"""Bravery audit for the overnight run. Checks NOTEBOOK.md against the ⚙ rules in CHARTER.md.

Usage:  .venv/bin/python audit.py [--now "YYYY-MM-DD HH:MM"] [--notebook PATH]
Appends one line per run to AUDIT.log (next to the notebook) and prints the report.
Exit code 0 = all rules pass, 1 = at least one rule fails.
"""
from __future__ import annotations

import argparse
import datetime as dt
import pathlib
import sys

FMT = "%Y-%m-%d %H:%M"
CATEGORIES = {"moonshot", "main", "check", "infra"}


def parse_table(text: str, header_first_cell: str) -> list[list[str]]:
    """Rows of the first markdown table whose header starts with `header_first_cell`."""
    rows, inside = [], False
    for line in text.splitlines():
        s = line.strip()
        if not s.startswith("|"):
            if inside:
                break
            continue
        cells = [c.strip() for c in s.strip("|").split("|")]
        if not inside:
            if cells and cells[0].lower() == header_first_cell:
                inside = True
            continue
        if set("".join(cells)) <= set("-: "):  # separator row
            continue
        rows.append(cells)
    return rows


def t(s: str) -> dt.datetime:
    return dt.datetime.strptime(s.strip(), FMT)


def audit(notebook: pathlib.Path, now: dt.datetime) -> tuple[bool, list[str]]:
    text = notebook.read_text()
    problems, lines = [], []

    # time log: | start | end | category | target | what |
    minutes = {c: 0.0 for c in CATEGORIES}
    stamps = []
    for r in parse_table(text, "start"):
        try:
            a, b, cat = t(r[0]), t(r[1]), r[2].lower()
        except (ValueError, IndexError):
            problems.append(f"unreadable time-log row: {r}")
            continue
        if cat not in CATEGORIES:
            problems.append(f"unknown category {cat!r} in time log")
            continue
        minutes[cat] += max((b - a).total_seconds() / 60, 0)
        stamps += [a, b]
    total = sum(minutes.values())

    # guess log: | id | logged | target | risk | guess | test | outcome |
    guesses = []
    for r in parse_table(text, "id"):
        try:
            guesses.append((t(r[1]), r[3].lower(), r[6] if len(r) > 6 else ""))
        except (ValueError, IndexError):
            problems.append(f"unreadable guess-log row: {r}")
    stamps += [g[0] for g in guesses]

    # portfolio: | item | rank | status | reason | pick back up when |   (item = "CODE: description")
    portfolio = parse_table(text, "item")
    statuses, ranked_active = {}, []
    for r in portfolio:
        item = r[0]
        code = item.split(":")[0].strip()
        status = r[2].lower() if len(r) > 2 else ""
        statuses[status] = statuses.get(status, 0) + 1
        if status not in {"active", "parked", "dropped", "done"}:
            problems.append(f"portfolio item without a valid status: {item[:50]!r} ({status!r})")
        try:
            rank = int(r[1])
        except (ValueError, IndexError):
            problems.append(f"portfolio item without an importance rank: {item[:50]!r}")
            continue
        if status == "active":
            ranked_active.append((rank, code))
    if not portfolio:
        problems.append("portfolio table missing or empty")
    top2 = {code for _, code in sorted(ranked_active)[:2]}

    # decision log: | time | decision | reason | most ambitious option |  (4th cell required from RULE_AMBITION on)
    RULE_AMBITION = t("2026-12-03 03:31")
    reviews = []
    for r in parse_table(text, "time"):
        try:
            when = t(r[0])
        except (ValueError, IndexError):
            problems.append(f"unreadable decision-log row: {r[:1]}")
            continue
        reviews.append(when)
        if when >= RULE_AMBITION and (len(r) < 4 or not r[3].strip()):
            problems.append(f"review at {r[0]} does not name the most ambitious option")
    stamps += reviews

    # time follows importance: >= 50% of time logged since the portfolio was created goes to the top-2 active
    if reviews:
        created = min(reviews)
        since, top = 0.0, 0.0
        for r in parse_table(text, "start"):
            try:
                a, b = t(r[0]), t(r[1])
            except (ValueError, IndexError):
                continue
            if b <= created:
                continue
            m = (b - max(a, created)).total_seconds() / 60
            since += m
            if r[3].strip() in top2:
                top += m
        lines.append(f"since portfolio: {since:.0f} min, top-2 active {sorted(top2)} got "
                     f"{(top / since if since else 0):.0%}")
        if since >= 30 and top / since < 0.50:
            problems.append(f"top-2 ranked active items got {top / since:.0%} < 50% of time since the portfolio was created")

    share = lambda c: minutes[c] / total if total else 0.0
    lines.append(f"logged {total/60:.2f} h | moonshot {share('moonshot'):.0%} | main {share('main'):.0%} "
                 f"| check {share('check'):.0%} | infra {share('infra'):.0%}")

    if total >= 120 and share("moonshot") < 0.50:
        problems.append(f"moonshot share {share('moonshot'):.0%} < 50%")
    if total >= 60 and share("check") > 0.10:
        problems.append(f"check share {share('check'):.0%} > 10%")

    bold = sum(g[1] == "bold" for g in guesses)
    lines.append(f"guesses {len(guesses)} | bold {bold} | resolved {sum(bool(g[2]) for g in guesses)}")
    if guesses and bold / len(guesses) < 0.60:
        problems.append(f"bold guesses {bold}/{len(guesses)} < 60%")

    lines.append("portfolio " + ", ".join(f"{k} {v}" for k, v in sorted(statuses.items()))
                 + f" | reviews {len(reviews)}")
    if reviews:
        gap_review = (now - max(reviews)).total_seconds() / 60
        lines.append(f"minutes since last portfolio review {gap_review:.0f}")
        if gap_review > 90:
            problems.append(f"no portfolio review for {gap_review:.0f} min (> 90)")
    else:
        problems.append("decision log has no reviews")

    if stamps:
        start = min(stamps)
        last_guess = max((g[0] for g in guesses), default=start)
        gap_guess = (now - last_guess).total_seconds() / 60
        gap_any = (now - max(stamps)).total_seconds() / 60
        lines.append(f"minutes since last guess {gap_guess:.0f} | since last entry {gap_any:.0f}")
        if gap_guess > 90:
            problems.append(f"no new guess for {gap_guess:.0f} min (> 90)")
        if gap_any > 75:
            problems.append(f"no notebook entry for {gap_any:.0f} min (> 75)")
    else:
        problems.append("notebook has no entries yet")

    return not problems, lines + [f"FAIL: {p}" for p in problems]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--now", help='override the clock, "YYYY-MM-DD HH:MM"')
    ap.add_argument("--notebook", default=str(pathlib.Path(__file__).with_name("NOTEBOOK.md")))
    a = ap.parse_args()
    now = t(a.now) if a.now else dt.datetime.now().replace(second=0, microsecond=0)
    nb = pathlib.Path(a.notebook)
    ok, lines = audit(nb, now)
    verdict = "PASS" if ok else "FAIL"
    report = f"[{now.strftime(FMT)}] {verdict} :: " + " || ".join(lines)
    with open(nb.with_name("AUDIT.log"), "a") as f:
        f.write(report + "\n")
    print(report)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

"""Append rows to NOTEBOOK.md tables and notes.

  log.py time  START END CATEGORY TARGET WHAT        (times "HH:MM", today's date assumed unless full)
  log.py guess ID TARGET RISK GUESS TEST             (logged-at = now)
  log.py outcome ID TEXT                              (fills the outcome cell of guess ID)
  log.py note TEXT                                    (timestamped note at the bottom)
"""
import datetime as dt
import pathlib
import sys

NB = pathlib.Path(__file__).resolve().parent.parent / "NOTEBOOK.md"


def stamp(s=None):
    now = dt.datetime.now()
    if s is None:
        return now.strftime("%Y-%m-%d %H:%M")
    return s if len(s) > 5 else now.strftime("%Y-%m-%d ") + s


def insert_row(text, header_first, row):
    lines = text.split("\n")
    i = next(k for k, l in enumerate(lines) if l.strip().startswith(f"| {header_first} |"))
    j = i + 2
    while j < len(lines) and lines[j].strip().startswith("|"):
        j += 1
    lines.insert(j, row)
    return "\n".join(lines)


def main(argv):
    kind, args = argv[0], argv[1:]
    text = NB.read_text()
    clean = lambda s: s.replace("|", "\\|").replace("\n", " ")
    if kind == "time":
        a, b, cat, tgt, what = args
        text = insert_row(text, "start", f"| {stamp(a)} | {stamp(b)} | {cat} | {tgt} | {clean(what)} |")
    elif kind == "guess":
        gid, tgt, risk, guess, test = args
        text = insert_row(text, "id", f"| {gid} | {stamp()} | {tgt} | {risk} | {clean(guess)} | {clean(test)} |  |")
    elif kind == "outcome":
        gid, out = args
        lines = text.split("\n")
        k = next(k for k, l in enumerate(lines) if l.startswith(f"| {gid} |"))
        cells = lines[k].rstrip().rstrip("|").split("|")
        cells[-1] = f" {clean(out)} "
        lines[k] = "|".join(cells) + "|"
        text = "\n".join(lines)
    elif kind == "note":
        text = text.rstrip("\n") + f"\n\n**{dt.datetime.now().strftime('%H:%M')}** {args[0]}\n"
    else:
        raise SystemExit(__doc__)
    NB.write_text(text)


if __name__ == "__main__":
    main(sys.argv[1:])

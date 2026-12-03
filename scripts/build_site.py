"""Render the overnight files as a small static site in the style of the chinese-world design notes (v3).

Pages: index (RESULTS.md), notebook (NOTEBOOK.md), resume (RESUME.md), charter (CHARTER.md), audit (AUDIT.log + git log).
Output: site/*.html. Rebuilt every loop cycle; serve site/ read-only.
"""
import datetime as dt
import html
import pathlib
import re
import subprocess

import markdown

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "site"
PAGES = [("index", "results", "RESULTS.md"), ("notebook", "notebook", "NOTEBOOK.md"),
         ("resume", "resume", "RESUME.md"), ("charter", "charter", "CHARTER.md"), ("audit", "audit + git", None)]
SWATCHES = ["var(--learnc)", "var(--build)", "var(--feel)", "var(--open)", "var(--frame)"]

CSS = """
:root { --bg:#f7f8f4; --ink:#18191a; --muted:#6b6e68; --faint:#a3a69f; --guide:#d5d8cf; --guide-on:#7d8a74;
  --bar:rgba(247,248,244,.92); --rule:#e3e6dd; --learnc:#9cc78f; --feel:#eaa984; --build:#8fb3dc; --open:#e5cf7f;
  --frame:#c9ccc3; --quote:#8a5cc4; --link:#3d6b8f; --code-bg:rgba(24,25,26,.06); --pass:#9cc78f; --fail:#eaa984;
  --ui: ui-rounded,"SF Pro Rounded",-apple-system,"Helvetica Neue",sans-serif; --mono: ui-monospace,"SF Mono",Menlo,monospace; }
:root[data-theme="dark"] { --bg:#161816; --ink:#e6e7e2; --muted:#9a9d96; --faint:#6c6f69; --guide:#33372f; --guide-on:#8fa384;
  --bar:rgba(22,24,22,.92); --rule:#2a2d28; --frame:#3a3d37; --quote:#b592e6; --link:#8fb8d8; --code-bg:rgba(230,231,226,.08); }
* { box-sizing:border-box; } html { -webkit-text-size-adjust:100%; text-size-adjust:100%; }
body { margin:0; background:var(--bg); color:var(--ink); font:16px/1.5 var(--ui); }
a { color:var(--link); overflow-wrap:anywhere; }
code { font:.86em var(--mono); background:var(--code-bg); border-radius:4px; padding:1px 4px; overflow-wrap:anywhere; }
pre { background:var(--code-bg); border-radius:8px; padding:10px 12px; overflow-x:auto; font-size:13px; }
pre code { background:none; padding:0; }
.wrap { max-width:820px; margin:0 auto; padding:0 16px 120px; }
.bar { position:sticky; top:0; z-index:5; background:var(--bar); backdrop-filter:blur(6px); -webkit-backdrop-filter:blur(6px); border-bottom:1px solid var(--rule); }
.bar .in { padding:8px 16px; display:flex; flex-wrap:wrap; justify-content:center; gap:6px 14px; align-items:center; font-size:13px; color:var(--muted); }
.bar button { font:inherit; color:var(--ink); background:none; border:1px solid var(--frame); border-radius:6px; padding:3px 9px; cursor:pointer; }
.bar button:hover { border-color:var(--guide-on); }
.bar .grp { display:flex; gap:4px; align-items:center; }
.theme { width:32px; height:26px; padding:0 !important; font-size:15px !important; line-height:1; }
header { padding:30px 0 12px; }
.rounds-nav { margin:0 0 14px; font-size:13px; color:var(--muted); }
.rounds-nav span { color:var(--ink); font-weight:600; }
h1 { margin:0; font-size:30px; line-height:1.15; letter-spacing:-.01em; }
.byline { margin:6px 0 0; color:var(--muted); font-size:14px; }
.chip { display:inline-block; padding:1px 8px; border-radius:10px; font-size:12px; font-weight:600; vertical-align:2px; }
.chip.pass { background:color-mix(in srgb, var(--pass) 40%, transparent); }
.chip.fail { background:color-mix(in srgb, var(--fail) 45%, transparent); }
details > summary { list-style:none; cursor:pointer; position:relative; padding-left:22px; border-radius:4px; }
details > summary::-webkit-details-marker { display:none; }
details > summary::before { content:""; position:absolute; left:5px; top:.62em; width:0; height:0; border-left:6px solid var(--faint);
  border-top:4.5px solid transparent; border-bottom:4.5px solid transparent; transition:transform .12s; }
details[open] > summary::before { transform:rotate(90deg); }
details > summary:hover::before { border-left-color:var(--ink); }
details:not([open]) > summary::after { content:" …"; color:var(--faint); font-weight:normal; }
.kids { position:relative; margin-left:9px; padding-left:20px; }
.kids::before { content:""; position:absolute; left:-6px; top:2px; bottom:4px; width:13px; cursor:pointer;
  background:linear-gradient(var(--guide),var(--guide)) center / 1px 100% no-repeat; }
.kids.on::before { background-image:linear-gradient(var(--guide-on),var(--guide-on)); background-size:2px 100%; }
.h2 { margin-top:26px; padding-top:18px; border-top:1px solid var(--rule); }
.h2 > summary { font-size:23px; font-weight:700; line-height:1.25; padding-left:26px; }
.h2 > summary::before { left:6px; top:.5em; }
.h2 > summary .sw { display:inline-block; width:11px; height:11px; border-radius:3px; margin-right:8px; vertical-align:2px; background:var(--frame); }
.h2 > .kids { margin-left:11px; margin-top:8px; }
.h3 { margin-top:14px; } .h3 > summary { font-size:18px; font-weight:600; font-style:italic; } .h3 > .kids { margin-top:4px; }
p { margin:6px 0; }
ul, ol { margin:6px 0; padding-left:22px; } li { margin:4px 0; } li::marker { color:var(--muted); }
blockquote { margin:10px 0; padding-left:12px; border-left:2px solid color-mix(in srgb, var(--quote) 40%, transparent); color:var(--quote); }
.table-scroll { overflow-x:auto; margin:8px 0 10px; }
table { border-collapse:collapse; width:100%; font-size:14px; line-height:1.4; }
th, td { padding:7px 10px 7px 0; border-bottom:1px solid var(--rule); text-align:left; vertical-align:top; }
th { font-size:12.5px; color:var(--muted); font-weight:600; }
table.wide { font-size:13px; } table.wide td { min-width:90px; }
td.pass { color:var(--guide-on); font-weight:600; } td.fail { color:#c4643a; font-weight:600; }
@media (max-width:600px) { table.wide thead { display:none; }
  table.wide, table.wide tbody, table.wide tr, table.wide td { display:block; width:auto; }
  table.wide tr { padding:8px 0; border-bottom:1px solid var(--rule); }
  table.wide td { border:0; padding:2px 0; min-width:0; }
  table.wide td::before { content:attr(data-label) ": "; color:var(--muted); font-size:12px; } }
@media (max-width:520px) { h1 { font-size:25px; } .h2 > summary { font-size:20px; } .h3 > summary { font-size:17px; }
  .kids { padding-left:15px; margin-left:7px; } .bar .in { padding-left:12px; padding-right:12px; gap:6px 10px; } }
"""

JS = """
const root = document.documentElement, themeBtn = document.getElementById('theme');
const setTheme = t => { root.dataset.theme = t; themeBtn.textContent = t === 'dark' ? '☀' : '☾'; };
try { setTheme(localStorage.getItem('kn-theme') || (matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light')); } catch { setTheme('light'); }
themeBtn.onclick = () => { const t = root.dataset.theme === 'dark' ? 'light' : 'dark'; setTheme(t); try { localStorage.setItem('kn-theme', t); } catch {} };
document.querySelectorAll('[data-act]').forEach(b => b.onclick = () =>
  document.querySelectorAll('details').forEach(d => d.open = b.dataset.act === 'open'));
document.querySelectorAll('.kids').forEach(k => {
  k.addEventListener('mousemove', e => k.classList.toggle('on', e.offsetX < 8 && e.target === k));
  k.addEventListener('mouseleave', () => k.classList.remove('on'));
  k.addEventListener('click', e => { if (e.target === k && e.offsetX < 8) k.parentElement.open = false; });
});
"""


def slug(s):
    return re.sub(r"[^a-z0-9]+", "-", re.sub(r"<[^>]+>", "", s).lower()).strip("-")[:60]


def nest(body):
    """Wrap h2/h3 sections in collapsible <details> with indent guides (the design-notes structure)."""
    parts = re.split(r"(<h[23][^>]*>.*?</h[23]>)", body, flags=re.S)
    out, open2, open3, n2 = [parts[0]], False, False, 0
    for chunk in parts[1:]:
        m = re.match(r"<h([23])[^>]*>(.*?)</h[23]>", chunk, flags=re.S)
        if not m:
            out.append(chunk); continue
        level, title = m.group(1), m.group(2)
        if level == "2":
            if open3: out.append("</div></details>"); open3 = False
            if open2: out.append("</div></details>")
            sw = SWATCHES[n2 % len(SWATCHES)]; n2 += 1
            out.append(f'<details class="h2" open id="{slug(title)}"><summary><span class="sw" style="background:{sw}"></span>{title}</summary><div class="kids">')
            open2 = True
        else:
            if open3: out.append("</div></details>")
            out.append(f'<details class="h3" open id="{slug(title)}"><summary>{title}</summary><div class="kids">')
            open3 = True
    if open3: out.append("</div></details>")
    if open2: out.append("</div></details>")
    return "".join(out)


def tables(body):
    def wrap(m):
        t = m.group(0)
        ncol = len(re.findall(r"<th", t.split("</tr>")[0]))
        cls = ' class="wide"' if ncol >= 4 else ""
        heads = [re.sub("<[^>]+>", "", h) for h in re.findall(r"<th[^>]*>(.*?)</th>", t, flags=re.S)]
        def label_row(r):
            cells = iter(heads)
            return re.sub(r"<td([^>]*)>", lambda c: f'<td{c.group(1)} data-label="{next(cells, "")}">', r.group(0))
        t = re.sub(r"<tr>.*?</tr>", label_row, t, flags=re.S)
        return f'<div class="table-scroll"><table{cls}>' + t[len("<table>"):] + "</div>"
    return re.sub(r"<table>.*?</table>", wrap, body, flags=re.S)


def audit_html():
    lines = [l for l in (ROOT / "AUDIT.log").read_text().splitlines() if l.strip()]
    rows = []
    for l in reversed(lines):
        m = re.match(r"\[(.*?)\] (PASS|FAIL) :: (.*)", l)
        if not m: continue
        when, verdict, rest = m.groups()
        rest = html.escape(rest).replace(" || ", "<br>")
        rows.append(f'<tr><td>{when}</td><td class="{verdict.lower()}">{verdict}</td><td>{rest}</td></tr>')
    log = subprocess.run(["git", "-C", str(ROOT), "log", "--date=format:%H:%M", "--format=%ad\t%s"], capture_output=True, text=True).stdout
    grows = "".join(f"<tr><td>{html.escape(a)}</td><td>{html.escape(b)}</td></tr>" for a, b in (x.split("\t", 1) for x in log.splitlines() if "\t" in x))
    sw = SWATCHES
    return (f'<details class="h2" open id="audit"><summary><span class="sw" style="background:{sw[0]}"></span>audit log (newest first)</summary><div class="kids">'
            f'<p>every audit run appends one line to <code>AUDIT.log</code>; it is never edited.</p>'
            f'<div class="table-scroll"><table><thead><tr><th>time</th><th>verdict</th><th>details</th></tr></thead><tbody>{"".join(rows)}</tbody></table></div></div></details>'
            f'<details class="h2" open id="git"><summary><span class="sw" style="background:{sw[1]}"></span>git history ({len(log.splitlines())} commits)</summary><div class="kids">'
            f'<div class="table-scroll"><table><thead><tr><th>time</th><th>commit</th></tr></thead><tbody>{grows}</tbody></table></div></div></details>')


def page(key, label, src):
    if src:
        text = (ROOT / src).read_text()
        m = re.match(r"#\s+(.+)\n", text)
        title = m.group(1) if m else label
        text = text[m.end():] if m else text
        body = markdown.markdown(text, extensions=["tables", "fenced_code", "sane_lists"])
        body = nest(tables(body))
    else:
        title, body = "audit log and git history", audit_html()
    last = [l for l in (ROOT / "AUDIT.log").read_text().splitlines() if l.strip()][-1]
    verdict = "pass" if "] PASS" in last else "fail"
    when = re.match(r"\[(.*?)\]", last).group(1)[-5:]
    nav = " · ".join(f"<span>{l}</span>" if k == key else f'<a href="{k}.html">{l}</a>' for k, l, _ in PAGES)
    now = dt.datetime.now().strftime("%b %-d, %Y %H:%M").lower()
    return f"""<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{html.escape(re.sub('<[^>]+>', '', title))}</title><style>{CSS}</style></head><body>
<div class="bar"><div class="in"><div class="grp"><button data-act="open">expand all</button><button data-act="close">collapse all</button></div>
<button class="theme" id="theme" title="switch light / dark" aria-label="switch light / dark">☾</button></div></div>
<div class="wrap"><header><p class="rounds-nav">{nav}</p><h1>{title}</h1>
<p class="byline">kempf–ness overnight run · page built {now} · last audit {when} <span class="chip {verdict}">{verdict.upper()}</span></p></header>
{body}</div><script>{JS}</script></body></html>"""


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    for key, label, src in PAGES:
        (OUT / f"{key}.html").write_text(page(key, label, src))
    print("built", ", ".join(f"site/{k}.html" for k, _, _ in PAGES))

# RESUME HERE (read this first after any interruption)

Updated every cycle. If you are a fresh session, or your context was compressed, read this file, then
CHARTER.md (rules), then the **Portfolio** and the last few **Decision log** rows in NOTEBOOK.md.
Nothing else needs re-deriving: results and proofs are in RESULTS.md, the full history is `git log`.

**Last updated:** 2026-12-03 06:03 · **Run ends:** 10:00 · **Loop prompt:**
`/loop keep working the Kempf–Ness overnight plan per CHARTER.md until 10:00 am`

## Environment

- Folder: `~/Desktop/classes/math-folklore/kempf-ness-overnight/`, Python `.venv/bin/python` (numpy, scipy, sympy, mpmath).
- Log helper: `.venv/bin/python scripts/log.py time|guess|outcome|note …` (writes NOTEBOOK.md tables).
- Audit: `.venv/bin/python audit.py` (appends to AUDIT.log; never edit or revert AUDIT.log).
- Commit after every cycle: `git -c user.name="Claude (overnight run)" -c user.email="noreply@anthropic.com" commit`.
- Decision-log rows are appended with a small inline Python snippet (see earlier commits); every row names the most ambitious option.

## Phone view (user asked 05:00)

- Public link (live while it runs): https://frozen-default-foam-dressing.trycloudflare.com/index.html
- Pages are built by `.venv/bin/python scripts/build_site.py` into `site/` (git-ignored). **Rebuild at the end of every cycle.**
- Served by `scripts/serve_site.py 8741` (127.0.0.1 only, no-store caching); tunnel `cloudflared tunnel --no-autoupdate --url http://127.0.0.1:8741`.
- PIDs: server 58634, tunnel 58641, watchdog 58681 (scratchpad `watchdog.sh`); both close automatically Fri Dec 4 05:03.
- If the user says they're done: kill the server and tunnel (check each PID's command first).

## Background jobs (check: `ps aux | grep -E "op1_msolve|msolve|scale_banded_pool|scale_iters"`)

| job | guess | output | relaunch if it died (from the folder) |
|---|---|---|---|
| Gauss-Newton (LM + CG) banded study, n = 200..1600 x 4 seeds | G30 (SCALE) | `results/scale_gn.txt` (one JSON line per run) | `.venv/bin/python scripts/scale_gn.py 200,400,800,1600 4 > results/scale_gn.txt` |

Run relaunches with the Bash tool's `run_in_background`, so their completion wakes the loop.

## Where things stand

- **Done/strong:** n = 2 closed form (Thm 1); complex-symmetric structure, CM coordinates, explicit metric for all n
  (Thm 2–2‴); OP3 resolved (Thm 6); OP2 symmetric half proved (Thm 4), n = 2 entropy exact (Thm 5).
- **OP1 (rank 1):** G17 SETTLED with msolve (installed, user-approved): n = 3 balanced point has degree 24, Galois group
  S₂₄, so no radical formula (Thm 2⁗ in RESULTS.md). n = 4 also done: degree 224, Galois S₂₂₄ (G27). Now G28: n = 5 degree.
- **Pending outcomes:** G30 (Gauss-Newton on banded). Done: G23 (dense flat), G25 (banded GD grows, falsified), G28 (n = 5 degree 3200), G29 conjecture d_n = 2^(2n-3)((n-1)!+1). When a job finishes: fill in the outcome (`log.py outcome`), update RESULTS.md,
  add a decision-log review, commit, audit.

## Next steps (in order)

1. When G30 finishes: compare cost (gradient-equivalents) vs n with GD's iterations (G25); record; update RESULTS scaling section.
3. Then, by importance rank: OP1 (any new executable angle on the inverse map), then OP5 (geodesics with the explicit
   metric), then OP4. Every switch needs a logged reason.
4. Before 10:00: final review, final audit, morning summary at the top of RESULTS.md, commit.

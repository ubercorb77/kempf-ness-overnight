# RESUME HERE (read this first after any interruption)

Updated every cycle. If you are a fresh session, or your context was compressed, read this file, then
CHARTER.md (rules), then the **Portfolio** and the last few **Decision log** rows in NOTEBOOK.md.
Nothing else needs re-deriving: results and proofs are in RESULTS.md, the full history is `git log`.

**Last updated:** 2026-12-03 06:21 · **Run ends:** 10:00 · **Loop prompt:**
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

## Background jobs (check: `ps aux | grep -E "julia|scale_hk"`)

Julia 1.13 (Homebrew) + HomotopyContinuation.jl are installed (project in `jl/`; run `julia --project=jl -t 8 ...`).

| job | guess | output | relaunch if it died (from the folder) |
|---|---|---|---|
| monodromy count, balancing (Brockett) problem, n = 6 | G34 (OP1) | `results/op1_hc_n6.txt` | `julia --project=jl -t 8 scripts/op1_hc.jl 6 0 nodegen 3 > results/op1_hc_n6.txt` |
| monodromy count, generic weights, n = 5 | G35 (OP1) | `results/op1_hc_generic_n5.txt` | `julia --project=jl -t 3 scripts/op1_hc_generic.jl 5 0 nodegen 3 > results/op1_hc_generic_n5.txt` |
| Ho-Kalman vs Gauss-Newton wall-clock, n = 400..3200 | G31 (SCALE) | `results/scale_hk.txt` | `.venv/bin/python scripts/scale_hk.py 3200 1 gn >> results/scale_hk.txt` |

Run relaunches with the Bash tool's `run_in_background`, so their completion wakes the loop.

## Where things stand

- **Done/strong:** n = 2 closed form (Thm 1); complex-symmetric structure, CM coordinates, explicit metric for all n
  (Thm 2–2‴); OP3 resolved (Thm 6); OP2 symmetric half proved (Thm 4), n = 2 entropy exact (Thm 5).
- **OP1 (rank 1):** G17 SETTLED with msolve (installed, user-approved): n = 3 balanced point has degree 24, Galois group
  S₂₄, so no radical formula (Thm 2⁗ in RESULTS.md). n = 4 also done: degree 224, Galois S₂₂₄ (G27). Now G28: n = 5 degree.
- **New tonight (06:10-06:20):** Thm 2⁵: d_n counts critical points of a Brockett function + linear term on SO(n,C); rank-one weights matter (G32); d_n = 2^(n-1) n! + e_n (G33). OEIS: 4,24,224,3200 = A224800 (predicts 70144 at n=6, vs G29's 103424); generic 4,40,960 = Bell(n) 2^C(n,2) (G35).
- **Pending outcomes:** G31, G34, G35. Done: G23 (dense flat), G25 (banded GD grows, falsified), G28 (n = 5 degree 3200), G29 conjecture d_n = 2^(2n-3)((n-1)!+1). When a job finishes: fill in the outcome (`log.py outcome`), update RESULTS.md,
  add a decision-log review, commit, audit.

## Next steps (in order)

1. When G34/G35/G31 finish: record outcomes, update RESULTS (Thm 2⁵ block and Result 5), decision-log review, commit, rebuild site.
3. Then, by importance rank: OP1 (any new executable angle on the inverse map), then OP5 (geodesics with the explicit
   metric), then OP4. Every switch needs a logged reason.
4. Before 10:00: final review, final audit, morning summary at the top of RESULTS.md, commit.

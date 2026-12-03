# RESUME HERE (read this first after any interruption)

Updated every cycle. If you are a fresh session, or your context was compressed, read this file, then
CHARTER.md (rules), then the **Portfolio** and the last few **Decision log** rows in NOTEBOOK.md.
Nothing else needs re-deriving: results and proofs are in RESULTS.md, the full history is `git log`.

**Last updated:** 2026-12-03 09:40 (RUN FINISHED at 10:00) · **Run ends:** 10:00 · **Loop prompt:**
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
| n = 6 rerun from a different start pair + trace test | G44 (OP1) | `results/op1_hc_n6b.txt`, solutions in `results/op1_sols_n6_b.jls` | `julia --project=jl -t 8 scripts/op1_hc_n6b.jl 6 0 nodegen > results/op1_hc_n6b.txt` |

Run relaunches with the Bash tool's `run_in_background`, so their completion wakes the loop.

## Where things stand

- **Done/strong:** n = 2 closed form (Thm 1); complex-symmetric structure, CM coordinates, explicit metric for all n
  (Thm 2–2‴); OP3 resolved (Thm 6); OP2 symmetric half proved (Thm 4), n = 2 entropy exact (Thm 5).
- **OP1 (rank 1):** G17 SETTLED with msolve (installed, user-approved): n = 3 balanced point has degree 24, Galois group
  S₂₄, so no radical formula (Thm 2⁗ in RESULTS.md). n = 4 also done: degree 224, Galois S₂₂₄ (G27). Now G28: n = 5 degree.
- **New tonight (06:10-06:20):** Thm 2⁵: d_n counts critical points of a Brockett function + linear term on SO(n,C); rank-one weights matter (G32); d_n = 2^(n-1) n! + e_n (G33). OEIS: 4,24,224,3200 = A224800 (predicts 70144 at n=6, vs G29's 103424); generic 4,40,960 = Bell(n) 2^C(n,2) (G35).
- **06:20-06:43:** G36/G37: solutions at infinity are rank-one isotropic escapes on the Vandermonde base locus; strata n=4: 192+32, n=5: 1920+1024+256. G38: generic weights keep all points finite, block decomposition with C_1..C_4 = 2, 0, 32, 512. G31 done (Ho-Kalman wins this benchmark).
- **07:00-08:05:** generic n=5 = 57216 (G35, G39 falsified), G40 block decomposition confirmed; G42 n=4 escape pairing verified; Lemma 7 PROVED (G43); n=6: d_6 >= 73382 (G34 partial; A224800 falsified).
- **08:05-09:41:** Thm 8 (escape-rate bound; d_2 = 4, d_3 = 24 proved), Cor 8.1 (n = 4 escape directions), G46 (parity = det), proof roadmap in RESULTS.
- **Still running after the run:** G44, n = 6 rerun + trace test (PID 78472, `results/op1_hc_n6b.txt`). If it reports 73382 and `trace test: true`, d_6 = 73382 is certified; if more, the first run was incomplete. Stop it with `kill 78472` after checking `ps -p 78472 -o args`. Done: G23 (dense flat), G25 (banded GD grows, falsified), G28 (n = 5 degree 3200), G29 conjecture d_n = 2^(2n-3)((n-1)!+1). When a job finishes: fill in the outcome (`log.py outcome`), update RESULTS.md,
  add a decision-log review, commit, audit.

## Next steps (in order)

0. When G44 finishes: record its outcome (`log.py outcome G44 ...`), update RESULTS (Thm 2⁗ paragraph, roadmap table, morning summary).
1. When G34/G35 finish: record outcomes, update RESULTS (Thm 2⁵ block and Result 5), decision-log review, commit, rebuild site.
3. Then, by importance rank: OP1 (any new executable angle on the inverse map), then OP5 (geodesics with the explicit
   metric), then OP4. Every switch needs a logged reason.
4. Before 10:00: final review, final audit, morning summary at the top of RESULTS.md, commit.

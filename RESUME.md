# RESUME HERE (read this first after any interruption)

Updated every cycle. If you are a fresh session, or your context was compressed, read this file, then
CHARTER.md (rules), then the **Portfolio** and the last few **Decision log** rows in NOTEBOOK.md.
Nothing else needs re-deriving: results and proofs are in RESULTS.md, the full history is `git log`.

**Last updated:** 2026-12-03 04:14 · **Run ends:** 10:00 · **Loop prompt:**
`/loop keep working the Kempf–Ness overnight plan per CHARTER.md until 10:00 am`

## Environment

- Folder: `~/Desktop/classes/math-folklore/kempf-ness-overnight/`, Python `.venv/bin/python` (numpy, scipy, sympy, mpmath).
- Log helper: `.venv/bin/python scripts/log.py time|guess|outcome|note …` (writes NOTEBOOK.md tables).
- Audit: `.venv/bin/python audit.py` (appends to AUDIT.log; never edit or revert AUDIT.log).
- Commit after every cycle: `git -c user.name="Claude (overnight run)" -c user.email="noreply@anthropic.com" commit`.
- Decision-log rows are appended with a small inline Python snippet (see earlier commits); every row names the most ambitious option.

## Background jobs (check: `ps aux | grep -E "op1_monodromy_sat|scale_banded_pool|scale_iters"`)

| job | guess | output | relaunch if it died (from the folder) |
|---|---|---|---|
| n = 3 monodromy, saturated tracker (attempt 5) | G17 (OP1) | `results/op1_monodromy_n3_sat.txt` | `.venv/bin/python scripts/op1_monodromy_sat.py 3 14 0 > results/op1_monodromy_n3_sat.txt` |
| banded iterations-vs-n study, 8 workers | G25 (SCALE) | `results/scale_banded.jsonl` (one JSON line per finished (n, seed)) | `.venv/bin/python scripts/scale_banded_pool.py results/scale_banded.jsonl` (re-runs all jobs; skip finished ones by hand if needed) |
| dense iterations-vs-n, n = 128 left | G23 (SCALE) | `results/scale_iters.txt` | `.venv/bin/python scripts/scale_iters.py > results/scale_iters.txt` (reruns n = 8…128) |

Run relaunches with the Bash tool's `run_in_background`, so their completion wakes the loop.

## Where things stand

- **Done/strong:** n = 2 closed form (Thm 1); complex-symmetric structure, CM coordinates, explicit metric for all n
  (Thm 2–2‴); OP3 resolved (Thm 6); OP2 symmetric half proved (Thm 4), n = 2 entropy exact (Thm 5).
- **Open core of OP1 (rank 1):** inverse spectral map (λ, R) → (x, y, u, v); is it expressible in radicals at n = 3? (G17).
  Four earlier approaches failed (see G17 outcome); attempt 5 is the saturated tracker with a fixed finite-solution filter.
- **Pending outcomes:** G17, G23, G25. When a job finishes: fill in the outcome (`log.py outcome`), update RESULTS.md,
  add a decision-log review, commit, audit.

## Next steps (in order)

1. When G17 finishes: if the loops give bijective permutations, report the group (order, transitive, symmetric, solvable).
   If tracks still fail, stop G17 for the night (five approaches) and ask the user in the morning about installing a
   homotopy-continuation package.
2. When G25/G23 finish: fit iterations vs n (log-log); record the outcome; update RESULTS.md's scaling section.
3. Then, by importance rank: OP1 (any new executable angle on the inverse map), then OP5 (geodesics with the explicit
   metric), then OP4. Every switch needs a logged reason.
4. Before 10:00: final review, final audit, morning summary at the top of RESULTS.md, commit.

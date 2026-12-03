# Overnight charter: Kempf–Ness open problems

Claude re-reads this file at the start of every work cycle (at least once an hour).
`audit.py` checks the numeric rules automatically. The rules don't change during the night.

## The targets (in priority order)

1. **Open Problem 1 for all n.** Find the exact balanced Γ at n = 2, then a high-order expansion around
   the normal case, then a pattern, then a conjecture for general n, then a proof attempt.
2. **Integrability.** Do the learning and balancing flows on Σ have hidden conserved quantities or a
   Lax pair? (Hint: the circulant locus gives the Calogero–Moser–Sutherland interaction, §7.2.)
3. **Settle the scaling question.** Use T\*T-preconditioned (natural-gradient) system identification to
   find a regime where it beats Ho–Kalman on wall-clock time, or argue convincingly that none exists.
4. **Formalize in Lean** the strongest result of the night (only if the user approved the download).

## Rules (audit.py checks the ones marked ⚙)

- ⚙ **Long shots get the time.** Once 2 hours are logged, targets 1–2 (`moonshot`) take ≥ 50% of
  logged time.
- ⚙ **Re-checking stays small.** Re-checking existing claims (`check`) takes ≤ 10% of logged time.
- ⚙ **Keep guessing.** A new guess goes in the guess log at least every 90 minutes.
- ⚙ **Guess big.** At least 60% of guesses are marked `bold`, meaning they'd be a new result if true.
- ⚙ **Don't stop.** The notebook gets a new entry at least every 75 minutes until 08:00.
- **Guess first, then test.** Each guess is logged *before* its test runs, and the result is filled
  in afterwards, including failures.
- **When something works, go harder.** The next step after a success is a stronger version of the
  same claim, not wrapping up.
- **Check results honestly.** Every claimed result gets a check level: `numeric` (float64, several
  seeds), `high-precision` (mpmath, ≥ 50 digits), `symbolic` (sympy), or `formal` (Lean). Never
  report a higher level than the one actually reached.
- **If an audit fails**, the next cycle starts with the boldest unfinished target, and the failure
  stays in the record.

## Record keeping

- `NOTEBOOK.md` has the time log, the guess log, and running notes. New entries are added at the
  bottom; earlier entries are never edited (a correction goes in as a new entry).
- `git commit` after every cycle, so the history shows what was written when.
- `audit.py` appends its result to `AUDIT.log` every cycle.

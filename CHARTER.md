# Overnight charter: Kempf–Ness open problems

Claude re-reads this file at the start of every work cycle (at least once an hour). **After any interruption
(compressed context, new session, lost connection), read `RESUME.md` first**: it says what is running, where
outputs go, how to relaunch, and what is next.
`audit.py` checks the numeric rules automatically. The rules don't change during the night.

## Courage

Courage in research begins with the belief that we can make meaningful progress on the problem before us. It means having the confidence to go after the heart of the problem rather than settling for what is immediately accessible or comfortable. There is something deeply rewarding about confronting the central difficulty, about pursuing the question whose answer would genuinely move things forward. We should aspire to tackle the meat, not just the gravy, and trust that with imagination, persistence, and thoughtful effort, we can accomplish more than we might initially believe possible.

Being brave in research is something we can actively cultivate. At every stage of a project, we can ask ourselves: What is the most meaningful progress we could make from where we stand today? What is the central obstacle, and what would it take to overcome it? Are we giving ourselves enough permission to pursue the ideas that excite us most? These questions should be a source of inspiration and possibility. They invite us to look beyond the obvious next step and imagine what we could achieve if we brought our full creativity, intelligence, and energy to the problem.

We can be strategic about our courage. Rather than allowing uncertainty to steer us toward marginal questions, we can develop creative ways of engaging directly with the central challenges. We can break difficult problems into insightful intermediate questions, explore unconventional approaches, and design investigations that give us a genuine chance of a breakthrough. The purpose of strategy is not to make our ambitions smaller, but to make our ambitions achievable. Every new insight, every unsuccessful attempt, and every unexpected observation can become a stepping stone toward something meaningful.

Above all, we should approach research with optimism and faith: faith in our ability to learn, faith in the power of sustained intellectual effort, and faith that problems that seem formidable today may become surprisingly tractable tomorrow. We do not need to know in advance exactly how we will succeed. Part of the beauty of research is discovering possibilities that we could not have anticipated when we began.

Let us make courage a habit of thought. Let us regularly renew our sense of what is possible, challenge unnecessarily conservative expectations, and direct our best efforts toward the questions that matter most within the problem we have chosen. We need not solve everything to do something remarkable. But we should give ourselves a genuine opportunity to make meaningful progress—and pursue that opportunity with enthusiasm, determination, creativity, and joy.


## The targets (in priority order)

1. **Open Problem 1 for all n.** Find the exact balanced Γ at n = 2, then a high-order expansion around
   the normal case, then a pattern, then a conjecture for general n, then a proof attempt.
2. **§10 Open Problem 2: entropy at a general point.** det of T\*T restricted to u(n) off the normal
   stratum, using the complex-symmetric balanced realization (G9–G11). (Replaced integrability at 03:28,
   which is now parked; see the portfolio.)
3. **Settle the scaling question.** Use T\*T-preconditioned (natural-gradient) system identification to
   find a regime where it beats Ho–Kalman on wall-clock time, or argue convincingly that none exists.
4. ~~Formalize in Lean~~ — dropped (decided 03:00: exact symbolic checking is enough tonight; the hour goes to target 2).

## Rules (audit.py checks the ones marked ⚙)

- ⚙ **Long shots get the time.** Once 2 hours are logged, targets 1–2 (`moonshot`) take ≥ 50% of
  logged time.
- ⚙ **Re-checking stays small.** Re-checking existing claims (`check`) takes ≤ 10% of logged time.
- ⚙ **Keep guessing.** A new guess goes in the guess log at least every 90 minutes.
- ⚙ **Guess big.** At least 60% of guesses are marked `bold`, meaning they'd be a new result if true.
- ⚙ **Don't stop.** The notebook gets a new entry at least every 75 minutes until 10:00.
- **Guess first, then test.** Each guess is logged *before* its test runs, and the result is filled
  in afterwards, including failures.
- **When something works, go harder.** The next step after a success is a stronger version of the
  same claim, not wrapping up.
- **Check results honestly.** Every claimed result gets a check level: `numeric` (float64, several
  seeds), `high-precision` (mpmath, ≥ 50 digits), or `symbolic` (sympy, exact rational arithmetic). Never
  report a higher level than the one actually reached.
- **If an audit fails**, the next cycle starts with the boldest unfinished target, and the failure
  stays in the record.

## Portfolio and decisions

- The full list of candidate problems, with status (`active` / `parked` / `dropped` / `done`), reason and
  pick-up condition, is the **Portfolio** table in `NOTEBOOK.md`.
- ⚙ **Review the portfolio** at every cycle and right after any result lands, and add a timestamped
  entry to the **Decision log** in `NOTEBOOK.md`, even when the decision is "no change". A review is due
  at least every 90 minutes. Each review answers two separate questions:
  1. Which problem's solution would matter most?
  2. What is the most ambitious step on it that has a genuine chance?

  Difficulty can shape the angle of attack, but it never decides which problem to work on. (The old
  single question, "what's the most meaningful problem I can make real progress on right now?",
  quietly rewarded tractability and was replaced at 03:31.)
- ⚙ **Every review names the most ambitious option.** Choosing anything else needs a one-line reason
  in that column: the burden of proof is on the safer choice. "Looks hard" is not a reason.
- **Importance ranks.** Every portfolio item has an importance rank, set by how much its solution
  would matter, not by how easy it looks. Changing a rank needs a result-based reason in the decision log.
- **Parking a higher-ranked item for a lower-ranked one** requires naming the specific obstacle and at
  least two distinct approaches that failed against it.
- ⚙ **Time follows importance.** At least 50% of the time logged since the portfolio was created
  (03:28) goes to the top two ranked active items (checked once 30 minutes have been logged since then).
- ⚙ **Every portfolio item has a status.**
- **No silent switches.** Nothing is dropped or parked without a decision-log entry, and every switch
  needs a reason: a result, a falsified guess, or at least about 30 minutes of honest effort.

## Record keeping

- `NOTEBOOK.md` has the time log, the guess log, and running notes. New entries are added at the
  bottom; earlier entries are never edited (a correction goes in as a new entry).
- `RESUME.md` is rewritten every cycle with the current state (running jobs, pending outcomes, next steps).
- `git commit` after every cycle, so the history shows what was written when.
- `audit.py` appends its result to `AUDIT.log` every cycle.

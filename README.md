# Kempf–Ness open problems: an overnight research log

One night (2026-12-03, ~03:00–10:00) of systematic work on the open problems in §10 of the notes
*Kempf–Ness for linear systems* (v6), done by Claude under a fixed charter, with a decision log and an automatic audit.
Everything that was tried, including what failed, is recorded here.

**Start with [RESULTS.md](RESULTS.md)**: the morning summary at the top has the main results, what was falsified and what is next.

## Headline results (SISO systems)

| result | status |
|---|---|
| Balanced point in closed form at n = 2 (Thm 1) | proved, checked symbolically |
| Complex-symmetric / Calogero–Moser form of the balanced point for every n (Thms 2–2‴) | proved, checked numerically n ≤ 8 |
| **No formula in radicals at n = 3, 4**: degree 24 and 224, Galois groups S₂₄ and S₂₂₄ (Thm 2⁗) | exact modular computation (msolve, 30 primes) + standard Galois theory |
| The degree counts critical points of a Brockett function plus a linear term on SO(n, ℂ) (Thm 2⁵) | reduction is algebra; equivalence with a *generic* linear term checked exactly for n ≤ 4 only |
| Counts 4, 24, 224, 3,200, and ≥ 73,440 at n = 6 | n ≤ 4 exact; n = 5 two methods agree; n = 6 a heuristic lower bound, uncertified |
| d_n = 2ⁿ⁻¹·n! + (branches escaping to infinity); escape-rate bound, so d₂ = 4 and d₃ = 24 (Lemma 7, Thm 8, Cor 8.1) | proved by hand (for the generic-linear-term version); unreviewed |
| Entropy: T\*T splits along o(n) ⊕ i·sym(n); the i·sym half is exactly 2ⁿ·∏\|R\|·\|V(λ)\|² (Thms 3, 4); exact at n = 2 (Thm 5) | proved, checked numerically n ≤ 6 |
| Open Problem 3: det(T\*T)·det h = \|V(λ)\|⁴, so Ric = 2i∂∂̄S off the discriminant (Thm 6) | proved, checked numerically n ≤ 5 |
| Scaling: matrix-free Gauss–Newton has flat cost in n; Ho–Kalman still wins on these benchmarks | numerical |

**Caveats.** The proofs were written overnight and have not been reviewed by anyone. At n = 5 the count 3,200 is the
number of critical points; irreducibility (and so the balanced point's degree) is shown only at n = 3, 4. Several guesses
were falsified during the night (two OEIS-suggested formulas among them); they are kept in NOTEBOOK.md.

## Layout

| file | what it is |
|---|---|
| [RESULTS.md](RESULTS.md) | theorems, proofs and evidence levels |
| [NOTEBOOK.md](NOTEBOOK.md) | time log, every guess (G1–G46) with its test and outcome, portfolio, decision log |
| [CHARTER.md](CHARTER.md) | the rules the run followed |
| [RESUME.md](RESUME.md) | recovery file used during the run (state at the end) |
| [audit.py](audit.py) | automatic checks of the charter's rules; history is written to local, git-ignored `AUDIT.log` |
| `scripts/` | one script per experiment (`t1_*`, `op1_*`, `op2_*`, `op3_*`, `scale_*`) |
| `results/` | raw outputs, including the msolve inputs and eliminants |
| `jl/` | Julia project (HomotopyContinuation.jl) |

## Reproducing

- Python 3.13 with numpy 2.5, scipy 1.18, sympy 1.14, mpmath 1.3: `python -m venv .venv && .venv/bin/pip install numpy scipy sympy mpmath`.
- [msolve](https://msolve.lip6.fr) 0.11 for the exact modular computations (`scripts/op1_msolve.py`, `scripts/op1_generic.py`).
- Julia 1.13 with HomotopyContinuation.jl: `julia --project=jl -e 'using Pkg; Pkg.instantiate()'`, then e.g.
  `julia --project=jl -t 8 scripts/op1_hc.jl 5 0 nodegen`.
- The n = 6 solution set (`results/op1_sols_n6_b.jls`, 43 MB) is not in the repository; `scripts/op1_hc_n6b.jl` regenerates it (~2 h).

## Open next steps

1. Certify d₆ (trace test or interval certification of the saved solutions).
2. Prove the n = 4 local lemma (one escaping branch per admissible direction), making d₄ = 224 a theorem.
3. Bound the escape exponent for all n; count branches per stratum to get a formula for d_n.
4. The o(n) entropy factor via expansions around normal systems.

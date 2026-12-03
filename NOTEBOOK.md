# Overnight notebook: Kempf–Ness open problems

Rules: see CHARTER.md. New entries are added at the bottom; earlier entries are never edited.
`audit.py` reads the two tables below.

## Time log

| start | end | category | target | what |
|---|---|---|---|---|
| 2026-12-03 02:45 | 2026-12-03 03:05 | infra | - | lab folder, charter, audit, venv |
| 2026-12-03 03:05 | 2026-12-03 03:06 | moonshot | T1 | n=2 SISO closed form: derivation, numeric + 50-digit + symbolic verification |

Categories: `moonshot` (targets 1–2), `main` (targets 3–4), `check` (re-checking existing claims), `infra` (setup, tooling).

## Guess log

| id | logged | target | risk | guess | test | outcome |
|---|---|---|---|---|---|---|
| G1 | 2026-12-03 03:03 | T1 | bold | n=2 SISO, exact: balanced shear \|g*\|=tanh(tau) where \|Delta\|^2 sinh(tau) + (\|R1\|+\|R2\|) tanh(tau) = 2 sqrt(\|R1\|\|R2\|) \|sin(theta/2)\|, theta=arg(R1 conj R2). Equivalently a quartic in u=e^tau (solvable by radicals). Kmin = sum\|lam\|^2 + \|Delta\|^2 sinh^2(tau) + 2\|R1+R2\| cosh(beta-tau), cosh(beta)=(\|R1\|+\|R2\|)/\|R1+R2\|. | build (A,B,C) from formula, check mu=0 at 50 digits + Markov params match; compare Kmin to independent numerical minimization over GL(2), 200 random H | CONFIRMED, symbolic. 600 random H: mu=0 to 1e-48 (50 digits), Markov params exact, brute-force min never below formula (worst -2e-15). Exact: sympy shows all 4 partials of the reduced energy vanish identically mod C^2=1+S^2 (t1_n2_symbolic.py); uniqueness from Cor 3.10. Needs lam1!=lam2, R1,R2!=0. |
| G2 | 2026-12-03 03:03 | T1 | bold | n=2 SISO balanced Gram matrix in gauge b=(1,1): Gamma = [[\|R1\|cosh tau, gamma],[conj gamma, \|R2\| cosh tau]], \|gamma\| = sqrt(\|R1\|\|R2\|) sinh tau, arg gamma = arg(-(1-e^{i theta})) | same test as G1 | CONFIRMED, symbolic (same tests). First attempt had arg gam missing a complex conjugate; Kmin was right but Gamma wrong. Fixed: arg gam = arg(-conj(1-e^{i theta})). |
| G3 | 2026-12-03 03:03 | T1 | bold | Geometric meaning: in hyperbolic 3-space Pos(2)/scale, tau is the hyperbolic distance from the balanced point to the geodesic of diagonal (normal) Gram matrices, and the B,C terms are horofunctions; the solution is a 1-D balance between the \|Delta\|^2 sinh^2(dist) potential and the horofunction pull | derive the dist formula independently and compare to tau on random data | CONFIRMED by computation: for det-normalized 2x2 Gamma, min_s tr(diag(e^-s,e^s) Gamma)/2 = 1/sqrt(1-\|g\|^2) = cosh(dist to diagonal geodesic), so \|g\| = tanh(dist) and tau IS the hyperbolic distance (curvature -1) from the balanced point to the normal geodesic. B,C terms are b*Gamma b and c Gamma^-1 c* with b b*, c*c rank one = horofunctions (exp of Busemann functions) in H^3. |

Risk: `bold` (a new result if true) or `safe`. Outcome: filled in after the test, with its check level.

## Notes

**03:02** Run starts. User set the end time to 10:00 and agreed to skip Lean. Courage section added to CHARTER.md by the user.

**03:03** Derivation (paper, 03:05-03:20): gauge b=(1,1), c=(R1,R2), Gamma=S*S. K = sum|lam|^2 + |Delta|^2|gam|^2/d + x+y+2Re gam + (y r1 + x r2 - 2Re(gam R1 conj R2))/d, d=xy-|gam|^2. Optimize phase of gam, then x,y at fixed xy (AM-GM), then substitute |gam|^2=d sinh^2 tau. Key identity: F^2-G^2=|R1+R2|^2=|h1|^2 independent of d, so the d-dependence enters only through a hyperbolic angle beta(d), minimized at d=|R1||R2| (AM-GM again). Reduces everything to one equation in tau.

**03:06** RESULT 1 (Open Problem 1, n=2 SISO, solved): the balanced shear is |g*| = tanh(tau), tau = hyperbolic distance from the balanced point to the normal geodesic, solving |Delta|^2 sinh(tau) + (|R1|+|R2|) tanh(tau) = 2 sqrt(|R1||R2|) |sin(theta/2)|. Kmin = sum|lam|^2 + |Delta|^2 sinh^2 tau + 2|R1+R2| cosh(beta - tau), cosh beta = (|R1|+|R2|)/|R1+R2|. Limits: Delta->inf gives the conformal value 2(|R1|+|R2|) (Prop 7.2); Delta->0 gives 2|R1+R2| = 2|h1| (Cauchy-Schwarz floor). Linearization reproduces Thm 6.2's Omega12 denominator. Next (charter: go harder): n=2 MIMO; general n via the symmetric-space picture.

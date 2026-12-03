"""G24 via the tau-involution: at n = 2, h = G_V - w w* / |T(xi_o)|^2 (rank-one correction), all explicit in tau."""
import sys, numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0]); import kn
rng = np.random.default_rng(6)
def explicit_h(lam, R):
    tau, beta = kn.n2_tau(abs(lam[0] - lam[1]) ** 2, abs(R[0]), abs(R[1]), np.angle(R[0] * np.conj(R[1])))
    psi = np.sqrt(R.astype(complex))
    best = None
    for sg in (1, -1):
        a = sg * tau
        E = np.array([[np.cosh(a), 1j * np.sinh(a)], [-1j * np.sinh(a), np.cosh(a)]])     # Gamma in psi-gauge
        S = np.array([[np.cosh(a / 2), 1j * np.sinh(a / 2)], [-1j * np.sinh(a / 2), np.cosh(a / 2)]])
        Si = np.linalg.inv(S); Ei = np.linalg.inv(E)
        A, B, C = S @ np.diag(lam) @ Si, S @ psi.reshape(2, 1), psi.reshape(1, 2) @ Si
        if np.linalg.norm(kn.mu(A, B, C)) > 1e-8: continue
        GV = np.zeros((4, 4), complex)
        GV[:2, :2] = E * Ei.T                                            # Fiedler matrix
        GV[2:, 2:] = (E + Ei.T) / (4 * np.outer(psi.conj(), psi))
        xo = np.array([[0, 1], [-1, 0]], complex)
        To = np.concatenate([(xo @ A - A @ xo).ravel(), (xo @ B).ravel(), (-C @ xo).ravel()])
        lifts = []
        for j in range(4):
            dl = np.zeros(2, complex); dp = np.zeros(2, complex)
            if j < 2: dl[j] = 1
            else: dp[j - 2] = 1 / (2 * psi[j - 2])
            lifts.append(np.concatenate([(S @ np.diag(dl) @ Si).ravel(), (S @ dp).ravel(), (dp @ Si).ravel()]))
        Vm = np.column_stack(lifts)
        GV_direct = Vm.conj().T @ Vm
        w = Vm.conj().T @ To
        best = (GV - np.outer(w, w.conj()) / np.real(np.vdot(To, To)), np.linalg.norm(GV - GV_direct))
    return best
def numeric_h(lam, R):
    A, B, C = kn.realization(lam, R); A, B, C, _ = kn.newton_balance(A, B, C, tol=1e-15)
    l, V = np.linalg.eig(A); V = V[:, [int(np.argmin(abs(l - x))) for x in lam]]
    S = V * np.linalg.solve(V, B).ravel(); Si = np.linalg.inv(S)
    A, B, C = S @ np.diag(lam) @ Si, S @ np.ones((2, 1)), R.reshape(1, 2) @ Si
    vec = lambda a, b, c: np.concatenate([a.ravel(), b.ravel(), c.ravel()])
    Tc = np.column_stack([vec(X @ A - A @ X, X @ B, -C @ X) for X in [np.eye(2)[:, [i]] @ np.eye(2)[[j]] for i in range(2) for j in range(2)]])
    lifts = []
    for j in range(4):
        dl = np.zeros(2, complex); dR = np.zeros(2, complex); (dl if j < 2 else dR)[j % 2] = 1
        lifts.append(vec(S @ np.diag(dl) @ Si, np.zeros((2, 1)), dR.reshape(1, 2) @ Si))
    Vm = np.column_stack(lifts); W = Vm - Tc @ np.linalg.solve(Tc.conj().T @ Tc, Tc.conj().T @ Vm)
    return W.conj().T @ W
worst, worstGV = 0, 0
for _ in range(20):
    lam = rng.normal(size=2) + 1j * rng.normal(size=2); R = rng.normal(size=2) + 1j * rng.normal(size=2)
    he, gv_err = explicit_h(lam, R); hn = numeric_h(lam, R)
    worst = max(worst, np.linalg.norm(he - hn) / np.linalg.norm(hn)); worstGV = max(worstGV, gv_err)
print(f"G_V block formula vs direct Gram: worst {worstGV:.1e};  rank-one formula h vs numeric quotient metric: worst rel err {worst:.2e} (20 random H)")

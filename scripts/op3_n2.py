"""G13 (OP3) at n = 2 SISO: is F = log det h + 2S - log|lam1 - lam2|^2 pluriharmonic in z = (lam1, lam2, R1, R2)?

h = quotient Kahler metric in holomorphic coordinates z: holomorphic lift v_j = d/dz_j of the realization
(S Lam S^-1, S 1, R S^-1) at fixed balanced S, projected orthogonally to the complexified orbit T(gl(2,C)).
2S = log det_C(T*T | gl(2,C)) + const. dd-bar F by central finite differences.
"""
import sys
import numpy as np
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import kn


def balanced_S(z):
    lam, R = z[:2], z[2:]
    A, B, C = kn.realization(lam, R)
    A, B, C, _ = kn.newton_balance(A, B, C, tol=1e-15)
    # recover S with A = S Lam S^-1, B = S 1 (gauge b_hat = 1)
    l, V = np.linalg.eig(A)
    order = [int(np.argmin(abs(l - x))) for x in lam]
    V = V[:, order]
    w = np.linalg.solve(V, B).ravel()
    return V * w


def gl_basis(n):
    out = []
    for i in range(n):
        for j in range(n):
            E = np.zeros((n, n), complex); E[i, j] = 1; out.append(E)
    return out


def vec(A, B, C):
    return np.concatenate([A.ravel(), B.ravel(), C.ravel()])


def F_parts(z):
    S = balanced_S(z)
    Si = np.linalg.inv(S)
    lam, R = z[:2], z[2:]
    A, B, C = S @ np.diag(lam) @ Si, S @ np.ones((2, 1)), R.reshape(1, 2) @ Si
    Tcols = np.column_stack([vec(X @ A - A @ X, X @ B, -C @ X) for X in gl_basis(2)])   # complex-linear T on gl(2,C)
    TT = Tcols.conj().T @ Tcols
    lifts = []
    for j in range(4):
        dlam = np.zeros(2, complex); dR = np.zeros(2, complex)
        if j < 2: dlam[j] = 1
        else: dR[j - 2] = 1
        lifts.append(vec(S @ np.diag(dlam) @ Si, np.zeros((2, 1)), dR.reshape(1, 2) @ Si))
    Vm = np.column_stack(lifts)
    W = Vm - Tcols @ np.linalg.solve(TT, Tcols.conj().T @ Vm)    # orthogonal to complexified orbit
    h = W.conj().T @ W
    return np.log(np.real(np.linalg.det(h))), np.log(np.real(np.linalg.det(TT))), np.log(abs(lam[0] - lam[1]) ** 2)


def ddbar(f, z, eps=2e-3):
    """Complex Hessian d^2 f / dz_j d conj(z_k) by central differences (f real)."""
    m = len(z); H = np.zeros((m, m), complex)
    e = np.eye(m)
    def fx(dx):
        return f(z + dx)
    for j in range(m):
        for k in range(m):
            # d/dz_j d/dzbar_k = 1/4 (d_xj - i d_yj)(d_xk + i d_yk)
            val = 0
            for a, ca in ((e[j], 1), (1j * e[j], -1j)):
                for b, cb in ((e[k], 1), (1j * e[k], 1j)):
                    d2 = (fx(eps * (a + b)) - fx(eps * (a - b)) - fx(eps * (b - a)) + fx(-eps * (a + b))) / (4 * eps**2)
                    val += ca * cb * d2
            H[j, k] = val / 4
    return H


if __name__ == "__main__":
    rng = np.random.default_rng(3)
    for trial in range(4):
        z = rng.normal(size=4) + 1j * rng.normal(size=4)
        parts = lambda zz: F_parts(zz)
        Hh = ddbar(lambda zz: parts(zz)[0], z)
        HF = ddbar(lambda zz: parts(zz)[0] + parts(zz)[1] - parts(zz)[2], z)
        Hs = ddbar(lambda zz: parts(zz)[1], z)
        print(f"trial {trial}: |ddbar log det h| = {np.linalg.norm(Hh):.4f}, |ddbar 2S| = {np.linalg.norm(Hs):.4f}, "
              f"|ddbar F| = {np.linalg.norm(HF):.2e}  (ratio {np.linalg.norm(HF) / np.linalg.norm(Hh):.2e})", flush=True)

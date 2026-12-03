"""G18: full vs complex-symmetric parametrization for SISO Markov-parameter fitting (plain GD + backtracking).

Loss L = sum_{k=0}^{K-1} |C A^k B - h_k|^2.  Recovery error: relative error of the first 2K Markov parameters
against the noiseless ground truth.  Usage: scale_sym.py n seeds
"""
import sys
import time

import numpy as np


def markov(A, B, C, K):
    out, v = np.empty(K, complex), B[:, 0].copy()
    for k in range(K):
        out[k] = C[0] @ v
        v = A @ v
    return out


def loss_grad_full(A, B, C, h):
    K = len(h); n = A.shape[0]
    P = np.empty((K, n), complex); v = B[:, 0].copy()
    for k in range(K):
        P[k] = v; v = A @ v
    Q = np.empty((K, n), complex); w = C[0].copy()          # backward Krylov vectors  C A^k
    for k in range(K):
        Q[k] = w; w = w @ A
    r = Q[:, :0].sum(1) if False else P @ C[0] - h           # r_k = C A^k B - h_k
    L = np.sum(abs(r) ** 2)
    gC = (r[:, None] * P.conj()).sum(0)                     # dL/d conj(C)
    gB = (r[:, None] * Q.conj()).sum(0)
    # dL/d conj(A) = sum_k r_k sum_{j<k} (C A^j)^* (A^{k-1-j} B)^*
    gA = np.zeros((n, n), complex)
    for k in range(1, K):
        gA += r[k] * Q[:k].conj().T @ P[k - 1::-1][:k].conj()
    return L, gA, gB[:, None], gC[None, :]


def loss_grad_sym(A, B, h):
    """Same loss with C = B^T, A = A^T: backward vectors are transposes of forward ones (Q = P), no second pass."""
    K = len(h); n = A.shape[0]
    P = np.empty((K, n), complex); v = B[:, 0].copy()
    for k in range(K):
        P[k] = v; v = A @ v
    r = P @ B[:, 0] - h                                     # B^T A^k B = (A^k B) . B  (A symmetric)
    L = np.sum(abs(r) ** 2)
    gB = 2 * (r[:, None] * P.conj()).sum(0)                 # B enters twice
    gA = np.zeros((n, n), complex)
    for k in range(1, K):
        gA += r[k] * P[:k].conj().T @ P[k - 1::-1][:k].conj()
    gA = (gA + gA.T) / 2 * 2 / 2                            # symmetric by construction; keep it exactly symmetric
    return L, gA, gB[:, None]


def run(n, seed, sym, iters_max=20000, target=1e-2, noise=1e-3):
    rng = np.random.default_rng(seed)
    cn = lambda *s: (rng.normal(size=s) + 1j * rng.normal(size=s)) / np.sqrt(2)
    A0 = cn(n, n); A0 *= 0.8 / max(abs(np.linalg.eigvals(A0)))
    B0, C0 = cn(n, 1), cn(1, n)
    K = 4 * n
    htrue = markov(A0, B0, C0, 2 * K)
    h = htrue[:K] + noise * np.linalg.norm(htrue[:K]) / np.sqrt(K) * cn(K)
    r2 = np.random.default_rng(seed + 1000)
    c2 = lambda *s: (r2.normal(size=s) + 1j * r2.normal(size=s)) / np.sqrt(2)
    A = c2(n, n) * 0.5 / np.sqrt(n); B = c2(n, 1) * 0.5; C = c2(1, n) * 0.5
    if sym:
        A = (A + A.T) / 2; C = B.T.copy()
    eta, t0 = 1e-2, time.perf_counter()
    for it in range(iters_max):
        if sym:
            L, gA, gB = loss_grad_sym(A, B, h)
        else:
            L, gA, gB, gC = loss_grad_full(A, B, C, h)
        if it % 25 == 0:
            Cc = B.T if sym else C
            err = np.linalg.norm(markov(A, B, Cc, 2 * K) - htrue) / np.linalg.norm(htrue)
            if err < target:
                return it, time.perf_counter() - t0, err
        gn = np.sum(abs(gA) ** 2) + np.sum(abs(gB) ** 2) + (0 if sym else np.sum(abs(gC) ** 2))
        while True:
            A2, B2 = A - eta * gA, B - eta * gB
            C2 = B2.T if sym else C - eta * gC
            L2 = np.sum(abs(markov(A2, B2, C2, K) - h) ** 2)
            if L2 <= L - 0.25 * eta * gn or eta < 1e-14:
                break
            eta *= 0.5
        A, B, C = A2, B2, C2
        eta *= 1.3
    return None, time.perf_counter() - t0, err


if __name__ == "__main__":
    # gradient check of both
    rng = np.random.default_rng(0); n = 4
    cn = lambda *s: rng.normal(size=s) + 1j * rng.normal(size=s)
    A, B, C, h = cn(n, n) * 0.3, cn(n, 1), cn(1, n), cn(12)
    L, gA, gB, gC = loss_grad_full(A, B, C, h)
    E = cn(n, n); eps = 1e-6
    fd = (loss_grad_full(A + eps * E, B, C, h)[0] - loss_grad_full(A - eps * E, B, C, h)[0]) / (2 * eps)
    print(f"full grad check (A dir): fd {fd:.10f} vs analytic {2 * np.real(np.vdot(gA, E)):.10f}")
    As = (A + A.T) / 2; Es = (E + E.T) / 2; Eb = cn(n, 1)
    L, gA, gB = loss_grad_sym(As, B, h)
    fd = (loss_grad_sym(As + eps * Es, B, h)[0] - loss_grad_sym(As - eps * Es, B, h)[0]) / (2 * eps)
    fdb = (loss_grad_sym(As, B + eps * Eb, h)[0] - loss_grad_sym(As, B - eps * Eb, h)[0]) / (2 * eps)
    print(f"sym grad check: A {fd:.10f} vs {2 * np.real(np.vdot(gA, Es)):.10f};  B {fdb:.10f} vs {2 * np.real(np.vdot(gB, Eb)):.10f}")
    ns = [int(x) for x in sys.argv[1].split(",")] if len(sys.argv) > 1 else [8]
    seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    for n in ns:
        for sym in (False, True):
            res = [run(n, s, sym) for s in range(seeds)]
            its = [r[0] for r in res]; tms = [r[1] for r in res]
            ok = [i for i in its if i is not None]
            print(f"n={n:3d} {'sym ' if sym else 'full'}: reached {len(ok)}/{seeds}; iters median "
                  f"{np.median(ok) if ok else float('nan'):.0f}; time median {np.median(tms):.2f}s; "
                  f"time/iter {np.median([t / max(1, (i or 20000)) for t, i in zip(tms, its)]) * 1e3:.3f} ms", flush=True)

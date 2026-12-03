"""G25: banded SISO system identification, iterations to fixed recovery error vs n (A.4's open item (a)).

A is tridiagonal, stored as three diagonals (sub, main, super). Loss L = sum_{k<K} |C A^k B - h_k|^2.
Gradient by the adjoint (costate) recursion, O(K n) per step:
  P_0 = B, P_{k+1} = A P_k;  r_k = C P_k - h_k
  mu_K = 0, mu_k = A^* mu_{k+1} + C^* r_k   (so dL/d conj(A) = sum_{k} mu_{k+1} P_k^*, restricted to the band)
  dL/d conj(B) = mu_0,  dL/d conj(C) = sum_k r_k P_k^*
Usage: scale_banded.py n1,n2,... seeds
"""
import sys
import time

import numpy as np


def matvec(d, x):  # d = (sub, main, sup); returns A x
    y = d[1] * x
    y[1:] += d[0] * x[:-1]
    y[:-1] += d[2] * x[1:]
    return y


def matvec_H(d, x):  # A^* x
    y = np.conj(d[1]) * x
    y[:-1] += np.conj(d[0]) * x[1:]
    y[1:] += np.conj(d[2]) * x[:-1]
    return y


def forward(d, B, C, K):
    P = np.empty((K, len(B)), complex); v = B.copy()
    for k in range(K):
        P[k] = v; v = matvec(d, v)
    return P, P @ C


def loss_grad(d, B, C, h):
    K = len(h)
    P, m = forward(d, B, C, K)
    r = m - h
    L = np.sum(abs(r) ** 2)
    gsub = np.zeros(len(B) - 1, complex); gmain = np.zeros(len(B), complex); gsup = np.zeros(len(B) - 1, complex)
    mu = np.zeros(len(B), complex)
    gC = np.zeros(len(B), complex)
    for k in range(K - 1, -1, -1):
        # mu currently = mu_{k+1}; gradient contribution mu_{k+1} P_k^* on the band
        Pk = np.conj(P[k])
        gmain += mu * Pk
        gsub += mu[1:] * Pk[:-1]
        gsup += mu[:-1] * Pk[1:]
        mu = matvec_H(d, mu) + np.conj(C) * r[k]
        gC += r[k] * Pk
    return L, (gsub, gmain, gsup), mu, gC


def make_truth(n, rng, g=None):
    g = min(0.4, 3.0 / n) if g is None else g   # bounded transient growth ~ e^{g n} <= e^3
    sub = np.exp(-g) * np.ones(n - 1) * (1 + 0.1 * rng.normal(size=n - 1))
    sup = np.exp(g) * np.ones(n - 1) * (1 + 0.1 * rng.normal(size=n - 1))
    main = 0.3 * (rng.normal(size=n) + 1j * rng.normal(size=n))
    d = [sub.astype(complex), main, sup.astype(complex)]
    # spectral radius of the tridiagonal matrix (dense eig is fine for n <= 2000 once per truth)
    A = np.diag(d[1]) + np.diag(d[0], -1) + np.diag(d[2], 1)
    s = 0.9 / max(abs(np.linalg.eigvals(A)))
    d = [x * s for x in d]
    B = (rng.normal(size=n) + 1j * rng.normal(size=n)) / np.sqrt(2 * n)
    C = (rng.normal(size=n) + 1j * rng.normal(size=n)) / np.sqrt(2)
    return d, B, C


def run(n, seed, target=1e-2, noise=1e-3, iters_max=20000):
    rng = np.random.default_rng(seed)
    d0, B0, C0 = make_truth(n, rng)
    K = 2 * n
    _, htrue = forward(d0, B0, C0, 2 * K)
    h = htrue[:K] + noise * np.linalg.norm(htrue[:K]) / np.sqrt(K) * (rng.normal(size=K) + 1j * rng.normal(size=K)) / np.sqrt(2)
    r2 = np.random.default_rng(seed + 777)
    c2 = lambda k, sc: sc * (r2.normal(size=k) + 1j * r2.normal(size=k)) / np.sqrt(2)
    d = [c2(n - 1, 0.3), c2(n, 0.3), c2(n - 1, 0.3)]
    gers = np.abs(d[1]).copy(); gers[1:] += np.abs(d[0]); gers[:-1] += np.abs(d[2])
    d = [x * (0.7 / gers.max()) for x in d]          # stable start: Gershgorin radius <= 0.7
    B, C = c2(n, 0.3 / np.sqrt(n)), c2(n, 0.3)
    eta, t0, err = 1e-2, time.perf_counter(), np.nan
    for it in range(iters_max):
        L, gd, gB, gC = loss_grad(d, B, C, h)
        if it % 25 == 0:
            err = np.linalg.norm(forward(d, B, C, 2 * K)[1] - htrue) / np.linalg.norm(htrue)
            if err < target:
                return it, time.perf_counter() - t0, err
        gn = sum(np.sum(abs(x) ** 2) for x in gd) + np.sum(abs(gB) ** 2) + np.sum(abs(gC) ** 2)
        while True:
            d2 = [x - eta * gx for x, gx in zip(d, gd)]; B2 = B - eta * gB; C2 = C - eta * gC
            L2 = np.sum(abs(forward(d2, B2, C2, K)[1] - h) ** 2)
            if L2 <= L - 0.25 * eta * gn or eta < 1e-16:
                break
            eta *= 0.5
        d, B, C = d2, B2, C2
        eta *= 1.3
        if not np.isfinite(L2):
            return None, time.perf_counter() - t0, np.nan
    return None, time.perf_counter() - t0, err


if __name__ == "__main__":
    rng = np.random.default_rng(0); n = 6
    c = lambda k: rng.normal(size=k) + 1j * rng.normal(size=k)
    d = [0.3 * c(n - 1), 0.3 * c(n), 0.3 * c(n - 1)]; B, C, h = c(n), c(n), c(10)
    L, gd, gB, gC = loss_grad(d, B, C, h)
    eps = 1e-6; errs = []
    for idx in range(3):
        E = c(len(d[idx])); dp = [x.copy() for x in d]; dm = [x.copy() for x in d]
        dp[idx] = dp[idx] + eps * E; dm[idx] = dm[idx] - eps * E
        fd = (loss_grad(dp, B, C, h)[0] - loss_grad(dm, B, C, h)[0]) / (2 * eps)
        errs.append(abs(fd - 2 * np.real(np.vdot(gd[idx], E))) / abs(fd))
    E = c(n); fdB = (loss_grad(d, B + eps * E, C, h)[0] - loss_grad(d, B - eps * E, C, h)[0]) / (2 * eps)
    fdC = (loss_grad(d, B, C + eps * E, h)[0] - loss_grad(d, B, C - eps * E, h)[0]) / (2 * eps)
    errs += [abs(fdB - 2 * np.real(np.vdot(gB, E))) / abs(fdB), abs(fdC - 2 * np.real(np.vdot(gC, E))) / abs(fdC)]
    print("gradient check rel errs (sub, main, sup, B, C):", " ".join(f"{e:.1e}" for e in errs), flush=True)
    ns = [int(a) for a in sys.argv[1].split(",")] if len(sys.argv) > 1 else [100]
    seeds = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    for n in ns:
        res = [run(n, s) for s in range(seeds)]
        its = [r[0] for r in res]; ok = [i for i in its if i is not None]
        print(f"n={n:5d}: iters {its}; median {np.median(ok) if ok else float('nan')}; reached {len(ok)}/{seeds}; "
              f"sec/run median {np.median([r[1] for r in res]):.1f}; final errs {[f'{r[2]:.1e}' for r in res]}", flush=True)

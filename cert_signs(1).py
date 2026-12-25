"""Certified exclusion of every coefficient sequence allowed by the Lean Frobenius relations.

Rigorous computer-assisted check (Arb via python-flint, exact integers, Higham bound for the
float64 dot products). Needs numpy and python-flint (tested with 0.9.0). Runtime about 13 min.
Usage: python3 cert_signs.py  -> prints the certificate and writes certificate.json beside it.
"""
import json, os
import numpy as np
from flint import arb, acb, ctx

ctx.prec = 200
N = 80
u = 2.0 ** -53
gam = lambda n: n * u / (1 - n * u)
G = gam(410)


def up(x):
    return (float(x.mid()) + float(x.rad())) * (1 + 1e-15) + 1e-300


dl = {pow(3, j, 1951): j for j in range(1950)}
e_chi = lambda p: (2 * dl[p]) % 5          # Lean chi(p) = zeta5^e  (chi 3 = zeta^2)
order3 = [2, 13, 43, 59, 67]
order5 = [3, 11, 17, 19, 31, 37, 41, 53, 61, 79]
zero = [5, 7, 23, 29, 47, 71, 73]
free = order3 + order5


def unit(k):
    v = np.zeros(5, np.int64); v[k % 5] = 1; return v


def sq(p):
    return (3 * e_chi(p)) % 5                 # s = zeta^sq with s^2 = chi(p)


cands = {}
for p in order3:
    k = sq(p); cands[p] = np.array([unit(k), -unit(k)])
for p in order5:
    k = sq(p)
    sphi = unit(k) + unit(k + 1) + unit(k + 4)   # s*phi,   phi = 1 + z + z^4
    sinv = unit(k + 1) + unit(k + 4)             # s/phi, 1/phi = z + z^4
    cands[p] = np.array([sphi, -sphi, sinv, -sinv])
strides = {}; s = 1
for p in free:
    strides[p] = s; s *= len(cands[p])
total = s


def fact(n):
    f = {}; d = 2
    while n > 1:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    return f


F = {n: fact(n) for n in range(2, N + 1)}
cmul = lambda a, b: np.stack([sum(a[i] * b[(j - i) % 5] for i in range(5)) for j in range(5)])
norm = lambda c: c - c.min(axis=0, keepdims=True)

# ---- Arb constants ----
pi = arb.pi(); sN = arb(1951).sqrt(); y0 = 1 / sN
zeta = (acb(2) / 5).exp_pi_i()
tau = acb(0)
for j in range(1950):
    k = pow(3, j, 1951); tau += zeta ** ((-2 * j) % 5) * (acb(2 * k) / 1951).exp_pi_i()
eps0 = -zeta ** 2 * tau / sN                 # Lean eps0
thetas = [0.0, 0.15, -0.15, 0.3, -0.3]
V, Vr, KAP = {}, {}, {}
for th in thetas:
    thb = arb(th); rot = acb(0, thb).exp(); kap = eps0.conjugate() * acb(0, -3 * thb).exp()
    KAP[th] = up(abs(kap))
    mids = np.zeros((N + 1, 5), complex); rads = np.zeros((N + 1, 5))
    for n in range(1, N + 1):
        w = n * (2 * pi * n * y0 * rot).bessel_k(0)
        for j in range(5):
            Wnj = w * zeta ** j; Vb = Wnj + kap * Wnj.conjugate()
            m = complex(float(Vb.real.mid()), float(Vb.imag.mid()))
            mids[n, j] = m; rads[n, j] = (up(Vb.real.rad() + Vb.imag.rad()) + 4 * u * abs(m)) * (1 + 1e-6)
    V[th], Vr[th] = mids, rads


def dfun(n):
    c = 1
    for k in fact(n).values():
        c *= k + 1
    return c


def tail_cert(th):   # >= sum_{n>80} n d(n) K0(2 pi n y0 cos th)
    c = 2 * pi * y0 * arb(th).cos(); T = arb(0)
    for n in range(81, 4001):
        T += n * dfun(n) * (c * n).bessel_k(0)
    x0 = c * 4001; lead = arb(4001) ** 2 * (pi / (2 * x0)).sqrt() * (-x0).exp()
    T += lead / (1 - (-c).exp() * (arb(4002) / 4001) ** 2)
    return up(T)


TC = {a: tail_cert(a) for a in (0.0, 0.15, 0.3)}


def evalD(idx, ths):
    M = len(idx)
    pv = {p: cands[p][(idx // strides[p]) % len(cands[p])].T.copy() for p in free}
    for p in zero:
        pv[p] = np.zeros((5, M), np.int64)
    one = np.zeros((5, M), np.int64); one[0] = 1
    pp = {}
    for p, kmax in ((2, 6), (3, 3), (5, 2), (7, 2)):
        a = [one, pv[p]]; e = e_chi(p)
        for k in range(2, kmax + 1):
            a.append(norm(cmul(pv[p], a[k - 1]) - np.roll(a[k - 2], e, axis=0)))
        pp[p] = a
    D = {t: np.zeros(M, complex) for t in ths}; E = {t: np.zeros(M) for t in ths}
    for n in range(1, N + 1):
        term = one
        if n > 1:
            for p, k in F[n].items():
                term = cmul(term, pp[p][k] if p in pp else pv[p])
            term = norm(term)
        tf = term.astype(float); ta = np.abs(tf)
        for t in ths:
            D[t] += V[t][n] @ tf
            E[t] += (Vr[t][n] + 2 * G * np.abs(V[t][n])) @ ta
    return D, E


thr = {t: (1 + KAP[t]) * TC[abs(t)] for t in thetas}
lower0 = np.empty(total)
chunk = 1 << 20
for st in range(0, total, chunk):
    idx = np.arange(st, min(total, st + chunk), dtype=np.int64)
    D, E = evalD(idx, [0.0])
    lower0[st:st + len(idx)] = np.abs(D[0.0]) * (1 - 4 * u) - E[0.0]
ok0 = lower0 > thr[0.0]
weak = np.nonzero(~ok0)[0]
D, E = evalD(weak, thetas)
best = np.zeros(len(weak))
for t in thetas:
    best = np.maximum(best, (np.abs(D[t]) * (1 - 4 * u) - E[t]) / thr[t])
cert = {"candidates": int(total), "excluded_at_y0": int(ok0.sum()), "needing_rotated_point": int(len(weak)),
        "all_excluded": bool(np.all(best > 1)), "min_best_ratio_rotated": float(best.min()),
        "min_slack_at_y0": float((lower0 - thr[0.0])[ok0].min()), "tail_upper": {str(k): v for k, v in TC.items()}}
print(cert)
json.dump(cert, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json"), "w"), indent=1)

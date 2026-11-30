#!/usr/bin/env python3
# py-rules-ok: exact rational check of one example, under one minute
"""Exact check of the Case 3 example in Appendix B of paper.tex (colliding poles).

(p,p') = (7,9), interior weight lambda = h_{5,2}, k = 1, N = 16, varpi = 3, E = 2.
The first-layer singular vectors have levels 10 and 14, so M^+ = 6 and M^- = 2, and
both leading Taylor coefficients at d_1 = h_{1,3} have 3-adic valuation -11.
The script computes H_6(mu^+) and H_2(mu^-) at d_1 and d_2 = h_{1,-3} with the
recursion that keeps the labels (u,1), compares them with Shapovalov inversion in
exact arithmetic, takes the torus norms N_{5,2} and N_{2,7} from their linear
factors and the Jantzen norms from Proposition 9.1, and checks X_1 and H_rat against
the formulas of Appendix B, and X_1 H_rat != 1.  --search lists the strict two-vector
levels of Case 3 with equal valuations at d_1 for p' <= 33, p <= 13, k <= 2 and
max(M^+, M^-) <= 14; the example is the first by max(M^+, M^-) and N.

Every check prints PASS or FAIL; the exit code is the number of failures.
Usage: python3 -u tools/check_case3_example.py [--search] [-h]
"""
import sys
import time
from fractions import Fraction as F
from math import factorial, gcd

if "-h" in sys.argv or "--help" in sys.argv:
    print(__doc__)
    sys.exit(0)

P, Q, R0, S0, N = 7, 9, 5, 2, 16
T0, FAIL = time.time(), 0


def log(m):
    print(f"[{time.time() - T0:6.1f}s] {m}", flush=True)


def check(name, ok):
    global FAIL
    log(f"{'PASS' if ok else 'FAIL'}: {name}")
    FAIL += not ok


def val(x, w=3):
    x = F(x)
    n, m, v = abs(x.numerator), x.denominator, 0
    while n % w == 0:
        n //= w
        v += 1
    while m % w == 0:
        m //= w
        v -= 1
    return v


def dx(x, p=P, q=Q):
    return F(x * x - (q - p) ** 2, 4 * p * q)


def mult(u, v, d, T):
    """R_{u,v} at b^2 = T: (1/2) T^(2uv-1) prod (mT+n)^-1 times the torus norm."""
    out = F(1, 2) * T ** (2 * u * v - 1)
    for m in range(1 - u, u + 1):
        for n in range(1 - v, v + 1):
            if (m, n) not in ((0, 0), (u, v)):
                out /= m * T + n
    for k in range(1, 2 * u, 2):
        for l0 in range(1, 2 * v, 2):
            for l in (l0, -l0):
                out *= F(1, 4) / T * ((1 - k) * T + (1 - l)) * ((1 + k) * T + (1 + l)) - d
    return out


def H_rec(M, Delta, d, T):
    """H_M by the recursion with the labels (u,1) only (d = h_{1,+-3})."""
    if M == 0:
        return F(1)
    hu = lambda u: F(1, 4) * ((T + 1) ** 2 - (u * T + 1) ** 2) / T
    return sum(mult(u, 1, d, T) / (Delta - hu(u)) * H_rec(M - u, hu(u) + u, d, T) for u in range(1, M + 1))


def parts(n, mx=None):
    mx = mx or n
    if n == 0:
        yield ()
    for k in range(min(n, mx), 0, -1):
        for t in parts(n - k, k):
            yield (k,) + t


def F_gram(M, h, c, d):
    """F_M = Tr(G^-1 rho) by exact inversion."""
    bas = list(parts(M))
    cache = {}

    def act(k, Y):   # L_k L_{-Y}|h>, k > 0, as a dict of partitions
        if (k, Y) in cache:
            return cache[k, Y]
        res = {}
        if Y:
            y, rest = Y[0], Y[1:]
            def add(Z, cf):
                if cf:
                    res[Z] = res.get(Z, F(0)) + cf
            for Z, cf in act(k, rest).items():
                for W, g in low(y, Z).items():
                    add(W, cf * g)
            n = k - y
            lev = sum(rest)
            if n == 0:
                add(rest, 2 * k * (h + lev) + c * F(k ** 3 - k, 12))
            elif n > 0:
                for Z, cf in act(n, rest).items():
                    add(Z, (k + y) * cf)
            else:
                for W, g in low(-n, rest).items():
                    add(W, (k + y) * g)
        cache[k, Y] = res
        return res

    def low(y, Z):   # L_{-y} L_{-Z}|h> in the ordered basis (parts decreasing)
        if not Z or y >= Z[0]:
            return {(y,) + Z: F(1)}
        res = {}
        for W, g in low(y, Z[1:]).items():
            for V, e in low(Z[0], W).items():
                res[V] = res.get(V, F(0)) + g * e
        for W, g in low(y + Z[0], Z[1:]).items():
            res[W] = res.get(W, F(0)) + (Z[0] - y) * g
        return res

    def pair(Y, vec):   # <h| L_Y vec, L_Y = L_{y_l} ... L_{y_1}: apply L_{y_1} first
        for y in Y:
            new = {}
            for Z, cf in vec.items():
                for W, g in act(y, Z).items():
                    new[W] = new.get(W, F(0)) + cf * g
            vec = new
        return vec.get((), F(0))

    mem = {}

    def rho(Y, vec_key):   # <h| L_Y V L_{-Z} |h>
        if (Y, vec_key) in mem:
            return mem[Y, vec_key]
        Z = vec_key
        if not Y:
            # <h|V L_{-z1}...: move L_{-z1} to the bra; factor from the commutator
            r = F(1)
            lev = sum(Z)
            for z in Z:
                lev -= z
                r *= z * d + lev   # -[L_-z, V] on z^{m1-m2-d}, m1 = 0, m2 = lev
            mem[Y, vec_key] = r
            return r
        # L_Y = L_{Y'} L_{y_1}: commute L_{y_1} through V
        y, rest = Y[0], Y[1:]
        m1, m2 = sum(rest), sum(Z)
        r = (y * d + (m1 - m2)) * rho(rest, Z)
        for W, g in act(y, Z).items():
            r += g * rho(rest, W)
        mem[Y, vec_key] = r
        return r

    n = len(bas)
    A = [[pair(Y, {Z: F(1)}) for Z in bas] + [rho(Z, Y) for Z in bas] for Y in bas]
    for i in range(n):
        pv = next(r for r in range(i, n) if A[r][i] != 0)
        A[i], A[pv] = A[pv], A[i]
        iv = 1 / A[i][i]
        A[i] = [x * iv for x in A[i]]
        for r in range(n):
            if r != i and A[r][i] != 0:
                f = A[r][i]
                A[r] = [a - f * b for a, b in zip(A[r], A[i])]
    return sum(A[i][n + i] for i in range(n))


def H_gram(M, h, c, d):
    eta = [1, -1, -1, 0, 0, 1, 0, 1]
    return sum(eta[j] * F_gram(M - j, h, c, d) for j in range(M + 1) if eta[j])


def taylor1(R, S, pt):
    out, seen = F(1), 0
    for a in range(1, 2 * R, 2):
        for l in range(1, 2 * S, 2):
            for r in (dx(Q * a - P * l), dx(Q * a + P * l)):
                if r == pt and not seen:
                    seen = 1
                else:
                    out *= pt - r
    assert seen
    return out


def search():
    def odd_primes(n):
        return [w for w in range(3, n + 1, 2) if n % w == 0 and all(w % t for t in range(3, int(w ** .5) + 1, 2))]
    hits = []
    for q in range(6, 34):
        for p in range(2, 14):
            if gcd(p, q) != 1:
                continue
            for w in odd_primes(q):
                E = val(q, w)
                for r in range(1, p):
                    for s in range(2, q - 1):
                        if s % w not in (1, w - 1) or q * r + p * s >= p * q:
                            continue
                        n0, n1 = q * r - p * s, q * r + p * s
                        lv = {1: (r * s, (p - r) * (q - s)), 2: (p * q + n0, p * q - n0),
                              3: ((r + p) * (s + q), (2 * p - r) * (2 * q - s))}
                        for k in (1, 2):
                            lab = {1: ([(r, s)], [(p - r, q - s)]),
                                   2: ([(r, s), (p + r, q - s)], [(r, s), (p - r, q + s)])}[k]
                            nk = {1: (n1, 2 * p * q - n1), 2: (2 * p * q + n0, 2 * p * q - n0)}[k]
                            for n in range(max(lv[k]) + 1, min(lv[k + 1])):
                                M = (n - lv[k][0], n - lv[k][1])
                                if max(M) > 14:
                                    break
                                V = []
                                for i in (0, 1):
                                    t = -M[i] * E
                                    for x1, sg in ((q - 3 * p, 1), (q - p, -1)):
                                        for a, b in lab[i]:
                                            for A in range(1, 2 * a, 2):
                                                for l in range(1, 2 * b, 2):
                                                    for x in (q * A - p * l, q * A + p * l):
                                                        if x * x != x1 * x1:
                                                            t += sg * val(x1 * x1 - x * x, w)
                                    for u in range(1, M[i] + 1):
                                        t -= val(u, w) + val(nk[i] ** 2 - (q * u - p) ** 2, w)
                                    V.append(t)
                                if V[0] == V[1]:
                                    hits.append((max(M), n, p, q, r, s, k, w, M, V[0]))
    hits.sort()
    log(f"{len(hits)} levels; first: {hits[:3]}")
    check("the first level is (p,p')=(7,9), (r,s)=(5,2), N=16", hits[0][1:6] == (16, 7, 9, 5, 2))


def main():
    T, c = F(-Q, P), 1 - F(6 * (Q - P) ** 2, P * Q)
    lam, mup, mum = dx(Q * R0 - P * S0), dx(59), dx(67)
    check("levels 10 and 14", mup - lam == 10 and mum - lam == 14)
    d1, d2 = dx(Q - 3 * P), dx(Q + 3 * P)
    log(f"c={c} lambda={lam} mu+={mup} mu-={mum} d1={d1} d2={d2}")
    th = -F(Q * R0 - P * S0, 2 * (Q - P))
    gp, gm = taylor1(5, 2, F(0)) / th, taylor1(2, 7, F(0)) / (-th)
    res = {}
    for nm, pt in (("d1", d1), ("d2", d2)):
        hp, hm = H_rec(6, mup, pt, T), H_rec(2, mum, pt, T)
        check(f"H_6, H_2 at {nm}: recursion equals Shapovalov inversion",
              hp == H_gram(6, mup, c, pt) and hm == H_gram(2, mum, c, pt))
        a, b = taylor1(5, 2, pt) / gp, taylor1(2, 7, pt) / gm
        res[nm] = (a, hp, b, hm)
        log(f"{nm}: v3 norm ratios {val(a)}, {val(b)}; blocks {val(hp)}, {val(hm)}; terms {val(a*hp)}, {val(b*hm)}")
        log(f"    H_2(mu-) = {hm}, ratio of the two terms = {a*hp/(b*hm)} = {float(a*hp/(b*hm)):.6g}")
    X = (res["d1"][0] / res["d1"][2]) / (res["d2"][0] / res["d2"][2])
    Hr = (res["d1"][1] / res["d2"][1]) / (res["d1"][3] / res["d2"][3])
    log(f"X_1={X}; v3(X_1-1)={val(X-1)}; v3(H_rat-1)={val(Hr-1)}; H_rat={Hr}")
    check("both terms have valuation -11 at d_1", val(res["d1"][0] * res["d1"][1]) == -11 == val(res["d1"][2] * res["d1"][3]))
    check("X_1 formula", X == -F(67 * (67 ** 2 - 49), 59 * (59 ** 2 - 49)) == F(-12395, 8437))
    check("v_3(X_1-1) = 1 = E - v_3(59^2-7^2)", val(X - 1) == 1 == 2 - val(59 ** 2 - 49))
    check("v_3(H_rat-1) = 3 >= v(k)+E = 2", val(Hr - 1) == 3)
    check("X_1 H_rat != 1, v_3(X_1 H_rat - 1) = 1", val(X * Hr - 1) == 1)
    if "--search" in sys.argv:
        search()
    log(f"done, {FAIL} failure(s)")
    return FAIL


if __name__ == "__main__":
    sys.exit(main())

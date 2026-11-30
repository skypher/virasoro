"""Exact check of the short proof of Proposition 9.1 (Section 8.1 route).

Usage: python3 -u tools/check_prop91.py [-h]
For coprime (p,p') and interior labels it computes, with u = T - T*, T = b^2:
 (1) the lowest d-coefficient of the leading u-coefficient of R_g for every label
     g from a node to a node at odd layer distance D = 2m+1, against
     (-1)^m theta_g / (m!^2 (p(p'-p)/p')^(2m)) d^D;
 (2) Top(lambda -> mu_k^+-) from Lemma 8.5(ii) (odd k) and Proposition 8.6 (even k),
     lowest d-coefficient, against Theta_k (+-theta)^k.
Progress is printed per model; a failed case is printed and stops the run.
"""
import sys
from fractions import Fraction as F
from math import gcd, factorial, comb
if '-h' in sys.argv or '--help' in sys.argv:
    print(__doc__); sys.exit(0)

def node_data(p, q, r, s, kmax):
    n0, n1, N0 = q*r - p*s, q*r + p*s, 2*p*q
    nodes = {(0, 0): (n0, F(0))}
    for k in range(1, kmax + 1):
        j = k // 2
        for sg in (1, -1):
            m = n0 + sg*j*N0 if k % 2 == 0 else (n1 + j*N0 if sg == 1 else n1 - (j + 1)*N0)
            nodes[(k, sg)] = (m, F(sg*k, 2))
    return n0, n1, N0, nodes

def lead(p, q, u, v):
    """Leading u-coefficient of A_g times N_g(b*,d): (pole order, [order in d, lowest coefficient]).
    Works with T: A_g = (1/2) prod (aT+e)^-1 b^(2uv*2-2-...): the power of b is even and combines with N_g;
    here A_g = (1/2) T^(2uv-1) prod (aT+e)^-1 and N_g factors are -d + (1/4)T^-1((1-k)T+(1-l))((1+k)T+(1+l))."""
    T = F(-q, p)
    A = F(1, 2) * T**(2*u*v - 1)
    pole = 0
    for a in range(1 - u, u + 1):
        for e in range(1 - v, v + 1):
            if (a, e) in ((0, 0), (u, v)):
                continue
            val = a*T + e
            if val == 0:
                pole += 1; A /= a        # (aT+e) = a u
            else:
                A /= val
    order, coef = 0, A
    for k in range(1, 2*u, 2):
        for l0 in range(1, 2*v, 2):
            for l in (l0, -l0):
                c0 = F(1, 4) / T * ((1 - k)*T + (1 - l)) * ((1 + k)*T + (1 + l))
                if c0 == 0:
                    order += 1; coef = -coef
                else:
                    coef *= c0
    return pole, order, coef

def run():
    tot1 = tot2 = 0
    models = [(p, q) for p in range(2, 7) for q in range(2, 9) if gcd(p, q) == 1 and p != q]
    for p, q in models:
        kmax = 4 if p*q > 14 else 6
        T = F(-q, p)
        c_ = F(p*(q - p), q)
        for r in range(1, p):
            for s in range(1, q):
                if q*r + p*s >= p*q:
                    continue
                n0, n1, N0, nodes = node_data(p, q, r, s, kmax)
                th = F(-n0, 2*(q - p))
                def label(x, y):
                    mx, my = nodes[x][0], nodes[y][0]
                    eps = 1 if my > 0 else -1
                    U, V = F(eps*(my + mx), 2*q), F(eps*(my - mx), 2*p)
                    assert U.denominator == V.denominator == 1 and U > 0 and V > 0
                    return int(U), int(V), eps
                # (1)
                for x in nodes:
                    for y in nodes:
                        D = y[0] - x[0]
                        if D <= 0 or D % 2 == 0:
                            continue
                        U, V, eps = label(x, y)
                        if U*V > 220:
                            continue
                        m = (D - 1)//2
                        pole, order, coef = lead(p, q, U, V)
                        thg = F(-(q*U - p*V), 2*(q - p))
                        want = (-1)**m * thg / (factorial(m)**2 * c_**(2*m))
                        if (pole, order, coef) != (D - 1, D, want):
                            print('FAIL (1)', p, q, r, s, x, y, pole, order, coef, want); sys.exit(1)
                        tot1 += 1
                # (2)
                def slope(x, y):
                    return F(q*q - p*p - nodes[x][0]*nodes[y][0], 4*q*q)
                def low(k):
                    return (-1)**(k//2) * comb(k - 1, (k - 1)//2)
                for k in range(1, kmax + 1):
                    for sg in (1, -1):
                        mu = (k, sg)
                        if k % 2 == 1:
                            U, V, eps = label((0, 0), mu)
                            if U*V > 220:
                                continue
                            pole, order, coef = lead(p, q, U, V)
                            for L in range(1, k, 2):
                                for s2 in (1, -1):
                                    coef *= slope((0, 0), mu) - slope((0, 0), (L, s2))
                        else:
                            j = k//2
                            tn = (k - 1, 1)
                            U, V, eps = label(tn, mu)
                            if U*V > 220:
                                continue
                            pole, order, c1 = lead(p, q, U, V)
                            kap = nodes[mu][1] / (nodes[(k - 1, -1)][1] - nodes[tn][1])
                            coef = low(k - 1)*th**(k - 1) * c1 / (F(nodes[tn][0], n0)*kap)
                            order += k - 1
                        if order != k or coef != low(k)*(sg*th)**k:
                            print('FAIL (2)', p, q, r, s, mu, order, coef, low(k)*(sg*th)**k); sys.exit(1)
                        tot2 += 1
        print('model', (p, q), 'ok; cumulative', tot1, tot2, flush=True)
    print('PASS: (1)', tot1, 'labels, (2)', tot2, 'top values', flush=True)

run()

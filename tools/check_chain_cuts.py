# py-rules-ok: exact check of small cases, under one minute
"""Exact checks of chain cuts (paper.tex, Sections 8.1 and 8.2) and of the 15/7 of the traces paper. Usage: python3 -u tools/check_chain_cuts.py [-h]
(1) interior nodes: chain coefficients from actual residues; resolvent formula, normalized chain coefficients,
    cutting identity  rhat_psi (pi_{i+1}-pi_{i-1}) = kappa rhat_psi' rhat_psi'' , the moment facts, Theorem 8.8;
(2) boundary nodes: the same with sign -eps in place of +1, the one-step recursion, Theorem 8.11(ii);
(3) traces: first-layer ratio of label (1,2), (k,m)=(0,1) at T=-4/3 equals 15/7 = 8/7 - (-1)."""
import sys
from fractions import Fraction as F
from math import gcd, comb, factorial
from itertools import product
if '-h' in sys.argv or '--help' in sys.argv:
    print(__doc__); sys.exit(0)
NCH = 0
def lead_R(p, q, u, v, d):
    """leading coefficient in (T-T*) of R_g/(2 b-power): pole order and value at T* (common b-powers are even and dropped
    consistently: R_g is a function of T)."""
    T = F(-q, p); A = F(1, 2) * T**(2*u*v - 1); pole = 0
    for a in range(1-u, u+1):
        for e in range(1-v, v+1):
            if (a, e) in ((0, 0), (u, v)): continue
            x = a*T + e
            if x == 0: pole += 1; A /= a
            else: A /= x
    for k in range(1, 2*u, 2):
        for l0 in range(1, 2*v, 2):
            for l in (l0, -l0):
                A *= F(1, 4)/T*((1-k)*T + (1-l))*((1+k)*T + (1+l)) - d
    return pole, A
def fform(j, l, D):
    n = (D-1)//2
    if j % 2 == 1 and D % 2 == 1: return F(0)
    i = j//2
    return F((-1)**i*comb(n, i)*comb(l+n, i), comb(l+D-1, i))
def chains(nodes, a, b, step):
    if a == b: return [[b]]
    out = []
    for c in nodes:
        if nodes[c]['L'] > nodes[a]['L'] and step(nodes[c]['L']-nodes[a]['L']) and (c == b or nodes[c]['L'] < nodes[b]['L']):
            for t in chains(nodes, c, b, step): out.append([a]+t)
    return out
def analyse(p, q, nodes, sgn, step, rg, interior, Lmax):
    """sgn: slope h'_{nu theta} = const - sgn*m_nu*m_theta (interior sgn=1, boundary sgn=-eps)"""
    global NCH
    slope = lambda a, b: F(q*q - p*p - sgn*nodes[a]['m']*nodes[b]['m'], 4*q*q)   # d/dT slope
    N0 = 2*p*q
    r = {}
    def rpsi(c):
        x = F(1)
        for i in range(len(c)-1): x *= rg(c[i], c[i+1])
        for i in range(1, len(c)-1): x /= slope(c[i-1], c[i]) - slope(c[i], c[i+1])
        return x
    Top, rh, FS, CH = {}, {}, {}, {}
    names = list(nodes)
    pairs = [(a, b) for a in names for b in names if 0 < nodes[b]['L']-nodes[a]['L'] and nodes[b]['L'] <= Lmax]
    for a, b in pairs:
        D = nodes[b]['L']-nodes[a]['L']; cs = chains(nodes, a, b, step); CH[a, b] = cs
        FS[a, b] = sorted({c[1] for c in cs}); assert len(FS[a, b]) == D
        for k in range(1, D+1):
            s = sum(rpsi(c)*slope(c[0], c[1])**(k-1) for c in cs)
            if k < D: assert s == 0
            else: Top[a, b] = s
        assert Top[a, b] != 0
        for th in FS[a, b]:
            lhs = sum(rpsi(c) for c in cs if c[1] == th); pr = F(1)
            for t2 in FS[a, b]:
                if t2 != th: pr *= slope(a, th)-slope(a, t2)
            assert lhs == Top[a, b]/pr
        nrm = Top[a, b]*(F(sgn*N0*nodes[a]['m'], 4*q*q))**(1-D)
        for c in cs: rh[tuple(c)] = rpsi(c)/nrm
    pi = lambda x: nodes[x]['pi']
    def Lf(a, b, i, j):
        return sum(rh[tuple(c)]*pi(c[1])**i*pi(c[-2])**j for c in CH[a, b])
    for a, b in pairs:
        D = nodes[b]['L']-nodes[a]['L']
        for i in range(D):
            for j in range(D-1-i): assert Lf(a, b, i, j) == 0
        assert Lf(a, b, D-1, 0) == (-1)**(D-1)
        assert Lf(a, b, D, 0) == (-1)**(D-1)*sum(pi(t) for t in FS[a, b])
        for c in CH[a, b]:
            for i in range(1, len(c)-1):
                x = c[i]; kap = Top[a, x]*Top[x, b]/Top[a, b]*(F(nodes[a]['m'])/nodes[x]['m'])**(nodes[b]['L']-nodes[x]['L'])
                assert rh[tuple(c)]*(pi(c[i+1])-pi(c[i-1])) == kap*rh[tuple(c[:i+1])]*rh[tuple(c[i:])]
                NCH += 1
        f = [(-1)**(D-1)*Lf(a, b, D-1-j, j) for j in range(D)]
        if interior:
            assert f == [fform(j, nodes[a]['L'], D) for j in range(D)]
        else:
            g = [F(1)]
            i0, k0 = nodes[a]['L'], nodes[b]['L']
            P = lambda n: F((-1)**n*((n+1)//2))
            for m in range(1, D): g.append(g[-1]*(P(i0)-P(k0-m))/(P(k0)-P(k0-m)))
            assert f == g
            for j in range(1, D):
                x = [n for n in names if nodes[n]['L'] == k0-j][0]
                kap = Top[a, x]*Top[x, b]/Top[a, b]*(F(nodes[a]['m'])/nodes[x]['m'])**j
                fx = (-1)**(j-1)*Lf(x, b, 0, j-1)
                assert f[j] == f[j-1]-kap*fx
                assert f[j]*nodes[b]['m'] == f[j-1]*nodes[a]['m']-kap*fx*nodes[x]['m']
    return len(pairs)
d = F(3, 7); np_ = 0
for p, q in [(2, 3), (2, 5), (3, 4), (3, 5), (4, 5)]:
    for r in range(1, p):
        for s in range(1, q):
            if q*r+p*s >= p*q: continue
            n0, n1, N0 = q*r-p*s, q*r+p*s, 2*p*q
            nodes = {'l': dict(m=n0, pi=F(0), L=0)}
            for k in range(1, 6):
                j = k//2
                for sg in (1, -1):
                    m = n0+sg*j*N0 if k % 2 == 0 else (n1+j*N0 if sg == 1 else n1-(j+1)*N0)
                    nodes[f'{k}{sg:+d}'] = dict(m=m, pi=F(sg*k, 2), L=k)
            cache = {}
            def rg(a, b):
                if (a, b) not in cache:
                    ma, mb = nodes[a]['m'], nodes[b]['m']; e = 1 if mb > 0 else -1
                    u, v = F(e*(mb+ma), 2*q), F(e*(mb-ma), 2*p)
                    assert u.denominator == v.denominator == 1 and u > 0 and v > 0
                    po, val = lead_R(p, q, int(u), int(v), d); assert po == nodes[b]['L']-nodes[a]['L']-1
                    cache[a, b] = val
                return cache[a, b]
            np_ += analyse(p, q, nodes, 1, lambda t: t % 2 == 1, rg, True, 5)
    print('interior', (p, q), 'pairs', np_, 'cuts', NCH, flush=True)
nb = 0
for p, q in [(2, 3), (2, 5), (3, 4), (3, 5)]:
    for m0 in range(1, p*q):
        if (m0 % p == 0) == (m0 % q == 0): continue
        eps = 1 if m0 % p == 0 else -1; N0 = 2*p*q
        nodes = {k: dict(m=m0+(-1)**k*((k+1)//2)*N0, pi=F((-1)**k*((k+1)//2)), L=k) for k in range(6)}
        cache = {}
        def rg(a, b):
            if (a, b) not in cache:
                ma, mb = nodes[a]['m'], nodes[b]['m']; y = abs(mb); x = -eps*(1 if mb > 0 else -1)*ma
                u, v = F(y+x, 2*q), F(y-x, 2*p); assert u.denominator == v.denominator == 1 and u > 0 and v > 0
                po, val = lead_R(p, q, int(u), int(v), d); assert po == nodes[b]['L']-nodes[a]['L']-1
                cache[a, b] = val
            return cache[a, b]
        nb += analyse(p, q, nodes, -eps, lambda t: True, rg, False, 5)
    print('boundary', (p, q), 'pairs', nb, 'cuts', NCH, flush=True)
T = F(-4, 3)
num = den = F(1)
for a in (0, 1):
    for e in (-1, 0, 1, 2):
        if (a, e) != (0, -1): num *= a*T+e+1
        if (a, e) != (0, 0): den *= a*T+e
assert num/den == F(15, 7) == F(8, 7)+1 == -3*(T+3)/(T-1)
print('traces 15/7 ok; ALL PASS', flush=True)

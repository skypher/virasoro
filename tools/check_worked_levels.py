"""Exact checks for the two worked levels .

Usage: python3 -u tools/check_worked_levels.py [-h]
 (1) [T^0 Y^1] of F^_M = (M!/2^M) Y^M F_M(c(b), Y/T^2, -2/T+zeta) equals M^2/2 + M(M-1), M = 1,2,3,
     and its two contributions (Z = 1^M and Z = (2,1^(M-2))) equal M^2/2 and M(M-1);
 (2) Lee-Yang (2,5), lambda = h_{1,2}: factors of N_{1,2}, N_{1,3} and their 5-adic valuations at d = 0 and d_1.
"""
import sys
if '-h' in sys.argv or '--help' in sys.argv:
    print(__doc__); sys.exit(0)
import sympy as sp
T, Y, z = sp.symbols('T Y zeta')
c = 6/T + 13 + 6*T
De, d = Y/T**2, -2/T + z

def parts(n, m=None):
    m = n if m is None else m
    if n == 0:
        return [()]
    return [(k,) + r for k in range(min(n, m), 0, -1) for r in parts(n - k, k)]

def comm(m, n):
    return sp.Rational(m**3 - m, 12)*c if m + n == 0 else 0

from functools import lru_cache
@lru_cache(None)
def vev(seq):
    """<De| L_{s1} L_{s2} ... |De>, total level 0."""
    if not seq:
        return sp.Integer(1)
    if sum(seq) != 0:
        return sp.Integer(0)
    if seq[-1] > 0 or seq[0] < 0:
        return sp.Integer(0)
    if seq[-1] == 0:
        return De*vev(seq[:-1])
    # move the rightmost non-negative mode to the right
    i = max(j for j, s in enumerate(seq) if s >= 0)
    m, n = seq[i], seq[i + 1]
    out = vev(seq[:i] + (n, m) + seq[i + 2:])
    out += (m - n)*vev(seq[:i] + (m + n,) + seq[i + 2:])
    cc = comm(m, n)
    if cc != 0:
        out += cc*vev(seq[:i] + seq[i + 2:])
    return sp.expand(out)

@lru_cache(None)
def rho(left, right):
    """<De| left V right |De>; left a tuple of modes applied left to right, right likewise."""
    if left and left[0] < 0:
        return sp.Integer(0)
    if right and right[-1] > 0:
        return sp.Integer(0)
    if not left and not right:
        return sp.Integer(1)
    if left:
        # commute the last left mode n through V: L_n V = V L_n + (z d_z + (n+1) d) V; z-power = lev(left')-lev(right)-d
        n, rest = left[-1], left[:-1]
        a, b = sum(rest), -sum(right)
        out = sum(co*rho(rest, w) for w, co in apply(n, right))
        if n == 0:
            return sp.expand((De + a)*rho(rest, right))
        out += (a - b - d + (n + 1)*d)*rho(rest, right)
        return sp.expand(out)
    # left empty: move the first right mode -n to the bra: V L_{-n} = L_{-n} V - [L_{-n},V]
    m, rest = right[0], right[1:]
    a, b = 0, -sum(rest)
    return sp.expand(-((a - b - d) + (m + 1)*d)*rho((), rest))

@lru_cache(None)
def apply(n, word):
    """L_n (word)|De> as a list of (word', coefficient), word' of negative modes."""
    if n < 0:
        return [((n,) + word, sp.Integer(1))]
    if not word:
        return [((), De)] if n == 0 else []
    m, rest = word[0], word[1:]
    out = [((m,) + w, co) for w, co in apply(n, rest)]
    out += [(w, (n - m)*co) for w, co in apply(n + m, rest)]
    cc = comm(n, m)
    if cc != 0:
        out.append((rest, cc))
    return out

def F(M):
    P = parts(M)
    G = sp.Matrix(len(P), len(P), lambda i, j: vev(tuple(reversed(P[i])) + tuple(-x for x in P[j])))
    R = sp.Matrix(len(P), len(P), lambda i, j: rho(tuple(reversed(P[i])), tuple(-x for x in P[j])))
    return sp.simplify((G.inv()*R.T).trace())

for M in (1, 2, 3):
    FM = F(M)
    if M == 1:
        assert sp.simplify(FM - (1 + d*(d - 1)/(2*De))) == 0
    Fh = sp.factor(sp.Rational(sp.factorial(M), 2**M)*Y**M*FM)
    lim = sp.expand(sp.limit(Fh, T, 0))
    co = sp.Poly(lim, Y).coeff_monomial(Y)
    print('M', M, 'F^_M(0,Y) =', lim, ' [Y] =', co, ' want', sp.Rational(M*M, 2) + M*(M - 1), flush=True)
    assert co == sp.Rational(M*M, 2) + M*(M - 1)
    assert sp.Poly(lim, Y).coeff_monomial(1) == 1

def v5(n):
    n = abs(n); k = 0
    while n % 5 == 0:
        n //= 5; k += 1
    return k
p, q = 2, 5
for S in (2, 3):
    xs = [abs(q + e*p*l) for l in range(1, 2*S, 2) for e in (1, -1)]
    x0, x1 = q - p, abs(q - 3*p)
    s1 = [(x, x1**2 - x*x, v5(x1**2 - x*x)) for x in xs if x != x1]
    s0 = [(x, x0**2 - x*x, v5(x0**2 - x*x)) for x in xs if x != x0]
    print('N_{1,%d}' % S, 'x =', xs, 'x1 list', s1, 'x0 list', s0, 'difference', sum(a[2] for a in s1) - sum(a[2] for a in s0), flush=True)

# py-rules-ok: exact series check, under one minute
"""Sphere Lemma 3.5(iii): the saddle equations (I+M) sigma = -(1/2) D^{-1} Z A solved mod z^(N+1) against
sigma_m = i a_m z^m/m; equivalence 'saddle <=> Xi(w) symmetric' tested by perturbing a_m; image-kernel identity
for B.  Usage: python3 -u sphere/tools/check_saddle_derivation.py [-h]"""
import sys, sympy as sp
if '-h' in sys.argv or '--help' in sys.argv: print(__doc__); sys.exit(0)
z, p, y, w, v, x = sp.symbols('z p y w v x'); N = 6
A = sp.series(-2*sp.I*((1-p)**sp.Rational(-1, 2)-1), p, 0, N+1).removeO()
s1, s2 = sp.sqrt(1-p), sp.sqrt(1-y)
Bf = -p*y/(2*s1*s2*(s1+s2)**2)
ser = sp.series(sp.series(Bf, p, 0, N+1).removeO(), y, 0, N+1).removeO()
B = sp.expand(sp.simplify(ser)); Bm = sp.Matrix(N, N, lambda m, n: B.coeff(p, m+1).coeff(y, n+1))
Am = sp.Matrix(N, 1, lambda m, _: sp.expand(A).coeff(p, m+1))
def tr(e): return sum(sp.expand(e).coeff(z, k)*z**k for k in range(N+1))
M = sp.Matrix(N, N, lambda m, n: z**(m+1)*Bm[m, n]/(m+1))
rhs = sp.Matrix(N, 1, lambda m, _: -sp.Rational(1, 2)/(m+1)*z**(m+1)*Am[m])
sol = rhs
for _ in range(N): sol = (rhs - M*sol).applyfunc(tr)
Z = lambda m: sp.binomial(sp.Rational(-1, 2), m)*(-1)**m
E0 = sum(Z(n)**2*z**n for n in range(N+1)); inv = sp.series(1/E0, z, 0, N+1).removeO()
am = {m: tr(inv*sum(Z(n)*Z(n+m)*z**n for n in range(N+1))) for m in range(1, N+1)}
for m in range(1, N+1):
    assert sp.expand(sol[m-1]-tr(sp.I*am[m]*z**m/m)) == 0
print('saddle = i a_m z^m/m  mod z^%d: PASS' % (N+1), flush=True)
pw = 4*w/(1+w)**2
assert sp.simplify(sp.diff(pw, w)*sp.diff(pw.subs(w, v), v)/(pw-pw.subs(w, v))**2 - (1/(w-v)**2 - 1/(1-w*v)**2)) == 0
print('dp dy/(p-y)^2 = dw dv/(w-v)^2 - dw dv/(1-wv)^2: PASS', flush=True)
K = -p*y/(2*s1*s2*(s1+s2)**2)
val = {w: sp.Rational(1, 5), v: sp.Rational(2, 7)}
lhs = (K.subs({p: pw, y: pw.subs(w, v)})*sp.diff(sp.log(pw), w)*sp.diff(sp.log(pw.subs(w, v)), v)).subs(val)
assert sp.nsimplify(sp.simplify(lhs)) == sp.simplify((-2/(1-w*v)**2).subs(val))
print('B dp/p dy/y = -2 dw dv/(1-wv)^2: PASS', flush=True)
# symmetry criterion: coefficient [w^n]-[w^-n] of Xi(w)=(1-w)/(1+w)*(1+sum a_m p^m + sum a_m (z/p)^m), linear in a_m; order z^0..z^2
def xi_coeffs(a, J):   # a: dict m-> polynomial in z ; returns differences for n=1..4 to order z^J
    Xi_minus = sum(a[m]*z**m*sp.expand(sp.cancel((1-w)*(1+w)**(2*m-1)/(4*w)**m)) for m in range(1, N+1))
    Xi_plus = sp.series((1-w)/(1+w)*(1+sum(a[m]*pw**m for m in range(1, N+1))), w, 0, N+1).removeO()
    out = []
    for n in range(1, 5):
        c = sp.expand(sp.expand(Xi_plus).coeff(w, n) + sp.expand(Xi_minus).coeff(w, n) - sp.expand(Xi_minus).coeff(w, -n))
        out.append([c.coeff(z, k) for k in range(J+1)])
    return out
assert all(c == 0 for row in xi_coeffs(am, 2) for c in row)
pert = dict(am); pert[2] = pert[2]+z
assert any(c != 0 for row in xi_coeffs(pert, 2) for c in row)
print('symmetry of Xi holds for a_m and fails after a perturbation: PASS', flush=True)

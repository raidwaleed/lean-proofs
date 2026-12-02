# Numerical test of the "uniform route" for the loss primes (PROOF_ODD.md section 8).
# Work in R/q^2 R, R = Z[alpha], alpha^2 = alpha + 1, elements as pairs (a, b) = a + b*alpha.
# For even k with q | g, k even, s = alpha^k, t = beta^k = 1/s:
#   W(0) = sum_j A_j (s^{d_j} - 1)/(lambda_j - 1),  A_j = C(p,j) u^{p-j} v^j,  d_j = p - 2j.
# First-order criterion (exact when every non-unit lambda_j - 1 has valuation 1):
#   loss at q  <=>  T := sum_{j in J} A_j d_j / eps_j  is nonzero mod q,  where
#   J = {j : lambda_j = 1 mod q},  eps_j = (lambda_j - 1)/q mod q.
# Also tested: the simpler sum N := sum_{j in J} A_j d_j (the proposal as stated).
import sympy as sp
from math import comb
def luc(n):
    a, b = 2, 1
    for _ in range(n): a, b = b, a + b
    return a
def alpha_rank(q):
    a, b, n = 0, 1, 0
    while True:
        a, b, n = b, (a + b) % q, n + 1
        if a == 0: return n
class Rq:
    def __init__(s, M): s.M = M
    def mul(s, x, y):
        a, b = x; c, d = y; M = s.M
        # (a + b al)(c + d al) = ac + (ad + bc) al + bd (al + 1)
        return ((a * c + b * d) % M, (a * d + b * c + b * d) % M)
    def add(s, x, y): return ((x[0] + y[0]) % s.M, (x[1] + y[1]) % s.M)
    def sub(s, x, y): return ((x[0] - y[0]) % s.M, (x[1] - y[1]) % s.M)
    def sc(s, c, x): return ((c * x[0]) % s.M, (c * x[1]) % s.M)
    def pw(s, x, e):
        r = (1, 0)
        if e < 0: x = s.inv(x); e = -e
        while e:
            if e & 1: r = s.mul(r, x)
            x = s.mul(x, x); e >>= 1
        return r
    def inv(s, x):
        a, b = x  # conj(a + b al) = a + b be = a + b (1 - al) = (a + b) - b al ; norm = a^2 + ab - b^2
        n = (a * a + a * b - b * b) % s.M
        ni = pow(n, -1, s.M)
        return (((a + b) * ni) % s.M, (-b * ni) % s.M)
    def zero_mod(s, x, q): return x[0] % q == 0 and x[1] % q == 0
def hensel_roots(q):
    """Roots of x^2 - x - 1 in Z/q^2 (split case), lifted from Z/q."""
    out = []
    if pow(5, (q - 1) // 2, q) != 1: return out
    r5 = sp.sqrt_mod(5, q)
    for sg in (1, -1):
        r = (1 + sg * r5) * pow(2, -1, q) % q
        M = q * q; x = r
        fx = (x * x - x - 1) % M; dfx = (2 * x - 1) % M
        x = (x - fx * pow(dfx, -1, M)) % M
        out.append(x)
    return out
rows = []
bad_T = bad_N = 0; tot = 0; vbig = []
for p in range(3, 62, 2):
    cand = set()
    for d in range(1, p + 1, 2): cand |= set(sp.primefactors(luc(d)))
    for q in sorted(cand):
        if q in (2, 5): continue
        al = alpha_rank(q)
        rule = al % 4 == 2 and (p % (q - 1)) >= al // 2
        M = q * q
        roots = hensel_roots(q)
        if not roots: continue      # inert: handled below (none occur for these q, see output)
        for a_ in roots:             # one prime of R above q per root
            b_ = (1 - a_) % M
            s5 = (2 * a_ - 1) % M; i5 = pow(s5, -1, M)
            for nm, (u, v) in (("F", (i5, (-i5) % M)), ("L", (1, 1))):
                T = 0; N = 0; J = []
                for j in range(p + 1):
                    lm1 = (pow(a_, p - j, M) * pow(b_, j, M) - 1) % M
                    if lm1 % q: continue
                    J.append(j)
                    if lm1 == 0: vbig.append((p, q, nm, j)); continue
                    eps = (lm1 // q) % q
                    Aj = comb(p, j) * (p - 2 * j) * pow(u, p - j, M) * pow(v, j, M)
                    T = (T + Aj * pow(eps, -1, q)) % q
                    N = (N + Aj) % q
                if not J: continue
                tot += 1
                if (T != 0) != rule: bad_T += 1; rows.append(("T", p, q, nm, a_ % q, J, rule))
                if (N != 0) != rule: bad_N += 1; rows.append(("N", p, q, nm, a_ % q, J, rule))
inert = [q for q in set().union(*[set(sp.primefactors(luc(d))) for d in range(1, 62, 2)])
         if q not in (2, 5) and not hensel_roots(q)]
print("inert loss candidates (none expected):", inert)
print("cases (p <= 61, prime of R above odd q != 5, q | L_d for odd d <= p, J nonempty):", tot)
print("criterion T (with unit parts 1/eps_j) disagrees with the alpha-rule in", bad_T, "cases")
print("criterion N (numerators only)          disagrees with the alpha-rule in", bad_N, "cases")
print("indices with v(lambda_j - 1) >= 2 (Wall-Sun-Sun type):", vbig[:10])
for r in rows:
    if r[0] == "T" or (r[1], r[2]) in {(x[1], x[2]) for x in rows if x[0] == "T"}: print("  disagreement", r)

# Theorem G (PROOF_ODD.md section 9): a criterion for every odd prime q != 5 with (U1).
# For odd p, q odd, q != 5, put a = v_q(p), v = v_q(c_p), mu = v_q(det_Y), det_Y = g_x c_y - g_y c_x.
# Claim (proved in PROOF_ODD.md section 9): for every k with f = v_q(g) > mu,
#     v_q(G^p(k)) = min(f + a, f + mu - v),
# and for 1 <= f <= mu the value is decided by a finite computation over k mod pi(q^N).
# This script, for each (p, q) listed as an argument or OPEN in a classification file:
#   * computes a, v, mu for both sequences;
#   * runs the finite check for 1 <= f <= mu (exact: c_p W(0) = Psi(G_k, G_{k+1}) - Psi(Y) mod q^N);
#   * compares the resulting valuations with the conjectured rule (alpha-rule).
import sys, math
from fractions import Fraction
import sympy as sp

def solve_psi(p, _cache={}):
    """Least c and integral Psi with Psi(y, x+y) - Psi(x, y) = c x^p (exact, DomainMatrix over QQ)."""
    if p in _cache: return _cache[p]
    from sympy.polys.matrices import DomainMatrix
    from sympy import QQ
    N = p + 1
    rows = [[QQ(0)] * N for _ in range(N)]
    for j in range(N):
        for t in range(j + 1):
            rows[p - t][j] += QQ(math.comb(j, t))
    for i in range(N): rows[i][i] -= QQ(1)
    A = DomainMatrix(rows, (N, N), QQ)
    b = DomainMatrix([[QQ(1 if i == 0 else 0)] for i in range(N)], (N, 1), QQ)
    sol = [A.lu_solve(b).to_Matrix()[i, 0] for i in range(N)]
    sol = [sp.Rational(x) for x in sol]
    c = 1
    for x in sol: c = c * int(x.q) // math.gcd(c, int(x.q))
    co = [int(x * c) for x in sol]
    g = math.gcd(*co, c)
    _cache[p] = (c // g, [x // g for x in co])
    return _cache[p]

def psi(co, x, y, M=None):
    p = len(co) - 1
    if M:
        return sum(co[j] * pow(x, p - j, M) * pow(y, j, M) for j in range(p + 1)) % M
    return sum(co[j] * x ** (p - j) * y ** j for j in range(p + 1))

def grad(co, Y):
    p = len(co) - 1; x, y = Y
    gx = sum(co[j] * (p - j) * x ** (p - j - 1) * y ** j for j in range(p))
    gy = sum(co[j] * j * x ** (p - j) * y ** (j - 1) for j in range(1, p + 1))
    return gx, gy

def v(q, n, cap=10 ** 9):
    if n == 0: return cap
    r = 0
    while n % q == 0: n //= q; r += 1
    return min(r, cap)

def alpha(q):
    a, b, n = 0, 1, 0
    while True:
        a, b, n = b, (a + b) % q, n + 1
        if a == 0: return n

def conj_val(p, q, f):
    """Conjectured v_q of G^p when q | g with v_q(g) = f (alpha-rule)."""
    al = alpha(q)
    a = v(q, p)
    if al % 4 == 2 and (p % (q - 1)) >= al // 2:
        return f - 1
    if a > 0 and al % 4 != 2:
        return f + a
    return f

def analyse(p, q, co, c):
    out = []
    a = v(q, p); vc = v(q, c)
    for nm, Y in (("F", (0, 1)), ("L", (2, 1))):
        gx, gy = grad(co, Y)
        cx, cy = -Y[1] - 2 * Y[0], 2 * Y[1] - Y[0]
        det = gx * cy - gy * cx
        mu = v(q, det)
        # generic range f > mu
        gen_ok = all(min(f + a, f + mu - vc) == conj_val(p, q, f) for f in range(mu + 1, mu + 6))
        # finite range 1 <= f <= mu
        fin = "none needed"
        if mu >= 1:
            N = mu + vc + a + 3
            M = q ** N
            G = [Y[0] % M, Y[1] % M]
            LIMIT = 3 * 10 ** 7
            while True:
                G.append((G[-1] + G[-2]) % M)
                if len(G) > 3 and G[-2] == G[0] and G[-1] == G[1]: break
                if len(G) > LIMIT: break
            if len(G) > LIMIT:
                out.append((nm, a, vc, mu, gen_ok, "finite check too large (period mod q^%d > %d), NOT done" % (N, LIMIT)))
                continue
            P = len(G) - 2
            bad = 0; seen = 0
            base = psi(co, Y[0], Y[1])
            for r in range(1, P + 1):
                Gk, Gk1 = G[r % P], G[(r + 1) % P]
                f = min(v(q, (Gk - Y[0]) % M, N), v(q, (Gk1 - Y[1]) % M, N))
                if f < 1 or f > mu: continue
                cw = (psi(co, Gk, Gk1, M) - base) % M
                V = v(q, cw, N)
                # if V >= N then V - vc >= mu + a + 3 > f + a, so the minimum is f + a regardless
                val = f + a if V >= N else min(f + a, V - vc)
                seen += 1
                if val != conj_val(p, q, f): bad += 1
            fin = "checked %d residues mod pi(q^%d)=%d, %s" % (seen, N, P, "ok" if bad == 0 else "%d BAD" % bad)
        out.append((nm, a, vc, mu, gen_ok, fin))
    return out

if __name__ == "__main__":
    pairs = [tuple(map(int, s.split(','))) for s in sys.argv[1:]]
    cache = {}
    for p, q in pairs:
        if p not in cache: cache[p] = solve_psi(p)
        c, co = cache[p]
        for nm, a, vc, mu, gen_ok, fin in analyse(p, q, co, c):
            print("p=%d q=%d %s: a=%d v_q(c_p)=%d mu=%d  f>mu formula matches conjecture: %s;  f<=mu: %s"
                  % (p, q, nm, a, vc, mu, gen_ok, fin))

# Classification of the exceptional primes for odd p (PROOF_ODD.md, sections 3 and 6).
# For each odd p it computes, exactly:
#   c_p    least c > 0 with c*x^p = Psi(x', x+x') - Psi(x, x') for an integer form Psi (Tool 2)
#   Lam_p  prod of L_d over odd d <= p   (c_p | Lam_p, Lemma 2)
#   Del_p  |det| of the coefficient matrix (Lemma 3), checked against the closed form
#   grad   the gradient of Psi_p at Y_F = (0,1) and Y_L = (2,1); Taylor coefficients for the gain test
# and sorts every prime q that is not "generic" (Theorem A) into the cases of Theorems B-E.
import sys
from fractions import Fraction
from math import comb, gcd
from functools import reduce
import sympy as sp

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 31

def fib(n):
    a, b = 0, 1
    for _ in range(n): a, b = b, a + b
    return a
def luc(n):
    a, b = 2, 1
    for _ in range(n): a, b = b, a + b
    return a

import odd_theoremG as TG

def solve_psi(p):
    """Return (c, coeffs) with Psi = sum coeffs[j] x^(p-j) y^j integral and c minimal (exact)."""
    return TG.solve_psi(p)

_PF = {}
def PF(n):
    """Prime factors of a small factor n (cached)."""
    if n <= 1: return []
    if n not in _PF: _PF[n] = sp.primefactors(n)
    return _PF[n]

def psi_eval(co, x, y):
    p = len(co) - 1
    return sum(co[j] * x ** (p - j) * y ** j for j in range(p + 1))

def taylor(co, Y):
    """T[(i,j)] = coefficient of z0^i z1^j in Psi(Y0+z0, Y1+z1) - Psi(Y0, Y1)."""
    z0, z1 = sp.symbols('z0 z1')
    P = sp.Poly(sp.expand(psi_eval(co, Y[0] + z0, Y[1] + z1) - psi_eval(co, Y[0], Y[1])), z0, z1)
    return {m: int(c) for m, c in zip(P.monoms(), P.coeffs())}

def v(q, n):
    if n == 0: return 10 ** 9
    r = 0
    while n % q == 0: n //= q; r += 1
    return r

def alpha(q):
    """Rank of apparition of q in the Fibonacci numbers."""
    if q == 5: return 5
    if q == 2: return 3
    leg = 1 if pow(5, (q - 1) // 2, q) == 1 else -1
    n = q - leg
    def F(m):  # fast doubling mod q
        def fd(m):
            if m == 0: return (0, 1)
            a, b = fd(m >> 1)
            c = a * ((2 * b - a) % q) % q
            d = (a * a + b * b) % q
            return (d, (c + d) % q) if m & 1 else (c, d)
        return fd(m)[0]
    best = n
    for d in sorted(sp.divisors(n)):
        if F(d) == 0: return d
    return best

def level_one(p, q):
    """Finite check of (U1): for every k, Windows(q) => q | Z_0, Z_1, for both sequences.
    D_n mod q depends on k mod pi (the period of G mod q) and W(0) mod q on k mod q*pi, so the
    residues r = k mod pi and t = (k - r)/pi mod q cover all k."""
    for (g0, g1) in ((0, 1), (2, 1)):
        G = [g0 % q, g1 % q]
        while True:
            G.append((G[-1] + G[-2]) % q)
            if len(G) > 3 and G[-2] == G[0] and G[-1] == G[1]: break
        pi = len(G) - 2
        G = G[:pi]
        P = [pow(x, p, q) for x in G]
        S = sum(P) % q
        pre = [0]
        for x in P: pre.append((pre[-1] + x) % q)
        for r in range(pi):
            if G[r] == G[0] and G[(r + 1) % pi] == G[1]: continue
            if all(P[(n + r) % pi] == P[n] for n in range(pi)):
                if not (S == 0 and pre[r] != 0): return False
    return True

YF, YL = (0, 1), (2, 1)
CF, CL = (-1, 2), (-5, 0)        # gradient of c(x,y) = y^2 - xy - x^2 at Y_F, Y_L

rows = []
out = []
for p in range(3, PMAX + 1, 2):
    print("progress: p =", p, flush=True, file=sys.stderr)
    c, co = solve_psi(p)
    # sanity: the identity, on random integers
    for (x, y) in ((3, 7), (-2, 5), (11, -4)):
        assert psi_eval(co, y, x + y) - psi_eval(co, x, y) == c * x ** p
    Lam = 1
    for d in range(1, p + 1, 2): Lam *= luc(d)
    assert Lam % c == 0
    Del = 1
    for j in range(p + 1): Del *= comb(p, j)
    for d in range(1, p + 1): Del *= fib(d) ** (p + 1 - d)
    if p <= 11:   # check the closed form of the coefficient determinant
        pts = [(fib(n - 1) if n else 1, fib(n)) for n in range(p + 1)]
        Mx = sp.Matrix([[comb(p, j) * s ** (p - j) * t ** j for j in range(p + 1)] for (s, t) in pts])
        assert abs(Mx.det()) == Del, (p, Mx.det(), Del)
    TF, TL = taylor(co, YF), taylor(co, YL)
    gF = (TF.get((1, 0), 0), TF.get((0, 1), 0)); gL = (TL.get((1, 0), 0), TL.get((0, 1), 0))
    detF = gF[0] * CF[1] - gF[1] * CF[0]; detL = gL[0] * CL[1] - gL[1] * CL[0]
    # factor the small pieces only (L_d, F_d, primes <= p); never the huge products or c_p itself
    delp = set(sp.primerange(2, p + 1))
    for d in range(1, p + 1): delp |= set(PF(fib(d)))
    cand = {2, 5} | set(PF(p)) | delp
    for d in range(1, p + 1, 2): cand |= set(PF(luc(d)))
    cval = {q: v(q, c) for q in sorted(cand) if c % q == 0}
    out.append("p = %d: c_p = %s, valuations at candidate primes %s; Del_p primes = %s" % (
        p, c, cval, sorted(delp)))
    out.append("   grad Psi at Y_F = %s, at Y_L = %s; det_F = %d, det_L = %d" % (gF, gL, detF, detL))
    for q in sorted(cand):
        a = v(q, p); m = p // q ** a
        # (U1) level one: Windows(q) => q | g
        if q == 2:
            u1 = "unit-Q"
        elif a == 0 and gcd(p, q - 1) == 1:
            u1 = "unit-Q"
        elif a > 0 and gcd(m, q - 1) == 1:
            u1 = "unit-Q (Frobenius)"
        elif Del % q != 0 and q not in (2, 5):
            u1 = "coefficient"
        elif level_one(p, q):
            u1 = "finite check"
        else:
            u1 = None
        # (W) the first window
        vc = v(q, c)
        status = None; note = ""
        if q == 2:
            if vc == 1 and gF[0] % 2 and gF[1] % 2 and gL[0] % 2 and gL[1] % 2:
                status = "Thm D: loss 2^[6|k]"
            else:
                note = "v2(c)=%d, grad parity F %s L %s" % (vc, (gF[0] % 2, gF[1] % 2), (gL[0] % 2, gL[1] % 2))
        elif a == 0 and vc == 0:
            status = "Thm A/B: no change"
        elif a == 0 and vc == 1:
            dF, dL = detF % q != 0, detL % q != 0
            status = "Thm C: %s (F), %s (L)" % ("loss" if dF else "no change", "loss" if dL else "no change")
        elif a == 0:
            note = "v_q(c_p) = %d >= 2" % vc
        elif a > 0 and vc == 0:
            # gain: Theorem E (q != 5, q odd, q not | Lam) or the Taylor test
            ok = q != 5 and Lam % q != 0
            if not ok:
                # Taylor test: v_q(T_ij) >= a - (i+j-1) for all i+j >= 1, both sequences
                ok = all(v(q, cf) >= a - (i + j - 1) for T in (TF, TL) for (i, j), cf in T.items())
                rule = "Taylor test"
            else:
                rule = "Thm E"
            if ok: status = "%s: gain %d^%d" % (rule, q, a)
            elif a == 1 and q != 5:
                # Theorem F: v_q(p) = 1, q odd, q != 5, q not | c_p: gain iff q | det
                gF_ = detF % q == 0; gL_ = detL % q == 0
                status = "Thm F: %s (F), %s (L)" % ("gain %d" % q if gF_ else "no change",
                                                   "gain %d" % q if gL_ else "no change")
            else: note = "gain prime, Taylor test fails"
        else:
            note = "q | p and q | c_p (gain and loss overlap)"
        if status is None and u1 is not None and q % 2 == 1 and q != 5:
            # Theorem G (PROOF_ODD.md section 9), with the finite check for 1 <= f <= mu
            res = TG.analyse(p, q, co, c)
            if all(r[4] and (r[5] == "none needed" or r[5].endswith(", ok")) for r in res):
                status = "Thm G: a=%d v=%d mu=(%d,%d), %s" % (res[0][1], res[0][2], res[0][3], res[1][3],
                                                             "; ".join(r[5] for r in res if r[5] != "none needed") or "no finite check")
                note = ""
            else:
                note = (note + "; " if note else "") + "Theorem G: " + " | ".join("%s gen=%s fin=%s" % (r[0], r[4], r[5]) for r in res)
        if u1 is None:
            note = (note + "; " if note else "") + "level one not covered"
            status = None
        al = alpha(q)
        conj = "conj: loss 2^[6|k]" if q == 2 else ""
        if q != 2 and q != 5 and al % 4 == 2 and (p % (q - 1) or (q - 1)) >= al // 2:
            conj = "conj: loss"
        if a > 0 and al % 4 != 2: conj = (conj + ", " if conj else "conj: ") + "gain %d^%d" % (q, a)
        rows.append((p, q, u1, status, note, conj))
        out.append("   q = %-10d alpha = %-6d U1: %-20s %s %s   [%s]" % (
            q, al, u1 or "-", status or "OPEN", ("(" + note + ")") if note else "", conj or "conj: no change"))
    out.append("")

print("\n".join(out))
print("SUMMARY: odd p fully covered by Theorems A-F (all primes):",
      [p for p in range(3, PMAX + 1, 2) if all(r[3] for r in rows if r[0] == p)])
print("OPEN cases (p, q):", [(r[0], r[1], r[4]) for r in rows if not r[3]])

# ---- numerical cross-check: v_q of the actual gcd against the proven classes ----
KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 120
Fs = [fib(i) for i in range(2 * KMAX + 80)]; Ls = [luc(i) for i in range(2 * KMAX + 80)]
bad = 0; tested = 0
for p in range(3, PMAX + 1, 2):
    prow = [r for r in rows if r[0] == p]
    for k in range(1, KMAX + 1):
        for nm, X in (("F", Fs), ("L", Ls)):
            pw = [x ** p for x in X[:k + 61]]
            W = sum(pw[:k]); acc = W
            for n in range(60):
                W += pw[n + k] - pw[n]; acc = gcd(acc, W)
            g = gcd(X[k + 1] - X[1], X[k + 2] - X[2])
            for (pp, q, u1, st, note, conj) in prow:
                if not st: continue
                f = v(q, g); pred = f
                if "loss 2" in st: pred = f - (1 if k % 6 == 0 else 0)
                elif "Thm C" in st or "Thm F" in st:
                    part = st.split(":")[1].split(",")[0 if nm == "F" else 1]
                    if f >= 1 and "loss" in part: pred = f - 1
                    if f >= 1 and "gain" in part: pred = f + 1
                elif "Thm G" in st:
                    if f >= 1: pred = TG.conj_val(p, q, f)
                elif "gain" in st:
                    if f >= 1: pred = f + v(q, p)
                tested += 1
                if v(q, acc) != pred:
                    bad += 1
                    if bad < 20: print("MISMATCH p=%d k=%d %s q=%d actual v=%d predicted %d (%s)" % (p, k, nm, q, v(q, acc), pred, st))
            # no other prime may differ from g
            rest = acc; rg = g
            for (pp, q, *_r) in prow:
                while rest % q == 0: rest //= q
                while rg % q == 0: rg //= q
            if rest != rg:
                bad += 1; print("MISMATCH outside candidate primes p=%d k=%d %s" % (p, k, nm))
print("cross-check k=1..%d, p<=%d: %d prime checks, %s" % (KMAX, PMAX, tested, "all agree" if bad == 0 else "%d MISMATCHES" % bad))

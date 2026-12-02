# Cheap part of Theorem G (PROOF_ODD.md section 9) for every odd p <= PMAX: no residue enumeration.
# For each odd p and each candidate prime q (factors of p, of L_d for odd d <= p, of F_d for d <= p,
# all primes <= p, and 2, 5) it records:
#   U1 route: "unit" (x -> x^p injective mod q), "coef" (q does not divide 10*Delta_p), or "finite"
#             (needs the level-one finite check; done here when pi(q) <= 5000);
#   a = v_q(p), v = v_q(c_p), mu_F, mu_L = v_q(det_Y) for Y = (0,1), (2,1);
#   the Theorem G offset for f > mu: min(a, mu - v), compared with the conjectured offset;
#   "all f" if the closed formula (or Theorems B, C, F) covers every f >= 1, else "f <= mu open".
# q = 2 uses Theorem D (v_2(c_p) = 1, gradients odd); q = 5 uses Theorem B (5 does not divide p)
# or the Taylor test E' (5 | p).  Output is written and flushed per p.
import sys, math
import sympy as sp
sys.argv = sys.argv[:1] + sys.argv[1:]
import odd_theoremG as TG

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 101
out = open(sys.argv[2] if len(sys.argv) > 2 else 'odd_triples.out', 'w')

def fib(n):
    a, b = 0, 1
    for _ in range(n): a, b = b, a + b
    return a
def luc(n):
    a, b = 2, 1
    for _ in range(n): a, b = b, a + b
    return a
_PF = {}
def PF(n):
    if n <= 1: return []
    if n not in _PF: _PF[n] = sp.primefactors(n)
    return _PF[n]

def level_one(p, q):
    """Finite check of (U1) for both sequences (k mod q*pi(q))."""
    for (g0, g1) in ((0, 1), (2, 1)):
        G = [g0 % q, g1 % q]
        while True:
            G.append((G[-1] + G[-2]) % q)
            if len(G) > 3 and G[-2] == G[0] and G[-1] == G[1]: break
        pi = len(G) - 2; G = G[:pi]
        P = [pow(x, p, q) for x in G]
        S = sum(P) % q
        pre = [0]
        for x in P: pre.append((pre[-1] + x) % q)
        for r in range(pi):
            if G[r] == G[0] and G[(r + 1) % pi] == G[1]: continue
            if all(P[(n + r) % pi] == P[n] for n in range(pi)):
                if not (S == 0 and pre[r] != 0): return False
    return True

def pisano(q):
    a, b, n = 0, 1, 0
    while True:
        a, b, n = b, (a + b) % q, n + 1
        if (a, b) == (0, 1): return n
        if n > 10 ** 6: return None

def taylor_low(co, Y, maxdeg):
    """Taylor coefficients T_il of Psi at Y with 1 <= i + l <= maxdeg."""
    p = len(co) - 1; y0, y1 = Y; T = {}
    for i in range(maxdeg + 1):
        for l in range(maxdeg + 1 - i):
            if i + l == 0: continue
            T[(i, l)] = sum(co[j] * math.comb(p - j, i) * y0 ** (p - j - i) * math.comb(j, l) * y1 ** (j - l)
                            for j in range(p + 1) if p - j >= i and j >= l)
    return T

rows = []
for p in range(3, PMAX + 1, 2):
    c, co = TG.solve_psi(p)
    delp = set(sp.primerange(2, p + 1))
    for d in range(1, p + 1): delp |= set(PF(fib(d)))
    cand = {2, 5} | set(PF(p)) | delp
    for d in range(1, p + 1, 2): cand |= set(PF(luc(d)))
    grads = {nm: TG.grad(co, Y) for nm, Y in (("F", (0, 1)), ("L", (2, 1)))}
    line = []
    for q in sorted(cand):
        a = TG.v(q, p); vq = TG.v(q, c)
        if q == 2:
            ok = vq == 1 and all(g % 2 for gg in grads.values() for g in gg)
            st = "D: loss 2^[6|k]" if ok else "OPEN (Theorem D hypotheses fail)"
            line.append((q, a, vq, None, "unit", st)); continue
        if q == 5:
            if a == 0:
                st = "B: no change" if vq == 0 else "OPEN (5 | c_p)"
            else:
                ok = all(TG.v(5, T) >= a - (i + l - 1) for Y in ((0, 1), (2, 1))
                         for (i, l), T in taylor_low(co, Y, a).items())
                st = "E': gain 5^%d" % a if (ok and vq == 0) else "OPEN (Taylor test fails)"
            line.append((q, a, vq, None, "unit", st)); continue
        m = p // q ** a
        if math.gcd(m, q - 1) == 1: u1 = "unit"
        elif q not in delp: u1 = "coef"
        else:
            pq = pisano(q)
            if pq is None or pq > 5000: u1 = None
            else: u1 = "finite" if level_one(p, q) else None
        mus = []
        for nm, Y in (("F", (0, 1)), ("L", (2, 1))):
            gx, gy = grads[nm]; cx, cy = -Y[1] - 2 * Y[0], 2 * Y[1] - Y[0]
            mus.append(TG.v(q, gx * cy - gy * cx))
        conj_off = TG.conj_val(p, q, 10) - 10
        offs = [min(a, mu - vq) for mu in mus]
        match = all(o == conj_off for o in offs)
        inL = any(luc(d) % q == 0 for d in range(1, p + 1, 2))
        # Theorems B, C (a = 0, v <= 1), F (a = 1, v = 0) and E (v = 0, q not dividing Lambda_p) cover all f
        old = (a == 0 and vq <= 1) or (a == 1 and vq == 0) or (vq == 0 and not inL)
        cover = "all f" if (old or max(mus) == 0) else "f <= mu open (mu=%s)" % mus
        if u1 is None: st = "OPEN (U1 not established)"
        elif not match: st = "MISMATCH formula %s vs conjecture %d" % (offs, conj_off)
        else: st = ("no change" if conj_off == 0 else ("loss %d" % -conj_off if conj_off < 0 else "gain %d" % conj_off)) + "; " + cover
        if st.startswith("no change; all f") and vq == 0 and a == 0: continue   # generic, not listed
        line.append((q, a, vq, mus, u1, st))
    out.write("p = %d\n" % p)
    for (q, a, vq, mus, u1, st) in line:
        out.write("   q = %-14d a=%d v=%d mu=%-8s U1=%-6s %s\n" % (q, a, vq, mus, u1, st))
        rows.append((p, q, a, vq, mus, u1, st))
    out.flush()
    print("done p =", p, flush=True)
open_rows = [r for r in rows if "OPEN" in r[6] or "MISMATCH" in r[6] or "open" in r[6]]
out.write("\nSUMMARY: rows needing more than the closed formula or open: %d\n" % len(open_rows))
for r in open_rows: out.write("   p=%d q=%d a=%d v=%d mu=%s U1=%s : %s\n" % r)
out.close()

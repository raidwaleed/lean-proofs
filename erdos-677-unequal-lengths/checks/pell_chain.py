# d2: elementary-proof attempt for M(n,4) = M(m,2)   (Erdos 677, unequal lengths (4,2))
# Run:  python3 -I chain.py            (about 1-3 minutes, exact integer arithmetic only)
#
# Reduction (all steps re-checked below):
#   t = n^2+5n+5, P4(n) = t^2-1, M(n,4) = P4/c, c = 2 (n != 2 mod 3) or 6 (n = 2 mod 3).
#   M(m,2) = (W^2-1)/4 with W = 2m+3.   Equation 4(t^2-1) = c(W^2-1):
#     c=2 : W^2 - 2 t^2 = -1   (branch "2")
#     c=6 : 3 W^2 - 2 t^2 = 1  (branch "6")
#   plus the square condition 4t+5 = (2n+5)^2 and the cell condition on n mod 3.
#   Every positive Pell solution is (W_j,t_j) = M^j (1,1), j >= 0.
import sys, time
from math import isqrt, gcd

T0 = time.time()
STATS = {}          # step -> [tests, failures]
COVERROWS = []
LOG = []

def say(*a):
    s = " ".join(str(x) for x in a)
    print(s); LOG.append(s)

def chk(step, cond, info=""):
    st = STATS.setdefault(step, [0, 0])
    st[0] += 1
    if not cond:
        st[1] += 1
        say("FAILURE in step", step, info)
    return cond

# ---------------------------------------------------------------- helpers
def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0

def is_square(x):
    return x >= 0 and isqrt(x) ** 2 == x

def primes_upto(N):
    s = bytearray([1]) * (N + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(N) + 1):
        if s[i]:
            s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(N + 1) if s[i]]

def lcm4(n):
    x = n + 1
    for k in (n + 2, n + 3, n + 4):
        x = x * k // gcd(x, k)
    return x

def matmul(A, B):
    return ((A[0][0]*B[0][0] + A[0][1]*B[1][0], A[0][0]*B[0][1] + A[0][1]*B[1][1]),
            (A[1][0]*B[0][0] + A[1][1]*B[1][0], A[1][0]*B[0][1] + A[1][1]*B[1][1]))

def inv(M):               # det 1
    (a, b), (c, d) = M
    assert a*d - b*c == 1
    return ((d, -b), (-c, a))

def mpow(M, e):
    if e < 0:
        M = inv(M); e = -e
    R = ((1, 0), (0, 1))
    while e:
        if e & 1: R = matmul(R, M)
        M = matmul(M, M); e >>= 1
    return R

def apply(M, v):
    return (M[0][0]*v[0] + M[0][1]*v[1], M[1][0]*v[0] + M[1][1]*v[1])

def vec(M, j, v0=(1, 1)):          # M^j v0, any integer j (exact)
    return apply(mpow(M, j), v0)

def A_exact(T, q):                 # A_q = tr(M^q)/2, A_0=1, A_1=T, A_{r+2}=2T A_{r+1}-A_r
    def f(q):                      # returns (A_q, A_{q+1})
        if q == 0: return (1, T)
        a, b = f(q // 2)
        A2 = 2*a*a - 1; A21 = 2*a*b - T
        if q % 2 == 0: return (A2, A21)
        return (A21, 2*b*b - 1)
    return f(q)[0]

def v2(x):
    c = 0
    while x % 2 == 0: x //= 2; c += 1
    return c

# ---------------------------------------------------------------- branches
M2 = ((3, 4), (2, 3))     # W^2-2t^2=-1 ,  (W,t) -> (3W+4t, 2W+3t)
M6 = ((5, 4), (6, 5))     # 3W^2-2t^2=1 ,  (W,t) -> (5W+4t, 6W+5t)
BR = {2: dict(M=M2, T=3), 6: dict(M=M6, T=5)}
def pell_ok(b, W, t):
    return (W*W - 2*t*t == -1) if b == 2 else (3*W*W - 2*t*t == 1)

# ================================================================ PART A
say("=== PART A: reduction facts and brute force (calibration) ===")
NA = 40000
sols = []
for n in range(0, NA):
    t = n*n + 5*n + 5
    P = (n+1)*(n+2)*(n+3)*(n+4)
    chk("A1 P4=t^2-1", P == t*t - 1, n)
    Mv = lcm4(n)
    c = P // Mv
    chk("A1 c in {2,6}, c=6 iff n=2 mod 3", P % Mv == 0 and c in (2, 6) and ((c == 6) == (n % 3 == 2)), n)
    r = isqrt(Mv)
    if r*r < Mv:
        pass
    # solve (m+1)(m+2) = Mv   (m+1 = r when r(r+1)=Mv)
    if r*(r+1) == Mv:
        sols.append((n, r - 1))
say("A2 all n<%d with M(n,4)=M(m,2) for some m:" % NA, sols)
chk("A2 brute force list", sols == [(0, 2), (3, 19), (8, 43)], sols)
say("   (n,m)=(0,2) has m<n+4 (overlapping blocks); disjoint solutions: (3,19), (8,43)")

# ---- calibration on LENGTH-FOUR (known answer: only j=2), with the same engine
def orbit_list(M, J, v0=(1, 1)):
    out = [v0]; v = v0
    for _ in range(J):
        v = apply(M, v); out.append(v)
    return out

def period_tables(M, mod_primes, L, conds, cell):
    """for each prime p: period (return of (1,1)), bad residue set; survivors mod L"""
    tabs = []
    for p in mod_primes:
        v = (1 % p, 1 % p); seq = [v]
        per = None
        for j in range(1, L + 1):
            v = ((M[0][0]*v[0] + M[0][1]*v[1]) % p, (M[1][0]*v[0] + M[1][1]*v[1]) % p)
            if v == (1 % p, 1 % p):
                per = j; break
            seq.append(v)
        assert per is not None and L % per == 0, (p, per, L)
        qr = {(x*x) % p for x in range(p)}
        bad = frozenset(j for j in range(per) if any((4*seq[j][c_] + 5) % p not in qr for c_ in conds))
        tabs.append((p, per, bad))
    return tabs

def survivors(tabs, L, cell):
    S = {j for j in range(L) if cell(j)}
    for p, per, bad in tabs:
        S = {j for j in S if (j % per) not in bad}
    return sorted(S)

def orbit_mod_table(M, N, L):
    v = (1 % N, 1 % N); out = [v]
    for j in range(1, L + 1):
        v = ((M[0][0]*v[0] + M[0][1]*v[1]) % N, (M[1][0]*v[0] + M[1][1]*v[1]) % N)
        out.append(v)
    assert out[L] == out[0], ("orbit mod %d not periodic with L=%d" % (N, L))
    return out

def Atab(T, m):                    # period of A_q mod m and table
    a = [1 % m, T % m]
    while True:
        a.append((2*T*a[-1] - a[-2]) % m)
        if a[-2] == a[0] and a[-1] == a[1]:
            return len(a) - 2, a[:-2]

def cover_check(T, N, s_min, ds, label, quiet=False):
    """for all s >= s_min: some d in ds with Jacobi(N / A_{2^s d}) = -1.  Jacobi(N/A) depends on A mod 4|N|."""
    m = 4 * abs(N)
    Pi, tab = Atab(T, m)
    # machine check: Jacobi(N / A_q) computed from the exact A_q equals Jacobi(N / (A_q mod 4|N|))
    for q in range(1, 300):
        Aq = A_exact(T, q)
        if Aq % 2 == 1:
            chk("cover: Jacobi depends only on A_q mod 4|N|", jacobi(N, Aq) == jacobi(N, tab[q % Pi]), (T, N, q))
    # eventual behaviour of 2^s mod Pi
    seen = {}; x = 1; s = 0
    while x not in seen:
        seen[x] = s; x = (x * 2) % Pi; s += 1
    e = seen[x]; c = s - e                       # preperiod e, period c (in s)
    fails = 0; rows = []
    for s in range(s_min, max(s_min, e) + c + 3):
        good = []
        for d in ds:
            q = (pow(2, s, Pi) * d) % Pi
            r = tab[q]
            if r % 2 == 1 and jacobi(N, r) == -1:
                good.append(d)
        rows.append((s, good))
        if not good: fails += 1
    if not quiet:
        COVERROWS.append("# %s  T=%d N=%d ds=%s s_min=%d\n" % (label, T, N, ds, s_min) + "\n".join("s=%d  d giving Jacobi(N/A_{2^s d})=-1: %s" % r_ for r_ in rows))
        say("   cover %s: T=%d N=%d  period of A_q mod %d = %d, 2^s mod Pi: preperiod %d period %d; s tested %d..%d; failures %d"
            % (label, T, N, m, Pi, e, c, s_min, rows[-1][0], fails))
    return fails, rows

say("--- calibration on LENGTH-FOUR (known answer: only j=2, i.e. x,y = 2,3 and 8,9) ---")
LF = {"ratio3": dict(M=((2, 1), (3, 2)), T=2, L=12, primes=[13], ds=(1,), smin=1, hperiod=6),
      "ratio3/2": dict(M=((5, 4), (6, 5)), T=5, L=36, primes=[97, 73], ds=(1, 3, 9), smin=1, hperiod=18)}
for name, sp in LF.items():
    M = sp["M"]; L = sp["L"]
    orb = orbit_list(M, 3000)
    # U=first coordinate, V=second; checks
    for j, (U, V) in enumerate(orb[:50]):
        chk("LF orbit equation", (V*V - 3*U*U == -2) if name == "ratio3" else (2*V*V - 3*U*U == -1), (name, j))
    tm3 = orbit_mod_table(M, 3, L)
    cell = lambda j, tm3=tm3: tm3[j][0] == 2 and tm3[j][1] == 1       # U=2, V=1 mod 3
    tabs = period_tables(M, sp["primes"], L, (0, 1), cell)
    S = survivors(tabs, L, cell)
    say("   LF %s: survivors mod %d with primes %s and the mod-3 cell condition: %s" % (name, L, sp["primes"], S))
    chk("LF sieve leaves only j=2", S == [2], S)
    # without the mod-3 cell condition the degenerate j=0 survives (non-vacuity)
    S0 = survivors(tabs, L, lambda j: True)
    say("   LF %s: WITHOUT the cell condition survivors: %s  (j=0 is the genuine degenerate solution U=V=1)" % (name, S0))
    chk("LF control: j=0 survives without cell", 0 in S0)
    # Jacobi step
    U2 = orb[2][0]; N = 5 - 4*U2
    fails, _ = cover_check(sp["T"], N, sp["smin"], sp["ds"], "LF " + name)
    chk("LF jacobi coverage", fails == 0, (name, fails))
    # brute force: which j<=3000 satisfy both squares + cell
    hits = [j for j, (U, V) in enumerate(orb)
            if U % 3 == 2 and V % 3 == 1 and is_square(4*U + 5) and is_square(4*V + 5)]
    say("   LF %s: brute force j<=3000 with both squares and cell: %s" % (name, hits))
    chk("LF brute force", hits == [2], hits)
# negative control of the cover test: a coverage claim that is false must be reported as failing
f_bad, rows_bad = cover_check(3, -111, 3, (1,), "CONTROL (d=1 only, must fail)", quiet=True)
say("   negative control: N=-111, d in {1} only: failures %d (>0 expected)" % f_bad)
chk("control: cover test can fail", f_bad > 0)

# ================================================================ PART B
say("=== PART B: completeness of the Pell orbits ===")
BOUND_T = 3_000_000
for b in (2, 6):
    M = BR[b]["M"]
    orb = orbit_list(M, 60)
    orbt = {v[1]: v for v in orb}
    found = []
    for t in range(1, BOUND_T + 1):
        W2 = 2*t*t - 1 if b == 2 else (2*t*t + 1)
        if b == 6:
            if W2 % 3: continue
            W2 //= 3
        r = isqrt(W2)
        if r*r == W2:
            found.append((r, t))
    inorbit = [v for v in orb if v[1] <= BOUND_T]
    say("B branch %d: positive solutions with t<=%d by brute force: %d; orbit elements in range: %d"
        % (b, BOUND_T, len(found), len(inorbit)))
    chk("B orbit completeness (brute force = orbit)", sorted(found) == sorted((W, t) for (W, t) in inorbit), b)
    # descent step: inverse matrix maps every solution with t >= t0 to a positive, smaller-t solution
    Mi = inv(M)
    t0 = 3 if b == 2 else 4
    for (W, t) in found:
        if t >= t0:
            W1, t1 = apply(Mi, (W, t))
            chk("B descent positive and smaller", W1 > 0 and 0 < t1 < t and pell_ok(b, W1, t1), (b, W, t))
        else:
            chk("B base cases", (W, t) == (1, 1), (b, W, t))
    # t<t0 non-base: none exist besides (1,1)
    chk("B no other small solution", [x for x in found if x[1] < t0] == [(1, 1)], b)

# ================================================================ PART C/D/E per branch
JMAX = 12000
orbs = {}
for b in (2, 6):
    M = BR[b]["M"]
    W = [1]; t = [1]
    v = (1, 1)
    for j in range(JMAX):
        v = apply(M, v); W.append(v[0]); t.append(v[1])
    orbs[b] = (W, t)
say("exact Pell orbits generated to j=%d (%.1fs)" % (JMAX, time.time() - T0))

SPEC = {
    2: dict(L=864, primes=[53, 73, 97, 107, 193, 1153], cellmod=3, cellset={2},
            expect=[1, 2, 861, 862],
            classes=[(1, 1, (1,)), (-2, 1, (1,)), (2, 1, (1, 3, 9, 27)), (-3, 1, (1, 3, 9, 27))],  # (j0, ...)
            ),
    6: dict(L=6048, primes=[7, 17, 31, 73, 107, 163, 193, 251, 337, 577, 673], cellmod=27, cellset={1, 19},
            expect=[0, 2, 3024],
            classes=[(2, 1, (1, 3, 7, 9, 21, 27, 63, 189))]),
}
for b in (2, 6):
    sp = SPEC[b]; M = BR[b]["M"]; T = BR[b]["T"]; L = sp["L"]
    W, tt = orbs[b]
    say("=== PART C (branch c=%d): residue sieve ===" % (2 if b == 2 else 6))
    tm = orbit_mod_table(M, sp["cellmod"], L)
    cell = lambda j, tm=tm, sp=sp: tm[j][1] in sp["cellset"]
    tabs = period_tables(M, sp["primes"], L, (1,), cell)
    S = survivors(tabs, L, cell)
    say("   survivors mod %d: %s" % (L, S))
    chk("C survivors as claimed", S == sp["expect"], S)
    with open("tables_b%d.txt" % b, "w") as fh:
        for p, per, bad in tabs:
            fh.write("p=%d period=%d bad residues of j mod period (4t_j+5 non-residue mod p): %s\n" % (p, per, sorted(bad)))
    # table cross-check against exact big-integer orbit
    for p, per, bad in tabs:
        qr = {(x*x) % p for x in range(p)}
        for j in range(0, JMAX + 1):
            isbad = (4*tt[j] + 5) % p not in qr
            chk("C table vs exact orbit", isbad == ((j % per) in bad), (b, p, j))
    for j in range(0, JMAX + 1):
        chk("C cell vs exact orbit", (tt[j] % sp["cellmod"] in sp["cellset"]) == cell(j % L), (b, j))
    # which j are removed by the sieve
    removed = [j for j in range(JMAX + 1) if (j % L) not in S]
    QRS = {p: {(x*x) % p for x in range(p)} for p, _, _ in tabs}
    for j in removed:
        ok = (tt[j] % sp["cellmod"] not in sp["cellset"]) or any((4*tt[j] + 5) % p not in QRS[p] for p, _, _ in tabs)
        chk("C removed j really violates a necessary condition", ok, (b, j))
    # brute force over all j <= JMAX: perfect squares 4t+5 and cell
    solsj = []
    for j in range(JMAX + 1):
        if tt[j] % sp["cellmod"] in sp["cellset"]:
            x = 4*tt[j] + 5
            if x % 64 in {0,1,4,9,16,17,25,33,36,41,49,57} and is_square(x):
                solsj.append(j)
    say("   brute force j<=%d: 4t_j+5 square and cell ok at j in %s" % (JMAX, solsj))
    chk("C brute force solutions", solsj == ([1, 2] if b == 2 else [0, 2]), solsj)

    say("=== PART D (branch c=%d): Jacobi coverage ===" % (2 if b == 2 else 6))
    for (j0, _, ds) in sp["classes"]:
        t0 = vec(M, j0)[1]
        N = 5 - 4*t0
        D = max(ds)
        s_min = 4
        chk("D class modulus gives s>=4 and D | h", (L // 2) % ((2 ** s_min) * D) == 0, (b, j0))
        chk("D base class is a survivor", (j0 % L) in S, (b, j0))
        fails, rows = cover_check(T, N, s_min, ds, "branch %d base j0=%d (t_j0=%d)" % (b, j0, t0))
        chk("D jacobi coverage", fails == 0, (b, j0, fails))
        # exact identity checks M^{2q} = -I mod A_q, and t_j = -t_j0 mod A_q
        for q in list(range(1, 80)) + [96, 128, 189, 256, 378, 512]:
            Aq = A_exact(T, q)
            Mq = mpow(M, 2*q)
            chk("D M^{2q} = -I mod A_q", all((Mq[i][k] + (1 if i == k else 0)) % Aq == 0 for i in (0, 1) for k in (0, 1)), (b, q))
            Mq1 = mpow(M, q)
            chk("D tr(M^q)=2A_q", Mq1[0][0] + Mq1[1][1] == 2*Aq, (b, q))
        # instance checks over all j in the class up to JMAX
        cnt = 0
        for j in range(j0 % L, JMAX + 1, L):
            if j == j0: continue
            h = (j - j0) // 2
            assert (j - j0) % 2 == 0
            s = v2(h)
            chk("D s>=s_min", s >= s_min, (b, j))
            good = None
            for d in ds:
                if h % d == 0 and (h // (2**s * d)) % 2 == 1:
                    q = 2**s * d
                    Aq = A_exact(T, q)
                    if jacobi(N, Aq) == -1:
                        good = (d, q, Aq); break
            if not chk("D witness exists for j in class", good is not None, (b, j)):
                continue
            d, q, Aq = good
            Wj, tj = W[j], tt[j]
            Wj0, tj0 = vec(M, j0)
            chk("D congruence W_j=-W_j0, t_j=-t_j0 mod A_q", (Wj + Wj0) % Aq == 0 and (tj + tj0) % Aq == 0, (b, j, q))
            chk("D 4t_j+5 = N mod A_q", (4*tj + 5 - N) % Aq == 0, (b, j))
            chk("D jacobi(N/A_q) = -1 exactly", jacobi(N, Aq) == -1, (b, j))
            chk("D hence 4t_j+5 not a square (checked directly)", not is_square(4*tj + 5), (b, j))
            cnt += 1
        say("   base j0=%d (N=%d): %d instances j<=%d verified with exact A_q" % (j0, N, cnt, JMAX))

# ================================================================ PART E: conversion to (n,m)
say("=== PART E: surviving j and the actual solutions ===")
for b, js in ((2, [1, 2]), (6, [0, 1, 2])):
    W, tt = orbs[b]
    for j in js:
        t = tt[j]; Wj = W[j]
        x = 4*t + 5
        if not is_square(x):
            say("   branch %d j=%d: t=%d, 4t+5=%d not a square" % (b, j, t, x)); continue
        u = isqrt(x); n = (u - 5) // 2; m = (Wj - 3) // 2
        cellok = (n % 3 == 2) == (b == 6) if n >= 0 else None
        say("   branch c=%d j=%d: t=%d, u=%d -> n=%d, W=%d -> m=%d; cell ok=%s; M(n,4)=%s M(m,2)=%s"
            % (2 if b == 2 else 6, j, t, u, n, Wj, m, cellok,
               lcm4(n) if n >= 0 else "n/a", (m+1)*(m+2) if m >= 0 else "n/a"))

# ================================================================ PART F: the gap in branch c=6
say("=== PART F: gap class of branch c=6 (j = 0 mod 3024) ===")
M = M6; T = 5
W, tt = orbs[6]
gap = [j for j in range(3024, JMAX + 1, 3024)]
for j in gap:
    chk("F gap j brute-force non-square", not is_square(4*tt[j] + 5), j)
say("   gap indices checked directly (all non-square): %s" % gap)
# structural remark, tested: the genuine degenerate solution j=0 passes every table and every Jacobi test of the
# shape t_j = -t_j0 mod A_q (it has q = -j0/2, A_{-q}=A_q); test that j=0 passes all tables of branch 6
tabs6 = period_tables(M6, SPEC[6]["primes"], 6048, (1,), lambda j: True)
chk("F j=0 passes every residue table (no modulus can separate it)", all((0 % per) not in bad for _, per, bad in tabs6))
chk("F j=3024k passes every residue table of branch 6", all(((3024*k) % per) not in bad for _, per, bad in tabs6 for k in range(1, 8)))
# informational: j-dependent Jacobi witnesses with full q=(j-j0)/2 for the first gap indices
for j in (3024, 6048):
    plus = minus = 0
    for j0 in range(-40, 41, 2):
        t0 = vec(M6, j0)[1]; N = 5 - 4*t0
        q = (j - j0) // 2
        if q <= 0 or N % 2 == 0: continue
        Aq = A_exact(5, q)
        jv = jacobi(N, Aq)
        if jv == -1: minus += 1
        elif jv == 1: plus += 1
    say("   j=%d: full-q Jacobi witnesses over even bases j0 in [-40,40]: -1 (would exclude j): %d, +1: %d" % (j, minus, plus))

# ================================================================ PART G: streaming brute force
JS = 40000
say("=== PART G: streaming brute force over all j <= %d (n up to ~10^%d for c=6) ===" % (JS, int(0.5*0.996*JS)))
smallp = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
Qm = 1
for p_ in smallp: Qm *= p_
QRm = {p_: {(x*x) % p_ for x in range(p_)} for p_ in smallp}
for b in (2, 6):
    M = BR[b]["M"]; sp = SPEC[b]
    v = (1, 1); hits = []; isq = 0
    for j in range(JS + 1):
        t = v[1]
        if t % sp["cellmod"] in sp["cellset"]:
            x = 4*t + 5
            r = x % Qm
            if all((r % p_) in QRm[p_] for p_ in smallp):
                isq += 1
                if is_square(x): hits.append(j)
        v = apply(M, v)
    say("   branch c=%d: j<=%d, 4t_j+5 a perfect square with cell ok only at j in %s (%d full square tests)" % (2 if b == 2 else 6, JS, hits, isq))
    chk("G streaming brute force", hits == ([1, 2] if b == 2 else [0, 2]), hits)

# ================================================================ SUMMARY
say("=== SUMMARY OF CHECK COUNTS (tests, failures) ===")
tot_f = 0
for k in sorted(STATS):
    say("   %-60s tests=%-8d failures=%d" % (k, STATS[k][0], STATS[k][1]))
    tot_f += STATS[k][1]
say("TOTAL FAILURES:", tot_f)
say("elapsed %.1fs" % (time.time() - T0))
open("chain_out.txt", "w").write("\n".join(LOG) + "\n")
open("cover_tables.txt", "w").write("\n\n".join(COVERROWS) + "\n")

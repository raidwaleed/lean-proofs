"""Theorem 2 (no coincidence M(n,a)=M(m,b), 2<=a<b<=BMAX, m>=n+a).
Proof skeleton being tested (see NOTE.md): c_b(m)=P_b(m)/M(m,b) divides (b-1)!, depends only on m mod lcm(1..b);
if M(n,a)=M(m,b), n<m, then Q(m):=prod_{i=a+1..b}(m+i) < c_b(m).  Enumerate the finite candidate set of m,
then solve P_a(n)=c*M(m,b) exactly for every defect value c of a.
Usage: python3 -I thm2_enum.py [BMAX=12] [calibration N=20000]
Exact integer arithmetic only (floats only to pick a bracket; every hit verified by exact lcm)."""
import sys, math, time, random
from math import gcd
BMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
NCAL = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
def lcmr(lo, hi):
    L = 1
    for t in range(lo, hi + 1): L = L * t // gcd(L, t)
    return L
def Mblk(x, k): return lcmr(x + 1, x + k)
def Pblk(x, k):
    r = 1
    for i in range(1, k + 1): r *= x + i
    return r
fails = 0
def check(c, msg):
    global fails
    print(("PASS " if c else "FAIL ") + msg)
    if not c: fails += 1

# ---- defect tables  c_b(r) = P_b(r)/M(r,b), r in [0, lcm(1..b))
LB = {b: lcmr(1, b) for b in range(2, BMAX + 1)}
TAB = {}
for b in range(2, BMAX + 1):
    t = []
    for r in range(LB[b]):
        P = Pblk(r, b); M = Mblk(r, b)
        assert P % M == 0
        t.append(P // M)
    TAB[b] = t
CS = {b: sorted(set(TAB[b])) for b in TAB}
print("defect-set sizes |C_b|:", {b: len(CS[b]) for b in CS})
# calibration of lemma ingredients (periodicity, divisibility by (b-1)!, sharpness) at random far points
random.seed(1)
okper = okdiv = True
for b in range(2, BMAX + 1):
    for _ in range(200):
        m = random.randrange(10**12)
        c = Pblk(m, b) // Mblk(m, b)
        okper &= (c == TAB[b][m % LB[b]])
    okdiv &= all(math.factorial(b - 1) % c == 0 for c in CS[b])
    okdiv &= (max(CS[b]) == math.factorial(b - 1))
check(okper, "c_b(m) = table[m mod lcm(1..b)] at 200 random m < 10^12 per b=2..%d" % BMAX)
check(okdiv, "every defect divides (b-1)! and max defect = (b-1)! (b=2..%d)" % BMAX)
# control: periodicity with half the modulus must fail for some b
badhalf = [b for b in range(3, BMAX + 1) if any(TAB[b][r] != TAB[b][(r % (LB[b] // 2))] for r in range(LB[b]))]
check(len(badhalf) > 0, "control: modulus lcm(1..b)/2 is NOT a period for b in %s (test can fail)" % badhalf)

def root_solve(a, target, hi):
    """integer n in [0,hi] with P_a(n)==target, or None. P_a increasing in n>=0."""
    if target < Pblk(0, a) or target > Pblk(hi, a): return None
    lo, h = 0, hi
    # float bracket
    try:
        est = math.exp(math.log(target) / a) - (a + 1) / 2
        e = int(est)
        l2, h2 = max(0, e - 40), min(hi, e + 40)
        if Pblk(l2, a) <= target <= Pblk(h2, a): lo, h = l2, h2
    except OverflowError: pass
    while lo < h:
        mid = (lo + h) // 2
        if Pblk(mid, a) < target: lo = mid + 1
        else: h = mid
    return lo if Pblk(lo, a) == target else None

def pair(a, b, mcap=None):
    """returns (#candidate m, list of solutions (n,m) with n<m [overlap allowed])"""
    fact = math.factorial(b - 1); Lb = LB[b]; tb = TAB[b]
    ncand = 0; sols = []; mmax = -1
    m = 0
    while True:
        Q = 1
        for i in range(a + 1, b + 1): Q *= m + i
        if Q >= fact:                      # Q increasing in m, c_b <= (b-1)!  -> no candidate beyond
            break
        if mcap is not None and m >= mcap: break
        if Q < tb[m % Lb]:
            ncand += 1; mmax = m
            if m >= 1:
                T = Mblk(m, b)
                Pm = Pblk(m - 1, a)
                for c in CS[a]:
                    if c * T > Pm: break
                    n = root_solve(a, c * T, m - 1)
                    if n is not None and Mblk(n, a) == T: sols.append((n, m))
        m += 1
    return ncand, sorted(set(sols)), mmax

# ---- calibration vs brute force: all values M(x,l), x<NCAL, l=2..BMAX, grouped by value
t0 = time.time()
byval = {}
for x in range(NCAL):
    L = 1
    for l in range(1, BMAX + 1):
        t = x + l; L = L * t // gcd(L, t)
        if l >= 2: byval.setdefault(L, []).append((x, l))
brute_short = []     # a<b, n<m (overlap allowed), m<NCAL
brute_flip = []      # a>b, disjoint (the known order)
for v, lst in byval.items():
    if len(lst) < 2: continue
    for (n, a) in lst:
        for (m, b) in lst:
            if n < m and a < b: brute_short.append((a, b, n, m))
            if a > b and m >= n + a: brute_flip.append((n, a, m, b))
brute_short.sort(); brute_flip.sort()
print("brute (m<%d): a<b, n<m overlap allowed: %d solutions; disjoint among them: %d; a>b disjoint: %s"
      % (NCAL, len(brute_short), sum(1 for (a,b,n,m) in brute_short if m >= n + a), brute_flip))
print("  brute time %.1fs" % (time.time() - t0))

# ---- main run
tot_c = 0; tot_s = []; res = {}
t0 = time.time()
for b in range(3, BMAX + 1):
    for a in range(2, b):
        nc, s, mm = pair(a, b)
        res[(a, b)] = (nc, s, mm)
        tot_c += nc; tot_s += [(a, b, n, m) for (n, m) in s]
        print("(a,b)=(%d,%d): candidates m: %d (max m %s); solutions n<m: %s; disjoint: %s"
              % (a, b, nc, mm if nc else "-", s, [x for x in s if x[1] >= x[0] + a]))
print("TOTAL candidates m (all m>=0, including m<a which cannot occur):", tot_c)
disj = [x for x in tot_s if x[3] >= x[2] + x[0]]
check(len(disj) == 0, "Theorem 2 range 2<=a<b<=%d: disjoint solutions found = %d" % (BMAX, len(disj)))
# calibration: pipeline's overlapping solutions with m<NCAL must equal brute force
pipe_small = sorted((a, b, n, m) for (a, b, n, m) in tot_s if m < NCAL)
check(pipe_small == brute_short, "pipeline (overlap allowed, m<%d) == brute force: %d vs %d solutions (non-vacuous: nonzero)" % (NCAL, len(pipe_small), len(brute_short)))
check(len(brute_short) > 0, "calibration set is non-empty")
check(len(brute_flip) == 7 or BMAX < 7 or NCAL < 1400, "dictionary brute force recovers the 7 known disjoint coincidences in the other order: %d" % len(brute_flip))
# control: remove the top defect class from the table for (11,12)-like pair -> candidates lost
if BMAX >= 12:
    sav = TAB[12][:]; top = math.factorial(11)
    TAB[12] = [c if c != top else 0 for c in sav]
    nc2, _, _ = pair(11, 12)
    TAB[12] = sav
    check(nc2 < res[(11, 12)][0], "control: deleting the top defect class lowers the (11,12) candidate count %d -> %d" % (res[(11,12)][0], nc2))
print("time %.1fs  TOTAL FAILS: %d" % (time.time() - t0, fails))

"""Theorem 1 pipeline: integral points on the four curves -> (n,m) -> exact lcm test.
Run:  python checks/thm1_mapback.py   (needs cypari2 and the pip-packaged Sage components, see README)
Also checks the polynomial identities behind the maps at many rational points (exact Fractions),
and the cell rule c(n) for k=3,4 by brute force.  Negative controls included."""
import sys
from math import gcd, isqrt
from fractions import Fraction
from sage.all__sagemath_schemes import *
from sage.schemes.elliptic_curves.constructor import EllipticCurve
from sage.rings.rational_field import QQ

def lcm_block(x, k):
    L = 1
    for i in range(1, k + 1):
        t = x + i; L = L * t // gcd(L, t)
    return L
def P(x, k):
    r = 1
    for i in range(1, k + 1): r *= x + i
    return r

fails = 0
def check(cond, msg):
    global fails
    print(("PASS " if cond else "FAIL ") + msg)
    if not cond: fails += 1

# ---- 1. identities (exact, 41 rational points each; polynomial identities of degree <= 6 in u)
def ident():
    ok = True
    for t in range(-20, 21):
        u = Fraction(2 * t + 1, 7) + Fraction(t, 3)
        S = 2 * u * u
        lhs = S**3 - 20 * S**2 + 68 * S
        Wsq = ((u*u - 5)**2 - 8) / 8            # W^2 from W^2 = 2V^2-1, V=(u^2-5)/4
        ok &= (lhs == 64 * u * u * Wsq)         # (8Wu)^2
        S = 6 * u * u
        lhs = S**3 - 60 * S**2 + 1188 * S
        Wsq = ((u*u - 5)**2 + 8) / 24           # 3W^2 = 2V^2+1
        ok &= (lhs == 5184 * u * u * Wsq)       # (72Wu)^2
        n = u
        V = n*n + 5*n + 5
        ok &= ((n+1)*(n+2)*(n+3)*(n+4) == V*V - 1)
        y = n + 2
        ok &= (y**3 - y == (n+1)*(n+2)*(n+3))
    return ok
check(ident(), "polynomial identities for the maps (41 rational points, exact)")

# ---- 2. cell rules by brute force
bad = 0
for n in range(0, 20000):
    if P(n,3) // lcm_block(n,3) != (2 if n % 2 else 1): bad += 1
    if P(n,4) // lcm_block(n,4) != (6 if n % 3 == 2 else 2): bad += 1
check(bad == 0, "cell rules P3/M3 = 1|2 (n even|odd), P4/M4 = 6 if n=2 mod 3 else 2, n<20000: %d violations" % bad)
bad_ctl = sum(1 for n in range(2000) if P(n,4)//lcm_block(n,4) != (6 if n % 3 == 0 else 2))
check(bad_ctl > 0, "negative control (wrong residue class) is detected: %d violations" % bad_ctl)

# ---- 3. integral points via Sage with the saturated bases, then map back
curves = {
 "37a1":  ([0,0,1,-1,0],   [(0,-1)]),
 "88a1":  ([0,0,0,-4,4],   [(2,-2)]),
 "c2":    ([0,-20,0,68,0], [(2,8),(18,24)]),
 "c6":    ([0,-60,0,1188,0], [(54,216),(6,-72)]),
}
pts = {}
for name, (a, g) in curves.items():
    E = EllipticCurve(QQ, a); B = [E(p) for p in g]
    pts[name] = sorted((int(Pt[0]), int(Pt[1])) for Pt in E.integral_points(mw_base=B, both_signs=True) if Pt.order() != 1 or True)
    print("%s: %d integral points, x-values %s" % (name, len(pts[name]), sorted(set(p[0] for p in pts[name]))))

cands = {"k3": set(), "k4": set()}
def try_nm(key, n, m):
    if n >= 0 and m >= 0:
        cands[key].add((n, m))
# (3,2) even n: y=n+2, Y=m+1  (37a1: Y^2+Y = y^3-y)
for (y, Y) in pts["37a1"]:
    n = y - 2
    if n % 2 == 0: try_nm("k3", n, Y - 1)
# (3,2) odd n: X=2(n+2), Y=2(2m+3)  (88a1)
for (X, Y) in pts["88a1"]:
    if X % 2 == 0 and (X // 2) % 2 == 1 and Y % 2 == 0 and (Y // 2) % 2 == 1:
        n = X // 2 - 2; W = Y // 2
        if W > 0 and n % 2 == 1: try_nm("k3", n, (W - 3) // 2)
# (4,2): S = c' u^2, u = 2n+5, Y = 8Wu (c=2) or 72Wu (c=6)
for key, cc, fac, ncell in (("c2", 2, 8, lambda n: n % 3 != 2), ("c6", 6, 72, lambda n: n % 3 == 2)):
    for (S, Y) in pts[key]:
        if S > 0 and S % cc == 0 and isqrt(S // cc)**2 == S // cc:
            u = isqrt(S // cc)
            if u % 2 == 1 and u >= 1:
                n = (u - 5) // 2 if u >= 5 else None
                if n is None or Y % (fac * u): continue
                W = abs(Y) // (fac * u)
                if W % 2 == 1 and ncell(n): try_nm("k4", n, (W - 3) // 2)
sols = {}
for key, k in (("k3", 3), ("k4", 4)):
    allr = sorted(cands[key])
    true_all = [(n, m) for (n, m) in allr if lcm_block(n, k) == lcm_block(m, 2)]
    disj = [(n, m) for (n, m) in true_all if m >= n + k]
    spurious = [(n, m) for (n, m) in allr if (n, m) not in true_all]
    print("k=%d: mapped candidates %s" % (k, allr))
    print("k=%d: exact lcm equal: %s ; disjoint (m>=n+k): %s ; mapped but NOT solutions: %s" % (k, true_all, disj, spurious))
    sols[k] = disj
check(sols[3] == [(4, 13), (153, 1363)], "k=3 disjoint solutions = (4,13),(153,1363)")
check(sols[4] == [(3, 19), (8, 43)], "k=4 disjoint solutions = (3,19),(8,43)")

# ---- 4. completeness cross-check: every genuine solution found by direct search is among the mapped points
for k, N in ((3, 400000), (4, 400000)):
    found = []
    for n in range(N):
        M = lcm_block(n, k)
        s = isqrt(4 * M + 1)
        if s * s == 4 * M + 1 and s % 2 == 1:
            m = (s - 3) // 2
            if m >= 0 and lcm_block(m, 2) == M: found.append((n, m))
    check(set(found) <= cands["k%d" % k], "k=%d: direct search n<%d (any m) finds %s, all among mapped points" % (k, N, found))
# negative control: re-run the c=2 mapping with the point S=242 deleted; (3,19) must disappear
lost = set()
for (S, Y) in [p for p in pts["c2"] if p[0] != 242]:
    if S > 0 and S % 2 == 0 and isqrt(S // 2)**2 == S // 2:
        u = isqrt(S // 2)
        if u % 2 == 1 and u >= 5 and Y % (8 * u) == 0:
            W = abs(Y) // (8 * u)
            if W % 2 == 1 and ((u - 5) // 2) % 3 != 2: lost.add(((u - 5) // 2, (W - 3) // 2))
check((3, 19) not in lost and (3, 19) in cands["k4"], "negative control: without S=242 the pipeline loses (3,19) (can fail)")
print("TOTAL FAILS:", fails)

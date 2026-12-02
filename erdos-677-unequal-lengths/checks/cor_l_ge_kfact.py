"""Corollary check: if l >= k! there is no coincidence M(n,k)=M(m,l) with n<m (any overlap), because
prod_{i=k+1..l}(m+i) >= l!/k! >= (l-1)! >= c_l(m).  Brute-force test, exact lcm, n<m<NM, plus a control pair that does have overlapping solutions."""
import sys
from math import gcd, factorial
NM = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
LMAX = 40
vals = {}   # (x,l) -> lcm
byl = {l: {} for l in range(2, LMAX + 1)}
for x in range(NM):
    L = 1
    for l in range(1, LMAX + 1):
        t = x + l; L = L * t // gcd(L, t)
        if l >= 2: byl[l].setdefault(L, []).append(x)
def coincid(k, l):
    out = []
    for v, xs in byl[k].items():
        ys = byl[l].get(v)
        if ys:
            for n in xs:
                for m in ys:
                    if n < m: out.append((n, m))
    return sorted(out)
bad = []
npairs = 0
for k in range(2, 6):
    for l in range(max(k + 1, factorial(k) if factorial(k) <= LMAX else LMAX + 1), LMAX + 1):
        if l >= factorial(k):
            npairs += 1
            c = coincid(k, l)
            if c: bad.append((k, l, c))
print("pairs (k,l) with l>=k!, k=2..5, l<=%d tested for n<m<%d: %d ; coincidences found: %s" % (LMAX, NM, npairs, bad))
ctrl = coincid(7, 8)
print("control (k,l)=(7,8) (l<k!): overlapping coincidences n<m<%d: %s" % (NM, ctrl))
print("PASS" if (not bad and ctrl) else "FAIL")

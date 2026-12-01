# Higher-level check (e >= 2) of Theorems C-F, and the period facts behind the k-form.
# For each odd p in the given classification file (default odd_classify.out) and each exceptional prime q <= 60 classified in odd_classify.out, take
# k = q^r * pi(q) (r = 1, 2), so that q^(r+1) | g, and compare v_q(gcd of windows) with the
# prediction. Arithmetic is mod q^14; windows n = 0..199 (the minimum is attained early).
import re
def pisano_pair(q, y0, y1):
    a, b, n = y0 % q, y1 % q, 0
    while True:
        a, b, n = b, (a + b) % q, n + 1
        if (a, b) == (y0 % q, y1 % q): return n
def alpha(q):
    a, b, n = 0, 1, 0
    while True:
        a, b, n = b, (a + b) % q, n + 1
        if a == 0: return n
def v(q, x):
    if x == 0: return 99
    r = 0
    while x % q == 0: x //= q; r += 1
    return r
cls = {}; p = None
import sys
for line in open(sys.argv[1] if len(sys.argv) > 1 else 'odd_classify.out'):
    m = re.match(r'p = (\d+):', line)
    if m: p = int(m.group(1)); continue
    m = re.search(r'q = (\d+)\s.*?U1: .{20} (.*?)\s+\[', line)
    if m and p: cls[(p, int(m.group(1)))] = m.group(2)
bad = 0; n_tests = 0
# period facts: for every loss prime q, pi_F(q) = pi_L(q) = alpha(q)
loss_q = sorted({q for (p, q), st in cls.items() if q != 2 and 'loss' in st})
for q in loss_q:
    a, pf, pl = alpha(q), pisano_pair(q, 0, 1), pisano_pair(q, 2, 1)
    ok = a == pf == pl
    if not ok: bad += 1
    print("loss prime %d: alpha=%d pi_F=%d pi_L=%d %s" % (q, a, pf, pl, "ok" if ok else "DIFFERENT"))
for (p, q), st in sorted(cls.items()):
    if q == 2 or q > 60 or not any(t in st for t in ('loss', 'gain')): continue
    M = q ** 14
    for nm, Y in (("F", (0, 1)), ("L", (2, 1))):
        pi = pisano_pair(q, *Y)
        for r in (1, 2):
            k = q ** r * pi
            N = k + 202
            G = [Y[0], Y[1]]
            for _ in range(N): G.append((G[-1] + G[-2]) % M)
            g = __import__('math').gcd(G[k + 1] - G[1], G[k + 2] - G[2], M)
            f = v(q, g)
            pw = [pow(x, p, M) for x in G[:N]]
            W = sum(pw[:k]) % M; m = v(q, W)
            for n in range(200):
                W = (W + pw[n + k] - pw[n]) % M; m = min(m, v(q, W))
            pred = f
            mm = re.match(r'Thm [CF]: (.*) \(F\), (.*) \(L\)', st)
            part = (mm.group(1) if nm == "F" else mm.group(2)) if mm else st
            if 'loss' in part: pred = f - 1
            elif 'gain' in part:
                g2 = re.search(r'gain (\d+)\^(\d+)', part)
                pred = f + (int(g2.group(2)) if g2 else 1)
            n_tests += 1
            if m != pred:
                bad += 1; print("MISMATCH p=%d q=%d %s k=%d f=%d actual=%d predicted=%d (%s)" % (p, q, nm, k, f, m, pred, st))
print("higher-level tests: %d, %s" % (n_tests, "all agree" if bad == 0 else "%d problems" % bad))

# Writes the input for gcheck.c.  Usage: gen.py finite | brute
import sys
sys.path.insert(0, '..'); sys.argv = sys.argv[:2]
import odd_theoremG as TG
mode = sys.argv[1]
def pisano_pair(q, y0, y1):
    a, b, n = y0 % q, y1 % q, 0
    while True:
        a, b, n = b, (a + b) % q, n + 1
        if (a, b) == (y0 % q, y1 % q): return n
lines = []
def block(md, p, q, E, Y, pi, K):
    c, co = TG.solve_psi(p)
    a, v = TG.v(q, p), TG.v(q, c)
    gx, gy = TG.grad(co, Y); cx, cy = -Y[1] - 2 * Y[0], 2 * Y[1] - Y[0]
    mu = TG.v(q, gx * cy - gy * cx)
    conjoff = TG.conj_val(p, q, 50) - 50
    if md == 0: E = mu + v + a + 3
    M = q ** E
    lines.append("%d %d %d %d %d %d %d %d %d %d %d %d" % (md, p, q, E, a, v, mu, conjoff, Y[0], Y[1], pi, K))
    lines.append(" ".join(str(x % M) for x in co))
if mode == "finite":
    for p in (55, 57, 59, 61, 63, 65, 77, 79, 81, 83, 85, 87, 99, 101):
        for Y in ((0, 1), (2, 1)):
            block(0, p, 11, 0, Y, pisano_pair(11, *Y), 0)
else:
    for q in (3, 7, 11, 13, 29):
        E = 1
        while q ** (E + 1) < 2 ** 62: E += 1
        for p in range(3, 62, 2):
            for Y in ((0, 1), (2, 1)):
                pi = pisano_pair(q, *Y)
                K = min(max(3 * q * q * pi, 2000), 59000)
                block(1, p, q, E, Y, pi, K)
print("\n".join(lines))

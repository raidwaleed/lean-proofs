# Writes cases.txt for oddcheck.c: one line "p q E type a" per (odd p <= PMAX, prime q).
# type 0 = conjecture predicts no change, 1 = loss of one q when q | g, 2 = gain q^a when q | g,
# 3 = q = 2 (loss of one 2 when 6 | k).  Primes: all q <= 127, all prime factors of p, and all
# prime factors of L_d for odd d <= p (the only possible loss primes), and of F_d for d <= p.
import sys, sympy as sp
PMAX = int(sys.argv[1])
def luc(n):
    a, b = 2, 1
    for _ in range(n): a, b = b, a + b
    return a
def alpha(q):
    a, b, n = 0, 1, 0
    while True:
        a, b, n = b, (a + b) % q, n + 1
        if a == 0: return n
def alpha_big(q):
    # rank of apparition via divisors of q - (5|q), fast doubling
    leg = sp.legendre_symbol(5, q)
    def F(m):
        def fd(m):
            if m == 0: return (0, 1)
            a, b = fd(m >> 1); c = a * ((2 * b - a) % q) % q; d = (a * a + b * b) % q
            return (d, (c + d) % q) if m & 1 else (c, d)
        return fd(m)[0]
    for d in sorted(sp.divisors(q - leg)):
        if F(d) == 0: return d
lucf = {}
skipped = []
out = []
for p in range(3, PMAX + 1, 2):
    qs = set(sp.primerange(2, 128)) | set(sp.primefactors(p))
    for d in range(1, p + 1, 2):
        if d not in lucf: lucf[d] = sp.primefactors(luc(d))
        qs |= set(lucf[d])
    for d in range(1, p + 1):
        if -d not in lucf:
            a, b = 0, 1
            for _ in range(d): a, b = b, a + b
            lucf[-d] = sp.primefactors(a) if a > 1 else []
        qs |= set(lucf[-d])
    for q in sorted(qs):
        if q >= 2 ** 62: skipped.append((p, q)); continue
        E = 1
        while q ** (E + 1) < 2 ** 62: E += 1
        al = alpha(q) if q < 10 ** 6 else alpha_big(q)
        a = 0; m = p
        while m % q == 0: m //= q; a += 1
        if q == 2: t = 3
        elif a > 0 and al % 4 != 2: t = 2
        elif q != 5 and al % 4 == 2 and (p % (q - 1)) >= al // 2: t = 1
        else: t = 0
        out.append("%d %d %d %d %d" % (p, q, E, t, a))
open("cases.txt", "w").write("\n".join(out) + "\n")
print(len(out), "cases; skipped (q >= 2^62):", skipped)

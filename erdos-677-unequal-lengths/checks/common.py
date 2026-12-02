# common helpers for d2 (exact integers only)
from math import isqrt, gcd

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

# Branch data.  State vector (W,t) with
#  branch 2: W^2 - 2 t^2 = -1,  M = [[3,4],[2,3]]   (W' = 3W+4t, t' = 2W+3t), start (1,1)
#  branch 6: 3 W^2 - 2 t^2 = 1, M = [[5,4],[6,5]]   (W' = 5W+4t, t' = 6W+5t), start (1,1)
BR = {
    2: dict(M=((3, 4), (2, 3)), T=3, c=2),
    6: dict(M=((5, 4), (6, 5)), T=5, c=6),
}

def step(b, v):
    (a, bb), (c, d) = BR[b]["M"]
    return (a*v[0] + bb*v[1], c*v[0] + d*v[1])

def orbit(b, J):
    v = (1, 1)
    out = [v]
    for _ in range(J):
        v = step(b, v)
        out.append(v)
    return out

def eq_ok(b, W, t):
    return (W*W - 2*t*t == -1) if b == 2 else (3*W*W - 2*t*t == 1)

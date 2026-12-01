# The gcd of all sums of k consecutive Fibonacci (or Lucas) cubes — proof

Every lemma below is tested numerically, for k ≤ 400 unless stated otherwise:

- `lemmas_check.py` checks the lemmas;
- `check.py` checks the main formula for k ≤ 1500 (output in `check_1500.out`);
- `conj_check.py` checks the printed conjectures, their variants and Corollary 3 for even
  k ≤ 1000 (output in `conj_check.out`).

The Lean file `FibCubesGcd.lean` follows the same route (see §6).

## 0. Notation and statement

**Indexing.** Our windows start at n ≥ 0. Guyer–Mbirika and Mbirika–Spilker start at n ≥ 1, and
He sums X_{n+1}, …, X_{n+k}. These give the same gcd. The window sums satisfy linear
recurrences with constant term ±1 (order 2 for plain sums; order 4, with characteristic
polynomial (x² − 4x − 1)(x² + x − 1), for cubes; He, Theorem 1). So any run of consecutive
windows generates the same ideal. This remark is paper-only: the Lean statement uses n ≥ 0.

**Sequences.**

- F_0 = 0, F_1 = 1, L_0 = 2, L_1 = 1, and F_{n+2} = F_{n+1} + F_n, L_{n+2} = L_{n+1} + L_n.
- Throughout, G denotes either sequence; we call it the *seed case* F or L.
- Write (y_0, y_1) = (G_0, G_1); this is (0, 1) for F and (2, 1) for L.

**Windows.** For k ≥ 1 and n ≥ 0 put

    W(n) = G_n³ + G_{n+1}³ + ⋯ + G_{n+k-1}³,      G³(k) = gcd{ W(n) : n ≥ 0 }.

**Base gcd.** Following Guyer–Mbirika (Corollaries 3.2 and 3.3), put

    g = g(k) = gcd(G_{k+1} − G_1, G_{k+2} − G_2),

which is F(k) = gcd(F_{k+1} − 1, F_{k+2} − 1) or L(k) = gcd(L_{k+1} − 1, L_{k+2} − 3).
Lemma 1(c) below re-proves that g is the gcd of all sums of k consecutive terms.

**Theorem.** For every k ≥ 1 and both seed cases,

    G³(k) = g(k) · 3^[8 | k] / 2^[6 | k].

Here [P] is 1 if P holds and 0 otherwise, and 2 | g whenever 6 | k (Lemma 6), so the quotient
is an integer.

**Equivalent form.** Since 3 | g ⇔ 8 | k and 4 | g ⇔ 6 | k (Lemma 6), the theorem can also be
written G³(k) = g · 3^[3 | g] / 2^[4 | g].

**Closed forms (Corollary 2)**, using Guyer–Mbirika's Table 1 for g:

| k | G³_F(k) | G³_L(k) |
|---|---|---|
| k ≡ 0 (mod 4) | F_{k/2} · 3^[8 \| k] / 2^[12 \| k] | 5·F_{k/2} · 3^[8 \| k] / 2^[12 \| k] |
| k ≡ 2 (mod 4) | L_{k/2} / 2^[k ≡ 6 (mod 12)] | L_{k/2} / 2^[k ≡ 6 (mod 12)] |
| k ≡ 3 (mod 6) | 2 | 2 |
| k ≡ ±1 (mod 6) | 1 | 1 |

These are checked against direct computation for k ≤ 400. They depend on Guyer–Mbirika's
Theorems 4.7, 4.8, 5.5 and 5.6, which we cite and have **not** re-proved or formalised.

**Further notation.**

- X_n = G_{n+k} (the shifted sequence).
- Z_n = X_n − G_n. Then Z_{n+2} = Z_{n+1} + Z_n, and g = gcd(Z_1, Z_2) = gcd(Z_0, Z_1),
  because Z_2 = Z_0 + Z_1.
- D_n = W(n+1) − W(n) = X_n³ − G_n³ = Z_n · Q(G_n, Z_n), where Q(y, z) = 3y² + 3yz + z².
- Ψ(x, y) = 3xy² − 3x³ − y³.
- c(x, y) = y² − xy − x².
- ε = (−1)^k.

## 1. Basic lemmas

**Lemma 1.**

- (a) For an integer m: m | Z_n for all n ≥ 0 ⇔ m | g.
- (b) m divides every W(n) ⇔ m | W(0) and m | D_n for all n.
- (c) The gcd of all sums G_n + ⋯ + G_{n+k-1} is g. This is Guyer–Mbirika's Theorem 3.1,
  re-proved here.

*Proof.*

- (a) Z obeys the Fibonacci recurrence, so Z_0, Z_1 generate every Z_n (induction); and
  gcd(Z_0, Z_1) = g.
- (b) W(n) = W(0) + D_0 + ⋯ + D_{n-1}.
- (c) The sum G_n + ⋯ + G_{n+k-1} equals G_{n+k+1} − G_{n+1} = Z_{n+1}, since
  G_0 + ⋯ + G_{m-1} = G_{m+1} − G_1. Now apply (a) to Z_1, Z_2. ∎

**Lemma 2 (exact sum of cubes).** For every sequence with G_{n+2} = G_{n+1} + G_n,

    2 · Σ_{i<k} G_i³ = Ψ(G_k, G_{k+1}) − Ψ(G_0, G_1).

*Proof.* Induction on k. The step requires
Ψ(y, x + y) − Ψ(x, y) = 2x³ for all x, y, which is a polynomial identity. ∎

**Lemma 3 (invariant).** c(G_{n+1}, G_{n+2}) = −c(G_n, G_{n+1}). Hence
c(X_0, X_1) = ε · c(y_0, y_1), with c(0, 1) = 1 and c(2, 1) = −5.

(For F this is Cassini's identity.) *Proof.* By the polynomial identity c(y, x + y) = −c(x, y). ∎

**Lemma 4 (expansions).** Write Y = (y_0, y_1) and Z = (Z_0, Z_1). Then

    2W(0) = Ψ(Y + Z) − Ψ(Y)
          = (3y_1² − 9y_0²)Z_0 + (6y_0y_1 − 3y_1²)Z_1 + R_2(Y; Z) + R_3(Z),

where

- R_2 = 3y_0Z_1² + 6y_1Z_0Z_1 − 9y_0Z_0² − 3y_1Z_1² is quadratic in Z, and
- R_3 = 3Z_0Z_1² − 3Z_0³ − Z_1³ is cubic in Z.

Also

    c(Y + Z) − c(Y) = (−y_1 − 2y_0) Z_0 + (2y_1 − y_0) Z_1 + c(Z_0, Z_1).

*Proof.* The first equality is Lemma 2, since X_0 = Y_0 + Z_0 and X_1 = Y_1 + Z_1. The rest is
polynomial algebra. ∎

**Consequence A.** If m | g, then m divides 2W(0) and every D_n. If moreover m is odd, then m
divides every window.

*Proof.* By Lemma 1(a), m | Z_n for all n, so m | D_n = Z_n·Q. Every term of Lemma 4 contains
a factor Z_0 or Z_1, so m | 2W(0). If m is odd, m | W(0), and Lemma 1(b) finishes. ∎

## 2. Local lemmas

**Lemma 5 (local behaviour of Q).** Let y, z be integers and e ≥ 1.

- (V2) If y is odd, then Q(y, z) is odd. Hence 2^e | zQ(y, z) ⇔ 2^e | z.
- (V3) If 3 ∤ y, then 3^e | zQ(y, z) ⇔ (3 | z and 3^{e−1} | z).
- (V5) If 5 ∤ y, then 5 ∤ Q(y, z). Hence 5^e | zQ(y, z) ⇔ 5^e | z.

*Proof.*

- (V2) Q ≡ y² + yz + z² (mod 2) is odd whenever y is odd.
- (V3) If 3 ∤ z, then zQ ≡ z³ ≢ 0 (mod 3). If z = 3t, then zQ = 9t(y² + 3yt + 3t²), and the
  bracket is ≡ y² ≢ 0 (mod 3). So 3^e | zQ ⇔ 3^e | 9t ⇔ 3^{e−1} | z.
- (V5) 4Q = 3(2y + z)² + z² (check: 12y² + 12yz + 3z² + z²). If 5 | Q, then
  3u² ≡ −z² (mod 5) with u = 2y + z. Multiplying by 2 gives u² ≡ 3z². Since 3 is not a square
  mod 5, this forces z ≡ 0, hence u ≡ 0, hence y ≡ 0 (mod 5).

The same is checked over all residues by `decide` in Lean. ∎

**Lemma 6 (residues).** In both seed cases:

- (i) 2 | Z_0 and 2 | Z_1 ⇔ 3 | k (that is, 2 | g ⇔ 3 | k);
- (ii) 3 | g ⇔ 8 | k;
- (iii) if k ≡ 3 (mod 6), then Z_0 ≡ 2 (mod 4) and Z_2 ≡ 0 (mod 4);
- consequently 2 | g whenever 6 | k, and 4 ∤ g whenever k is odd.

*Proof.* By Lemma 1(a), applied with k replaced by a period P and m a small modulus,
G_{n+P} ≡ G_n (mod m) as soon as m divides G_P − G_0 and G_{P+1} − G_1. This holds for:

| (m, P) | values for F | values for L |
|---|---|---|
| (2, 3) | F_3 = 2, F_4 − 1 = 2 | L_3 − 2 = 2, L_4 − 1 = 6 |
| (4, 6) | 8, 12 | 16, 28 |
| (3, 8) | 21, 33 | 45, 75 |

So Z_j(k) mod m depends only on k mod P, and (i)–(iii) are finite checks of the first P
values. For example, mod 3: F_r ≡ 0 only for r = 0, 4, and F_5 − 1 = 4 ≢ 0, so only r = 0
qualifies. For L, L_r − 2 ≡ 0 (mod 3) only for r = 0, 5, 7, with L_6 − 1 = 17 and L_8 − 1 = 46
nonzero mod 3. In Lean these finite checks are `decide`/`norm_num`. If k is odd and 4 | g,
then 2 | g, so k ≡ 3 (mod 6) by (i), and then (iii) gives 4 ∤ Z_0, a contradiction. ∎

## 3. The theorem, prime by prime

Let N = g · 3^[8|k] / 2^[6|k]. Then N · 2^[6|k] = g · 3^[8|k], so for a prime power q = p^e:

- for p ∤ 6: q | N ⇔ q | g;
- for p = 3: q | N ⇔ q | g·3^[8|k];
- for p = 2: q | N ⇔ q·2^[6|k] | g.

Since an integer d divides an integer M iff every prime power dividing d divides M, it is
enough to prove, for every prime p and every e ≥ 1 (e = 0 is trivial):

    (★)   q = p^e divides every W(n)   ⇔   q | N.

### 3.1 Primes p ≥ 5 for F, p ≥ 7 for L

(⇐) Here q | g, and q is odd, so Consequence A applies.

(⇒) Assume q divides every window. Then q | D_0, D_1, D_2, D_3. Write x = X_0, x' = X_1;
then X_2 = x + x' and X_3 = x + 2x', and likewise for G. Expanding,

    D_3 + D_0 − 6D_1 − 2D_2 = 6(x x'² − y_0 y_1²).

(This is a polynomial identity in x, x' with y_0, y_1, y_2 = y_0 + y_1, y_3 = y_0 + 2y_1
substituted.) Since gcd(q, 6) = 1, q | x x'² − y_0 y_1², and q | D_1 = x'³ − y_1³ = x'³ − 1.

- **F** (y_0 = 0). From q | x x'² and q | x'³ − 1 we get q | x = x'·(x x'²) − x(x'³ − 1).
  By Lemma 3, x'² − x x' − x² = ε, so q | x'² − ε. Using ε² = 1:

      x' − ε = ε·[ x'(ε − x'²) + (x'³ − 1) ],

  so q | x' − ε. Then q | x'² − 1 and q | x'² − ε, hence q | 1 − ε. If ε = −1 this gives
  q | 2, which is impossible. So ε = 1 and q | x' − 1. Hence q | Z_0 = x and q | Z_1 = x' − 1,
  so q | g = N's q-part.
- **L** (y_0 = 2, y_1 = 1). We have q | x x'² − 2, and
  x − 2x' = x'(x x'² − 2) − x(x'³ − 1), so q | t := x − 2x'. By Lemma 3,
  x'² − x x' − x² = −5ε. Substituting x = 2x' + t gives 5(x'² − ε) = −5x't − t², so
  q | 5(x'² − ε). Since p ≠ 5, q | x'² − ε, and as for F we get ε = 1 and q | x' − 1. Then
  q | x − 2 = t + 2(x' − 1). So q | Z_0, Z_1, i.e. q | g.

### 3.2 The prime 5 for L

(⇐) As in 3.1 (Consequence A).

(⇒) L_0 = 2 and L_1 = 1 are prime to 5. By (V5), 5^e | D_0 = Z_0 Q(2, Z_0) gives 5^e | Z_0,
and 5^e | D_1 gives 5^e | Z_1. So 5^e | g.

### 3.3 The prime 3

Choose two indices n_1, n_2 with 3 ∤ G_{n_i} and gcd(Z_{n_1}, Z_{n_2}) = g:

- for F, (n_1, n_2) = (1, 2), with G = 1, 1;
- for L, (n_1, n_2) = (0, 1), with G = 2, 1.

(⇒) If 3^e divides every window, then 3^e | D_{n_1} and 3^e | D_{n_2}. By (V3), 3 | Z_{n_i}
and 3^{e−1} | Z_{n_i}, so 3 | g and 3^{e−1} | g. By Lemma 6(ii), 8 | k, so N's 3-part
condition is 3^e | 3g, which holds.

(⇐) Assume 3^e | g·3^[8|k].

- If 8 ∤ k, then 3^e | g with e ≥ 1, so 3 | g, contradicting Lemma 6(ii).
- If 8 | k, then 3 | g (Lemma 6) and 3^{e−1} | g. Put f = max(1, e − 1); then 3^f | Z_n for
  all n.
  - Each D_n = Z_n Q(G_n, Z_n), and Q(G_n, Z_n) ≡ Z_n² ≡ 0 (mod 3), so 3^{f+1} | D_n.
  - In 2W(0) = Ψ(Y + Z) − Ψ(Y), write

        Ψ(Y + Z) − Ψ(Y) = 3[(y_0+Z_0)(y_1+Z_1)² − y_0y_1²] − 3[(y_0+Z_0)³ − y_0³] − Z_1 Q(y_1, Z_1).

    The first two brackets lie in the ideal (Z_0, Z_1) and carry a factor 3. The last term is
    divisible by 3^{f+1} as before. So 3^{f+1} | 2W(0), hence 3^e | W(0) (as f + 1 ≥ e).
  - By Lemma 1(b), 3^e divides every window.

### 3.4 The prime 2

Both seed cases have y_0 even and y_1 odd, and G_1, G_2 odd (F: 1, 1; L: 1, 3). Since
gcd(Z_1, Z_2) = g, (V2) gives:

    (2a)  2^e | D_1 and 2^e | D_2   ⇔   2^e | g.

**Lemma 7.** Let e ≥ 1 and 2^e | g. Then 2^e | W(0) ⇔ 2^{e+1} | Z_0 + Z_1 (= Z_2).

*Proof.* Write Z_i = 2^e z_i. In Lemma 4, R_2 and R_3 are divisible by 2^{2e}, and
2e ≥ e + 1. The linear coefficients 3y_1² − 9y_0² and 6y_0y_1 − 3y_1² are both odd. Hence
2W(0) ≡ 2^e(z_0 + z_1) (mod 2^{e+1}), and 2^{e+1} | 2W(0) ⇔ 2 | z_0 + z_1. ∎

**Lemma 8.** If k is even, e ≥ 1 and 2^e | g, then 2^{e+1} | Z_0.

*Proof.* For k even, Lemma 3 gives c(X_0, X_1) = c(Y), so by Lemma 4

    (−y_1 − 2y_0) Z_0 + (2y_1 − y_0) Z_1 + c(Z_0, Z_1) = 0.

Dividing by 2^e: (odd)·z_0 + (even)·z_1 = −2^e c(z_0, z_1), which is even. So z_0 is even. ∎

**Proof of (★) for p = 2.**

(⇒) Assume 2^e divides every window. By (2a), 2^e | g, and by Lemma 7, 2^{e+1} | Z_0 + Z_1.

- If k is even, Lemma 8 gives 2^{e+1} | Z_0, hence 2^{e+1} | Z_1, so 2^{e+1} | g. In
  particular 2 | g, so 3 | k (Lemma 6), so 6 | k and N's condition is 2^{e+1} | g, which
  holds.
- If k is odd, 6 ∤ k and N's condition is 2^e | g, which holds.

(⇐) Assume 2^e | N.

- If 6 | k, then 2^{e+1} | g. So 2^{e+1} | Z_0 + Z_1, and Lemma 7 gives 2^e | W(0). Also
  2^e | Z_n for all n, so 2^e | D_n. Lemma 1(b) finishes.
- If 6 ∤ k, then 2^e | g, so 2 | g, so 3 | k (Lemma 6), so k is odd and k ≡ 3 (mod 6). Then
  Lemma 6(iii) gives Z_0 ≡ 2 (mod 4), so 4 ∤ g and e = 1; and 4 | Z_2, so Lemma 7 (with e = 1)
  gives 2 | W(0). Also 2 | D_n for all n, and Lemma 1(b) finishes. ∎

This completes (★) for every prime, and so proves the Theorem.

## 4. Corollaries

**Corollary 1 (statement in the form of Question 6.1).** G³_F(k) = F(k)·3^[8|k]/2^[6|k] and
G³_L(k) = L(k)·3^[8|k]/2^[6|k] for all k ≥ 1.

**Corollary 2 (closed forms).** Combine the Theorem with Guyer–Mbirika's Table 1, using:

- 8 | k ⇒ 4 | k;
- for 4 | k: 6 | k ⇔ 12 | k;
- for k ≡ 2 (mod 4): 6 | k ⇔ k ≡ 6 (mod 12);
- for odd k: g ∈ {1, 2} and neither factor applies.

**Corollary 3 (the printed Fibonacci conjecture, with its two cases interchanged).** For every
even k ≥ 2,

    G³_F(k) = ½·gcd(F³_{k+1} − 1, F³_{k+2} − 1)   if 6 | k,
    G³_F(k) =    gcd(F³_{k+1} − 1, F³_{k+2} − 1)   if 6 ∤ k.

*Proof.* Let D_F = gcd(D_1, D_2), the gcd on the right (since F_1 = F_2 = 1). We compare
valuations with N, prime by prime.

- **p = 2.** By (V2), v_2(D_F) = v_2(g) = v_2(N) + [6 | k].
- **p = 3.** By (V3), v_3(D_F) = v_3(g) + [3 | g] = v_3(N).
- **p ≥ 5, lower bound.** Z_n | D_n, so v_p(D_F) ≥ v_p(g) = v_p(N).
- **p ≥ 5, upper bound.** Let q = p^e divide D_1 and D_2. Put u = F_{k+1} and w = F_{k+2}.
  Then u³ ≡ w³ ≡ 1 (mod q), and Lemma 3 at index k + 1 with k even gives u² + uw − w² = 1.
  - Suppose p ∤ w − u. Then ω = w/u (mod p) satisfies ω³ = 1 and ω ≠ 1, so
    1 + ω − ω² = −2ω² and the invariant reads −2ω²u² ≡ 1. Squaring and using ω³ = u³ = 1
    gives 4ωu ≡ 1; cubing gives 64 ≡ 1, so p | 63, i.e. p = 7. For p = 7 and k even,
    (F_{k+1}, F_{k+2}) mod 7 runs over (1,1), (2,3), (5,1), (6,0), (6,6), (5,4), (2,6),
    (1,0), since the Pisano period mod 7 is 16. None of these pairs has u³ ≡ w³ ≡ 1 with
    u ≢ w. So p | w − u.
  - Then w³ − u³ = (w − u)(w² + wu + u²) with second factor ≡ 3u² ≢ 0 (mod p), so
    q | w − u = F_k = Z_0. Then u² ≡ 1 and u³ ≡ 1, so q | u − 1 = Z_1, and q | g.

So D_F = N · 2^[6|k]. ∎ (Paper proof only; checked numerically for even k ≤ 1000 in `conj_check.py`. Not in Lean.)

**Remark (Lucas variants).** For L, the printed shape fails in the four variants we tested: the
cases as printed or interchanged, with −9 or with −27 = L_2³. For example,
gcd(L³_{k+1} − 1, L³_{k+2} − 27) with the cases interchanged gives:

- k = 6: 28, while 𝓛³(6) = 2;
- k = 22: 1393 = 7·199, while 𝓛³(22) = 199;
- k = 24: 28080, while 𝓛³(24) = 1080.

See `conj_check.py`. The Theorem gives the correct value. We have not analysed why extra primes
appear.

## 5. What is and is not proved

- **Proved on paper, for all k ≥ 1, both sequences:** the Theorem, by the argument above. Every
  case is covered: p ≥ 5 (F), p ≥ 7 (L), p = 5 (L), p = 3 and p = 2. No step is restricted to
  special k.
- **Corollary 2** relies on Guyer–Mbirika's closed forms for g, which are cited, not
  re-proved.
- **Corollary 3** is proved on paper only.
- **Not addressed:** powers n ≥ 4 (the second half of Question 6.1).

## 6. Map to the Lean file (`FibCubesGcd.lean`, all compiled)

| Paper | Lean |
|---|---|
| Lemma 1(a) | `dvd_Z_of_dvd`, `dvd_Zs_all`, `Zs_two` |
| Lemma 1(b) | `win_succ`, `dvd_all_win_iff` |
| Lemma 1(c) (Guyer–Mbirika, Corollaries 3.2 and 3.3) | `plain_window`, `plain_iff`, `fib_window_gcd`, `luc_window_gcd` |
| Lemma 2 | `two_mul_sum_cubes`, `two_mul_win_zero` |
| Lemma 3 | `inv_k` |
| Lemma 4 / Consequence A | `psi_split`, `two_win_split`, `dvd_two_win_of`, `windows_of_dvd_Z` |
| Lemma 5 | `V2`, `V3`, `V5`, `three_dvd_Q` |
| Lemma 6 | `mod_reduce`, `res_iff`, `F_L6i`, `F_L6ii`, `F_L6iii`, `L_L6i`, `L_L6ii`, `L_L6iii` |
| Lemma 7 | `two_adic_W0` |
| Lemma 8 | `two_adic_Z0` |
| §3.1 | `F_big`, `L_big` |
| §3.2 | `L_p5` |
| §3.3 | `F_h3`, `L_h3`, `windows_three` |
| §3.4 | `F_h2`, `L_h2` |
| Assembly of §3 | `pp_main` (generic in the seed), then `fib_pp`, `luc_pp` |
| From prime powers to all d | `nat_main` |
| Theorem | `fib_cubes_gcd`, `luc_cubes_gcd` |
| Exactness of the division | `fib_formula_exact`, `luc_formula_exact` |

Corollaries 2 and 3 are **not** formalised.

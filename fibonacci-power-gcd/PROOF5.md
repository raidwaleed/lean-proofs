# Fifth powers: the gcd of all sums of k consecutive G_n^5

Status: **proved, and machine-checked** in `FifthPowersGcd.lean` (Lean 4.33.1, Mathlib
`0df444a3…`; `#print axioms` lists only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`,
no `native_decide`). Lean theorem names are given in brackets.

## Statement

Let G be F (Fibonacci, G_0 = 0, G_1 = 1) or L (Lucas, G_0 = 2, G_1 = 1), and let
g = gcd(G_{k+1} − G_1, G_{k+2} − G_2) be Guyer–Mbirika's F(k), resp. L(k). Write [P] for 1 if P
holds and 0 otherwise. For every k ≥ 1, the gcd of all sums W(n) = Σ_{i=n}^{n+k−1} G_i^5 (n ≥ 0) is

- 𝓕⁵(k) = F(k) · 5^[20|k] / (2^[6|k] · 11^[10|k])   [`fib_fifth_gcd`]
- 𝓛⁵(k) = L(k) · 5^[4|k]  / (2^[6|k] · 11^[10|k])   [`luc_fifth_gcd`]

and the divisions are exact [`fib_fifth_exact`, `luc_fifth_exact`]. The Lean statements say: for
every k and d, d divides every W(n) iff d divides the right-hand side (k = 0 included, trivially).

Since 5 | F(k) ⟺ 20 | k and 5 | L(k) ⟺ 4 | k, both read 𝓖⁵(k) = g · 5^[5|g] / (2^[6|k] · 11^[11|g]).
Compared with the cube theorem (g · 3^[8|k] / 2^[6|k]): the loss at 2 is the same, the gain moves
from 3 to 5, and there is a new loss at 11.

Brute-force check of the exact Lean right-hand sides: k ≤ 300 (`p5_statement_check.out`); of every
lemma below: k ≤ 600 (`p5_lemmas.py`, `p5_lemmas.out`). Polynomial identities: `certs5.py`.

## Notation and tools

Z_n = G_{n+k} − G_n, so g | m ⟺ m divides Z_0 and Z_1 (Z_{n+2} = Z_n + Z_{n+1}), and
D_n = W(n+1) − W(n) = G_{n+k}^5 − G_n^5 = Z_n · Q(G_n, Z_n), where
Q(y, z) = 5y⁴ + 10y³z + 10y²z² + 5yz³ + z⁴.

1. **Telescoping** [`dvd_all_win_iff`]. m divides every W(n) ⟺ m | W(0) and m | D_n for all n.
2. **Sum identity** [`sum_fifth`]. With Ψ(x,y) = −15x⁵ + 30x⁴y + 20x³y² − 30x²y³ − 5xy⁴ + 7y⁵ one
   has Ψ(y, x+y) − Ψ(x, y) = 22x⁵, hence 22·W(0) = Ψ(G_k, G_{k+1}) − Ψ(G_0, G_1).
3. **Expansion** [`expand22`]. Put y = G_0, y' = G_1, z_0 = Z_0, z_1 = Z_1. Then
   22·W(0) = g_x z_0 + g_y z_1 + z_0² r_00 + z_0 z_1 r_01 + z_1² r_11
   with integer polynomials r_ij and the gradient (g_x, g_y) = ∇Ψ(y, y'):
   g_x = −75y⁴ + 120y³y' + 60y²y'² − 60yy'³ − 5y'⁴, g_y = 30y⁴ + 40y³y' − 90y²y'² − 20yy'³ + 35y'⁴.
   Every coefficient of g_x, g_y is divisible by 5. Values: Fibonacci (−5, 35), Lucas (−125, 435).
   Consequence: if m | Z_0 and m | Z_1 then m | 22·W(0).
4. **Invariant** [`inv_k`, `inv_lin`]. c(x,y) = y² − xy − x² satisfies c(G_k, G_{k+1}) =
   (−1)^k c(G_0, G_1). For even k this linearises to
   (−y' − 2y) z_0 + (2y' − y) z_1 = −(z_1² − z_0 z_1 − z_0²).
5. **Local facts** [`V2`, `V3`, `V5`, `five_dvd_Q`], checked over ZMod 2, 3, 5:
   - y odd ⇒ Q(y,z) odd; 3 ∤ y ⇒ 3 ∤ Q(y,z).
   - 5 ∤ y, e ≥ 1: 5^e | z·Q(y,z) ⇒ 5 | z and 5^{e−1} | z. (Q ≡ z⁴ mod 5 gives 5 | z; writing
     z = 5t, z·Q = 25t·R with R ≡ y⁴ ≢ 0 mod 5.)
   - 5 | z ⇒ 5 | Q(y,z).
6. **Residues** [`F_L2`, `F_L5`, `F_L11`, `F_L4` and Lucas analogues], by periodicity of G mod m:
   2 | g ⟺ 3 | k; 5 | g ⟺ 20 | k (F), 4 | k (L); 11 | g ⟺ 10 | k; and if k ≡ 3 mod 6 then
   Z_0 ≡ 2 mod 4 and 4 | Z_0 + Z_1.

## The prime-by-prime argument [`pp_main`]

Fix a prime p and e ≥ 1. "Windows(p^e)" means p^e divides every W(n).

**(a) p ∉ {2, 3, 5}: the coefficient argument** [`coef`, `F_big`, `L_big`]. Write x = G_k,
x' = G_{k+1}. Using G_{n+k} = F_{n−1}x + F_n x' and G_n = F_{n−1}y + F_n y', one checks
6D_0 − 185D_1 − 90D_2 + 90D_3 + 15D_4 − 2D_5 = 150 (x x'⁴ − y y'⁴),
so p^e | x x'⁴ − y y'⁴; also D_1 = x'⁵ − y'⁵. With the invariant this forces Z_0 ≡ Z_1 ≡ 0:
- Fibonacci (y, y') = (0, 1): x' is a unit and x x'⁴ ≡ 0, so x ≡ 0; then x'² ≡ (−1)^k, and
  x' − 1 = (x'⁵ − 1) − x'(x'² + 1)(x'² − 1) gives x' ≡ 1. For odd k this gives p^e | 2, impossible.
- Lucas (2, 1): x ≡ 2x' (from x x'⁴ ≡ 2, x'⁵ ≡ 1), the invariant gives 5(x'² − (−1)^k) ≡ 0, and
  p ≠ 5 gives the same conclusion, x' ≡ 1, x ≡ 2.

So Windows(p^e) ⇒ p^e | g. Conversely p^e | g ⇒ p^e | Z_n ⇒ p^e | D_n, and p^e | 22·W(0) by tool 3;
if p ≠ 11 then p^e | W(0). Hence for p ∉ {2, 3, 5, 11}: **Windows(p^e) ⟺ p^e | g.**

**(b) p = 3.** At two indices with 3 ∤ G_n (F: n = 1, 2; L: n = 0, 1), 3^e | D_n = Z_n Q(G_n, Z_n)
and 3 ∤ Q give 3^e | Z_n; so 3^e | g. The converse is as in (a). **Windows(3^e) ⟺ 3^e | g.**

**(c) p = 11, the loss** [`eleven_adic`]. Windows(11^e) ⇒ 11^e | g by (a), so 11 | g, 10 | k and
k is even. Now 11^e | W(0) ⟺ 11^{e+1} | 22·W(0) ⟺ 11^{e+1} | u := g_x Z_0 + g_y Z_1, since the
quadratic terms are divisible by 11^{2e}. Tool 4 gives 11^{e+1} | w := c_x Z_0 + c_y Z_1 with
(c_x, c_y) = (−y' − 2y, 2y' − y). The determinant Δ = g_x c_y − g_y c_x is 25 (F) and 2175 =
3·5²·29 (L), both prime to 11, and Δ·Z_0 = c_y u − g_y w, Δ·Z_1 = g_x w − c_x u. So
11^{e+1} | Z_0, Z_1, i.e. 11^{e+1} | g. Conversely 11^{e+1} | g gives Windows(11^e) by tools 1 and 3.
**Windows(11^e) ⟺ 11^{e+1} | g ⟺ 11^e · 11^[10|k] | g.**

**(d) p = 5, the gain** [`windows_five`]. At two indices with 5 ∤ G_n (F: n = 1, 2; L: n = 0, 1),
fact 5 gives 5 | g and 5^{e−1} | g. Conversely, if 5 | g and 5^{e−1} | g then 5^e | Z_n Q(G_n, Z_n)
for all n (since 5 | Z_n ⇒ 5 | Q), and in tool 3 every term of 22·W(0) is divisible by 5^e
(5 | g_x, g_y; the quadratic terms by 5·5^{e−1}). **Windows(5^e) ⟺ 5^e | g · 5^[5|g].**

**(e) p = 2, the loss** [`two_adic_W0`, `two_adic_Z0`]. Windows(2^e) ⇒ 2^e | g (y odd ⇒ Q odd, at
F: n = 1, 2; L: n = 1, 2). Given 2^e | Z_0, Z_1: since g_x, g_y are odd for both sequences,
tool 3 gives 2^e | W(0) ⟺ 2^{e+1} | Z_0 + Z_1 (Lemma 7). For even k, tool 4 with −y' − 2y odd and
2y' − y even gives 2^{e+1} | Z_0 (Lemma 8). The case analysis is then word for word that of the
cube theorem: **Windows(2^e) ⟺ 2^{e+[6|k]} | g.**

**Assembly** [`nat_main`]. Combining (a)–(e), Windows(p^e) ⟺ p^e · 2^[6|k] · 11^[10|k] divides
g · 5^[5|g], for every prime power; and 2^[6|k] · 11^[10|k] | g. A natural number d divides every
W(n) iff each prime power dividing d does, which gives the theorem.

## Where the special primes come from (for the general odd-p analysis)

- 2 and 11 are the loss primes: they divide L_3 = 4 and L_5 = 11, the odd-index Lucas numbers L_j
  with j ≤ 5. In (c) the loss needs a 2×2 determinant prime to q; in (e) it needs g_x, g_y odd.
- 5 is the gain prime because Q(y, z) ≡ z⁴ mod 5, i.e. p = 5 divides every inner binomial coefficient.
- 3 is neither, for p = 5: Q is a unit mod 3 when 3 ∤ y.

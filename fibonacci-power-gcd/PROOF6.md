# Sixth powers and squares: the gcd of all sums of k consecutive G_n^6 and G_n^2

Status: **proved, and machine-checked** in `SixthPowersGcd.lean` (1,188 lines, only
`import Mathlib`).
- Toolchain: Lean 4.33.1, Mathlib `0df444a3…`.
- `#print axioms` for all six main theorems lists only `propext`, `Classical.choice`,
  `Quot.sound`. No `sorry`, no `native_decide`, 0 warnings.
- The polynomial certificates used in the file come from `checks/certs6.py` (sympy).
- The exact Lean right-hand sides match brute force for k ≤ 300 (`checks/p6_statement_check.out`).

## Statements

Write F_k for the Fibonacci numbers and [P] for 1 if P holds, else 0. For every k:

| | even k | odd k |
|---|---|---|
| 𝒢²_F(k) [`fib_sq_gcd`] | F_k | gcd(2, F_k) |
| 𝒢²_L(k) [`luc_sq_gcd`] | 5F_k | gcd(2, F_k) |
| 𝒢⁶_F(k) [`fib_sixth_gcd`] | F_k / 2^[6∣k] | gcd(2, F_k) |
| 𝒢⁶_L(k) [`luc_sixth_gcd`] | 5F_k / 2^[6∣k] | gcd(2, F_k) |

Hence 𝒢⁶ = 𝒢² / 2^[6|k] for both sequences. [`fib_sixth_eq_sq` and `luc_sixth_eq_sq` restate the sixth-power theorems with the squares closed form on the right; with `fib_sq_gcd` and `luc_sq_gcd` this is the relation.] That is the
relation we had conjectured from computation before proving it.

**Credit.**
- Mbirika–Spilker (Fibonacci Quarterly 60 (2022) 255–269, arXiv:2204.12626) prove
  𝒢² = gcd(G_kG_{k+1} − G_0G_1, G_{k+1}² − G_1², G_{k+2}² − G_2²) and give closed forms for
  Fibonacci and Lucas numbers.
- The closed form in the table was fitted from our own data (windows from n ≥ 0) and proved here.
  It was not checked line by line against their printed corollaries, including their indexing
  convention.
- The sixth-power formula is new to our knowledge (see `LITERATURE.md`; no search there targeted sixth powers specifically, so this rests on the general queries).

## Notation and tools

k = j + 1, a = F_{k−1}, b = F_k, ε = (−1)^k.
- **Cassini:** a² + ab − b² = ε [`cassini`].
- **Shift:** G_{n+k} = aG_n + bG_{n+1} [`shift`].
- **Windows** ⟺ first window and all D_n = G_{n+k}^p − G_n^p [`dvd_all_win_iff`].
- Note that gcd(a, b) = 1 [`cop_ab`].

**First windows.**
- Sixth powers: Ψ(x,y) = −4x⁶ + 2x⁵y + 5x⁴y² − 5x²y⁴ + 2xy⁵ satisfies Ψ(y, x+y) − Ψ(x, y) = 4x⁶,
  so 4·W(0) = Ψ(G_k, G_{k+1}) − Ψ(G_0, G_1) [`sum6`].
- Squares: W(0) = G_kG_{k+1} − G_k² − (G_0G_1 − G_0²) [`sum2`].
- p ≡ 2 (mod 4) is what makes this possible: the eigenvalue (αβ)^{p/2} = −1 ≠ 1, so the method of
  the odd-power proof applies.

**Even k (ε = 1).** Then a² − 1 = b(b − a), so everything has the factor b:
- D⁶_n = b·E(a, b, G_n, G_{n+1}) [`D_even`], and 4W⁶(0) = b·H_F(a, b) with
  H_F = 2a⁵ + 5a⁴b − 5a²b³ + 2ab⁴ (exact) [`F_W`], and 4W⁶(0) = b·H_L for Lucas [`L_W`].
- Squares: D²_n = b((b − a)G_n² + 2aG_nG_{n+1} + bG_{n+1}²), W²_F(0) = ab and W²_L(0) = 5ab.

## Sixth powers, even k (prime power q^e, e ≥ 1) [`fib_even`, `luc_even`]

- **(⇐) for odd q ≠ 5 (and Fibonacci at 5):** q^e | b gives q^e | D_n = bE_n, and q^e | 4W(0) = bH
  gives q^e | W(0) [`back`].
- **q ∤ 30: the coefficient argument** [`F_coef`, `L_coef`].
  - From D_0, …, D_6, explicit integer combinations give 1·(a⁶ − 1) and 720·a⁵b (Fibonacci), and
    156250·(a⁶ − 1) and 11250000·a⁵b (Lucas). All these constants have prime factors in {2, 3, 5}.
  - So q^e | a⁶ − 1 and q^e | a⁵b, hence q^e | b = a·a⁵b − b(a⁶ − 1).
- **q = 3.**
  - First 3 | b. For F this is D_0 = b⁶. For L, a `decide` check over ZMod 3 shows that D_0, D_1,
    D_2 ≡ 0 with Cassini force b ≡ 0.
  - Then H(a, 0) ≢ 0 (mod 3) when a² ≡ 1 [`z3F`, `z3L`]. So 3^e | 4W(0) = bH gives 3^e | b.
  - (The D_n give nothing more at 3: E_n ≡ 0 (mod 3) whenever 3 | b.)
- **q = 5, Fibonacci.** D_0 = b⁶ gives 5 | b. Then E(a, 0, 1, 1) ≢ 0 (mod 5) [`z5F`], so
  5^e | D_1 = bE_1 gives 5^e | b.
- **q = 5, Lucas (the factor 5): Windows(5^e) ⟺ 5^{e−1} | b.**
  - (⇒) For every Cassini pair mod 25, E(a, b, 2, 1) or E(a, b, 1, 3) is ≢ 0 (mod 25) [`z25L`].
    So D_0 = bE_0 or D_1 = bE_1 gives 5^{e−1} | b [`five_cancel`].
  - (⇐) L_{n+1} ≡ 3L_n (mod 5) [`L_mod5`], and E(a, b, y, 3y) ≡ 0 (mod 5) [`z5LE`], so
    5·5^{e−1} | D_n. Also 5 | H_L [`z5LH`], so 5^e | W(0).
- **q = 2: the loss.**
  - Windows(2) forces 2 | b, from D_0 (for L via (2a+b)⁶ − 64 ≡ b⁶ mod 2), hence 3 | k, hence
    6 | k and 8 | b.
  - Then H ≡ 2 (mod 4) whenever 4 | b [`z4F`, `z4L`], so 4W(0) = bH = 2b(1 + 2t). This gives
    2^e | W(0) ⟺ 2^{e+1} | b, while D_n = bE_n needs only 2^e | b [`two_even`].
  - So Windows(2^e) ⟺ 2^{e+1} | b. That is the factor 2^[6|k].
  - If 6 ∤ k then b is odd and both sides fail.

## Sixth powers, odd k (ε = −1) [`fib_odd`, `luc_odd`]

The target is gcd(2, F_k): no odd prime, and 2 to the first power exactly when 2 | b.

- **Odd q, Fibonacci.** D_0 = b⁶ gives q | b. The identity
  2 = −((a+b)⁶ − 1) + b·X + (a² + ab − b² + 1)(a⁴ − a² + 1), with the last factor 0 by Cassini,
  then gives q | 2. A contradiction.
- **Odd q, Lucas.**
  - q ∤ 30: the coefficient argument gives q | b and q | a⁶ − 1, and Cassini gives
    a⁶ + 1 = b(b − a)(a⁴ − a² + 1). So q | 2.
  - q = 3, 5: no Cassini pair with ε = −1 makes D_0, D_1, D_2 all vanish [`z3Lodd`, `z5Lodd`].
- **q = 2.**
  - D_0 gives 2 | b, so 3 | k and k ≡ 3 (mod 6). Then F_{k−1} ≡ 1, 5, 9, 13 and F_k ≡ 2 (mod 16)
    (period 24) [`ab16`].
  - This gives 4W(0) ≡ 8 (mod 16) [`F_odd16`, `L_odd16`, via `z16F`, `z16L`]. So W(0) ≡ 2 (mod 4)
    and e = 1.
  - Conversely a is odd, so G_{n+k} ≡ G_n (mod 2) and every D_n is even [`odd_D_even`].

## Squares [`fib_sq_even`, `luc_sq_even`, `fib_sq_odd`, `luc_sq_odd`]

- **Even k.** W_F(0) = ab and W_L(0) = 5ab, with gcd(a, b) = 1.
  - Fibonacci: D_0 = b² gives q | b, so q ∤ a, so q^e | ab gives q^e | b.
  - Lucas, q ≠ 5: the same, from D_0 = 5b².
  - Lucas, q = 5: the window conditions are 5^{e−1} | b², b(a + 2b) and ab. If 5 | b then 5 ∤ a and
    5^{e−1} | b. If 5 ∤ b then e = 1 and 5^0 | b trivially. Conversely, the D_n are
    5·b·(…) because L_{n+1} ≡ 3L_n (mod 5).
- **Odd k.**
  - Fibonacci: 2 = −((a+b)² − 1) + b(a + 2b), using Cassini.
  - Lucas: D_0 = 5b² − 8, D_1 = 5ab + 10b² − 2 and W(0) = 5ab + 4 combine to 10, which excludes
    every odd q (and 5 ∤ 8).
  - At 2: W_F(0) = ab and W_L(0) = 5ab + 4 are ≡ 2 (mod 4) when a is odd and b ≡ 2 (mod 4) [`ab4`].

## Assembly

`pp_to_all` passes from prime powers to every divisor d. For odd k, `gcd2_iff`:
p^e | gcd(2, m) ⟺ p = 2 ∧ e = 1 ∧ 2 | m. For even k, `two_j_fib` gives 2^[6|k] | F_k, so the
division is exact.

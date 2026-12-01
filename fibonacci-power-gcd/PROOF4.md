# Fourth powers: the gcd of all sums of k consecutive F_i⁴ or L_i⁴

Status: proved on paper (below) and in Lean (`FourthPowersGcd.lean`, about 1000 lines, no `sorry`).

Numerical checks:

- `p4_check.py`: the theorem, for k ≤ 1000 (brute force over 300 windows for k ≤ 60);
- `p4_lemmas.py`: Cassini, both first-window formulas, b | D_n, L5a, A2, Claim C and W_L(0) ≡ k (mod 5), for k ≤ 600 (output in `p4_lemmas.out`);
- `certs.py` generates the polynomial certificates that Lean's `ring` re-checks.

## Statement

For k ≥ 1 let G⁴_X(k) = gcd over n ≥ 0 of X_n⁴ + ⋯ + X_{n+k−1}⁴. Then

    G⁴_L(k) = gcd(6k, F_k),
    G⁴_F(k) = gcd(6k, F_k) / gcd(5, k).

The division is exact, because 5 | k implies 5 = F_5 | F_k.

**First values, k = 1 … 24** (`table.py`):

| k | 1–12 | 13–24 |
|---|---|---|
| Fibonacci | 1, 1, 2, 3, 1, 4, 1, 3, 2, 1, 1, 72 | 1, 1, 2, 3, 1, 4, 1, 3, 2, 1, 1, 144 |
| Lucas | 1, 1, 2, 3, 5, 4, 1, 3, 2, 5, 1, 72 | 1, 1, 10, 3, 1, 4, 1, 15, 2, 1, 1, 144 |

**In words.** Unlike p = 1, 2, 3, these gcds stay tied to the length k: no prime outside 6k can
divide them. The reason is a constant term in the fourth powers:

    25F_n⁴ = L_{4n} − 4(−1)ⁿL_{2n} + 6,    L_n⁴ = L_{4n} + 4(−1)ⁿL_{2n} + 6,

so every window contains 6k (over 25 for F).

**Indexing.** Windows start at n ≥ 0 here. Starting at n ≥ 1, as in Mbirika–Spilker, gives the
same gcd, because the window sums satisfy a recurrence of order 5 with constant term ±1. This
remark is paper-only, not in Lean.

**Credit.** Closed forms for Σ F_i⁴ and Σ L_i⁴ are classical (e.g. Adegoke, arXiv:1706.00407,
after Melham). Identity 2 below is re-derived in a form convenient for the proof. What is new
here is the gcd formula.

## Notation

Write k = j + 1, a = F_{k−1} = F_j, b = F_k and ε = (−1)^k.

- **Cassini:** a² + ab − b² = ε, and ε² = 1.
- **Shift:** for any sequence G with G_{n+2} = G_{n+1} + G_n,
  G_{n+k} = a·G_n + b·G_{n+1}.

## Identities

1. **(Factorisation)** D_n := G_{n+k}⁴ − G_n⁴ = b·E_n, where

       E_n = (b − a)(a² + ε)G_n⁴ + 4a³G_n³G_{n+1} + 6a²bG_n²G_{n+1}²
             + 4ab²G_nG_{n+1}³ + b³G_{n+1}⁴.

   This uses a⁴ − 1 = (a² − ε)(a² + ε) = b(b − a)(a² + ε).
2. **(First window)**

       Σ_{i<k} L_i⁴ = 6k + b·B_L,    25·Σ_{i<k} F_i⁴ = 6k + b·B_F,

   with B_{L/F} = (2a + b)((2b − a)² + 2ε) ∓ 4ε(2b − a). The proof is by induction on k; the
   step is a polynomial identity modulo the two relations.
   - Equivalent closed form: 25·W_F(n) = 6k + F_k[L_kL_{4n+2k−2} + 4(−1)^{n+k}L_{2n+k−1}], and
     the same for W_L with the opposite sign and no factor 25. Checked numerically; not used
     in Lean.
3. **(Windows)** q divides every window ⇔ q | W(0) and q | D_n for all n. (Telescoping.)

**Consequence.** If q | b and q | 6k, then q divides every Lucas window, and every Fibonacci
window when 5 ∤ q.

## The direction "every window ⇒ q | N", prime by prime (q = p^e, e ≥ 1)

**p ≥ 5 for F, p ≥ 7 for L (coefficient argument).**

- D_0, …, D_4 are integer combinations of the five "coefficients" a⁴ − 1, a³b, a²b², ab³, b⁴.
- The 5×5 matrix has determinant 2⁷·3² = 1152 (Fibonacci) or 2⁷·3²·5¹⁰ (Lucas). Its adjugate
  gives explicit combinations Σλ_nD_n = det·(a⁴ − 1) and Σμ_nD_n = det·a³b.
- So q | a⁴ − 1 and q | a³b, hence q | b = a·a³b − b(a⁴ − 1).
- Then q | 6k, from identity 2 (for F, using 5 ∤ q).

**p = 3 (sign argument).**

- If 3 ∤ Y, then X² + Y² is prime to 3. So 3^e | X⁴ − Y⁴ forces 3^e | X − Y or 3^e | X + Y,
  since 3 cannot divide both.
- Apply this at three consecutive indices where G is prime to 3 (F: n = 1, 2, 3; L: n = 3, 4, 5),
  using X_{n+2} = X_n + X_{n+1}.
- Mixed signs would give 3^e | 2, 8 or 14. So the signs agree. Then:
  - F: b = X_2 − X_1 ≡ 0;
  - L: 5b = 7(X_3 ∓ 4) − 4(X_4 ∓ 7) ≡ 0.

**p = 2.**

- If 3 ∤ k, then b is odd, so D_0 is odd (F: b⁴; L: (2a + b)⁴ − 16). Nothing to prove.
- If 3 | k, then b is even, and B is even (B ≡ b·a² mod 2). Write W′ = 6k + bB, where W′ is
  W(0) for L and 25·W(0) for F.
  - **k odd:** if 4 | W′, then 4 | bB, so 4 | 6k, a contradiction. So e = 1, and 2 | b.
  - **k even:** let v = v₂(k) ≥ 1. Lemma A2 gives 2^(v+2) | b. If e ≥ v + 2, then
    2^(v+2) | W′ − bB = 6k, so 2^(v+1) | k, a contradiction. So 2^e | 2^(v+2) | b.

**p = 5, Lucas.**

- L_i ≢ 0 (mod 5) by periodicity, so L_i⁴ ≡ 1 and W(0) ≡ k (mod 5). Hence 5 | k.
- Let v = v₅(k) ≥ 1. By L5a, 5^v | b. Since 5 | b and Cassini gives a² ≡ ε,
  B_L = 10εa + b·M + 2a·(Cassini), so 5 | B_L.
- If e ≥ v + 1, then 5^(v+1) | W(0) − bB_L = 6k, a contradiction. So 5^e | 5^v | b and 5^e | k.

**p = 5, Fibonacci.** Here the target is 5^(e+1) | 6k and 5^(e+1) | b.

- The coefficient argument gives 5^e | b.
- Then 5^(e+2) | 25W(0) = 6k + bB_F gives 5^e | k.
- **Claim C** at level e gives 5^(e+2) | R(k) := 25W(0) − 20k. Hence 5^(e+2) | 20k, so
  5^(e+1) | k. L5a then gives 5^(e+1) | b.

**Reverse direction, Fibonacci at 5.** If 5^(e+1) | k, Claim C at level e+1 gives
5^(e+3) | 25W(0) − 20k. Since 5^(e+2) | 20k, we get 5^(e+2) | 25W(0), so 5^e | W(0).
And 5^e | b gives 5^e | D_n.

## Auxiliary lemmas

**(A2)** If 3 | k and 2^(j+1) | k, then 2^(j+3) | F_k.

- j = 0: F_6 = 8 divides F_k.
- Step: F_{2m} = F_m·L_m, and L_m = 2F_{m+1} − F_m is even when F_m is.

**(L5a)** If 5^j | k, then 5^j | F_k.

- F_{5m} = F_m·P₅(F_{m−1}, F_m), where P₅ = 5(5a²b² + 5ab³ + 1) modulo the relations. So
  5 | F_{5m}/F_m.
- The polynomial F_{5m} = b₅(a, b) comes from iterating the shift five times.

**(Claim C)** For j ≥ 1: 5^j | k ⇒ 5^(j+2) | R(k) = 25·Σ_{i<k} F_i⁴ − 20k.

Equivalently, Σ_{i<k} F_i⁴ ≡ 4k/5 (mod 5^(v₅(k))).

- **j = 1:** F_{n+5} = 3F_n + 5F_{n+1} ≡ 3F_n and 3⁴ ≡ 1 (mod 5). So every window of length 5
  is ≡ Σ_{i<5} F_i⁴ = 99 ≡ 4, and Σ_{i<5m} F_i⁴ ≡ 4m (mod 5).
- **j = 2:** F_{n+25} = 46368F_n + 75025F_{n+1} ≡ 18F_n and 18⁴ ≡ 1 (mod 25). So
  Σ_{i<25m} F_i⁴ ≡ 20m (mod 25), since Σ_{i<25} F_i⁴ ≡ 20.
- **j ≥ 2 → j + 1:** write k = 5m with 5^j | m. Then

      R(5m) − 5R(m) = F_m³ · Z(F_{m−1}, F_m)

  modulo the relations (Z is an explicit polynomial). Since v₅(F_m) ≥ j (L5a), the right side
  is divisible by 5^(3j) and 3j ≥ j + 3. The term 5R(m) is divisible by 5^(j+3) by induction.

## Assembly

For prime powers:

- **Lucas:** every window ⇔ q | 6k and q | F_k.
- **Fibonacci, p ≠ 5:** the same.
- **Fibonacci, p = 5:** every window ⇔ 5^(e+1) | 6k and 5^(e+1) | F_k.

Both sides are then compared with q | gcd(6k, F_k) (Lucas), and with
q·gcd(5, k) | gcd(6k, F_k) (Fibonacci). A prime-power decomposition
(`Nat.dvd_iff_prime_pow_dvd_dvd`) gives every d.

## Map to Lean

| Paper | Lean (`FourthPowersGcd.lean`) |
|---|---|
| Identity 1 | `D_eq` |
| Identity 2 | `fib_first`, `luc_first` |
| Identity 3 | `dvd_all_win_iff` |
| Coefficient argument | `F_coef`, `L_coef` |
| p = 3 | `pm3`, `fib_three`, and the p = 3 branch of `luc_pp` |
| p = 2 | `two_case` |
| A2 | `two_adic` |
| L5a | `five_dvd_F`, with `F5m` |
| Claim C | `C_base1`, `C_base2`, `R_step`, `C_all` |
| Prime powers | `luc_pp`, `fib_pp`, `fib_pp5` |
| Main theorems | `luc_fourth_gcd`, `fib_fourth_gcd` |

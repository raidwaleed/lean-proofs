<!-- Markdown version of paper.tex. -->

# The GCD of sums of k consecutive Fibonacci and Lucas cubes

**Raidh Shaaz Waleed** — December 2026

**Abstract.** For k ≥ 1 let 𝓕³(k) be the greatest common divisor of all sums
F_n³ + F_{n+1}³ + ⋯ + F_{n+k−1}³ (n ≥ 0) of k consecutive Fibonacci cubes, and let 𝓛³(k) be
the same for Lucas numbers. Mbirika and Spilker asked (Question 6.1 of their 2022 paper on
squares) for these values and conjectured formulas for even k. A recent preprint of He shows
that the formulas as printed fail. We prove that, for every k ≥ 1,

  𝓕³(k) = 𝓕(k) · 3^[8 | k] / 2^[6 | k]  and  𝓛³(k) = 𝓛(k) · 3^[8 | k] / 2^[6 | k],

where 𝓕(k) and 𝓛(k) are the gcds of sums of k consecutive Fibonacci and Lucas numbers
determined by Guyer and Mbirika.

- For even k, the Fibonacci formula is the printed conjecture with its two cases interchanged.
- For Lucas numbers, the analogous repairs we tested fail.
- Both statements are formalised and checked in Lean 4 with Mathlib.

## 1. Introduction

Let F_0 = 0, F_1 = 1, L_0 = 2, L_1 = 1, and X_{n+2} = X_{n+1} + X_n for X ∈ {F, L}. For k ≥ 1
let 𝓧^m(k) be the gcd of the sums X_n^m + ⋯ + X_{n+k−1}^m over n ≥ 0, and write 𝓧(k) = 𝓧¹(k).

**Indexing.** The cited papers start windows at n ≥ 1; this gives the same gcd. The window sums
satisfy linear recurrences with constant term ±1: of order 2 for m = 1, and of order 4 for
m = 3 [He, Thm 1]. So any run of consecutive windows generates the same ideal.

**Guyer and Mbirika [GM]** proved (Corollaries 3.2 and 3.3) that

- 𝓕(k) = gcd(F_{k+1} − 1, F_{k+2} − 1), and
- 𝓛(k) = gcd(L_{k+1} − 1, L_{k+2} − 3).

Their Table 1 gives closed forms:

| k | 𝓕(k) | 𝓛(k) |
|---|---|---|
| 4 \| k | F_{k/2} | 5F_{k/2} |
| k ≡ 2 (mod 4) | L_{k/2} | L_{k/2} |
| k ≡ 3 (mod 6) | 2 | 2 |
| k ≡ ±1 (mod 6) | 1 | 1 |

**Mbirika and Spilker [MS]** treated squares. Their Question 6.1 says that the guess
𝓖ⁿ(k) = gcd(Gⁿ_{k+1} − Gⁿ_1, Gⁿ_{k+2} − Gⁿ_2) "does not appear to be true even in the case of
n = 3". It then proposes, for even k:

- 𝓕³(k) = gcd(F³_{k+1} − 1, F³_{k+2} − 1) if 6 | k, and half of it if 6 ∤ k;
- 𝓛³(k) = gcd(L³_{k+1} − 1, L³_{k+2} − 9) if 6 | k, and half of it if 6 ∤ k.

It also asks whether these can be proved and extended to n ≥ 4.

**He [He]** (preprint, 30 November 2026) proved two things:

- the cube windows satisfy an order-4 recurrence with characteristic polynomial
  (x² − 4x − 1)(x² + x − 1), so four windows determine the gcd;
- both printed formulas fail in both branches. For example, 𝓕³(6) = 2 ≠ 4 and
  𝓛³(12) = 20 ≠ 2.

He gives no corrected formula. To our knowledge none has been published. A separate
formalisation of Question 6.2 of [MS] records Question 6.1 as unresolved [OI]. Mbirika,
Schrader and Spilker [MSS] study the analogous gcds for Pell-type sequences; for m ≥ 2 they give
only partial results.

**Theorem 1.** For every k ≥ 1,

  𝓕³(k) = 𝓕(k)·3^[8|k]/2^[6|k]  and  𝓛³(k) = 𝓛(k)·3^[8|k]/2^[6|k],

and the quotients are integers. Equivalently, with g = 𝓕(k) or 𝓛(k), the cube gcd is
g·3^[3|g]/2^[4|g].

**Corollary 2 (closed forms).**

| k | 𝓕³(k) | 𝓛³(k) |
|---|---|---|
| 4 \| k | F_{k/2}·3^[8\|k]/2^[12\|k] | 5F_{k/2}·3^[8\|k]/2^[12\|k] |
| k ≡ 2 (mod 4) | L_{k/2}/2^[k ≡ 6 (mod 12)] | L_{k/2}/2^[k ≡ 6 (mod 12)] |
| odd k | 2 if 3 \| k, else 1 | 2 if 3 \| k, else 1 |

**Corollary 3 (the Fibonacci conjecture, corrected).** For every even k ≥ 2,

  𝓕³(k) = gcd(F³_{k+1} − 1, F³_{k+2} − 1) / 2^[6|k].

This is the printed formula with the conditions "6 | k" and "6 ∤ k" interchanged.

For Lucas numbers the analogous repairs we tested fail: the cases as printed or interchanged,
with 9 or with 27 = L_2³. For example, with 27 and the cases interchanged, at k = 22 we get
gcd(L³_23 − 1, L³_24 − 27) = 1393 = 7·199, while 𝓛³(22) = 199.

Theorem 1 is formalised in Lean (Section 6). Corollaries 2 and 3 are proved on paper only.
Fourth powers are treated separately in `PROOF4.md` and `FourthPowersGcd.lean`; powers n ≥ 5 are not addressed.

## 2. Notation and lemmas

Let G be F or L, and (y_0, y_1) = (G_0, G_1). Put:

- W(n) = Σ_{i=n}^{n+k−1} G_i³;
- X_n = G_{n+k}, Z_n = X_n − G_n, and D_n = W(n+1) − W(n) = X_n³ − G_n³;
- Q(y, z) = 3y² + 3yz + z²;
- Ψ(x, y) = 3xy² − 3x³ − y³;
- c(x, y) = y² − xy − x²;
- ε = (−1)^k.

Then Z satisfies the Fibonacci recurrence, D_n = Z_n·Q(G_n, Z_n), and
g := gcd(Z_1, Z_2) = gcd(Z_0, Z_1) is 𝓕(k) or 𝓛(k).

- **Lemma 1.**
  - (a) m | Z_n for all n ⇔ m | g.
  - (b) m divides every W(n) ⇔ m | W(0) and m | D_n for all n.
  - (c) G_n + ⋯ + G_{n+k−1} = Z_{n+1}, so 𝓖(k) = g. This re-proves [GM, Thm 3.1] for F and L.
- **Lemma 2.** 2·Σ_{i<k} G_i³ = Ψ(G_k, G_{k+1}) − Ψ(G_0, G_1). The induction step is the
  identity Ψ(y, x + y) − Ψ(x, y) = 2x³.
- **Lemma 3.** c(G_{n+1}, G_{n+2}) = −c(G_n, G_{n+1}). Hence c(X_0, X_1) = ε·c(y_0, y_1),
  with c(0, 1) = 1 and c(2, 1) = −5.
- **Identity (★★).** 2W(0) = 3[Z_0(X_1² − (X_0² + X_0y_0 + y_0²)) + Z_1y_0(X_1 + y_1)]
  − Z_1Q(y_1, Z_1). Equivalently, 2W(0) = (3y_1² − 9y_0²)Z_0 + (6y_0y_1 − 3y_1²)Z_1 + R, where
  R has degree at least 2 in Z.
- **Consequence A.** If m | g, then m | 2W(0) and m | D_n for all n. If moreover m is odd, then
  m divides every window.
- **Lemma 5.** Let e ≥ 1.
  - (V2) If y is odd, Q(y, z) is odd.
  - (V3) If 3 ∤ y, then 3^e | zQ(y, z) ⇔ 3 | z and 3^{e−1} | z.
  - (V5) If 5 ∤ y, then 5 ∤ Q(y, z), since 4Q = 3(2y + z)² + z² and 3 is not a square mod 5.
- **Lemma 6.** In both cases:
  - (i) 2 | g ⇔ 3 | k;
  - (ii) 3 | g ⇔ 8 | k;
  - (iii) if k ≡ 3 (mod 6), then Z_0 ≡ 2 and Z_2 ≡ 0 (mod 4).

  These come from periodicity mod 2, 4 and 3 with periods 3, 6 and 8.

## 3. Proof of Theorem 1

Let N = g·3^[8|k]/2^[6|k]. It suffices to show, for each prime power q = p^e with e ≥ 1, that
q divides every window ⇔ q·2^[6|k] | g·3^[8|k].

**p ≥ 5 (F), p ≥ 7 (L).** "⇐" is Consequence A. For "⇒", put x = X_0 and x' = X_1. Then
D_3 + D_0 − 6D_1 − 2D_2 = 6(xx'² − y_0y_1²), so q | xx'² − y_0y_1², and q | x'³ − 1.

- **F:** q | x. Lemma 3 gives x'² ≡ ε, hence x' ≡ ε, hence ε = 1 and x' ≡ 1 (as q ∤ 2). So
  q | Z_0, Z_1.
- **L:** q | t := x − 2x'. Lemma 3 gives 5(x'² − ε) = −5x't − t² ≡ 0, so x'² ≡ ε, and as for F,
  x' ≡ 1. Then Z_0 = t + 2(x' − 1) ≡ 0.

**p = 5 (L).** By (V5) at n = 0, 1.

**p = 3.** Use (V3) at indices (1, 2) for F and (0, 1) for L.

- (⇒) We get 3 | g and 3^{e−1} | g, hence 8 | k by Lemma 6.
- (⇐) Let 8 | k and f = max(1, e − 1). Then 3^{f+1} | D_n, and 3^{f+1} | 2W(0) by (★★).

**p = 2.** By (V2) at n = 1, 2: 2^e | D_1, D_2 ⇔ 2^e | g.

- **Lemma 7.** If 2^e | g with e ≥ 1, then 2^e | W(0) ⇔ 2^{e+1} | Z_0 + Z_1. (The linear
  coefficients in (★★) are odd.)
- **Lemma 8.** If k is even and 2^e | g with e ≥ 1, then 2^{e+1} | Z_0. (Use Lemma 3 with
  ε = 1.)

These, together with Lemma 6, finish the case split: k even or odd, and 6 | k or not. ∎

## 4. Corollaries

**Corollary 2** follows from Theorem 1 and [GM, Table 1].

**Corollary 3.** Compare valuations of D_F = gcd(D_1, D_2) with those of N.

- **p = 2:** (V2) gives v_2(D_F) = v_2(g).
- **p = 3:** (V3) gives v_3(D_F) = v_3(g) + [3 | g].
- **p ≥ 5:** put u = F_{k+1} and w = F_{k+2}, so u³ ≡ w³ ≡ 1 and u² + uw − w² = 1.
  - If p ∤ w − u, then ω = w/u gives 4ωu ≡ 1, so 64 ≡ 1 and p = 7.
  - For p = 7 and even k, the residue table of (F_{k+1}, F_{k+2}) rules this out.
  - So p^e | w − u = F_k, and then u ≡ 1. ∎

## 5. Values

| k | 𝓕 | 𝓕³ | 𝓛 | 𝓛³ | | k | 𝓕 | 𝓕³ | 𝓛 | 𝓛³ |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 1 | 1 | 1 | 1 | | 16 | 21 | 63 | 105 | 315 |
| 2 | 1 | 1 | 1 | 1 | | 17 | 1 | 1 | 1 | 1 |
| 3 | 2 | 2 | 2 | 2 | | 18 | 76 | 38 | 76 | 38 |
| 4 | 1 | 1 | 5 | 5 | | 19 | 1 | 1 | 1 | 1 |
| 5 | 1 | 1 | 1 | 1 | | 20 | 55 | 55 | 275 | 275 |
| 6 | 4 | 2 | 4 | 2 | | 21 | 2 | 2 | 2 | 2 |
| 7 | 1 | 1 | 1 | 1 | | 22 | 199 | 199 | 199 | 199 |
| 8 | 3 | 9 | 15 | 45 | | 23 | 1 | 1 | 1 | 1 |
| 9 | 2 | 2 | 2 | 2 | | 24 | 144 | 216 | 720 | 1080 |
| 10 | 11 | 11 | 11 | 11 | | 25 | 1 | 1 | 1 | 1 |
| 11 | 1 | 1 | 1 | 1 | | 26 | 521 | 521 | 521 | 521 |
| 12 | 8 | 4 | 40 | 20 | | 27 | 2 | 2 | 2 | 2 |
| 13 | 1 | 1 | 1 | 1 | | 28 | 377 | 377 | 1885 | 1885 |
| 14 | 29 | 29 | 29 | 29 | | 29 | 1 | 1 | 1 | 1 |
| 15 | 2 | 2 | 2 | 2 | | 30 | 1364 | 682 | 1364 | 682 |

- The columns 𝓕 and 𝓛 are OEIS A210209 and A229339 [OEIS]. The cube sequences are not in the OEIS
  (1 Dec 2026).
- Numerical checks:
  - Theorem 1: k ≤ 1500, both sequences.
  - Corollary 3 and the printed formulas: even k ≤ 1000, exact arithmetic (`conj_check.py`).
  - All lemmas: k ≤ 400.

## 6. Formalisation

`FibCubesGcd.lean` (about 900 lines, only `import Mathlib` [Mathlib]) proves the following,
with windows starting at n ≥ 0:

```lean
theorem fib_cubes_gcd (k d : ℕ) :
  (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 3) ↔
    d ∣ baseF k * 3 ^ (if 8 ∣ k then 1 else 0) / 2 ^ (if 6 ∣ k then 1 else 0)
```

- **Fibonacci base gcd:** `baseF k = Nat.gcd (fib (k+1) - 1) (fib (k+2) - 1)`.
- **Lucas version:** `luc_cubes_gcd`, with Lucas numbers defined locally; `luc_succ_eq` proves
  L_{n+1} = F_n + F_{n+2}. The base gcd is `baseL k = Nat.gcd (luc (k+1) - 1) (luc (k+2) - 3)`.
- **Exactness of the division:** `fib_formula_exact`, `luc_formula_exact`.
- **Guyer–Mbirika's base theorems, re-proved:** `fib_window_gcd`, `luc_window_gcd`.
- **Checking:** Lean 4.33.1, Mathlib commit 0df444a3. No `sorry`, no `native_decide`.
  `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
- **Not formalised:** Corollaries 2 and 3.

## 7. Remarks

- For fourth powers see `PROOF4.md` and `FourthPowersGcd.lean` in this folder. Powers n ≥ 5, the rest of the second half of Question 6.1, are not addressed.
- The ingredients are:
  - the factorisation D_n = Z_n·Q(G_n, Z_n);
  - the exact sum identity of Lemma 2;
  - the alternating invariant c.

**Acknowledgements.** This work was done with substantial assistance from an AI system (Claude,
by Anthropic): literature search, proof, numerical checks and Lean formalisation. The main
theorem is machine-checked in Lean. We thank Z. He for the preprint [He], whose four-window
reduction and counterexamples prompted this note.

## References

- [GM] D. Guyer, A. Mbirika, *GCD of sums of k consecutive Fibonacci, Lucas, and generalized
  Fibonacci numbers*, J. Integer Seq. 24 (2021), Art. 21.9.8; arXiv:2104.12262.
- [MS] A. Mbirika, J. Spilker, *GCD of sums of k consecutive squares of generalized Fibonacci
  numbers*, Fibonacci Quart. 60(5) (2022) 255–269; arXiv:2204.12626.
- [MSS] A. Mbirika, J. Schrader, J. Spilker, *Pell and associated Pell braid sequences as GCDs of
  sums of k consecutive Pell, balancing, and related numbers*, J. Integer Seq. 26 (2023),
  Art. 23.6.4.
- [He] Z. He, *Finite observable modules for recurrence-window divisibility*, Zenodo preprint,
  30 Nov 2026, doi:10.5281/zenodo.24669514.
- [OI] The Omega Institute, `trureturing` repository, problem record on Mbirika–Spilker
  Question 6.2, 2026.
- [Mathlib] The mathlib Community, *The Lean mathematical library*, CPP 2020.
- [OEIS] OEIS Foundation, A210209, A229339.

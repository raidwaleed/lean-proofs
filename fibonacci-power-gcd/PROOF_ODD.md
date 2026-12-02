# Odd powers: what is proved, and what is still a conjecture

Date: 2 Dec 2026. **Status of this document:**
- Paper proofs plus exact computer computations. They were written and checked within one working
  session and have not been independently reviewed.
- Three levels, kept separate throughout:
  - **machine-checked in Lean:** p = 3 (`FibCubesGcd.lean`), p = 5 (`FifthPowersGcd.lean`),
    p = 7 (`SeventhPowersGcd.lean`, added 2 Dec 2026);
  - **proved on paper with exact computation, not reviewed:** every odd p ≤ 101 (p ≤ 53 by
    Theorems A–F; p ≤ 101 by Theorem G as well, see §9 and §10);
  - **conjecture:** odd p ≥ 103.

**How to read this file.** §0–§8 were written before Theorem G and describe the state at p ≤ 53.
Where they call p = 55–61 open, §9 and §10 supersede them.

**Scripts and outputs** (in `checks/odd/`).
- `odd_classify.py` → `odd_classify.out` (p ≤ 31, cross-check k ≤ 150) and `odd_classify61.out`
  (p ≤ 61, cross-check k ≤ 100).
- `odd_e2_check.py` → `odd_e2_check.out` and `odd_e2_check61.out`: higher prime powers and the
  period facts.
- `odd_table.py` builds the table in §6.
- `bigcheck_gen.py`, `oddcheck.c`: the rule checked for k ≤ 5000, odd p ≤ 101, with 0
  mismatches in 47,082,092 comparisons (`oddcheck_101.out`).
- `uniform_test.py` → `uniform_test.out`: the uniform-route test of §8.

## 0. Summary (state before §9 and §10)

- **Proved for all odd p** (Theorems A–F, §3): each odd p reduces to the finitely many primes
  dividing 10·p·Λ_p·Δ_p. Every other prime contributes no change (Theorem A). For each exceptional
  prime, Theorems B–F give an explicit sufficient criterion:
  - exact integer computations on one polynomial Ψ_p;
  - for some primes, a finite check over residues of k.
- **Proved for every odd p ≤ 53, all k ≥ 1, both sequences** (paper + exact computation;
  computer-assisted). Every exceptional prime meets a criterion, which gives

  𝓖ᵖ(k) = g · ∏_{gain q, q ∣ g} q^{v_q(p)} / ( 2^{[6∣k]} · ∏_{odd loss q, q ∣ g} q ),

  with g = F(k) or L(k) and the loss and gain primes listed per p in §6. This is the **g-form**.
- **The k-form, i.e. the conjectured rule, also holds for p ≤ 53.** The rule: loss when
  α(q) ≡ 2 mod 4, α(q) | k and (p mod (q−1)) ≥ α(q)/2, plus 2 when 6 | k; gain when q | p,
  α(q) ≢ 2 mod 4 and π(q) | k.
  - Prime by prime, the proved classes agree with the rule.
  - q | g ⟺ π_X(q) | k holds by definition, since the pair (G_k, G_{k+1}) returns to (G_0, G_1).
  - For every loss prime, π_F(q) = π_L(q) = α(q) was checked exactly (`odd_e2_check61.out`).
- **Checks.**
  - The proved classes were compared with brute force, prime by prime, with no disagreement:
    k ≤ 150 for p ≤ 31 and k ≤ 100 for p ≤ 61.
  - Higher prime powers (q^2, q^3 | g) were tested at k = q·π(q) and q²·π(q) for every
    exceptional q ≤ 60: 456 tests, all agree.
- **Open (only q = 11 in the range checked):** p = 55, 57, 59, 61, all at q = 11.
  - p = 55: 11 | p and 11 | c_p.
  - p = 57, 59, 61: v_11(c_p) = 2.
  - The data agree with the conjectured rule there, but the criteria of §3 do not apply.
- **Still a conjecture for general odd p.** The open lemmas are listed in §4.
- **Novelty for odd p ≥ 7 and the general analysis:** nothing found (§7).

## 1. Notation

p ≥ 3 odd; G = F (Y = (G_0, G_1) = (0, 1)) or G = L (Y = (2, 1)). Z_n = G_{n+k} − G_n,
g = gcd(Z_0, Z_1) (Guyer–Mbirika's F(k), L(k)); f = v_q(g). Windows(m) means m divides every
W(n) = Σ_{i=n}^{n+k−1} G_i^p. D_n = W(n+1) − W(n) = Z_n Q_p(G_n, Z_n), with
Q_p(y, z) = ((y+z)^p − y^p)/z. α(q) is the rank of apparition of q.

Two finite constants:
- Λ_p = ∏_{d odd, d ≤ p} L_d;
- Δ_p = ∏_{j=0}^{p} C(p, j) · ∏_{d=1}^{p} F_d^{p+1−d}.

## 2. Tools (all p)

**T1 (telescoping).** Windows(m) ⟺ m | W(0) and m | D_n for all n.

**T2 (sum identity).** Let S act on binary forms of degree p by Ψ(x, x') ↦ Ψ(x', x + x').
- *Claim:* det(S − I) = ±Λ_p.
- *Proof:* S is induced by the matrix [[0,1],[1,1]], with eigenvalues α, β, so on degree-p forms
  its eigenvalues are λ_j = α^{p−j}β^j (0 ≤ j ≤ p). Pair j with p − j (p is odd, so there is no
  middle term): (λ_j − 1)(λ_{p−j} − 1) = (αβ)^p − (αβ)^j L_{p−2j} + 1 = −(−1)^j L_{p−2j}. As j
  runs over 0 ≤ j < p/2, the index d = p − 2j runs over the odd numbers ≤ p.
- *Consequence:* there are a least integer c_p ≥ 1 with c_p | Λ_p and an integral form Ψ_p with
  Ψ_p(x', x + x') − Ψ_p(x, x') = c_p x^p. By induction on k,
  c_p W(0) = Ψ_p(G_k, G_{k+1}) − Ψ_p(G_0, G_1).
  (p = 3: c = 2; p = 5: c = 22, Ψ_5 as in PROOF5.md.)

**T3 (Taylor).** c_p W(0) = g_x Z_0 + g_y Z_1 + Σ_{i+j ≥ 2} T_ij(Y) Z_0^i Z_1^j, where
(g_x, g_y) = ∇Ψ_p(Y) and the T_ij are integers. Every term contains a Z, so q^e | g ⇒ q^e | c_p W(0).

**T4 (invariant).** c(x, y) = y² − xy − x² has c(G_k, G_{k+1}) = (−1)^k c(Y), with c(Y) = 1 (F) and
−5 (L). Hence, for an odd prime q ≠ 5, q | g ⇒ k is even. For even k, with
(c_x, c_y) = ∇c(Y) = (−1, 2) (F) or (−5, 0) (L):
w := c_x Z_0 + c_y Z_1 = −(Z_1² − Z_0 Z_1 − Z_0²).

**T5 (level lifting).** Let q | Z_n.
- If q ∤ p and q ∤ G_n, then Q_p(G_n, Z_n) ≡ p G_n^{p−1} ≢ 0 (mod q), so v_q(D_n) = v_q(Z_n).
- If q is odd and q | p, then v_q(D_n) ≥ v_q(Z_n) + v_q(p), with equality when q ∤ G_n (lifting
  the exponent). When also q | G_n, every term of (y+z)^p − y^p has valuation ≥ v(z) + p − 1, and
  p − 1 ≥ v_q(p).
- Two consecutive indices with q ∤ G_n always exist: F_1 = F_2 = 1; L_0, L_1 = 2, 1 (q odd);
  L_1, L_2 = 1, 3 (q = 2). Since Z_{n+2} = Z_n + Z_{n+1}, these two indices control g.

**U1 (level one).** The property "Windows(q) ⇒ q | g". It holds in any of these cases:
- (i) **x ↦ x^p is a bijection of F_q**, i.e. gcd(p, q−1) = 1, or q | p with gcd(p/q^{v_q(p)}, q−1) = 1.
  Then q | D_n gives G_{n+k} ≡ G_n for every n. This includes q = 2 and q = 3.
- (ii) **The coefficient argument, when q ∤ 10Δ_p.**
  - Put s_n = F_{n−1} (s_0 = 1), t_n = F_n. Then D_n = Σ_j C(p,j) s_n^{p−j} t_n^j (m_j(X) − m_j(Y)),
    where m_j(x, x') = x^{p−j} x'^j and X = (G_k, G_{k+1}).
  - The matrix [C(p,j) s_n^{p−j} t_n^j] (0 ≤ n, j ≤ p) has |det| = Δ_p: the binomials times a
    homogeneous Vandermonde, whose factors are |s_m t_n − s_n t_m| = F_{n−m}. Hence
    m_j(X) ≡ m_j(Y) (mod q) for all j.
  - Fibonacci: x'^p ≡ 1 and x x'^{p−1} ≡ 0 give x ≡ 0, then x'² ≡ (−1)^k by T4, then
    x' ≡ x'^p·(−1)^{k(p−1)/2} = ±1, and k odd would give q | 2. So x' ≡ 1.
  - Lucas: x ≡ 2x', then T4 gives 5(x'² − (−1)^k) ≡ 0, and the same steps follow.
  - p = 5 is the Lean lemma `coef` (with 150 instead of Δ_5).
- (iii) **A finite check.** D_n mod q depends only on k mod π(q), and W(0) mod q only on k mod q·π(q).
  `level_one` in `odd_classify.py` checks every residue (exact, all k).

## 3. Theorems for all odd p

In each case the claim is, for all k and e ≥ 0, "Windows(q^e) ⟺ q^e | g · (gain) / (loss)". As in
the p = 3 and p = 5 proofs, these combine over all prime powers into the formula for 𝓖ᵖ(k).

**Theorem A (generic primes).** If q ∤ 10·p·Λ_p·Δ_p, then Windows(q^e) ⟺ q^e | g.

**Theorem B (no change).** If q ∤ p, q ∤ c_p and U1 holds, then Windows(q^e) ⟺ q^e | g.
- (⇒) For e ≥ 1, U1 gives q | g, and T5 at two consecutive indices gives q^e | g.
- (⇐) q^e | Z_n gives q^e | D_n; T3 gives q^e | c_p W(0), so q^e | W(0).
- Theorem A is the case q ∤ 10Δ_p of U1(ii), together with c_p | Λ_p.

**Theorem C (loss at q ∤ p).** Let q be odd, q ≠ 5, q ∤ p, v_q(c_p) = 1, U1, and
det_Y := g_x c_y − g_y c_x. Put δ = 1 if q ∤ det_Y and δ = 0 otherwise. Then
Windows(q^e) ⟺ q^{e + δ·[q | g]} | g.
- For e ≥ 1, (⇒) of Theorem B gives q^e | g, so k is even (T4).
- Since q^e | Z, the quadratic terms in T3 and T4 are divisible by q^{2e}. Write
  u := g_x Z_0 + g_y Z_1. Then q^e | W(0) ⟺ q^{e+1} | u, and q^{e+1} | w always.
- If δ = 1: det_Y Z_0 = c_y u − g_y w and det_Y Z_1 = g_x w − c_x u give q^{e+1} | Z_0, Z_1.
- If δ = 0: (g_x, g_y) ≡ λ(c_x, c_y) (mod q), because ∇c(Y) ≢ 0 for q ≠ 5. So u ≡ λw ≡ 0
  (mod q^{e+1}) automatically.
- (p = 5, q = 11 is the Lean lemma `eleven_adic`.)

**Theorem D (q = 2).** If v_2(c_p) = 1 and g_x, g_y are odd for both sequences, then
Windows(2^e) ⟺ 2^{e + [6 | k]} | g.
- U1 holds by (i). Q_p(y, z) is odd for odd y and any z, so Windows(2^e) ⇒ 2^e | g.
- Given 2^e | Z: 2^e | W(0) ⟺ 2^{e+1} | u ⟺ 2^{e+1} | Z_0 + Z_1 (Lemma 7).
- Lemma 8 (from T4), the facts for k ≡ 3 mod 6, and the case analysis are independent of p and
  copied from the cube proof.

**Theorem E (gain, q ∤ Λ_p).** Let q be odd, q ≠ 5, q | p, a = v_q(p), q ∤ Λ_p, and U1. Then
Windows(q^e) ⟺ q^e | g · q^{a·[q | g]}.
- (⇒) U1 gives q | g. Lifting the exponent at q ∤ G_n gives v_q(Z_n) ≥ e − a.
- (⇐) Work in R = Z_q[α], which is étale over Z_q because q ≠ 5.
  - Write G_i = uα^i + vβ^i. Here u, v are units: F: u = −v = 1/√5; L: u = v = 1.
  - q^f | Z_0, Z_1 (f ≥ 1) gives s = α^k ≡ 1 and t = β^k ≡ 1 (mod q^f R).
  - Then W(0) = Σ_j C(p,j) u^{p−j} v^j (s^{p−j} t^j − 1)/(λ_j − 1). Each λ_j − 1 is a unit because
    their product is ±Λ_p.
  - Lifting the exponent in R puts s^N − 1 and t^N − 1 in q^{f + v_q(N)} R. With
    v_q(C(p,j)) ≥ a − v_q(j), every term lies in q^{f+a} R. So v_q(W(0)) ≥ f + a, and likewise for
    every D_n.

**Theorem E′ (gain, Taylor test).** The same conclusion holds for odd q | p with q ∤ c_p and U1,
provided v_q(T_ij(Y)) ≥ a − (i + j − 1) for all i + j ≥ 1. Then every Taylor term has valuation
≥ f + a. This covers q = 5 (5 never divides an L_n).

**Theorem F (q = p-type overlap, v_q(p) = 1).** Let q be odd, q ≠ 5, v_q(p) = 1, q ∤ c_p (q may
divide Λ_p), and U1. Then Windows(q^e) ⟺ q^e | g · q^{γ·[q | g]}, where γ = 1 if q | det_Y and
γ = 0 otherwise.
- Lifting the exponent gives f ≤ v_q(𝓖) ≤ f + 1.
- The value f + 1 occurs iff q^{f+1} | u. By the argument of Theorem C, that happens iff
  q | det_Y.

## 4. What remains for a proof for every odd p (open lemmas)

The proof for a given p is complete as soon as every prime q | 10·p·Λ_p·Δ_p satisfies U1 and the
hypothesis of one of B–F. Each of the following, if proved for all odd p, would remove the
computation:

1. **(c_p)** v_2(c_p) = 1, and v_q(c_p) ≤ 1 for odd q ∤ p (needed for Theorems C and D).
   - This is **false in general**: v_11(c_p) = 2 for p = 57, 59, 61. That is why those p are open.
   - For p ≤ 53, c_p is squarefree and every loss prime divides c_p. The converse fails: 11 | c_21,
     but 11 is not a loss prime for p = 21, because 11 | det_Y.
   - A general proof needs a version of Theorem C for v_q(c_p) ≥ 2.
2. **(gradient parity)** g_x and g_y are odd at Y_F and Y_L.
3. **(determinant rule)** For q | c_p with q ∤ p: q ∤ det_Y iff (p mod (q−1)) ≥ α(q)/2. For q = p
   with α(p) ≡ 2 mod 4: p ∤ det_Y. (Checked for p ≤ 31.)
4. **(level one)** U1 for every exceptional q. Cases (i)/(ii) cover most; the rest were checked by
   finite computation for p ≤ 31. A uniform argument is missing, e.g. for q | F_d with d ≤ p and
   gcd(p, q−1) > 1.
5. **(gain at higher overlaps)** q | p with v_q(p) ≥ 2 and q | c_p, or q = 5 with 5 | p in general.
   For p ≤ 31 the relevant cases (5 ∈ {15, 25}) pass the Taylor test.

## 5. Lean

Not started for general p. The paper proof is not complete for all p: it depends on per-p
computations and on the open lemmas of §4. The statement a general Lean file would prove:

```lean
/-- For each odd p, exceptional data computed by a certified procedure. -/
theorem fib_odd_gcd (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p) (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ p) ↔
      d ∣ baseF k * gainF p k / lossF p k
```

Here `gainF p k = ∏_{q | p, α(q) ≢ 2 (4), π(q) | k} q^{v_q(p)}` and
`lossF p k = 2^[6|k] · ∏_{q odd, α(q) ≡ 2 (4), α(q) | k, (p mod (q−1)) ≥ α(q)/2} q`; Lucas is the
same with `baseL` and `π_L`.

- **Realistic route.** One file per p, like `FifthPowersGcd.lean`, with Ψ_p, c_p and the gradient
  certificates generated by `odd_classify.py`.
- **Size.** The generic part (Theorems B–F as hypotheses-in, conclusion-out lemmas, about 600 lines,
  reusing p = 5) is written once. Each p then adds roughly 150–300 lines plus the size of Ψ_p.
  For p ≤ 11 this fits in the ~2,500-line budget; for larger p the certificates grow quickly
  (Ψ_31 has 44-digit coefficients).
- A uniform proof would need open lemmas 1–5 first.

## 6. Per-p table (from `odd_classify61.out`, p ≤ 61)

Exceptional primes only (all others: Theorem A). "Loss" means 𝓖 is divided by q when q | g (by 2
when 6 | k). "Gain" means 𝓖 is multiplied by q^{v_q(p)} when q | g. Each entry is proved by the
theorem named in the output file, except the "open" column.

| p | loss primes (when q ∣ g) | gain (when q ∣ g) | open |
|---|---|---|---|
| 3 | 2 (if 6∣k) | 3 | none |
| 5 | 2 (if 6∣k), 11 | 5 | none |
| 7 | 2 (if 6∣k), 11, 29 | 7 | none |
| 9 | 2 (if 6∣k), 11, 19, 29 | 3^2 | none |
| 11 | 2 (if 6∣k), 19, 29, 199 | — | none |
| 13 | 2 (if 6∣k), 19, 29, 199, 521 | 13 | none |
| 15 | 2 (if 6∣k), 11, 19, 29, 31, 199, 521 | 3, 5 | none |
| 17 | 2 (if 6∣k), 11, 19, 29, 31, 199, 521, 3571 | 17 | none |
| 19 | 2 (if 6∣k), 11, 29, 31, 199, 521, 3571, 9349 | — | none |
| 21 | 2 (if 6∣k), 29, 31, 199, 211, 521, 3571, 9349 | 3, 7 | none |
| 23 | 2 (if 6∣k), 29, 31, 139, 199, 211, 461, 521, 3571, 9349 | 23 | none |
| 25 | 2 (if 6∣k), 11, 29, 31, 101, 139, 151, 199, 211, 461, 521, 3571, 9349 | 5^2 | none |
| 27 | 2 (if 6∣k), 11, 19, 29, 31, 101, 139, 151, 199, 211, 461, 521, 3571, 5779, 9349 | 3^3 | none |
| 29 | 2 (if 6∣k), 11, 19, 31, 59, 101, 139, 151, 199, 211, 461, 521, 3571, 5779, 9349, 19489 | — | none |
| 31 | 2 (if 6∣k), 19, 59, 101, 139, 151, 199, 211, 461, 521, 3571, 5779, 9349, 19489, 3010349 | — | none |
| 33 | 2 (if 6∣k), 19, 59, 101, 139, 151, 199, 211, 461, 521, 3571, 5779, 9349, 9901, 19489, 3010349 | 3 | none |
| 35 | 2 (if 6∣k), 11, 19, 29, 59, 71, 101, 139, 151, 199, 211, 461, 521, 911, 3571, 5779, 9349, 9901, 19489, 3010349 | 5, 7 | none |
| 37 | 2 (if 6∣k), 11, 29, 59, 71, 101, 139, 151, 199, 211, 461, 521, 911, 3571, 5779, 9349, 9901, 19489, 3010349, 54018521 | 37 | none |
| 39 | 2 (if 6∣k), 11, 29, 59, 71, 79, 101, 139, 151, 199, 211, 461, 521, 859, 911, 3571, 5779, 9349, 9901, 19489, 3010349, 54018521 | 3, 13 | none |
| 41 | 2 (if 6∣k), 29, 59, 71, 79, 101, 139, 151, 199, 211, 461, 521, 859, 911, 3571, 5779, 9349, 9901, 19489, 3010349, 54018521, 370248451 | 41 | none |
| 43 | 2 (if 6∣k), 29, 59, 71, 79, 101, 139, 151, 199, 211, 461, 521, 859, 911, 3571, 5779, 6709, 9349, 9901, 19489, 144481, 3010349, 54018521, 370248451 | 43 | none |
| 45 | 2 (if 6∣k), 11, 19, 29, 31, 59, 71, 79, 101, 139, 151, 181, 199, 211, 461, 521, 541, 859, 911, 3571, 5779, 6709, 9349, 9901, 19489, 144481, 3010349, 54018521, 370248451 | 3^2, 5 | none |
| 47 | 2 (if 6∣k), 11, 19, 29, 31, 59, 71, 79, 101, 139, 151, 181, 199, 211, 461, 521, 541, 859, 911, 3571, 5779, 6709, 9349, 9901, 19489, 144481, 3010349, 54018521, 370248451, 6643838879 | 47 | none |
| 49 | 2 (if 6∣k), 11, 19, 29, 31, 59, 71, 79, 101, 139, 151, 181, 199, 211, 461, 521, 541, 859, 911, 3571, 5779, 6709, 9349, 9901, 19489, 144481, 3010349, 54018521, 370248451, 599786069, 6643838879 | 7^2 | none |
| 51 | 2 (if 6∣k), 19, 29, 31, 59, 71, 79, 101, 139, 151, 181, 199, 211, 461, 521, 541, 859, 911, 919, 3469, 3571, 5779, 6709, 9349, 9901, 19489, 144481, 3010349, 54018521, 370248451, 599786069, 6643838879 | 3, 17 | none |
| 53 | 2 (if 6∣k), 19, 29, 31, 59, 71, 79, 101, 139, 151, 181, 199, 211, 461, 521, 541, 859, 911, 919, 3469, 3571, 5779, 6709, 9349, 9901, 19489, 144481, 3010349, 54018521, 370248451, 599786069, 6643838879, 119218851371 | 53 | none |
| 55 | 2 (if 6∣k), 29, 31, 59, 71, 79, 101, 139, 151, 181, 199, 211, 331, 461, 521, 541, 859, 911, 919, 3469, 3571, 5779, 6709, 9349, 9901, 19489, 39161, 144481, 3010349, 54018521, 370248451, 599786069, 6643838879, 119218851371 | 5 | 11 |
| 57 | 2 (if 6∣k), 31, 59, 71, 79, 101, 139, 151, 181, 199, 211, 229, 331, 461, 521, 541, 859, 911, 919, 3469, 3571, 5779, 6709, 9349, 9901, 19489, 39161, 95419, 144481, 3010349, 54018521, 370248451, 599786069, 6643838879, 119218851371 | 3 | 11 |
| 59 | 2 (if 6∣k), 31, 71, 79, 101, 139, 151, 181, 199, 211, 229, 331, 461, 521, 541, 709, 859, 911, 919, 3469, 3571, 5779, 6709, 8969, 9349, 9901, 19489, 39161, 95419, 144481, 336419, 3010349, 54018521, 370248451, 599786069, 6643838879, 119218851371 | — | 11 |
| 61 | 2 (if 6∣k), 71, 79, 101, 139, 151, 181, 199, 211, 229, 331, 461, 521, 541, 709, 859, 911, 919, 3469, 3571, 5779, 6709, 8969, 9349, 9901, 19489, 39161, 95419, 144481, 336419, 3010349, 54018521, 370248451, 599786069, 6643838879, 119218851371, 5600748293801 | 61 | 11 |

Every proved entry agrees with the conjectured α-rule. In the open cases the data (k ≤ 100) also
agree with it.

## 7. Sources and novelty

- **Credited tools.**
  - The shift formula, Cassini's identity and d'Ocagne's identity (|F_{m−1}F_n − F_{n−1}F_m| =
    F_{n−m}) are classical.
  - Lifting the exponent is standard.
  - Guyer–Mbirika's Theorem 3.1 and Corollaries 3.2–3.3 supply g.
  - The period facts π(q) = α(q)·ord_q(F_{α(q)+1}) and "π_L(q) = π_F(q) for q ≠ 5" are classical
    (Wall 1960; Vinson 1963). Here they were only checked numerically for the primes used.
- **T2.**
  - The determinant ∏_j (α^{p−j}β^j − 1) is the value at x = 1 of the denominator of the
    generating function of F_n^p, ∏_j (1 − α^{p−j}β^j x). That denominator is classical (Riordan
    1962; Carlitz; Horadam). Seibert and Trojovský relate products of Lucas numbers to it
    ([JIS 10](https://cs.uwaterloo.ca/journals/JIS/VOL10/Seibert/seibert7.pdf)).
  - Closed forms for sums of low powers: Frontczak
    ([MJUM](https://pubs.lib.umn.edu/index.php/mjum/article/view/4125)) and Adegoke
    ([arXiv:1706.00407](https://arxiv.org/abs/1706.00407)).
  - We did not locate the exact statement of T2 (an integral Ψ_p with c_p | Λ_p). It is proved here
    and is probably classical.
- **Novelty (searched 2 Dec 2026: arXiv, Zenodo, the web).** No result found on the gcd of sums of
  k consecutive p-th powers of Fibonacci or Lucas numbers for p ≥ 5.
  - Zixuan He's Zenodo preprint (10.5281/zenodo.24669514, v1.0 only) treats cubes.
  - Mbirika–Spilker pose the question (Question 6.1) and settle squares.
  - To our knowledge Theorems A–F and the p ≤ 53 result are new. This is not a guarantee.

## 8. A uniform route through the Binet form (tested 2 Dec 2026; does not close)

This section records an attempt to replace c_p, Ψ_p and det_Y by a formula valid for all p. The
idea came from another AI session. Theorems A–F above are unchanged. Script:
`uniform_test.py`, output `uniform_test.out`.

**Set-up.**
- Let q be odd, q ≠ 5, with q | g (f = v_q(g) ≥ 1); then k is even (T4). Put s = α^k and t = β^k,
  so st = 1.
- Work at a prime 𝔮 of R = ℤ[α] above q. Every loss candidate up to p = 61 is split, so R_𝔮 = ℤ_q
  with α the Hensel root of x² − x − 1.
- With A_j = C(p,j) u^{p−j} v^j, d_j = p − 2j and λ_j = α^{p−j} β^j,

  W(0) = Σ_j A_j (s^{d_j} − 1)/(λ_j − 1),  s^{d} − 1 = d(s − 1) + O((s − 1)²),  v_𝔮(s − 1) = f.

  (The last equality holds because Z_0, Z_1 = (s − 1)·(unit combination); see Theorem E.)

**First-order criterion.**
- Let J = {j : λ_j ≡ 1 (mod 𝔮)}. For j ∈ J, λ_j − 1 = q ε_j with ε_j a 𝔮-unit, provided
  v_𝔮(λ_j − 1) = 1.
- Terms with j ∉ J have valuation ≥ f. Second-order terms have valuation ≥ 2f − 1 ≥ f. So
  W(0) ≡ (s − 1)/q · T (mod 𝔮^f), with T := Σ_{j ∈ J} A_j d_j / ε_j.
- Hence, **if every j ∈ J has v_𝔮(λ_j − 1) = 1: there is a loss at q (v_q(𝓖) = f − 1) iff T ≢ 0
  (mod 𝔮)**. Otherwise v_q(𝓖) = f. This is proved by the argument just given, and is the analogue
  of Theorem C without c_p.
- J is a residue class modulo m = ord_𝔮(β/α). The bad
  denominators occur exactly at the loss candidates q | L_d, d = |p − 2j| odd.

**Test** (all p ≤ 61, all odd q ≠ 5 dividing some L_d with d odd ≤ p, both primes 𝔮 above q, both
sequences; 2212 cases with J ≠ ∅):
- T ≢ 0 agrees with the α-rule in **2204 of 2212** cases.
- The 8 disagreements are p = 55 and p = 61 at q = 11. There some j ∈ J has
  v_𝔮(λ_j − 1) ≥ 2, so the hypothesis fails: d_j is a multiple of 55, and v_11(L_55) = 2 by lifting
  the exponent.
- In those cases the dropped terms enter at order f − 2 and the first-order criterion does not apply.
  (p = 57, 59 also have such indices; T happens to agree there, but that is not a proof.)
- This is the same obstruction as the v_11(c_p) = 2 in §4, now located exactly. It is not a
  Wall–Sun–Sun phenomenon: it comes from 11 | d, not from q² | L_{α(q)/2}.

**The closed-form step fails as proposed.**
- The suggestion was to evaluate the numerator sum N := Σ_{j ∈ J} A_j d_j with a roots-of-unity
  filter. N ≢ 0 disagrees with the α-rule in **48 of 2212** cases (e.g. p = 21, 31, 41, 51 at
  q = 11, and p = 23 at q = 29). So the unit parts ε_j cannot be dropped.
- They also do not factor out. Writing j = j₀ + m t, ε_j ≡ ε_{j₀} + t·δ (mod 𝔮), where
  ρ^m = 1 + qδ and ρ = β/α. So T = Σ_t A_{j₀+mt} d_{j₀+mt} / (ε_{j₀} + tδ), a binomial sum with
  denominators linear in t, which a roots-of-unity filter does not evaluate.
- A uniform proof would need a closed form for this sum, or a different argument for it. That is
  not done, and the α-rule for general p remains a conjecture.

**What this section adds, rigorously.**
1. The first-order criterion above, for every odd p and every odd q ≠ 5 with all
   v_𝔮(λ_j − 1) ≤ 1. It is a cleaner equivalent of Theorem C; it is still a finite computation per
   (p, q), not a closed form.
2. An exact description of where p ≥ 55 is harder: indices with 11 | d_j. A second-order version of
   the criterion is the natural next step for p = 55–61.

Odd k (st = −1), q = 2, q = 5 and the gain primes are not treated by this route; Theorems D, E, E′
and F stand.

## 9. Theorem G: one criterion for every odd prime q ≠ 5 (added 2 Dec 2026)

Status: paper proof plus a finite computation per (p, q). Not machine-checked, not independently
reviewed. It contains Theorems B, C, E′ (for q ≠ 5) and F as special cases, and it settles the
cases left open in §4 at q = 11. Scripts (in `checks/odd/`): `odd_theoremG.py`, and `odd_classify.py`, which now
falls back on Theorem G.

**Data.** For odd p, an odd prime q ≠ 5 and a sequence with initial pair Y:
- a = v_q(p) and v = v_q(c_p);
- μ = v_q(det_Y), where det_Y = g_x c_y − g_y c_x, (g_x, g_y) = ∇Ψ_p(Y) and
  (c_x, c_y) = ∇c(Y) = (−y_1 − 2y_0, 2y_1 − y_0);
- f = v_q(g).

**Theorem G.** Assume (U1) at q. Then:
- if f = 0, q does not divide every window (assuming also det_Y ≠ 0, so that μ is finite);
- if f > μ, v_q(𝒢ᵖ(k)) = min(f + a, f + μ − v);
- if 1 ≤ f ≤ μ, then v_q(𝒢ᵖ(k)) = min(f + a, v_q(c_p W(0)) − v), and v_q(c_p W(0)) is
  determined (up to the cap below) by (G_k, G_{k+1}) mod q^N with N = μ + v + a + 3, hence by
  k mod π(q^N). So this range is a finite check.

**Proof.**
1. *The differences D_n (any f ≥ 1).*
   - By (U1) and lifting the exponent (q odd), v_q(D_n) ≥ v_q(Z_n) + a for every n.
   - Equality holds at the two consecutive indices with q ∤ G_n, and there min v_q(Z_n) = f.
   - So "q^e divides every D_n" ⟺ e ≤ f + a.
   - Hence v_q(𝒢) = min(f + a, v_q(W(0))) = min(f + a, v_q(c_pW(0)) − v).
2. *The first window.*
   - Write Z = q^f ζ with ζ = (ζ_0, ζ_1) primitive. The Taylor expansion (T3) gives
     c_pW(0) = q^f u′(ζ) + q^{2f} H_2(ζ) + …, where u′(ζ) = g_xζ_0 + g_yζ_1.
   - Since q | g and q ≠ 2, 5, k is even (T4). The linearised invariant in T4 gives
     w′(ζ) := c_xζ_0 + c_yζ_1 = −q^f c(ζ).
3. *The key step.*
   - ∇c(Y) ≢ 0 (mod q) for q ≠ 5, so there is λ with ∇Ψ(Y) = λ∇c(Y) + q^μ r.
   - Then det(r, ∇c) = det_Y / q^μ is a q-unit.
   - Because w′(ζ) ≡ 0 (mod q) and ζ is primitive, r·ζ is a unit. (Over 𝔽_q, a vector orthogonal to
     ∇c and to r would be 0.)
   - Hence u′(ζ) = λw′(ζ) + q^μ (r·ζ) = −λ q^f c(ζ) + q^μ·unit, so v_q(u′(ζ)) = μ when f > μ.
   - The remaining terms have valuation ≥ 2f > f + μ. So v_q(c_pW(0)) = f + μ, and part 1 gives
     the formula.
4. *The cap in the finite range.* If v_q(c_pW(0)) ≥ N, then v_q(c_pW(0)) − v ≥ μ + a + 3 > f + a,
   so the minimum is f + a. That is why reading c_pW(0) = Ψ_p(G_k, G_{k+1}) − Ψ_p(Y) mod q^N
   suffices. ∎

**Special cases.**
- v = a = 0: no change. This is Theorem B.
- v = 1, a = 0: one factor q is lost iff μ = 0. This is Theorem C.
- v = 0, a = 1: one factor q is gained iff μ ≥ 1. This is Theorem F.

**The q = 11 cases open in §4** (`odd_theoremG.py`; both sequences give the same numbers):

| p | a | v = v_11(c_p) | μ | f > μ gives | finite check (1 ≤ f ≤ μ) |
|---|---|---|---|---|---|
| 55 | 1 | 2 | 1 | min(f+1, f−1) = f − 1: loss | 1,610,510 residues mod π(11⁷): all agree |
| 57 | 0 | 2 | 1 | f − 1: loss | 146,410 residues mod π(11⁶): all agree |
| 59 | 0 | 2 | 1 | f − 1: loss | 146,410 residues mod π(11⁶): all agree |
| 61 | 0 | 2 | 2 | min(f, f) = f: no change | 1,756,920 residues mod π(11⁷): all agree |

Each row agrees with the conjectured α-rule (loss at 11 for p = 55, 57, 59; none for 61).

- **Files:** `odd_theoremG_run1.out` (p = 55, 57, 59) and `odd_theoremG_recheck.out` (p = 21, 61).
- **A bug in the first run:** it counted residues whose valuation exceeded the working precision as
  failures (at p = 21 and 61). After the fix, step 4 decides those residues, and the re-run shows
  agreement everywhere.

## 10. State after Theorem G, odd p ≤ 101 (2 Dec 2026)

**Files.**
- `odd_triples.py` → `odd_triples.out`: the cheap table, for every odd p ≤ 101 and every candidate
  prime. No residue enumeration.
- `gcheck/gcheck.c` with `gcheck/gen.py`:
  - `finite.out`: the finite checks;
  - `brute.out`: the break-test.

**What was computed.**
1. **The cheap table** (all odd p ≤ 101; q = 2, 5, every prime factor of p, of L_d for odd
   d ≤ p, of F_d for d ≤ p, and every prime ≤ p).
   - (U1) is established at every prime: by injectivity of x ↦ x^p, by the coefficient argument,
     or by the finite level-one check.
   - Theorem D holds at 2 for every p, and Theorem B or E′ holds at 5.
   - For every odd q ≠ 5, the Theorem G offset min(a, μ − v) equals the conjectured offset, for
     both sequences: **no mismatch**.
   - Every prime is settled for all f by Theorems B, C, E, F or by the closed formula (μ = 0),
     except 14 rows, all at q = 11: p = 55, 57, 59, 61, 63, 65, 77, 79, 81, 83, 85, 87, 99, 101.
     These have v₁₁(c_p) = 2 and μ ∈ {1, 2}.
2. **Finite checks for those 14 rows** (`finite.out`).
   - Only k with 11 | g matter, i.e. k = π_X(11)·t = 10t.
   - Since π(11^N) divides 10·11^(N−1), t ranging over 1..11^(N−1) covers every residue of k
     mod π(11^N), with N = μ + v + a + 3 as in §9.
   - At most 11⁶ = 1,771,561 evaluations per row, within the 10⁷ budget.
   - **All 28 (row, sequence) checks: 0 mismatches.** p = 55–61 reproduce the earlier Python
     counts exactly.
   - (The precision bound N is the one proved in §9, step 4. The suggested further reduction to
     the unit part of t was not needed and was not attempted.)
3. **Break-test against brute force** (`brute.out`).
   - Setting: q ∈ {3, 7, 11, 13, 29}, every odd p ≤ 61, both sequences, and k up to
     3q²π_X(q) (at least 2000, at most 59,000).
   - Compared: v_q of the actual window gcd (windows n < 200, arithmetic mod q^E < 2^62) against
     Theorem G's prediction, in both regimes.
   - Coverage: 300 cases, 3,450,000 k-values, of which 227,400 have q | g and 27,100 lie in the
     finite range 1 ≤ f ≤ μ.
   - **Result: 0 mismatches.**
   - Negative controls: adding 1 to the prediction is caught in all 200,300 cases with f > μ and in
     all 27,100 cases with f ≤ μ. (An earlier note said 1,786; that was a count of output lines.)
   - No (U1) failure occurred: every k with f = 0 has v_q = 0.

**What is now true, in three levels.**
- **Machine-checked in Lean:** p = 3, 5, 7 among the odd exponents (also p = 2, 4, 6).
- **Paper proof plus finite computation** (not machine-checked, not independently reviewed):
  - every odd p ≤ 53, by Theorems A–F (§3, §6);
  - every odd p ≤ 101, by Theorems A–G: the closed formula of Theorem G where μ = 0 or the older
    theorems apply, and the completed finite checks for the 14 rows at q = 11.
  - So **the conjectured α-rule is proved, at this level, for every odd p ≤ 101, both sequences,
    all k.**
  - Caveat: the finite parts (the level-one checks and the Theorem G checks) are computer
    calculations whose correctness rests on the scripts.
- **Conjecture:** odd p ≥ 103.

**What a proof for all odd p would still need.**
1. (U1) at every exceptional prime q, uniformly in p. It is easy when gcd(p/q^a, q − 1) = 1 or
   q ∤ 10Δ_p, but otherwise needs an argument.
2. Formulas for v = v_q(c_p) and μ = v_q(det_Y) as functions of p. Theorem G then gives the loss
   or gain as min(a, μ − v) for f > μ. The α-rule says this should be −1 exactly when
   α(q) ≡ 2 mod 4, α(q) | k and (p mod (q−1)) ≥ α(q)/2.
3. A uniform treatment of the finite range f ≤ μ (or a proof that μ stays bounded).
4. Primes 2 and 5 for general p (Theorem D needs v₂(c_p) = 1 and odd gradients; 5 | p needs
   the Taylor test).

**Does the table suggest the formulas?** Only partly. At q = 11:
- v₁₁(c_p) is 0 for p = 3, 11, 13, 23, 33, and 1 for the other p ≤ 53;
- from p = 55 on, it is 2 exactly when p mod 22 ∈ [11, 21] (p = 55–65, 77–87, 99–101), plausibly
  because 11² | L_55;
- μ takes the values 0, 1, 2 without a pattern we could state.

The *offset* min(a, μ − v), however, always equals the α-rule's prediction: −1 iff
(p mod 10) ≥ 5, including when 11 | p (loss at 55, 77, 99; none at 11, 33). So the cancellation between v
and μ is regular even though v and μ separately are not. A general proof would have to explain
that cancellation, probably through the Binet form of §8 rather than through c_p.

## 11. Corrections after a separate AI review (2 Dec 2026)

The review found no false theorem. Corrections to the text above:
- **(U1)** has a short proof for Fibonacci at every prime, and for Lucas at every prime dividing some Lucas number. For Fibonacci: q | F_k and a^p ≡ 1 with a⁴ ≡ 1 give a ≡ 1. Only Lucas at primes dividing no Lucas number still needs the arguments of §2.
- **Theorem E:** use both v_q C(p,j) ≥ a − v_q(j) and v_q C(p,j) ≥ a − v_q(p−j).
- **Brute force for p ≤ 61 (§0)** left out q = 11 at p = 55, 57, 59, 61. The 456 tests left out q = 11 at p = 57, 59, 61.
- **π_F = π_L = α for loss primes** was checked only to p = 61; it follows from Cassini in general.

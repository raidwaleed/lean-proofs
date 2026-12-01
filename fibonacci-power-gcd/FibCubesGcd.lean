import Mathlib

/-!
# The gcd of all sums of `k` consecutive Fibonacci (and Lucas) cubes

Main results (see `PROOF.md` for the paper proof that this file follows):

* `FibCubes.fib_cubes_gcd (k d : ℕ)`:
  `(∀ n, d ∣ ∑ i ∈ Ico n (n + k), fib i ^ 3) ↔ d ∣ baseF k * 3 ^ [8 ∣ k] / 2 ^ [6 ∣ k]`,
  where `baseF k = gcd (fib (k+1) - 1) (fib (k+2) - 1)` is Guyer–Mbirika's `F(k)`.
  Equivalently: the gcd of all sums of `k` consecutive Fibonacci cubes is
  `F(k) · 3^[8 ∣ k] / 2^[6 ∣ k]`.
* `FibCubes.luc_cubes_gcd`: the same with Lucas numbers `luc` (defined locally, since Mathlib has
  none; `luc_succ_eq` checks `L_{n+1} = F_n + F_{n+2}`) and `baseL k = gcd (L_{k+1} - 1) (L_{k+2} - 3)`.
* `fib_formula_exact`, `luc_formula_exact`: the division by `2 ^ [6 ∣ k]` is exact.
* `fib_window_gcd`, `luc_window_gcd`: `baseF k`, `baseL k` are the gcds of all sums of `k`
  consecutive Fibonacci / Lucas numbers (Guyer–Mbirika, Corollaries 3.2 and 3.3, re-proved).

The statements hold for every `k` (for `k = 0` both sides are trivially true).
No `sorry`, no `native_decide`, no extra axioms: `#print axioms` at the end of the file lists only
`propext`, `Classical.choice`, `Quot.sound`. Checked with Lean 4.33.1 and Mathlib at commit
`0df444a360eaa60ab8c11dca51a86af692955474`.

Author: Raidh Shaaz Waleed (GitHub: raidwaleed). Written with AI assistance (Claude).
-/

open Finset

namespace FibCubes

/-! ## Part 1: generic facts about sequences with `G (n+2) = G n + G (n+1)` over `ℤ` -/

/-- `Ψ(x,y) = 3xy² − 3x³ − y³`. -/
def Psi (x y : ℤ) : ℤ := 3 * x * y ^ 2 - 3 * x ^ 3 - y ^ 3

/-- The invariant `c(x,y) = y² − xy − x²`. -/
def cInv (x y : ℤ) : ℤ := y ^ 2 - x * y - x ^ 2

/-- Window of `k` consecutive cubes starting at `n`. -/
def win (G : ℕ → ℤ) (k n : ℕ) : ℤ := ∑ i ∈ Ico n (n + k), G i ^ 3

lemma dvd_congr_sub {m a b : ℤ} (h : m ∣ a - b) : m ∣ a ↔ m ∣ b :=
  ⟨fun h' => by simpa using dvd_sub h' h, fun h' => by simpa using dvd_add h h'⟩

lemma win_eq (G : ℕ → ℤ) (k n : ℕ) : win G k n = ∑ i ∈ range k, G (n + i) ^ 3 := by
  unfold win; rw [sum_Ico_eq_sum_range]; simp

lemma win_succ (G : ℕ → ℤ) (k n : ℕ) :
    win G k (n + 1) - win G k n = G (n + k) ^ 3 - G n ^ 3 := by
  rw [win_eq, win_eq, ← sum_sub_distrib]
  have h := sum_range_sub (fun i => G (n + i) ^ 3) k
  simp only [add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [show n + 1 + i = n + (i + 1) by ring]

/-- Lemma 1(b): a modulus divides every window iff it divides the first window and every
difference `G(n+k)³ − G(n)³`. -/
lemma dvd_all_win_iff (G : ℕ → ℤ) (k : ℕ) (m : ℤ) :
    (∀ n, m ∣ win G k n) ↔ m ∣ win G k 0 ∧ ∀ n, m ∣ G (n + k) ^ 3 - G n ^ 3 := by
  constructor
  · intro h
    exact ⟨h 0, fun n => by rw [← win_succ]; exact dvd_sub (h _) (h _)⟩
  · rintro ⟨h0, hD⟩ n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have e : win G k (n + 1) = win G k n + (G (n + k) ^ 3 - G n ^ 3) := by
        have := win_succ G k n; linarith
      rw [e]; exact dvd_add ih (hD n)

lemma cube_diff (y z : ℤ) : (y + z) ^ 3 - y ^ 3 = z * (3 * y ^ 2 + 3 * y * z + z ^ 2) := by ring

section Rec

variable (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
include hG

/-- Lemma 2. -/
lemma two_mul_sum_cubes (k : ℕ) :
    2 * ∑ i ∈ range k, G i ^ 3 = Psi (G k) (G (k + 1)) - Psi (G 0) (G 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, show k + 1 + 1 = k + 2 by ring, hG k]
    unfold Psi; ring

lemma two_mul_win_zero (k : ℕ) :
    2 * win G k 0 = Psi (G k) (G (k + 1)) - Psi (G 0) (G 1) := by
  rw [win_eq]; simpa using two_mul_sum_cubes G hG k

/-- Lemma 3. -/
lemma inv_k (k : ℕ) : cInv (G k) (G (k + 1)) = (-1) ^ k * cInv (G 0) (G 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by ring, hG k, pow_succ, mul_assoc, mul_comm (-1 : ℤ), ← mul_assoc, ← ih]
    unfold cInv; ring

lemma Z_rec (k n : ℕ) :
    G (n + 2 + k) - G (n + 2) = (G (n + k) - G n) + (G (n + 1 + k) - G (n + 1)) := by
  rw [show n + 2 + k = n + k + 2 by ring, show n + 1 + k = n + k + 1 by ring, hG (n + k), hG n]
  ring

/-- Lemma 1(a), the direction used: `m ∣ Z₀, Z₁` gives `m ∣ Zₙ` for every `n`. -/
lemma dvd_Z_of_dvd (k : ℕ) (m : ℤ) (h0 : m ∣ G (0 + k) - G 0) (h1 : m ∣ G (1 + k) - G 1) :
    ∀ n, m ∣ G (n + k) - G n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | n + 2 => rw [Z_rec G hG k n]; exact dvd_add (ih n (by omega)) (ih (n + 1) (by omega))

lemma period_mod (P : ℕ) (m : ℤ) (h0 : m ∣ G (0 + P) - G 0) (h1 : m ∣ G (1 + P) - G 1)
    (r q : ℕ) : m ∣ G (r + P * q) - G r := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := dvd_Z_of_dvd G hG P m h0 h1 (r + P * q)
    rw [show r + P * (q + 1) = r + P * q + P by ring]
    have e : G (r + P * q + P) - G r = (G (r + P * q + P) - G (r + P * q)) + (G (r + P * q) - G r) := by
      ring
    rw [e]; exact dvd_add h ih

/-- Residues modulo `m` depend only on the index modulo a period `P`. -/
lemma mod_reduce (P : ℕ) (m : ℤ) (h0 : m ∣ G (0 + P) - G 0) (h1 : m ∣ G (1 + P) - G 1)
    (k j : ℕ) : m ∣ G (k + j) - G (k % P + j) := by
  have h := period_mod G hG P m h0 h1 (k % P + j) (k / P)
  rwa [show k % P + j + P * (k / P) = k + j by have := Nat.mod_add_div k P; omega] at h

end Rec

/-! ## Local lemmas (Lemma 5) -/

lemma int_dvd_iff_zmod (p : ℕ) [NeZero p] (a : ℤ) : (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm

lemma Q_not_two (y z : ℤ) (hy : ¬ (2 : ℤ) ∣ y) : ¬ (2 : ℤ) ∣ 3 * y ^ 2 + 3 * y * z + z ^ 2 := by
  have key : ∀ a b : ZMod 2, a ≠ 0 → 3 * a ^ 2 + 3 * a * b + b ^ 2 ≠ 0 := by decide
  have hy' : ((y : ℤ) : ZMod 2) ≠ 0 := fun h => hy (by exact_mod_cast (int_dvd_iff_zmod 2 y).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 2 _).mp (by exact_mod_cast h)
  push_cast at h'
  exact key _ _ hy' h'

lemma Q_not_five (y z : ℤ) (hy : ¬ (5 : ℤ) ∣ y) : ¬ (5 : ℤ) ∣ 3 * y ^ 2 + 3 * y * z + z ^ 2 := by
  have key : ∀ a b : ZMod 5, a ≠ 0 → 3 * a ^ 2 + 3 * a * b + b ^ 2 ≠ 0 := by decide
  have hy' : ((y : ℤ) : ZMod 5) ≠ 0 := fun h => hy (by exact_mod_cast (int_dvd_iff_zmod 5 y).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 5 _).mp (by exact_mod_cast h)
  push_cast at h'
  exact key _ _ hy' h'

lemma cube_not_three (y z : ℤ) (hz : ¬ (3 : ℤ) ∣ z) :
    ¬ (3 : ℤ) ∣ z * (3 * y ^ 2 + 3 * y * z + z ^ 2) := by
  have key : ∀ a b : ZMod 3, b ≠ 0 → b * (3 * a ^ 2 + 3 * a * b + b ^ 2) ≠ 0 := by decide
  have hz' : ((z : ℤ) : ZMod 3) ≠ 0 := fun h => hz (by exact_mod_cast (int_dvd_iff_zmod 3 z).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 3 _).mp (by exact_mod_cast h)
  push_cast at h'
  exact key _ _ hz' h'

lemma sq_term_not_three (y t : ℤ) (hy : ¬ (3 : ℤ) ∣ y) : ¬ (3 : ℤ) ∣ y ^ 2 + 3 * y * t + 3 * t ^ 2 := by
  have key : ∀ a b : ZMod 3, a ≠ 0 → a ^ 2 + 3 * a * b + 3 * b ^ 2 ≠ 0 := by decide
  have hy' : ((y : ℤ) : ZMod 3) ≠ 0 := fun h => hy (by exact_mod_cast (int_dvd_iff_zmod 3 y).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 3 _).mp (by exact_mod_cast h)
  push_cast at h'
  exact key _ _ hy' h'

lemma coprime_pow_of_not_dvd {p : ℤ} (hp : Prime p) {a : ℤ} (h : ¬ p ∣ a) (e : ℕ) :
    IsCoprime (p ^ e) a :=
  ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr h).pow_left

/-- (V2) -/
lemma V2 (y z : ℤ) (hy : ¬ (2 : ℤ) ∣ y) (e : ℕ) :
    (2 : ℤ) ^ e ∣ (y + z) ^ 3 - y ^ 3 ↔ (2 : ℤ) ^ e ∣ z := by
  rw [cube_diff]
  have hc := coprime_pow_of_not_dvd Int.prime_two (Q_not_two y z hy) e
  exact ⟨fun h => hc.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

/-- (V5) -/
lemma V5 (y z : ℤ) (hy : ¬ (5 : ℤ) ∣ y) (e : ℕ) :
    (5 : ℤ) ^ e ∣ (y + z) ^ 3 - y ^ 3 ↔ (5 : ℤ) ^ e ∣ z := by
  rw [cube_diff]
  have h5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hc := coprime_pow_of_not_dvd h5 (Q_not_five y z hy) e
  exact ⟨fun h => hc.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

/-- (V3), forward direction. -/
lemma V3 (y z : ℤ) (hy : ¬ (3 : ℤ) ∣ y) (e : ℕ) (he : 1 ≤ e)
    (h : (3 : ℤ) ^ e ∣ (y + z) ^ 3 - y ^ 3) : (3 : ℤ) ∣ z ∧ (3 : ℤ) ^ (e - 1) ∣ z := by
  rw [cube_diff] at h
  have h3 : (3 : ℤ) ∣ z * (3 * y ^ 2 + 3 * y * z + z ^ 2) :=
    dvd_trans (dvd_pow_self 3 (by omega)) h
  have hz : (3 : ℤ) ∣ z := by
    by_contra hz; exact cube_not_three y z hz h3
  refine ⟨hz, ?_⟩
  obtain ⟨t, rfl⟩ := hz
  have e9 : 3 * t * (3 * y ^ 2 + 3 * y * (3 * t) + (3 * t) ^ 2)
      = 3 * (3 * t) * (y ^ 2 + 3 * y * t + 3 * t ^ 2) := by ring
  rw [e9] at h
  have h3' : Prime (3 : ℤ) := Int.prime_three
  have hc := coprime_pow_of_not_dvd h3' (sq_term_not_three y t hy) e
  have h2 := hc.dvd_of_dvd_mul_right h
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ, mul_comm _ (3 : ℤ)] at h2
  simpa using (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp h2

/-- If `3 ∣ z` then `3 ∣ Q(y,z)`, for every `y`. -/
lemma three_dvd_Q (y z : ℤ) (hz : (3 : ℤ) ∣ z) : (3 : ℤ) ∣ 3 * y ^ 2 + 3 * y * z + z ^ 2 := by
  obtain ⟨t, rfl⟩ := hz
  exact ⟨y ^ 2 + 3 * y * t + 3 * t ^ 2, by ring⟩


/-! ## Part 2: the shifted differences `Zₙ = G(n+k) − G(n)` and the generic prime-power theorem -/

/-- `Zₙ = G(n+k) − G(n)`. -/
def Zs (G : ℕ → ℤ) (k n : ℕ) : ℤ := G (n + k) - G n

lemma psi_split (x x' y y' : ℤ) : Psi x x' - Psi y y' =
    3 * ((x - y) * (x' ^ 2 - (x ^ 2 + x * y + y ^ 2)) + (x' - y') * (y * (x' + y'))) -
      (x' - y') * (x' ^ 2 + x' * y' + y' ^ 2) := by
  unfold Psi; ring

lemma isCoprime_three_two (f : ℕ) : IsCoprime ((3 : ℤ) ^ f) 2 :=
  (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)).pow_left

lemma two_pow_sq_dvd (e : ℕ) (he : 1 ≤ e) {a b : ℤ} (ha : (2 : ℤ) ^ e ∣ a) (hb : (2 : ℤ) ^ e ∣ b) :
    (2 : ℤ) ^ (e + 1) ∣ a * b :=
  dvd_trans (pow_dvd_pow 2 (by omega : e + 1 ≤ e + e)) (by rw [pow_add]; exact mul_dvd_mul ha hb)

section Seeds

variable (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ)

lemma Zs_zero : Zs G k 0 = G k - G 0 := by simp [Zs]
lemma Zs_one : Zs G k 1 = G (k + 1) - G 1 := by simp [Zs, Nat.add_comm 1 k]

lemma D_eq (n : ℕ) : G (n + k) ^ 3 - G n ^ 3 = (G n + Zs G k n) ^ 3 - G n ^ 3 := by
  unfold Zs; ring_nf

lemma D_dvd_of_Z (m : ℤ) (n : ℕ) (h : m ∣ Zs G k n) : m ∣ G (n + k) ^ 3 - G n ^ 3 := by
  rw [D_eq, cube_diff]; exact dvd_mul_of_dvd_left h _

include hG

lemma Zs_two : Zs G k 2 = Zs G k 0 + Zs G k 1 := by
  have := Z_rec G hG k 0; simp only [Zs] at *; simpa using this

lemma dvd_Zs_all (m : ℤ) (h0 : m ∣ Zs G k 0) (h1 : m ∣ Zs G k 1) : ∀ n, m ∣ Zs G k n :=
  dvd_Z_of_dvd G hG k m h0 h1

lemma two_win_split : 2 * win G k 0 =
    3 * (Zs G k 0 * (G (k + 1) ^ 2 - (G k ^ 2 + G k * G 0 + G 0 ^ 2)) +
        Zs G k 1 * (G 0 * (G (k + 1) + G 1))) -
      Zs G k 1 * (G (k + 1) ^ 2 + G (k + 1) * G 1 + G 1 ^ 2) := by
  rw [two_mul_win_zero G hG, psi_split, Zs_zero, Zs_one]

/-- Consequence A (first half). -/
lemma dvd_two_win_of (m : ℤ) (h0 : m ∣ Zs G k 0) (h1 : m ∣ Zs G k 1) : m ∣ 2 * win G k 0 := by
  rw [two_win_split G hG]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left h0 _)
    (dvd_mul_of_dvd_left h1 _)) _) (dvd_mul_of_dvd_left h1 _)

/-- Consequence A. -/
lemma windows_of_dvd_Z (q : ℤ) (hq2 : IsCoprime q 2) (h0 : q ∣ Zs G k 0) (h1 : q ∣ Zs G k 1) :
    ∀ n, q ∣ win G k n :=
  (dvd_all_win_iff G k q).mpr ⟨hq2.dvd_of_dvd_mul_left (dvd_two_win_of G hG k q h0 h1),
    fun n => D_dvd_of_Z G k q n (dvd_Zs_all G hG k q h0 h1 n)⟩

/-- §3.3 (⇐): if `3 ∣ Z₀, Z₁` and `3^f ∣ Z₀, Z₁` then `3^(f+1)` divides every window. -/
lemma windows_three (f : ℕ) (h30 : (3 : ℤ) ∣ Zs G k 0) (h31 : (3 : ℤ) ∣ Zs G k 1)
    (hf0 : (3 : ℤ) ^ f ∣ Zs G k 0) (hf1 : (3 : ℤ) ^ f ∣ Zs G k 1) :
    ∀ n, (3 : ℤ) ^ (f + 1) ∣ win G k n := by
  refine (dvd_all_win_iff G k _).mpr ⟨?_, fun n => ?_⟩
  · apply (isCoprime_three_two (f + 1)).dvd_of_dvd_mul_left
    rw [two_win_split G hG]
    have hC : G (k + 1) ^ 2 + G (k + 1) * G 1 + G 1 ^ 2
        = 3 * G 1 ^ 2 + 3 * G 1 * Zs G k 1 + Zs G k 1 ^ 2 := by rw [Zs_one]; ring
    rw [hC]
    apply dvd_sub
    · rw [pow_succ, mul_comm]
      exact mul_dvd_mul_left 3 (dvd_add (dvd_mul_of_dvd_left hf0 _) (dvd_mul_of_dvd_left hf1 _))
    · rw [pow_succ]; exact mul_dvd_mul hf1 (three_dvd_Q _ _ h31)
  · rw [D_eq, cube_diff, pow_succ]
    exact mul_dvd_mul (dvd_Zs_all G hG k _ hf0 hf1 n)
      (three_dvd_Q _ _ (dvd_Zs_all G hG k 3 h30 h31 n))

/-- Lemma 7. -/
lemma two_adic_W0 (e : ℕ) (he : 1 ≤ e) (h0 : (2 : ℤ) ^ e ∣ Zs G k 0) (h1 : (2 : ℤ) ^ e ∣ Zs G k 1)
    (ha0 : (2 : ℤ) ∣ 3 * G 1 ^ 2 - 9 * G 0 ^ 2 - 1) (ha1 : (2 : ℤ) ∣ 6 * G 0 * G 1 - 3 * G 1 ^ 2 - 1) :
    (2 : ℤ) ^ e ∣ win G k 0 ↔ (2 : ℤ) ^ (e + 1) ∣ Zs G k 0 + Zs G k 1 := by
  have step : (2 : ℤ) ^ e ∣ win G k 0 ↔ (2 : ℤ) ^ (e + 1) ∣ 2 * win G k 0 := by
    rw [pow_succ, mul_comm _ (2 : ℤ)]
    exact (mul_dvd_mul_iff_left (by norm_num)).symm
  rw [step]
  apply dvd_congr_sub
  have hx : G k = G 0 + Zs G k 0 := by rw [Zs_zero]; ring
  have hx' : G (k + 1) = G 1 + Zs G k 1 := by rw [Zs_one]; ring
  have key : 2 * win G k 0 - (Zs G k 0 + Zs G k 1) =
      (3 * G 1 ^ 2 - 9 * G 0 ^ 2 - 1) * Zs G k 0 + (6 * G 0 * G 1 - 3 * G 1 ^ 2 - 1) * Zs G k 1 +
        Zs G k 0 * Zs G k 0 * (-9 * G 0 - 3 * Zs G k 0) +
        Zs G k 0 * Zs G k 1 * (6 * G 1 + 3 * Zs G k 1) +
        Zs G k 1 * Zs G k 1 * (3 * G 0 - 3 * G 1 - Zs G k 1) := by
    rw [two_mul_win_zero G hG, hx, hx']; unfold Psi; ring
  rw [key]
  have l0 : (2 : ℤ) ^ (e + 1) ∣ (3 * G 1 ^ 2 - 9 * G 0 ^ 2 - 1) * Zs G k 0 := by
    rw [pow_succ, mul_comm _ (2 : ℤ)]; exact mul_dvd_mul ha0 h0
  have l1 : (2 : ℤ) ^ (e + 1) ∣ (6 * G 0 * G 1 - 3 * G 1 ^ 2 - 1) * Zs G k 1 := by
    rw [pow_succ, mul_comm _ (2 : ℤ)]; exact mul_dvd_mul ha1 h1
  exact dvd_add (dvd_add (dvd_add (dvd_add l0 l1)
    (dvd_mul_of_dvd_left (two_pow_sq_dvd e he h0 h0) _))
    (dvd_mul_of_dvd_left (two_pow_sq_dvd e he h0 h1) _))
    (dvd_mul_of_dvd_left (two_pow_sq_dvd e he h1 h1) _)

/-- Lemma 8. -/
lemma two_adic_Z0 (e : ℕ) (he : 1 ≤ e) (hk : Even k) (h0 : (2 : ℤ) ^ e ∣ Zs G k 0)
    (h1 : (2 : ℤ) ^ e ∣ Zs G k 1) (hb0 : ¬ (2 : ℤ) ∣ -G 1 - 2 * G 0) (hb1 : (2 : ℤ) ∣ 2 * G 1 - G 0) :
    (2 : ℤ) ^ (e + 1) ∣ Zs G k 0 := by
  have hinv := inv_k G hG k
  rw [hk.neg_one_pow, one_mul] at hinv
  have hx : G k = G 0 + Zs G k 0 := by rw [Zs_zero]; ring
  have hx' : G (k + 1) = G 1 + Zs G k 1 := by rw [Zs_one]; ring
  rw [hx, hx'] at hinv
  have key : (-G 1 - 2 * G 0) * Zs G k 0 =
      -((2 * G 1 - G 0) * Zs G k 1 + (Zs G k 1 * Zs G k 1 - Zs G k 0 * Zs G k 1 - Zs G k 0 * Zs G k 0)) := by
    unfold cInv at hinv; linear_combination hinv
  have hd : (2 : ℤ) ^ (e + 1) ∣ (-G 1 - 2 * G 0) * Zs G k 0 := by
    rw [key]
    refine dvd_neg.mpr (dvd_add ?_ (dvd_sub (dvd_sub ?_ ?_) ?_))
    · rw [pow_succ, mul_comm _ (2 : ℤ)]; exact mul_dvd_mul hb1 h1
    · exact two_pow_sq_dvd e he h1 h1
    · exact two_pow_sq_dvd e he h0 h1
    · exact two_pow_sq_dvd e he h0 h0
  exact (coprime_pow_of_not_dvd Int.prime_two hb0 (e + 1)).dvd_of_dvd_mul_left hd

end Seeds

lemma isCoprime_prime_of_ne {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (e f : ℕ) :
    IsCoprime ((p : ℤ) ^ e) ((r : ℤ) ^ f) :=
  (Nat.Coprime.isCoprime ((Nat.coprime_primes hp hr).mpr hne)).pow

/-- The generic prime-power theorem (§3), with the sequence-specific facts as hypotheses. -/
theorem pp_main (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ) (g : ℤ)
    (hg : ∀ m, m ∣ g ↔ m ∣ Zs G k 0 ∧ m ∣ Zs G k 1)
    (hbig : ∀ p e : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → 1 ≤ e →
      (∀ n, (p : ℤ) ^ e ∣ G (n + k) ^ 3 - G n ^ 3) → (p : ℤ) ^ e ∣ g)
    (h3 : ∀ e : ℕ, 1 ≤ e → (∀ n, (3 : ℤ) ^ e ∣ G (n + k) ^ 3 - G n ^ 3) →
      (3 : ℤ) ∣ g ∧ (3 : ℤ) ^ (e - 1) ∣ g)
    (h2 : ∀ e : ℕ, (∀ n, (2 : ℤ) ^ e ∣ G (n + k) ^ 3 - G n ^ 3) → (2 : ℤ) ^ e ∣ g)
    (L6i : (2 : ℤ) ∣ g ↔ 3 ∣ k) (L6ii : (3 : ℤ) ∣ g ↔ 8 ∣ k)
    (L6iii : k % 6 = 3 → ¬ (4 : ℤ) ∣ Zs G k 0 ∧ (4 : ℤ) ∣ Zs G k 0 + Zs G k 1)
    (ha0 : (2 : ℤ) ∣ 3 * G 1 ^ 2 - 9 * G 0 ^ 2 - 1) (ha1 : (2 : ℤ) ∣ 6 * G 0 * G 1 - 3 * G 1 ^ 2 - 1)
    (hb0 : ¬ (2 : ℤ) ∣ -G 1 - 2 * G 0) (hb1 : (2 : ℤ) ∣ 2 * G 1 - G 0)
    (p e : ℕ) (hp : p.Prime) :
    (∀ n, (p : ℤ) ^ e ∣ win G k n) ↔
      (p : ℤ) ^ e * 2 ^ (if 6 ∣ k then 1 else 0) ∣ g * 3 ^ (if 8 ∣ k then 1 else 0) := by
  -- `2 ^ j ∣ g`
  have h2j : (2 : ℤ) ^ (if 6 ∣ k then 1 else 0) ∣ g := by
    split_ifs with h6
    · simpa using L6i.mpr (dvd_trans (by norm_num) h6)
    · simp
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero, one_mul, isUnit_one, IsUnit.dvd, implies_true, true_iff]
    exact dvd_mul_of_dvd_left h2j _
  have hW := dvd_all_win_iff G k
  by_cases hp2 : p = 2
  · subst hp2
    push_cast
    -- RHS ↔ 2^(e+j) ∣ g
    have hR : (2 : ℤ) ^ e * 2 ^ (if 6 ∣ k then 1 else 0) ∣ g * 3 ^ (if 8 ∣ k then 1 else 0) ↔
        (2 : ℤ) ^ e * 2 ^ (if 6 ∣ k then 1 else 0) ∣ g := by
      rw [← pow_add]
      exact ⟨fun h => (isCoprime_prime_of_ne Nat.prime_two Nat.prime_three (by norm_num) _ _
        |> fun c => by exact_mod_cast c.dvd_of_dvd_mul_right h), fun h => dvd_mul_of_dvd_left h _⟩
    rw [hR, hW]
    constructor
    · rintro ⟨hW0, hD⟩
      have hg2 := (hg _).mp (h2 e hD)
      have h7 := (two_adic_W0 G hG k e he hg2.1 hg2.2 ha0 ha1).mp hW0
      rcases Nat.even_or_odd k with hk | hk
      · have hz0 := two_adic_Z0 G hG k e he hk hg2.1 hg2.2 hb0 hb1
        have hz1 : (2 : ℤ) ^ (e + 1) ∣ Zs G k 1 := by simpa using dvd_sub h7 hz0
        have hge : (2 : ℤ) ^ (e + 1) ∣ g := (hg _).mpr ⟨hz0, hz1⟩
        have h3k : 3 ∣ k := L6i.mp (dvd_trans (dvd_pow_self 2 (by omega)) hge)
        have h6 : 6 ∣ k := by
          obtain ⟨r, hr⟩ := hk; omega
        simpa [h6, pow_succ] using hge
      · have h6 : ¬ 6 ∣ k := by
          intro h; obtain ⟨r, hr⟩ := hk; omega
        simpa [h6] using (hg _).mpr hg2
    · intro hR'
      by_cases h6 : 6 ∣ k
      · simp only [h6, if_true, pow_one] at hR'
        rw [← pow_succ] at hR'
        have hz := (hg _).mp hR'
        have he' : (2 : ℤ) ^ e ∣ (2 : ℤ) ^ (e + 1) := pow_dvd_pow 2 (by omega)
        have hz0 := dvd_trans he' hz.1
        have hz1 := dvd_trans he' hz.2
        exact ⟨(two_adic_W0 G hG k e he hz0 hz1 ha0 ha1).mpr (dvd_add hz.1 hz.2),
          fun n => D_dvd_of_Z G k _ n (dvd_Zs_all G hG k _ hz0 hz1 n)⟩
      · simp only [h6, if_false, pow_zero, mul_one] at hR'
        have hz := (hg _).mp hR'
        have h3k : 3 ∣ k := L6i.mp (dvd_trans (dvd_pow_self 2 (by omega)) hR')
        have hk6 : k % 6 = 3 := by omega
        obtain ⟨hn4, h4⟩ := L6iii hk6
        have he1 : e = 1 := by
          by_contra hne
          exact hn4 (dvd_trans (by
            rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) hz.1)
        subst he1
        exact ⟨(two_adic_W0 G hG k 1 le_rfl hz.1 hz.2 ha0 ha1).mpr (by simpa using h4),
          fun n => D_dvd_of_Z G k _ n (dvd_Zs_all G hG k _ hz.1 hz.2 n)⟩
  have cop2 : IsCoprime ((p : ℤ) ^ e) ((2 : ℤ) ^ (if 6 ∣ k then 1 else 0)) := by
    exact_mod_cast isCoprime_prime_of_ne hp Nat.prime_two hp2 e _
  -- RHS ↔ p^e ∣ g * 3^i
  have hR : (p : ℤ) ^ e * 2 ^ (if 6 ∣ k then 1 else 0) ∣ g * 3 ^ (if 8 ∣ k then 1 else 0) ↔
      (p : ℤ) ^ e ∣ g * 3 ^ (if 8 ∣ k then 1 else 0) :=
    ⟨fun h => dvd_trans (dvd_mul_right _ _) h,
      fun h => cop2.mul_dvd h (dvd_mul_of_dvd_left h2j _)⟩
  rw [hR]
  by_cases hp3 : p = 3
  · subst hp3
    push_cast
    constructor
    · intro hall
      have hD := ((hW _).mp hall).2
      obtain ⟨h3g, h3e⟩ := h3 e he hD
      have h8 := L6ii.mp h3g
      simp only [h8, if_true, pow_one]
      rw [show e = (e - 1) + 1 by omega, pow_succ]
      exact mul_dvd_mul h3e dvd_rfl
    · intro hR'
      by_cases h8 : 8 ∣ k
      · simp only [h8, if_true, pow_one] at hR'
        have h3g := L6ii.mpr h8
        rw [show e = (e - 1) + 1 by omega, pow_succ] at hR'
        have h3e : (3 : ℤ) ^ (e - 1) ∣ g := (mul_dvd_mul_iff_right (by norm_num)).mp hR'
        have hz3 := (hg _).mp h3g
        intro n
        rcases Nat.lt_or_ge e 2 with hlt | hge
        · have hall := windows_three G hG k 1 hz3.1 hz3.2 (by simpa using hz3.1) (by simpa using hz3.2) n
          exact dvd_trans (pow_dvd_pow 3 (by omega)) hall
        · have hz := (hg _).mp h3e
          have hall := windows_three G hG k (e - 1) hz3.1 hz3.2 hz.1 hz.2 n
          rwa [show e - 1 + 1 = e by omega] at hall
      · simp only [h8, if_false, pow_zero, mul_one] at hR'
        exact absurd (L6ii.mp (dvd_trans (dvd_pow_self 3 (by omega)) hR')) h8
  · have cop3 : IsCoprime ((p : ℤ) ^ e) ((3 : ℤ) ^ (if 8 ∣ k then 1 else 0)) := by
      exact_mod_cast isCoprime_prime_of_ne hp Nat.prime_three hp3 e _
    have hR2 : (p : ℤ) ^ e ∣ g * 3 ^ (if 8 ∣ k then 1 else 0) ↔ (p : ℤ) ^ e ∣ g :=
      ⟨fun h => cop3.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩
    rw [hR2]
    constructor
    · intro hall
      exact hbig p e hp hp2 hp3 he ((hW _).mp hall).2
    · intro hpg
      have hz := (hg _).mp hpg
      have cop : IsCoprime ((p : ℤ) ^ e) 2 := by
        simpa using isCoprime_prime_of_ne hp Nat.prime_two hp2 e 1
      exact windows_of_dvd_Z G hG k _ cop hz.1 hz.2

/-- From the prime-power statement to every divisor `d` (natural-number form). -/
theorem nat_main (S : ℕ → ℕ) (b j i : ℕ)
    (hS : ∀ p e : ℕ, p.Prime → ((∀ n, p ^ e ∣ S n) ↔ p ^ e * 2 ^ j ∣ b * 3 ^ i))
    (hdiv : 2 ^ j ∣ b * 3 ^ i) (d : ℕ) :
    (∀ n, d ∣ S n) ↔ d ∣ b * 3 ^ i / 2 ^ j := by
  have hN : ∀ p e : ℕ, p ^ e ∣ b * 3 ^ i / 2 ^ j ↔ p ^ e * 2 ^ j ∣ b * 3 ^ i := by
    intro p e
    conv_rhs => rw [← Nat.div_mul_cancel hdiv]
    exact (Nat.mul_dvd_mul_iff_right (by positivity)).symm
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  constructor
  · intro h p e hp hpe
    rw [hN, ← hS p e hp]
    exact fun n => (Nat.dvd_iff_prime_pow_dvd_dvd (S n) d).mp (h n) p e hp hpe
  · intro h n
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hpe
    exact ((hS p e hp).mpr ((hN p e).mp (h p e hp hpe))) n

/-! ## Part 3: helpers shared by the two sequences -/

lemma int_dvd_natgcd (m : ℤ) (a b : ℕ) :
    m ∣ ((Nat.gcd a b : ℕ) : ℤ) ↔ m ∣ (a : ℤ) ∧ m ∣ (b : ℤ) := by
  simp only [Int.dvd_natCast, Nat.dvd_gcd_iff]

lemma res_iff (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (P : ℕ) (m : ℤ)
    (h0 : m ∣ G (0 + P) - G 0) (h1 : m ∣ G (1 + P) - G 1) (k j : ℕ) :
    m ∣ Zs G k j ↔ m ∣ G (k % P + j) - G j := by
  apply dvd_congr_sub
  have := mod_reduce G hG P m h0 h1 k j
  unfold Zs; rw [Nat.add_comm j k]; convert this using 1; ring

lemma coprime_six {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (e : ℕ) :
    IsCoprime ((p : ℤ) ^ e) 6 := by
  have hn : ¬ p ∣ 6 := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 3 by simpa using h) with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    · exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
  have := (Nat.Coprime.isCoprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hn)).pow_left (m := e)
  simpa using this

lemma coprime_five {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (e : ℕ) : IsCoprime ((p : ℤ) ^ e) 5 := by
  have := isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 5) h5 e 1
  simpa using this

lemma not_dvd_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e) :
    ¬ (p : ℤ) ^ e ∣ 2 := by
  intro h
  have h' : (p : ℤ) ∣ ((2 : ℕ) : ℤ) :=
    dvd_trans (dvd_pow_self (p : ℤ) (show e ≠ 0 by omega)) (by simpa using h)
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h'))

/-- Window sums of the plain sequence: `Σ_{i<k} G(n+i) = Z_{n+1}` (Guyer–Mbirika, Thm 3.1). -/
lemma plain_window (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k n : ℕ) :
    ∑ i ∈ Ico n (n + k), G i = Zs G k (n + 1) := by
  rw [sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_left]
  induction k with
  | zero => simp [Zs]
  | succ k ih =>
    rw [sum_range_succ, ih]
    unfold Zs
    rw [show n + 1 + (k + 1) = (n + k) + 2 by ring, hG (n + k), show n + 1 + k = n + k + 1 by ring]
    ring

lemma plain_iff (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ) (m : ℤ) :
    (∀ n, m ∣ ∑ i ∈ Ico n (n + k), G i) ↔ m ∣ Zs G k 1 ∧ m ∣ Zs G k 2 := by
  simp only [plain_window G hG]
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h1, h2⟩ n
    have h0 : m ∣ Zs G k 0 := by
      have := dvd_sub h2 h1; rwa [Zs_two G hG, add_sub_cancel_right] at this
    exact dvd_Zs_all G hG k m h0 h1 (n + 1)

/-! ## Part 4: Fibonacci numbers -/

/-- Fibonacci numbers as integers. -/
def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)

lemma F_rec (n : ℕ) : F (n + 2) = F n + F (n + 1) := by simp [F, Nat.fib_add_two]

/-- Guyer–Mbirika's `F(k) = gcd(F_{k+1} − 1, F_{k+2} − 1)` (their Corollary 3.2). -/
def baseF (k : ℕ) : ℕ := Nat.gcd (Nat.fib (k + 1) - 1) (Nat.fib (k + 2) - 1)

lemma F_hg' (k : ℕ) (m : ℤ) : m ∣ (baseF k : ℤ) ↔ m ∣ Zs F k 1 ∧ m ∣ Zs F k 2 := by
  have h1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
  have e1 : Zs F k 1 = ((Nat.fib (k + 1) - 1 : ℕ) : ℤ) := by
    simp [Zs, F, Nat.cast_sub h1, Nat.add_comm 1 k]
  have e2 : Zs F k 2 = ((Nat.fib (k + 2) - 1 : ℕ) : ℤ) := by
    simp [Zs, F, Nat.cast_sub h2, Nat.add_comm 2 k]
  rw [e1, e2]; exact int_dvd_natgcd m _ _

lemma F_hg (k : ℕ) (m : ℤ) : m ∣ (baseF k : ℤ) ↔ m ∣ Zs F k 0 ∧ m ∣ Zs F k 1 := by
  rw [F_hg', Zs_two F F_rec k]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using dvd_sub h2 h1, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨h1, dvd_add h0 h1⟩

/-- Guyer–Mbirika, Corollary 3.2, re-proved: `baseF k` is the gcd of all sums of `k`
consecutive Fibonacci numbers. -/
theorem fib_window_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i) ↔ d ∣ baseF k := by
  have h := plain_iff F F_rec k d
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + k), Nat.fib i : ℕ) : ℤ) = ∑ i ∈ Ico n (n + k), F i := by
    intro n; simp [F]
  rw [← Int.natCast_dvd_natCast, F_hg', ← h]
  simp only [← hc, Int.natCast_dvd_natCast]

lemma F_L6i (k : ℕ) : (2 : ℤ) ∣ (baseF k : ℤ) ↔ 3 ∣ k := by
  have p0 : (2 : ℤ) ∣ F (0 + 3) - F 0 := by norm_num [F]
  have p1 : (2 : ℤ) ∣ F (1 + 3) - F 1 := by norm_num [F]
  rw [F_hg, res_iff F F_rec 3 2 p0 p1 k 0, res_iff F F_rec 3 2 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 3 > 0 by norm_num)
  generalize k % 3 = r at hr ⊢
  interval_cases r <;> norm_num [F]

lemma F_L6ii (k : ℕ) : (3 : ℤ) ∣ (baseF k : ℤ) ↔ 8 ∣ k := by
  have p0 : (3 : ℤ) ∣ F (0 + 8) - F 0 := by norm_num [F]
  have p1 : (3 : ℤ) ∣ F (1 + 8) - F 1 := by norm_num [F]
  rw [F_hg, res_iff F F_rec 8 3 p0 p1 k 0, res_iff F F_rec 8 3 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 8 > 0 by norm_num)
  generalize k % 8 = r at hr ⊢
  interval_cases r <;> norm_num [F]

lemma F_L6iii (k : ℕ) (hk : k % 6 = 3) : ¬ (4 : ℤ) ∣ Zs F k 0 ∧ (4 : ℤ) ∣ Zs F k 0 + Zs F k 1 := by
  have p0 : (4 : ℤ) ∣ F (0 + 6) - F 0 := by norm_num [F]
  have p1 : (4 : ℤ) ∣ F (1 + 6) - F 1 := by norm_num [F]
  rw [← Zs_two F F_rec k, res_iff F F_rec 6 4 p0 p1 k 0, res_iff F F_rec 6 4 p0 p1 k 2, hk]
  norm_num [F]

/-- §3.1 for Fibonacci: the coefficient argument. -/
lemma F_big (k : ℕ) (q : ℤ) (hq6 : IsCoprime q 6) (hq2 : ¬ q ∣ 2)
    (hD : ∀ n, q ∣ F (n + k) ^ 3 - F n ^ 3) : q ∣ Zs F k 0 ∧ q ∣ Zs F k 1 := by
  have v0 : F 0 = 0 := by simp [F]
  have v1 : F 1 = 1 := by simp [F]
  have v2 : F 2 = 1 := by simp [F]
  have v3 : F 3 = 2 := by norm_num [F]
  have e2 : F (2 + k) = F k + F (k + 1) := by rw [Nat.add_comm 2 k]; exact F_rec k
  have e3 : F (3 + k) = F k + 2 * F (k + 1) := by
    rw [Nat.add_comm 3 k, show k + 3 = (k + 1) + 2 by ring, F_rec (k + 1),
      show k + 1 + 1 = k + 2 by ring, F_rec k]; ring
  have d0 := hD 0
  have d1 := hD 1
  have d2 := hD 2
  have d3 := hD 3
  rw [zero_add, v0] at d0
  rw [Nat.add_comm 1 k, v1] at d1
  rw [e2, v2] at d2
  rw [e3, v3] at d3
  have h6 : q ∣ 6 * (F k * F (k + 1) ^ 2) := by
    have : 6 * (F k * F (k + 1) ^ 2) = ((F k + 2 * F (k + 1)) ^ 3 - 2 ^ 3) + (F k ^ 3 - 0 ^ 3)
        - 6 * (F (k + 1) ^ 3 - 1 ^ 3) - 2 * ((F k + F (k + 1)) ^ 3 - 1 ^ 3) := by ring
    rw [this]
    exact dvd_sub (dvd_sub (dvd_add d3 d0) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have hxx := hq6.dvd_of_dvd_mul_left h6
  have hx : q ∣ F k := by
    have : F k = F (k + 1) * (F k * F (k + 1) ^ 2) - F k * (F (k + 1) ^ 3 - 1 ^ 3) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hxx _) (dvd_mul_of_dvd_right d1 _)
  have hinv := inv_k F F_rec k
  rw [v0, v1] at hinv
  unfold cInv at hinv
  have hsq : q ∣ F k * F (k + 1) + F k ^ 2 :=
    dvd_add (dvd_mul_of_dvd_left hx _) (by rw [sq]; exact dvd_mul_of_dvd_left hx _)
  refine ⟨by rw [Zs_zero, v0, sub_zero]; exact hx, ?_⟩
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow] at hinv
    have h1 : q ∣ F (k + 1) ^ 2 - 1 := by
      have : F (k + 1) ^ 2 - 1 = F k * F (k + 1) + F k ^ 2 := by linarith
      rw [this]; exact hsq
    rw [Zs_one, v1]
    have : F (k + 1) - 1 = -(F (k + 1) * (F (k + 1) ^ 2 - 1)) + (F (k + 1) ^ 3 - 1 ^ 3) := by ring
    rw [this]; exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right h1 _)) d1
  · exfalso
    rw [ho.neg_one_pow] at hinv
    have h1 : q ∣ F (k + 1) ^ 2 + 1 := by
      have : F (k + 1) ^ 2 + 1 = F k * F (k + 1) + F k ^ 2 := by linarith
      rw [this]; exact hsq
    have h2 : q ∣ F (k + 1) + 1 := by
      have : F (k + 1) + 1 = F (k + 1) * (F (k + 1) ^ 2 + 1) - (F (k + 1) ^ 3 - 1 ^ 3) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) d1
    apply hq2
    have : (2 : ℤ) = (F (k + 1) ^ 2 + 1) - (F (k + 1) + 1) * (F (k + 1) - 1) := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

lemma F_h3 (k e : ℕ) (he : 1 ≤ e) (hD : ∀ n, (3 : ℤ) ^ e ∣ F (n + k) ^ 3 - F n ^ 3) :
    (3 : ℤ) ∣ (baseF k : ℤ) ∧ (3 : ℤ) ^ (e - 1) ∣ (baseF k : ℤ) := by
  have a1 := V3 (F 1) (Zs F k 1) (by norm_num [F]) e he (by have := hD 1; rwa [D_eq] at this)
  have a2 := V3 (F 2) (Zs F k 2) (by norm_num [F]) e he (by have := hD 2; rwa [D_eq] at this)
  exact ⟨(F_hg' k 3).mpr ⟨a1.1, a2.1⟩, (F_hg' k _).mpr ⟨a1.2, a2.2⟩⟩

lemma F_h2 (k e : ℕ) (hD : ∀ n, (2 : ℤ) ^ e ∣ F (n + k) ^ 3 - F n ^ 3) :
    (2 : ℤ) ^ e ∣ (baseF k : ℤ) := by
  have a1 := (V2 (F 1) (Zs F k 1) (by norm_num [F]) e).mp (by have := hD 1; rwa [D_eq] at this)
  have a2 := (V2 (F 2) (Zs F k 2) (by norm_num [F]) e).mp (by have := hD 2; rwa [D_eq] at this)
  exact (F_hg' k _).mpr ⟨a1, a2⟩

theorem fib_pp (k p e : ℕ) (hp : p.Prime) :
    (∀ n, (p : ℤ) ^ e ∣ win F k n) ↔
      (p : ℤ) ^ e * 2 ^ (if 6 ∣ k then 1 else 0) ∣ (baseF k : ℤ) * 3 ^ (if 8 ∣ k then 1 else 0) :=
  pp_main F F_rec k _ (F_hg k)
    (fun p e hp h2 h3 he hD => (F_hg k _).mpr
      (F_big k _ (coprime_six hp h2 h3 e) (not_dvd_two hp h2 he) hD))
    (F_h3 k) (F_h2 k) (F_L6i k) (F_L6ii k) (F_L6iii k)
    (by norm_num [F]) (by norm_num [F]) (by norm_num [F]) (by norm_num [F]) p e hp

/-- **Main theorem (Fibonacci).** For every `k`, a natural number `d` divides every sum of `k`
consecutive Fibonacci cubes `F_n³ + ⋯ + F_{n+k-1}³` (`n ≥ 0`) iff `d` divides
`F(k) · 3^[8 ∣ k] / 2^[6 ∣ k]`, where `F(k) = gcd(F_{k+1} − 1, F_{k+2} − 1)`.
In other words the gcd of all these sums is `F(k) · 3^[8 ∣ k] / 2^[6 ∣ k]`. -/
theorem fib_cubes_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 3) ↔
      d ∣ baseF k * 3 ^ (if 8 ∣ k then 1 else 0) / 2 ^ (if 6 ∣ k then 1 else 0) := by
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 3 : ℕ) : ℤ) = win F k n := by
    intro n; simp [win, F]
  apply nat_main _ (baseF k) _ _ _ _ d
  · intro p e hp
    have h := fib_pp k p e hp
    constructor
    · intro hn
      have h' : ∀ n, (p : ℤ) ^ e ∣ win F k n := fun n => by rw [← hc]; exact_mod_cast hn n
      exact_mod_cast h.mp h'
    · intro hb n
      have := h.mpr (by exact_mod_cast hb) n
      rw [← hc] at this; exact_mod_cast this
  · by_cases h6 : 6 ∣ k
    · have : (2 : ℤ) ∣ (baseF k : ℤ) := (F_L6i k).mpr (dvd_trans (by norm_num) h6)
      simp only [h6, if_true, pow_one]
      exact dvd_mul_of_dvd_left (by exact_mod_cast this) _
    · simp [h6]

/-- The division in `fib_cubes_gcd` is exact. -/
theorem fib_formula_exact (k : ℕ) : 2 ^ (if 6 ∣ k then 1 else 0) ∣ baseF k := by
  split_ifs with h6
  · have : (2 : ℤ) ∣ (baseF k : ℤ) := (F_L6i k).mpr (dvd_trans (by norm_num) h6)
    exact_mod_cast this
  · simp

/-! ## Part 5: Lucas numbers -/

/-- Lucas numbers `L₀ = 2, L₁ = 1, L_{n+2} = L_n + L_{n+1}`. Mathlib has no Lucas numbers, so
they are defined here; `luc_succ_eq` checks agreement with `L_{n+1} = F_n + F_{n+2}`. -/
def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc n + luc (n + 1)

theorem luc_succ_eq (n : ℕ) : luc (n + 1) = Nat.fib n + Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n + 2 =>
      have h1 := ih n (by omega)
      have h2 : luc (n + 2) = Nat.fib (n + 1) + Nat.fib (n + 3) := ih (n + 1) (by omega)
      have f1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
      have f3 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
      show luc (n + 3) = Nat.fib (n + 2) + Nat.fib (n + 4)
      have l : luc (n + 3) = luc (n + 1) + luc (n + 2) := rfl
      rw [l, h1, h2, f3]; omega

lemma luc_zero : luc 0 = 2 := rfl

/-- Lucas numbers as integers. -/
def L (n : ℕ) : ℤ := (luc n : ℤ)

lemma L_rec (n : ℕ) : L (n + 2) = L n + L (n + 1) := by simp [L, luc]

lemma luc_bounds (n : ℕ) : 1 ≤ luc (n + 1) ∧ 3 ≤ luc (n + 2) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have : luc (n + 1 + 2) = luc (n + 1) + luc (n + 2) := rfl
    exact ⟨show 1 ≤ luc (n + 2) by omega, by rw [this]; omega⟩

/-- Guyer–Mbirika's `L(k) = gcd(L_{k+1} − 1, L_{k+2} − 3)` (their Corollary 3.3). -/
def baseL (k : ℕ) : ℕ := Nat.gcd (luc (k + 1) - 1) (luc (k + 2) - 3)

lemma L_hg' (k : ℕ) (m : ℤ) : m ∣ (baseL k : ℤ) ↔ m ∣ Zs L k 1 ∧ m ∣ Zs L k 2 := by
  obtain ⟨h1, h2⟩ := luc_bounds k
  have v1 : L 1 = 1 := rfl
  have v2 : L 2 = 3 := rfl
  have e1 : Zs L k 1 = ((luc (k + 1) - 1 : ℕ) : ℤ) := by
    rw [Zs_one, v1, Nat.cast_sub h1]; rfl
  have e2 : Zs L k 2 = ((luc (k + 2) - 3 : ℕ) : ℤ) := by
    rw [Zs, v2, Nat.cast_sub h2, Nat.add_comm 2 k]; rfl
  rw [e1, e2]; exact int_dvd_natgcd m _ _

lemma L_hg (k : ℕ) (m : ℤ) : m ∣ (baseL k : ℤ) ↔ m ∣ Zs L k 0 ∧ m ∣ Zs L k 1 := by
  rw [L_hg', Zs_two L L_rec k]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using dvd_sub h2 h1, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨h1, dvd_add h0 h1⟩

/-- Guyer–Mbirika, Corollary 3.3, re-proved: `baseL k` is the gcd of all sums of `k`
consecutive Lucas numbers. -/
theorem luc_window_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), luc i) ↔ d ∣ baseL k := by
  have h := plain_iff L L_rec k d
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + k), luc i : ℕ) : ℤ) = ∑ i ∈ Ico n (n + k), L i := by
    intro n; simp [L]
  rw [← Int.natCast_dvd_natCast, L_hg', ← h]
  simp only [← hc, Int.natCast_dvd_natCast]

lemma L_L6i (k : ℕ) : (2 : ℤ) ∣ (baseL k : ℤ) ↔ 3 ∣ k := by
  have p0 : (2 : ℤ) ∣ L (0 + 3) - L 0 := by norm_num [L, luc]
  have p1 : (2 : ℤ) ∣ L (1 + 3) - L 1 := by norm_num [L, luc]
  rw [L_hg, res_iff L L_rec 3 2 p0 p1 k 0, res_iff L L_rec 3 2 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 3 > 0 by norm_num)
  generalize k % 3 = r at hr ⊢
  interval_cases r <;> norm_num [L, luc]

lemma L_L6ii (k : ℕ) : (3 : ℤ) ∣ (baseL k : ℤ) ↔ 8 ∣ k := by
  have p0 : (3 : ℤ) ∣ L (0 + 8) - L 0 := by norm_num [L, luc]
  have p1 : (3 : ℤ) ∣ L (1 + 8) - L 1 := by norm_num [L, luc]
  rw [L_hg, res_iff L L_rec 8 3 p0 p1 k 0, res_iff L L_rec 8 3 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 8 > 0 by norm_num)
  generalize k % 8 = r at hr ⊢
  interval_cases r <;> norm_num [L, luc]

lemma L_L6iii (k : ℕ) (hk : k % 6 = 3) : ¬ (4 : ℤ) ∣ Zs L k 0 ∧ (4 : ℤ) ∣ Zs L k 0 + Zs L k 1 := by
  have p0 : (4 : ℤ) ∣ L (0 + 6) - L 0 := by norm_num [L, luc]
  have p1 : (4 : ℤ) ∣ L (1 + 6) - L 1 := by norm_num [L, luc]
  rw [← Zs_two L L_rec k, res_iff L L_rec 6 4 p0 p1 k 0, res_iff L L_rec 6 4 p0 p1 k 2, hk]
  norm_num [L, luc]

/-- §3.1 for Lucas (primes `p ≥ 7`): the coefficient argument. -/
lemma L_big (k : ℕ) (q : ℤ) (hq6 : IsCoprime q 6) (hq5 : IsCoprime q 5) (hq2 : ¬ q ∣ 2)
    (hD : ∀ n, q ∣ L (n + k) ^ 3 - L n ^ 3) : q ∣ Zs L k 0 ∧ q ∣ Zs L k 1 := by
  have v0 : L 0 = 2 := rfl
  have v1 : L 1 = 1 := rfl
  have v2 : L 2 = 3 := rfl
  have v3 : L 3 = 4 := rfl
  have e2 : L (2 + k) = L k + L (k + 1) := by rw [Nat.add_comm 2 k]; exact L_rec k
  have e3 : L (3 + k) = L k + 2 * L (k + 1) := by
    rw [Nat.add_comm 3 k, show k + 3 = (k + 1) + 2 by ring, L_rec (k + 1),
      show k + 1 + 1 = k + 2 by ring, L_rec k]; ring
  have d0 := hD 0
  have d1 := hD 1
  have d2 := hD 2
  have d3 := hD 3
  rw [zero_add, v0] at d0
  rw [Nat.add_comm 1 k, v1] at d1
  rw [e2, v2] at d2
  rw [e3, v3] at d3
  have h6 : q ∣ 6 * (L k * L (k + 1) ^ 2 - 2) := by
    have : 6 * (L k * L (k + 1) ^ 2 - 2) = ((L k + 2 * L (k + 1)) ^ 3 - 4 ^ 3) + (L k ^ 3 - 2 ^ 3)
        - 6 * (L (k + 1) ^ 3 - 1 ^ 3) - 2 * ((L k + L (k + 1)) ^ 3 - 3 ^ 3) := by ring
    rw [this]
    exact dvd_sub (dvd_sub (dvd_add d3 d0) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have hxx := hq6.dvd_of_dvd_mul_left h6
  have ht : q ∣ L k - 2 * L (k + 1) := by
    have : L k - 2 * L (k + 1) = L (k + 1) * (L k * L (k + 1) ^ 2 - 2) - L k * (L (k + 1) ^ 3 - 1 ^ 3) := by
      ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hxx _) (dvd_mul_of_dvd_right d1 _)
  have hinv := inv_k L L_rec k
  rw [v0, v1] at hinv
  unfold cInv at hinv
  have hR : q ∣ -(5 * L (k + 1) * (L k - 2 * L (k + 1)) + (L k - 2 * L (k + 1)) ^ 2) :=
    dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right ht _) (by rw [sq]; exact dvd_mul_of_dvd_left ht _))
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow] at hinv
    have h5 : 5 * (L (k + 1) ^ 2 - 1) = -(5 * L (k + 1) * (L k - 2 * L (k + 1)) + (L k - 2 * L (k + 1)) ^ 2) := by
      linear_combination (-1 : ℤ) * hinv
    have h1 : q ∣ L (k + 1) ^ 2 - 1 := hq5.dvd_of_dvd_mul_left (by rw [h5]; exact hR)
    have hx1 : q ∣ L (k + 1) - 1 := by
      have : L (k + 1) - 1 = -(L (k + 1) * (L (k + 1) ^ 2 - 1)) + (L (k + 1) ^ 3 - 1 ^ 3) := by ring
      rw [this]; exact dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right h1 _)) d1
    refine ⟨?_, by rw [Zs_one, v1]; exact hx1⟩
    rw [Zs_zero, v0]
    have : L k - 2 = (L k - 2 * L (k + 1)) + 2 * (L (k + 1) - 1) := by ring
    rw [this]; exact dvd_add ht (dvd_mul_of_dvd_right hx1 _)
  · exfalso
    rw [ho.neg_one_pow] at hinv
    have h5 : 5 * (L (k + 1) ^ 2 + 1) = -(5 * L (k + 1) * (L k - 2 * L (k + 1)) + (L k - 2 * L (k + 1)) ^ 2) := by
      linear_combination (-1 : ℤ) * hinv
    have h1 : q ∣ L (k + 1) ^ 2 + 1 := hq5.dvd_of_dvd_mul_left (by rw [h5]; exact hR)
    have h2 : q ∣ L (k + 1) + 1 := by
      have : L (k + 1) + 1 = L (k + 1) * (L (k + 1) ^ 2 + 1) - (L (k + 1) ^ 3 - 1 ^ 3) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) d1
    apply hq2
    have : (2 : ℤ) = (L (k + 1) ^ 2 + 1) - (L (k + 1) + 1) * (L (k + 1) - 1) := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

/-- §3.2: the prime 5 for Lucas. -/
lemma L_p5 (k e : ℕ) (hD : ∀ n, (5 : ℤ) ^ e ∣ L (n + k) ^ 3 - L n ^ 3) :
    (5 : ℤ) ^ e ∣ (baseL k : ℤ) := by
  have a0 := (V5 (L 0) (Zs L k 0) (by norm_num [L, luc]) e).mp (by have := hD 0; rwa [D_eq] at this)
  have a1 := (V5 (L 1) (Zs L k 1) (by norm_num [L, luc]) e).mp (by have := hD 1; rwa [D_eq] at this)
  exact (L_hg k _).mpr ⟨a0, a1⟩

lemma L_h3 (k e : ℕ) (he : 1 ≤ e) (hD : ∀ n, (3 : ℤ) ^ e ∣ L (n + k) ^ 3 - L n ^ 3) :
    (3 : ℤ) ∣ (baseL k : ℤ) ∧ (3 : ℤ) ^ (e - 1) ∣ (baseL k : ℤ) := by
  have a0 := V3 (L 0) (Zs L k 0) (by norm_num [L, luc]) e he (by have := hD 0; rwa [D_eq] at this)
  have a1 := V3 (L 1) (Zs L k 1) (by norm_num [L, luc]) e he (by have := hD 1; rwa [D_eq] at this)
  exact ⟨(L_hg k 3).mpr ⟨a0.1, a1.1⟩, (L_hg k _).mpr ⟨a0.2, a1.2⟩⟩

lemma L_h2 (k e : ℕ) (hD : ∀ n, (2 : ℤ) ^ e ∣ L (n + k) ^ 3 - L n ^ 3) :
    (2 : ℤ) ^ e ∣ (baseL k : ℤ) := by
  have a1 := (V2 (L 1) (Zs L k 1) (by norm_num [L, luc]) e).mp (by have := hD 1; rwa [D_eq] at this)
  have a2 := (V2 (L 2) (Zs L k 2) (by norm_num [L, luc]) e).mp (by have := hD 2; rwa [D_eq] at this)
  exact (L_hg' k _).mpr ⟨a1, a2⟩

theorem luc_pp (k p e : ℕ) (hp : p.Prime) :
    (∀ n, (p : ℤ) ^ e ∣ win L k n) ↔
      (p : ℤ) ^ e * 2 ^ (if 6 ∣ k then 1 else 0) ∣ (baseL k : ℤ) * 3 ^ (if 8 ∣ k then 1 else 0) :=
  pp_main L L_rec k _ (L_hg k)
    (fun p e hp h2 h3 he hD => by
      by_cases h5 : p = 5
      · subst h5; exact_mod_cast L_p5 k e (by exact_mod_cast hD)
      · exact (L_hg k _).mpr
          (L_big k _ (coprime_six hp h2 h3 e) (coprime_five hp h5 e) (not_dvd_two hp h2 he) hD))
    (L_h3 k) (L_h2 k) (L_L6i k) (L_L6ii k) (L_L6iii k)
    (by norm_num [L, luc]) (by norm_num [L, luc]) (by norm_num [L, luc]) (by norm_num [L, luc]) p e hp

/-- **Main theorem (Lucas).** For every `k`, a natural number `d` divides every sum of `k`
consecutive Lucas cubes `L_n³ + ⋯ + L_{n+k-1}³` (`n ≥ 0`) iff `d` divides
`L(k) · 3^[8 ∣ k] / 2^[6 ∣ k]`, where `L(k) = gcd(L_{k+1} − 1, L_{k+2} − 3)`. -/
theorem luc_cubes_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), luc i ^ 3) ↔
      d ∣ baseL k * 3 ^ (if 8 ∣ k then 1 else 0) / 2 ^ (if 6 ∣ k then 1 else 0) := by
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + k), luc i ^ 3 : ℕ) : ℤ) = win L k n := by
    intro n; simp [win, L]
  apply nat_main _ (baseL k) _ _ _ _ d
  · intro p e hp
    have h := luc_pp k p e hp
    constructor
    · intro hn
      have h' : ∀ n, (p : ℤ) ^ e ∣ win L k n := fun n => by rw [← hc]; exact_mod_cast hn n
      exact_mod_cast h.mp h'
    · intro hb n
      have := h.mpr (by exact_mod_cast hb) n
      rw [← hc] at this; exact_mod_cast this
  · by_cases h6 : 6 ∣ k
    · have : (2 : ℤ) ∣ (baseL k : ℤ) := (L_L6i k).mpr (dvd_trans (by norm_num) h6)
      simp only [h6, if_true, pow_one]
      exact dvd_mul_of_dvd_left (by exact_mod_cast this) _
    · simp [h6]

theorem luc_formula_exact (k : ℕ) : 2 ^ (if 6 ∣ k then 1 else 0) ∣ baseL k := by
  split_ifs with h6
  · have : (2 : ℤ) ∣ (baseL k : ℤ) := (L_L6i k).mpr (dvd_trans (by norm_num) h6)
    exact_mod_cast this
  · simp

/-! ## Sanity checks by evaluation (not part of the proof) -/

example : baseF 24 * 3 ^ (if 8 ∣ 24 then 1 else 0) / 2 ^ (if 6 ∣ 24 then 1 else 0) = 216 := by
  decide
example : baseL 24 * 3 ^ (if 8 ∣ 24 then 1 else 0) / 2 ^ (if 6 ∣ 24 then 1 else 0) = 1080 := by
  decide

end FibCubes

#print axioms FibCubes.fib_cubes_gcd
#print axioms FibCubes.luc_cubes_gcd
#print axioms FibCubes.fib_window_gcd
#print axioms FibCubes.luc_window_gcd
#print axioms FibCubes.luc_succ_eq

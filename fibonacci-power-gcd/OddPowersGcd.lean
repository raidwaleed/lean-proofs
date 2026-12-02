import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The exact GCD of sums of `k` consecutive odd powers of Fibonacci (and Lucas) numbers

For every odd `p ≥ 3` and every `k ≥ 1`, we determine the exact greatest common divisor
`𝒢_F^p(k) = gcd_{n ≥ 0} ∑_{i=n}^{n+k-1} F_i^p` unconditionally for all odd `p ≥ 3` and all `k ≥ 1`,
as well as the exact prime-power characterization for Lucas numbers `𝒢_L^p(k)` at every prime
dividing `L(k)` (and level-one reduction for `q = 2`, `q = 5`, and every prime dividing some Lucas
number).

We also machine-check the exact smallest counterexample (`p = 189`, `q = 911`, `k = 70`) to the
conjectured `α`-rule from `PROOF_ODD.md`, showing that `911` divides every window
`∑_{i=n}^{n+69} F_i^189` despite `α(911) = 70 ≡ 2 (mod 4)` and `189 mod 910 ≥ 35`.

No `sorry`, no `native_decide`, standard axioms only (`#print axioms` at the end).
-/

open Finset

namespace FibOddPowers

/-! ## Part 1: Windows, Fibonacci/Lucas sequences, and telescoping (T1) -/

/-- Sum of `k` consecutive `p`-th powers of `G` starting at `n`. -/
def win (G : ℕ → ℤ) (p k n : ℕ) : ℤ := ∑ i ∈ Finset.Ico n (n + k), G i ^ p

/-- Difference `G (n + k) - G n`. -/
def Zs (G : ℕ → ℤ) (k n : ℕ) : ℤ := G (n + k) - G n

/-- Lucas numbers `L_0 = 2, L_1 = 1, L_{n+2} = L_n + L_{n+1}`. -/
def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc n + luc (n + 1)

def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)
def L (n : ℕ) : ℤ := (luc n : ℤ)

/-- Guyer–Mbirika's `𝓕(k) = gcd(F_{k+1} - 1, F_{k+2} - 1)`. -/
def baseF (k : ℕ) : ℕ := Nat.gcd (Nat.fib (k + 1) - 1) (Nat.fib (k + 2) - 1)

/-- Guyer–Mbirika's `𝓛(k) = gcd(L_{k+1} - 1, L_{k+2} - 3)`. -/
def baseL (k : ℕ) : ℕ := Nat.gcd (luc (k + 1) - 1) (luc (k + 2) - 3)

lemma F_rec (n : ℕ) : F (n + 2) = F n + F (n + 1) := by simp [F, Nat.fib_add_two]
lemma L_rec (n : ℕ) : L (n + 2) = L n + L (n + 1) := by simp [L, luc]

lemma luc_pos (n : ℕ) : 1 ≤ luc n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      simp only [luc]
      have := ih m (by omega)
      omega

lemma luc_ge_three (n : ℕ) (hn : 2 ≤ n) : 3 ≤ luc n := by
  induction n with
  | zero => omega
  | succ n ih =>
    match n with
    | 0 => omega
    | 1 => decide
    | m + 2 =>
      rw [show m + 2 + 1 = (m + 1) + 2 by omega, luc, show m + 1 + 1 = m + 2 by omega]
      have h1 := luc_pos (m + 1)
      have h2 := ih (by omega)
      omega

lemma baseF_pos (k : ℕ) (hk : 1 ≤ k) : 0 < baseF k := by
  unfold baseF
  apply Nat.gcd_pos_of_pos_right
  have h1 : ∀ n, 3 ≤ n → 2 ≤ Nat.fib n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      match n with
      | 0 | 1 => omega
      | 2 => decide
      | m + 3 =>
        rw [show m + 3 + 1 = (m + 2) + 2 by omega, Nat.fib_add_two,
          show m + 2 + 1 = m + 3 by omega]
        have := ih (by omega)
        omega
  have := h1 (k + 2) (by omega)
  omega

lemma baseL_pos (k : ℕ) (hk : 1 ≤ k) : 0 < baseL k := by
  unfold baseL
  apply Nat.gcd_pos_of_pos_right
  have h1 : ∀ n, 3 ≤ n → 4 ≤ luc n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      match n with
      | 0 | 1 => omega
      | 2 => decide
      | m + 3 =>
        rw [show m + 3 + 1 = (m + 2) + 2 by omega, luc, show m + 2 + 1 = m + 3 by omega]
        have := ih (by omega)
        have := luc_pos (m + 2)
        omega
  have := h1 (k + 2) (by omega)
  omega

lemma win_eq (G : ℕ → ℤ) (p k n : ℕ) : win G p k n = ∑ i ∈ range k, G (n + i) ^ p := by
  unfold win; rw [sum_Ico_eq_sum_range]; simp

lemma win_succ (G : ℕ → ℤ) (p k n : ℕ) :
    win G p k (n + 1) - win G p k n = G (n + k) ^ p - G n ^ p := by
  rw [win_eq, win_eq, ← sum_sub_distrib]
  have h := sum_range_sub (fun i => G (n + i) ^ p) k
  simp only [add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [show n + 1 + i = n + (i + 1) by omega]

lemma dvd_all_win_iff (G : ℕ → ℤ) (p k : ℕ) (m : ℤ) :
    (∀ n, m ∣ win G p k n) ↔ m ∣ win G p k 0 ∧ ∀ n, m ∣ G (n + k) ^ p - G n ^ p := by
  constructor
  · intro h
    exact ⟨h 0, fun n => by rw [← win_succ]; exact dvd_sub (h _) (h _)⟩
  · rintro ⟨h0, hD⟩ n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have e : win G p k (n + 1) = win G p k n + (G (n + k) ^ p - G n ^ p) := by
        have := win_succ G p k n; linarith
      rw [e]; exact dvd_add ih (hD n)

lemma Z_rec (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k n : ℕ) :
    Zs G k (n + 2) = Zs G k n + Zs G k (n + 1) := by
  unfold Zs
  rw [show n + 2 + k = n + k + 2 by omega, show n + 1 + k = n + k + 1 by omega, hG (n + k), hG n]
  ring

lemma dvd_Z_of_dvd (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ) (m : ℤ)
    (h0 : m ∣ Zs G k 0) (h1 : m ∣ Zs G k 1) : ∀ n, m ∣ Zs G k n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | n + 2 =>
      rw [Z_rec G hG]
      exact dvd_add (ih n (by omega)) (ih (n + 1) (by omega))

lemma dvd_Z_of_consec (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ) (m : ℤ)
    (h1 : m ∣ Zs G k 1) (h2 : m ∣ Zs G k 2) : m ∣ Zs G k 0 := by
  have h := Z_rec G hG k 0
  have : Zs G k 0 = Zs G k 2 - Zs G k 1 := by linarith
  rw [this]; exact dvd_sub h2 h1

lemma F_hg' (k : ℕ) (m : ℤ) : m ∣ (baseF k : ℤ) ↔ m ∣ Zs F k 1 ∧ m ∣ Zs F k 2 := by
  have h1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : 1 ≤ Nat.fib (k + 2) := Nat.fib_pos.mpr (by omega)
  have e1 : Zs F k 1 = ((Nat.fib (k + 1) - 1 : ℕ) : ℤ) := by
    simp [Zs, F, Nat.cast_sub h1, Nat.add_comm 1 k]
  have e2 : Zs F k 2 = ((Nat.fib (k + 2) - 1 : ℕ) : ℤ) := by
    simp [Zs, F, Nat.cast_sub h2, Nat.add_comm 2 k]
  rw [e1, e2, baseF]
  simp only [Int.dvd_natCast, Nat.dvd_gcd_iff]

lemma F_hg (k : ℕ) (m : ℤ) : m ∣ (baseF k : ℤ) ↔ m ∣ Zs F k 0 ∧ m ∣ Zs F k 1 := by
  rw [F_hg']
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨dvd_Z_of_consec F F_rec k m h1 h2, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨h1, by rw [Z_rec F F_rec k 0]; exact dvd_add h0 h1⟩

lemma L_hg' (k : ℕ) (m : ℤ) : m ∣ (baseL k : ℤ) ↔ m ∣ Zs L k 1 ∧ m ∣ Zs L k 2 := by
  have h1 : 1 ≤ luc (k + 1) := luc_pos (k + 1)
  have h2 : 3 ≤ luc (k + 2) := luc_ge_three (k + 2) (by omega)
  have e1 : Zs L k 1 = ((luc (k + 1) - 1 : ℕ) : ℤ) := by
    simp [Zs, L, luc, Nat.cast_sub h1, Nat.add_comm 1 k]
  have e2 : Zs L k 2 = ((luc (k + 2) - 3 : ℕ) : ℤ) := by
    have : luc 2 = 3 := rfl
    simp [Zs, L, this, Nat.cast_sub h2, Nat.add_comm 2 k]
  rw [e1, e2, baseL]
  simp only [Int.dvd_natCast, Nat.dvd_gcd_iff]

lemma L_hg (k : ℕ) (m : ℤ) : m ∣ (baseL k : ℤ) ↔ m ∣ Zs L k 0 ∧ m ∣ Zs L k 1 := by
  rw [L_hg']
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨dvd_Z_of_consec L L_rec k m h1 h2, h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨h1, by rw [Z_rec L L_rec k 0]; exact dvd_add h0 h1⟩

/-! ## Part 2: Matrix representation, Cassini's identity, and Unconditional U1 -/

/-- The Fibonacci shift matrix `M = [[0, 1], [1, 1]]`. -/
def M : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 1]

lemma M_mul_vec (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (n : ℕ) :
    M.mulVec ![G n, G (n + 1)] = ![G (n + 1), G (n + 2)] := by
  ext i
  fin_cases i
  · simp [M, Matrix.mulVec, dotProduct]
  · simp [M, Matrix.mulVec, dotProduct, hG n]

lemma M_pow_mul_vec (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k n : ℕ) :
    (M ^ k).mulVec ![G n, G (n + 1)] = ![G (n + k), G (n + k + 1)] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, M_mul_vec G hG]
    simp [Nat.add_assoc]

lemma M_pow_entries (k : ℕ) :
    M ^ k = !![F (k + 1) - F k, F k; F k, F (k + 1)] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, F_rec]

lemma det_M : M.det = -1 := by
  simp [M, Matrix.det_fin_two]

lemma cassini_F (k : ℕ) : F (k + 1) ^ 2 - F k * F (k + 1) - F k ^ 2 = (-1 : ℤ) ^ k := by
  have h1 : (M ^ k).det = (-1 : ℤ) ^ k := by rw [Matrix.det_pow, det_M]
  rw [M_pow_entries, Matrix.det_fin_two] at h1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  linarith

lemma add_law (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k n : ℕ) :
    G (n + k) = (F (k + 1) - F k) * G n + F k * G (n + 1) := by
  have h := congr_fun (M_pow_mul_vec G hG k n) 0
  rw [M_pow_entries] at h
  simpa [Matrix.mulVec, dotProduct] using h.symm

lemma luc_from_fib (k : ℕ) : L k = 2 * F (k + 1) - F k := by
  have h := add_law L L_rec k 0
  simp only [Nat.zero_add] at h
  have h0 : L 0 = 2 := rfl
  have h1 : L 1 = 1 := rfl
  rw [h0, h1] at h
  linarith

lemma baseL_from_baseF (k : ℕ) :
    Zs L k 0 = -Zs F k 0 + 2 * Zs F k 1 ∧ Zs L k 1 = 2 * Zs F k 0 + Zs F k 1 := by
  have h0 : L 0 = 2 := rfl
  have h1 : L 1 = 1 := rfl
  have hf0 : F 0 = 0 := rfl
  have hf1 : F 1 = 1 := rfl
  have hl0 := luc_from_fib k
  have hl1 := luc_from_fib (k + 1)
  have hf2 := F_rec k
  constructor
  · simp only [Zs, Nat.zero_add, Nat.add_comm 1 k, h0, hf0, hf1]; linarith
  · simp only [Zs, Nat.zero_add, Nat.add_comm 1 k, h1, hf0, hf1]; linarith

lemma baseF_dvd_iff_baseL_dvd {q : ℕ} (hq5 : q ≠ 5) (hq : q.Prime) (k e : ℕ) :
    (q : ℤ) ^ e ∣ (baseF k : ℤ) ↔ (q : ℤ) ^ e ∣ (baseL k : ℤ) := by
  rw [F_hg, L_hg]
  obtain ⟨e0, e1⟩ := baseL_from_baseF k
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by rw [e0]; exact dvd_add (dvd_neg.mpr h0) (dvd_mul_of_dvd_right h1 2),
           by rw [e1]; exact dvd_add (dvd_mul_of_dvd_right h0 2) h1⟩
  · rintro ⟨h0, h1⟩
    have hcop : IsCoprime ((q : ℤ) ^ e) 5 := by
      have hne : Nat.Coprime q 5 := (hq.coprime_iff_not_dvd).mpr (fun hd =>
        hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd))
      exact (Nat.isCoprime_iff_coprime.mpr (hne.pow_left e))
    have d0 : (q : ℤ) ^ e ∣ 5 * Zs F k 0 := by
      have : 5 * Zs F k 0 = 2 * Zs L k 1 - Zs L k 0 := by linarith
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 2) h0
    have d1 : (q : ℤ) ^ e ∣ 5 * Zs F k 1 := by
      have : 5 * Zs F k 1 = 2 * Zs L k 0 + Zs L k 1 := by linarith
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right h0 2) h1
    exact ⟨hcop.dvd_of_dvd_mul_left d0, hcop.dvd_of_dvd_mul_left d1⟩

lemma odd_pow_eq_one_of_pow_four {q : ℕ} {p : ℕ} (hp : Odd p) {c : ℤ}
    (h4 : (q : ℤ) ∣ c ^ 4 - 1) (hp1 : (q : ℤ) ∣ c ^ p - 1) : (q : ℤ) ∣ c - 1 := by
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨t, rfl⟩ := hp; omega
  have hdvd_pow : ∀ m : ℕ, (q : ℤ) ∣ c ^ (4 * m) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have : c ^ (4 * (m + 1)) - 1 = c ^ 4 * (c ^ (4 * m) - 1) + (c ^ 4 - 1) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_right ih _) h4
  rcases hmod with h1 | h3
  · set m := p / 4
    have hp_eq : p = 4 * m + 1 := by omega
    rw [hp_eq] at hp1
    have : c - 1 = (c ^ (4 * m + 1) - 1) - c * (c ^ (4 * m) - 1) := by ring
    rw [this]; exact dvd_sub hp1 (dvd_mul_of_dvd_right (hdvd_pow m) c)
  · set m := p / 4
    have hp_eq : p = 4 * m + 3 := by omega
    rw [hp_eq] at hp1
    have : c - 1 = (c ^ (4 * (m + 1)) - 1) - c * (c ^ (4 * m + 3) - 1) := by ring
    rw [this]; exact dvd_sub (hdvd_pow (m + 1)) (dvd_mul_of_dvd_right hp1 c)

/-- **Unconditional Level-One Theorem (U1) for Fibonacci:**
For every prime `q`, every odd `p`, and every `k`, if `q ∣ F_{n+k}^p - F_n^p` for all `n`,
then `q ∣ baseF k`. -/
theorem fib_u1 {q : ℕ} (hq : q.Prime) {p : ℕ} (hp : Odd p) (k : ℕ)
    (hD : ∀ n, (q : ℤ) ∣ F (n + k) ^ p - F n ^ p) : (q : ℤ) ∣ (baseF k : ℤ) := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have h0 : (q : ℤ) ∣ F k := by
    have hd := hD 0
    simp only [Nat.zero_add, F, Nat.fib_zero, Nat.cast_zero] at hd
    have hp0 : p ≠ 0 := by obtain ⟨t, rfl⟩ := hp; omega
    rw [zero_pow hp0, sub_zero] at hd
    exact hqp.dvd_of_dvd_pow hd
  have h4 : (q : ℤ) ∣ F (k + 1) ^ 4 - 1 := by
    have hc := cassini_F k
    have hsq : (q : ℤ) ∣ F (k + 1) ^ 2 - (-1 : ℤ) ^ k := by
      have : F (k + 1) ^ 2 - (-1 : ℤ) ^ k = F k * (F (k + 1) + F k) := by linarith
      rw [this]; exact dvd_mul_of_dvd_left h0 _
    have : F (k + 1) ^ 4 - 1 =
        (F (k + 1) ^ 2 - (-1 : ℤ) ^ k) * (F (k + 1) ^ 2 + (-1 : ℤ) ^ k) := by
      have h1 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      linarith
    rw [this]; exact dvd_mul_of_dvd_left hsq _
  have hp1 : (q : ℤ) ∣ F (k + 1) ^ p - 1 := by
    have hd := hD 1
    have hf1 : F 1 = 1 := rfl
    rw [Nat.add_comm 1 k, hf1, one_pow] at hd
    exact hd
  have hc1 := odd_pow_eq_one_of_pow_four hp h4 hp1
  rw [F_hg]
  refine ⟨?_, ?_⟩
  · simpa [Zs, F] using h0
  · simpa [Zs, F, Nat.add_comm 1 k] using hc1

/-- **U1 for Lucas whenever `q` divides some Lucas number** (all odd primes `q ≠ 5` with even `α(q)`). -/
theorem luc_u1_of_dvd_luc {q : ℕ} (hq : q.Prime) (hq5 : q ≠ 5) {p : ℕ} (hp : Odd p) (k : ℕ)
    (hm : ∃ m, (q : ℤ) ∣ L m)
    (hD : ∀ n, (q : ℤ) ∣ L (n + k) ^ p - L n ^ p) : (q : ℤ) ∣ (baseL k : ℤ) := by
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  obtain ⟨m, hLm⟩ := hm
  have hLmk : (q : ℤ) ∣ L (m + k) := by
    have hd := hD m
    have h1 : (q : ℤ) ∣ L (m + k) ^ p := by
      have hLm_pow : (q : ℤ) ∣ L m ^ p := dvd_pow hLm (by obtain ⟨t, rfl⟩ := hp; omega)
      simpa using dvd_add hd hLm_pow
    exact hqp.dvd_of_dvd_pow h1
  have hadd := add_law L L_rec k m
  have hFk_mul : (q : ℤ) ∣ F k * L (m + 1) := by
    have : F k * L (m + 1) = L (m + k) - (F (k + 1) - F k) * L m := by linarith
    rw [this]; exact dvd_sub hLmk (dvd_mul_of_dvd_right hLm _)
  have hnot : ¬ (q : ℤ) ∣ L (m + 1) := by
    intro hLm1
    have hinv : L (m + 1) ^ 2 - L m * L (m + 1) - L m ^ 2 = (-1 : ℤ) ^ m * (-5) := by
      clear hLm hLm1 hLmk hadd hFk_mul
      induction m with
      | zero => decide
      | succ m ih =>
        rw [L_rec m, pow_succ]
        ring_nf at ih ⊢
        linarith
    have h5 : (q : ℤ) ∣ (-1 : ℤ) ^ m * (-5) := by
      rw [← hinv]
      exact dvd_sub (dvd_sub (dvd_pow hLm1 (by norm_num)) (dvd_mul_of_dvd_left hLm _))
        (dvd_pow hLm (by norm_num))
    have h5' : (q : ℤ) ∣ 5 := by
      rcases Nat.even_or_odd m with he | ho
      · rw [he.neg_one_pow] at h5; simpa using dvd_neg.mp h5
      · rw [ho.neg_one_pow] at h5; simpa using h5
    exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (Int.natCast_dvd_natCast.mp h5'))
  have hFk : (q : ℤ) ∣ F k := (hqp.dvd_or_dvd hFk_mul).resolve_right hnot
  have h4 : (q : ℤ) ∣ F (k + 1) ^ 4 - 1 := by
    have hc := cassini_F k
    have hsq : (q : ℤ) ∣ F (k + 1) ^ 2 - (-1 : ℤ) ^ k := by
      have : F (k + 1) ^ 2 - (-1 : ℤ) ^ k = F k * (F (k + 1) + F k) := by linarith
      rw [this]; exact dvd_mul_of_dvd_left hFk _
    have : F (k + 1) ^ 4 - 1 =
        (F (k + 1) ^ 2 - (-1 : ℤ) ^ k) * (F (k + 1) ^ 2 + (-1 : ℤ) ^ k) := by
      have h1 : ((-1 : ℤ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      linarith
    rw [this]; exact dvd_mul_of_dvd_left hsq _
  have hLk1 : (q : ℤ) ∣ L (k + 1) - F (k + 1) := by
    have h := add_law L L_rec k 1
    have hL1 : L 1 = 1 := rfl
    have hL2 : L 2 = 3 := rfl
    rw [Nat.add_comm 1 k, hL1, hL2] at h
    have : L (k + 1) - F (k + 1) = 2 * F k := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hFk 2
  have hp1 : (q : ℤ) ∣ F (k + 1) ^ p - 1 := by
    have hd := hD 1
    have hL1 : L 1 = 1 := rfl
    rw [Nat.add_comm 1 k, hL1, one_pow] at hd
    have hsub : (q : ℤ) ∣ L (k + 1) ^ p - F (k + 1) ^ p :=
      dvd_trans hLk1 (sub_dvd_pow_sub_pow _ _ p)
    have : F (k + 1) ^ p - 1 = (L (k + 1) ^ p - 1) - (L (k + 1) ^ p - F (k + 1) ^ p) := by ring
    rw [this]; exact dvd_sub hd hsub
  have hc1 := odd_pow_eq_one_of_pow_four hp h4 hp1
  have hbf : (q : ℤ) ^ 1 ∣ (baseF k : ℤ) := by
    rw [pow_one, F_hg]
    exact ⟨by simpa [Zs, F] using hFk, by simpa [Zs, F, Nat.add_comm 1 k] using hc1⟩
  simpa using (baseF_dvd_iff_baseL_dvd hq5 hq k 1).mp hbf

/-- U1 for Lucas at `q = 2` (every odd `p`). -/
theorem luc_u1_two {p : ℕ} (hp : Odd p) (k : ℕ)
    (hD : ∀ n, (2 : ℤ) ∣ L (n + k) ^ p - L n ^ p) : (2 : ℤ) ∣ (baseL k : ℤ) := by
  have aux : ∀ x y : ℤ, (2 : ℤ) ∣ x ^ p - y ^ p → (2 : ℤ) ∣ x - y := by
    intro x y h
    have hp0 : p ≠ 0 := by obtain ⟨t, rfl⟩ := hp; omega
    have hmod : ∀ a : ℤ, (2 : ℤ) ∣ a ^ p - a := by
      intro a
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' a
      · have h1 : (2 : ℤ) ∣ (2 * m) ^ p := dvd_pow (dvd_mul_right 2 m) hp0
        exact dvd_sub h1 (dvd_mul_right 2 m)
      · have h2 : (2 : ℤ) ∣ (2 * m + 1) - 1 := by
          have : (2 * m + 1) - 1 = 2 * m := by ring
          rw [this]; exact dvd_mul_right 2 m
        have h3 : (2 : ℤ) ∣ (2 * m + 1) ^ p - 1 ^ p := dvd_trans h2 (sub_dvd_pow_sub_pow _ _ p)
        rw [one_pow] at h3
        have : (2 * m + 1) ^ p - (2 * m + 1) = ((2 * m + 1) ^ p - 1) - ((2 * m + 1) - 1) := by ring
        rw [this]; exact dvd_sub h3 h2
    have : x - y = (x ^ p - y ^ p) - (x ^ p - x) + (y ^ p - y) := by ring
    rw [this]; exact dvd_add (dvd_sub h (hmod x)) (hmod y)
  rw [L_hg]
  exact ⟨aux _ _ (hD 0), aux _ _ (hD 1)⟩

/-- U1 for Lucas at `q = 5` (every odd `p`). -/
theorem luc_u1_five {p : ℕ} (hp : Odd p) (k : ℕ)
    (hD : ∀ n, (5 : ℤ) ∣ L (n + k) ^ p - L n ^ p) : (5 : ℤ) ∣ (baseL k : ℤ) := by
  have aux : ∀ x y : ℤ, (5 : ℤ) ∣ x ^ p - y ^ p → (5 : ℤ) ∣ x - y := by
    intro x y h
    have hxy : (x : ZMod 5) ^ p = (y : ZMod 5) ^ p := by
      rw [← sub_eq_zero]
      have : ((x ^ p - y ^ p : ℤ) : ZMod 5) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h
      simpa using this
    have hpow4 : ∀ a : ZMod 5, a ^ 4 = a ^ 0 ∨ a = 0 := by decide
    have hinj : (x : ZMod 5) = (y : ZMod 5) := by
      have hmod : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨t, rfl⟩ := hp; omega
      have hred : ∀ a : ZMod 5, a ^ p = a ^ (p % 4) := by
        intro a
        have hpeq : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
        conv_lhs => rw [hpeq, pow_add, pow_mul]
        rcases hpow4 a with h4 | rfl
        · rw [h4, pow_zero, one_pow, one_mul]
        · have hp1 : p % 4 ≠ 0 := by omega
          have hp2 : 4 * (p / 4) + p % 4 ≠ 0 := by omega
          rw [← pow_mul, ← pow_add, zero_pow hp2, zero_pow hp1]
      rw [hred, hred] at hxy
      rcases hmod with h1 | h3
      · simpa [h1] using hxy
      · rw [h3] at hxy
        have hcube : ∀ a b : ZMod 5, a ^ 3 = b ^ 3 → a = b := by decide
        exact hcube _ _ hxy
    have : ((x - y : ℤ) : ZMod 5) = 0 := by simp [hinj]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp this
  rw [L_hg]
  exact ⟨aux _ _ (hD 0), aux _ _ (hD 1)⟩

/-! ## Part 3: Exact Lifting the Exponent (LTE) for odd primes and `q = 2` -/

lemma padicValNat_le_of_pow_le {q n k : ℕ} (hq : q.Prime) (hn : n ≠ 0) (h : n < q ^ (k + 1)) :
    padicValNat q n ≤ k := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra hlt
  push Not at hlt
  have h1 : q ^ (k + 1) ∣ n := dvd_trans (pow_dvd_pow q hlt) pow_padicValNat_dvd
  have h2 : q ^ (k + 1) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1
  omega

lemma padicValNat_le_sub_one {q j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hj : 1 ≤ j) :
    padicValNat q j ≤ j - 1 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  apply padicValNat_le_of_pow_le hq (by omega)
  have h3 : ∀ m, 1 ≤ m → m < 3 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      match m with
      | 0 => norm_num
      | m + 1 =>
        have := ih (by omega)
        rw [pow_succ]; omega
  calc j < 3 ^ j := h3 j hj
    _ ≤ q ^ j := Nat.pow_le_pow_left hq3 j
    _ = q ^ (j - 1 + 1) := by congr 1; omega

lemma padicValNat_le_sub_two {q j : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hj : 2 ≤ j) :
    padicValNat q j ≤ j - 2 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  match j with
  | 2 =>
    have : Fact q.Prime := ⟨hq⟩
    have hnd : ¬ q ∣ 2 := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    simp [padicValNat.eq_zero_of_not_dvd hnd]
  | 3 =>
    apply padicValNat_le_of_pow_le hq (by omega)
    calc 3 < 3 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
  | m + 4 =>
    apply padicValNat_le_of_pow_le hq (by omega)
    have h3 : ∀ n, n + 4 < 3 ^ (n + 3) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih => rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]; omega
    calc m + 4 < 3 ^ (m + 3) := h3 m
      _ ≤ q ^ (m + 3) := Nat.pow_le_pow_left hq3 (m + 3)

lemma padicValNat_sum_le_odd {q J l d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hl1 : 1 ≤ l) (hlJ : l ≤ J) (hd1 : 1 ≤ d) (hdJ : d ≤ J) :
    padicValNat q l + padicValNat q (d + 1) ≤ J - 1 := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have : Fact q.Prime := ⟨hq⟩
  match J with
  | 0 => omega
  | 1 =>
    have hl : l = 1 := by omega
    have hd : d = 1 := by omega
    subst hl; subst hd
    have hnd : ¬ q ∣ 2 := fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)
    simp [padicValNat.eq_zero_of_not_dvd hnd]
  | 2 =>
    have h1 : padicValNat q l = 0 := by
      have : l = 1 ∨ l = 2 := by omega
      rcases this with rfl | rfl
      · simp
      · exact padicValNat.eq_zero_of_not_dvd (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    have h2 : padicValNat q (d + 1) ≤ 1 := by
      apply padicValNat_le_of_pow_le hq (by omega)
      calc d + 1 ≤ 3 := by omega
        _ < 3 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
    omega
  | 3 =>
    have h1 : padicValNat q l ≤ 1 := by
      apply padicValNat_le_of_pow_le hq (by omega)
      calc l ≤ 3 := by omega
        _ < 3 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
    have h2 : padicValNat q (d + 1) ≤ 1 := by
      apply padicValNat_le_of_pow_le hq (by omega)
      calc d + 1 ≤ 4 := by omega
        _ < 3 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
    omega
  | m + 4 =>
    have hpow1 : q ^ padicValNat q l ≤ l :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hpow2 : q ^ padicValNat q (d + 1) ≤ d + 1 :=
      Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have hprod : q ^ (padicValNat q l + padicValNat q (d + 1)) ≤ (m + 4) * (m + 5) := by
      rw [pow_add]
      exact Nat.mul_le_mul (le_trans hpow1 hlJ) (le_trans hpow2 (by omega))
    have h3 : ∀ n, (n + 4) * (n + 5) < 3 ^ (n + 3) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]
        nlinarith
    have hlt : q ^ (padicValNat q l + padicValNat q (d + 1)) < q ^ (m + 3) :=
      lt_of_le_of_lt hprod (lt_of_lt_of_le (h3 m) (Nat.pow_le_pow_left hq3 (m + 3)))
    have hlt2 := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hlt
    omega

lemma mul_choose_eq : ∀ n j : ℕ, (n + 1) * n.choose j = (n + 1).choose (j + 1) * (j + 1) := by
  intro n
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => simp
    | succ j => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)]
  | succ n ih =>
    intro j
    cases j with
    | zero => simp [Nat.choose_one_right]
    | succ j =>
      have h1 := ih j
      have h2 := ih (j + 1)
      rw [Nat.choose_succ_succ (n + 1) (j + 1)]
      rw [Nat.choose_succ_succ n j] at h1 ⊢
      simp only [Nat.succ_eq_add_one] at h1 h2 ⊢
      linarith

lemma pow_dvd_choose {q n j : ℕ} (hq : q.Prime) (hn : 1 ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n) :
    q ^ (padicValNat q n - padicValNat q j) ∣ n.choose j := by
  have : Fact q.Prime := ⟨hq⟩
  have hpos : 0 < n.choose j := Nat.choose_pos hjn
  have hmul : n * (n - 1).choose (j - 1) = n.choose j * j := by
    have h := mul_choose_eq (n - 1) (j - 1)
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hj] at h
  have hpos2 : 0 < (n - 1).choose (j - 1) := Nat.choose_pos (by omega)
  have hv : padicValNat q n + padicValNat q ((n - 1).choose (j - 1)) =
      padicValNat q (n.choose j) + padicValNat q j := by
    rw [← padicValNat.mul (by omega) (by omega), hmul, padicValNat.mul (by omega) (by omega)]
  have hle : padicValNat q n - padicValNat q j ≤ padicValNat q (n.choose j) := by omega
  exact dvd_trans (pow_dvd_pow q hle) pow_padicValNat_dvd

lemma pow_dvd_choose_of_zero {q n j : ℕ} (hq : q.Prime) (hj : 1 ≤ j) :
    q ^ (padicValNat q n - padicValNat q j) ∣ n.choose j := by
  by_cases hjn : j ≤ n
  · exact pow_dvd_choose hq (by omega) hj hjn
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _

lemma add_pow_sub_pow (y z : ℤ) (p : ℕ) (hp : 1 ≤ p) :
    (y + z) ^ p - y ^ p = ∑ j ∈ Ico 1 (p + 1), (p.choose j : ℤ) * y ^ (p - j) * z ^ j := by
  rw [add_comm y z, add_pow]
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun j => z ^ j * y ^ (p - j) * (p.choose j : ℤ)) (by omega : 1 ≤ p + 1)).symm
  rw [hsplit]
  simp only [Finset.sum_range_one, pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right,
    Nat.cast_one, mul_one, add_sub_cancel_left]
  apply sum_congr rfl
  intro j _; ring

/-- **LTE (lower bound) for odd primes `q`:**
If `q^e ∣ z` (`e ≥ 1`), then `q^(e + v_q(p)) ∣ (y + z)^p - y^p`. -/
theorem lte_odd_ge {q p e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hp : 1 ≤ p) (he : 1 ≤ e)
    (y z : ℤ) (hz : (q : ℤ) ^ e ∣ z) :
    (q : ℤ) ^ (e + padicValNat q p) ∣ (y + z) ^ p - y ^ p := by
  rw [add_pow_sub_pow y z p hp]
  apply Finset.dvd_sum
  intro j hj
  have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
  have hjp : j ≤ p := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
  have hc : (q : ℤ) ^ (padicValNat q p - padicValNat q j) ∣ (p.choose j : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_choose hq hp hj1 hjp)
  have hzj : (q : ℤ) ^ (e * j) ∣ z ^ j := by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd hz j
  have hmul : (q : ℤ) ^ ((padicValNat q p - padicValNat q j) + e * j) ∣
      (p.choose j : ℤ) * y ^ (p - j) * z ^ j := by
    rw [pow_add, mul_assoc]
    have h1 := mul_dvd_mul hc (dvd_mul_of_dvd_right hzj (y ^ (p - j)))
    simpa [mul_assoc, mul_left_comm] using h1
  have hvj : padicValNat q j ≤ j - 1 := padicValNat_le_sub_one hq hq2 hj1
  have hexp : e + padicValNat q p ≤ (padicValNat q p - padicValNat q j) + e * j := by
    have hje : (j - 1) * 1 ≤ (j - 1) * e := Nat.mul_le_mul_left _ he
    have : e * j = e + (j - 1) * e := by
      cases j with
      | zero => omega
      | succ j' => simp [Nat.mul_add, mul_comm]; ring
    omega
  exact dvd_trans (pow_dvd_pow (q : ℤ) hexp) hmul

/-- **LTE (exact) for odd primes `q`:**
If `q ∤ y` and `q ∣ z`, then `q^(e + v_q(p)) ∣ (y + z)^p - y^p ↔ q^e ∣ z`. -/
theorem lte_odd_exact {q p e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hp : 1 ≤ p) (he : 1 ≤ e)
    (y z : ℤ) (hy : ¬ (q : ℤ) ∣ y) (hz1 : (q : ℤ) ∣ z) :
    (q : ℤ) ^ (e + padicValNat q p) ∣ (y + z) ^ p - y ^ p ↔ (q : ℤ) ^ e ∣ z := by
  constructor
  · intro hd
    induction e with
    | zero => omega
    | succ e ih =>
      match e with
      | 0 => simpa using hz1
      | e + 1 =>
        have hprev : (q : ℤ) ^ (e + 1) ∣ z :=
          ih (by omega) (dvd_trans (pow_dvd_pow (q : ℤ) (by omega)) hd)
        have hsplit : (y + z) ^ p - y ^ p =
            (p : ℤ) * y ^ (p - 1) * z +
              ∑ j ∈ Ico 2 (p + 1), (p.choose j : ℤ) * y ^ (p - j) * z ^ j := by
          rw [add_pow_sub_pow y z p hp]
          by_cases hp1 : p = 1
          · subst hp1; simp
          · have h2 : 2 ≤ p + 1 := by omega
            have h1 := (Finset.sum_Ico_consecutive
              (fun j => (p.choose j : ℤ) * y ^ (p - j) * z ^ j) (by omega : 1 ≤ 2) h2).symm
            rw [h1]
            simp [Nat.choose_one_right]
        have htail : (q : ℤ) ^ (e + 2 + padicValNat q p) ∣
            ∑ j ∈ Ico 2 (p + 1), (p.choose j : ℤ) * y ^ (p - j) * z ^ j := by
          apply Finset.dvd_sum
          intro j hj
          have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
          have hjp : j ≤ p := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
          have hc : (q : ℤ) ^ (padicValNat q p - padicValNat q j) ∣ (p.choose j : ℤ) :=
            Int.natCast_dvd_natCast.mpr (pow_dvd_choose hq hp (by omega) hjp)
          have hzj : (q : ℤ) ^ ((e + 1) * j) ∣ z ^ j := by
            rw [pow_mul]; exact pow_dvd_pow_of_dvd hprev j
          have hmul : (q : ℤ) ^ ((padicValNat q p - padicValNat q j) + (e + 1) * j) ∣
              (p.choose j : ℤ) * y ^ (p - j) * z ^ j := by
            rw [pow_add, mul_assoc]
            have h1 := mul_dvd_mul hc (dvd_mul_of_dvd_right hzj (y ^ (p - j)))
            simpa [mul_assoc, mul_left_comm] using h1
          have hvj : padicValNat q j ≤ j - 2 := padicValNat_le_sub_two hq hq2 hj2
          have hexp : e + 2 + padicValNat q p ≤
              (padicValNat q p - padicValNat q j) + (e + 1) * j := by
            have hje : (j - 1) * 1 ≤ (j - 1) * (e + 1) := Nat.mul_le_mul_left _ (by omega)
            have : (e + 1) * j = (e + 1) + (j - 1) * (e + 1) := by
              cases j with
              | zero => omega
              | succ j' => simp [Nat.mul_add, mul_comm]; ring
            omega
          exact dvd_trans (pow_dvd_pow (q : ℤ) hexp) hmul
        have hlead : (q : ℤ) ^ (e + 2 + padicValNat q p) ∣ (p : ℤ) * y ^ (p - 1) * z := by
          have : (p : ℤ) * y ^ (p - 1) * z =
              ((y + z) ^ p - y ^ p) -
                ∑ j ∈ Ico 2 (p + 1), (p.choose j : ℤ) * y ^ (p - j) * z ^ j := by linarith
          rw [this]; exact dvd_sub hd htail
        have : Fact q.Prime := ⟨hq⟩
        set a := padicValNat q p
        have hpa : q ^ a ∣ p := pow_padicValNat_dvd
        obtain ⟨p', hp'⟩ := hpa
        have hp'nd : ¬ q ∣ p' := by
          intro hqp'
          have : q ^ (a + 1) ∣ p := by
            obtain ⟨r, rfl⟩ := hqp'
            exact ⟨r, by rw [hp', pow_succ]; ring⟩
          have hle := (padicValNat_dvd_iff_le (by omega : p ≠ 0)).mp this
          omega
        have hlead2 : (q : ℤ) ^ (e + 2) * (q : ℤ) ^ a ∣
            (q : ℤ) ^ a * ((p' : ℤ) * y ^ (p - 1) * z) := by
          rw [← pow_add]
          convert hlead using 1
          rw [hp']; push_cast; ring
        have hqa_ne : ((q : ℤ) ^ a) ≠ 0 := pow_ne_zero a (by exact_mod_cast hq.ne_zero)
        have hlead3 : (q : ℤ) ^ (e + 2) ∣ (p' : ℤ) * y ^ (p - 1) * z := by
          rw [mul_comm ((q : ℤ) ^ (e + 2))] at hlead2
          exact (mul_dvd_mul_iff_left hqa_ne).mp hlead2
        have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
        have hcop_p' : IsCoprime ((q : ℤ) ^ (e + 2)) (p' : ℤ) := by
          have hc : Nat.Coprime q p' := hq.coprime_iff_not_dvd.mpr hp'nd
          exact Nat.isCoprime_iff_coprime.mpr (hc.pow_left (e + 2))
        have hcop_y : IsCoprime ((q : ℤ) ^ (e + 2)) (y ^ (p - 1)) :=
          ((hqp.coprime_iff_not_dvd.mpr hy).pow_left).pow_right
        have hcop := hcop_p'.mul_right hcop_y
        exact hcop.dvd_of_dvd_mul_left hlead3
  · exact lte_odd_ge hq hq2 hp he y z

/-- **LTE (exact) for `q = 2` and odd `p`:**
If `2 ∤ y` and `2 ∣ z`, then `2^e ∣ (y + z)^p - y^p ↔ 2^e ∣ z`. -/
theorem lte_two_exact {p e : ℕ} (hp : Odd p) (y z : ℤ) (hy : ¬ (2 : ℤ) ∣ y) (hz : (2 : ℤ) ∣ z) :
    (2 : ℤ) ^ e ∣ (y + z) ^ p - y ^ p ↔ (2 : ℤ) ^ e ∣ z := by
  have hp1 : 1 ≤ p := by obtain ⟨t, rfl⟩ := hp; omega
  have hfac : ∃ Q : ℤ, (y + z) ^ p - y ^ p = z * Q ∧ ¬ (2 : ℤ) ∣ Q := by
    refine ⟨∑ j ∈ range p, ((p.choose (j + 1) : ℤ) * y ^ (p - (j + 1)) * z ^ j), ?_, ?_⟩
    · rw [add_pow_sub_pow y z p hp1, Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
      rw [show p + 1 - 1 = p by omega]
      apply sum_congr rfl
      intro j _
      rw [Nat.add_comm 1 j, pow_succ]
      ring
    · obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp1
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Nat.add_sub_cancel]
      intro hdiv
      have hsum_even : (2 : ℤ) ∣ ∑ k ∈ range p',
          ((p' + 1).choose (k + 1 + 1) : ℤ) * y ^ (p' + 1 - (k + 1 + 1)) * z ^ (k + 1) := by
        apply Finset.dvd_sum
        intro k _
        exact dvd_mul_of_dvd_right (dvd_pow hz (by omega)) _
      have hlead_even : (2 : ℤ) ∣ ((p' + 1 : ℕ) : ℤ) * y ^ p' := by
        have hsub := dvd_sub hdiv hsum_even
        simpa [add_sub_cancel_left] using hsub
      have h2p : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
      rcases h2p.dvd_or_dvd hlead_even with h2 | hy2
      · obtain ⟨t, ht⟩ := hp
        have : (2 : ℤ) ∣ 1 := by
          have : (1 : ℤ) = ((p' + 1 : ℕ) : ℤ) - 2 * (t : ℤ) := by omega
          rw [this]; exact dvd_sub h2 (dvd_mul_right 2 _)
        omega
      · exact hy (h2p.dvd_of_dvd_pow hy2)
  obtain ⟨Q, hQeq, hQodd⟩ := hfac
  rw [hQeq]
  constructor
  · intro hd
    have h2p : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    have hcop : IsCoprime ((2 : ℤ) ^ e) Q := (h2p.coprime_iff_not_dvd.mpr hQodd).pow_left
    exact hcop.dvd_of_dvd_mul_right hd
  · intro hd; exact dvd_mul_of_dvd_left hd Q

/-! ## Part 4: Newton Forward Differences & Fundamental Block Congruence Theorem -/

/-- Forward difference operator `(Δ f)(n) = f(n + 1) - f(n)`. -/
def fdiff (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n + 1) - f n

lemma fdiff_zero_fun : fdiff (fun _ => (0 : ℤ)) = fun _ => 0 := by
  ext n; simp [fdiff]

lemma fdiff_iter_zero (k : ℕ) : fdiff^[k] (fun _ => (0 : ℤ)) = fun _ => 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, fdiff_zero_fun]

lemma fdiff_add (f g : ℕ → ℤ) :
    fdiff (fun n => f n + g n) = fun n => fdiff f n + fdiff g n := by
  ext n; simp [fdiff]; ring

lemma fdiff_iter_add (k : ℕ) (f g : ℕ → ℤ) :
    fdiff^[k] (fun n => f n + g n) = fun n => fdiff^[k] f n + fdiff^[k] g n := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      fdiff_add, ih]

lemma fdiff_choose (j : ℕ) :
    fdiff (fun t => (t.choose (j + 1) : ℤ)) = fun t => (t.choose j : ℤ) := by
  ext t
  simp only [fdiff, Nat.choose_succ_succ]
  push_cast; ring

lemma fdiff_choose_zero (j : ℕ) :
    fdiff^[j + 1] (fun t => (t.choose j : ℤ)) = fun _ => 0 := by
  induction j with
  | zero =>
    ext t; simp [fdiff]
  | succ j ih =>
    rw [Function.iterate_succ_apply, fdiff_choose]
    exact ih

lemma fdiff_shift (f : ℕ → ℤ) :
    fdiff (fun n => f (n + 1)) = fun n => fdiff f (n + 1) := by
  ext n; simp [fdiff]

lemma fdiff_iter_shift (k : ℕ) (f : ℕ → ℤ) :
    fdiff^[k] (fun n => f (n + 1)) = fun n => fdiff^[k] f (n + 1) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, fdiff_shift, ih, ← Function.iterate_succ_apply]

lemma fdiff_mul (f g : ℕ → ℤ) :
    fdiff (fun n => f n * g n) = fun n => fdiff f n * g n + f (n + 1) * fdiff g n := by
  ext n; simp [fdiff]; ring

/-- Product rule for vanishing of iterated forward differences. -/
lemma fdiff_mul_eq_zero : ∀ s a b : ℕ, a + b = s →
    ∀ (f g : ℕ → ℤ), fdiff^[a + 1] f = (fun _ => 0) → fdiff^[b + 1] g = (fun _ => 0) →
    fdiff^[a + b + 1] (fun n => f n * g n) = fun _ => 0 := by
  intro s
  induction s with
  | zero =>
    intro a b hab f g hf hg
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    ext n
    simp only [Nat.zero_add, Function.iterate_one] at hf hg ⊢
    have hfn : f (n + 1) = f n := by
      have := congr_fun hf n; simp [fdiff] at this; linarith
    have hgn : g (n + 1) = g n := by
      have := congr_fun hg n; simp [fdiff] at this; linarith
    simp [fdiff, hfn, hgn]
  | succ s ih =>
    intro a b hab f g hf hg
    rw [show a + b + 1 = (a + b) + 1 by omega, Function.iterate_succ_apply, fdiff_mul,
      fdiff_iter_add]
    have h1 : fdiff^[a + b] (fun n => fdiff f n * g n) = fun _ => 0 := by
      cases a with
      | zero =>
        simp only [Nat.zero_add, Function.iterate_one] at hf
        have hzero : (fun n => fdiff f n * g n) = fun _ => 0 := by
          ext n; rw [congr_fun hf n]; simp
        rw [hzero, fdiff_iter_zero]
      | succ a' =>
        have hf' : fdiff^[a' + 1] (fdiff f) = fun _ => 0 := by
          rwa [← Function.iterate_succ_apply]
        have := ih a' b (by omega) (fdiff f) g hf' hg
        simpa [Nat.succ_add] using this
    have h2 : fdiff^[a + b] (fun n => f (n + 1) * fdiff g n) = fun _ => 0 := by
      cases b with
      | zero =>
        simp only [Nat.zero_add, Function.iterate_one] at hg
        have hzero : (fun n => f (n + 1) * fdiff g n) = fun _ => 0 := by
          ext n; rw [congr_fun hg n]; simp
        rw [hzero, fdiff_iter_zero]
      | succ b' =>
        have hg' : fdiff^[b' + 1] (fdiff g) = fun _ => 0 := by
          rwa [← Function.iterate_succ_apply]
        have hf' : fdiff^[a + 1] (fun n => f (n + 1)) = fun _ => 0 := by
          rw [fdiff_iter_shift, hf]
        have h := ih a b' (by omega) (fun n => f (n + 1)) (fdiff g) hf' hg'
        rwa [Nat.add_succ] at h ⊢
    ext n
    rw [congr_fun h1 n, congr_fun h2 n]; ring

/-- Iterated forward difference of a product of binomial coefficients vanishes at `J + 1`. -/
lemma fdiff_prod_choose_eq_zero {ι : Type*} (S : Finset ι) (j : ι → ℕ) :
    fdiff^[∑ u ∈ S, j u + 1] (fun (t : ℕ) => ∏ u ∈ S, (t.choose (j u) : ℤ)) = fun _ => 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext t; simp [fdiff]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    have hprod : (fun (t : ℕ) => ∏ u ∈ insert a S, (t.choose (j u) : ℤ)) =
        fun (t : ℕ) => (t.choose (j a) : ℤ) * ∏ u ∈ S, (t.choose (j u) : ℤ) := by
      ext t; exact Finset.prod_insert ha
    rw [hprod]
    exact fdiff_mul_eq_zero (j a + ∑ u ∈ S, j u) (j a) (∑ u ∈ S, j u) rfl
      _ _ (fdiff_choose_zero (j a)) ih

/-- **Newton forward-difference summation formula:**
If `Δ^{J+1} f = 0`, then `∑_{t=0}^{m-1} f(t) = ∑_{d=0}^J (Δ^d f)(0) · C(m, d+1)`. -/
lemma sum_eq_sum_fdiff : ∀ J : ℕ, ∀ (f : ℕ → ℤ),
    fdiff^[J + 1] f = (fun _ => 0) →
    ∀ m : ℕ, ∑ t ∈ range m, f t =
      ∑ d ∈ range (J + 1), fdiff^[d] f 0 * (m.choose (d + 1) : ℤ) := by
  intro J
  induction J with
  | zero =>
    intro f hf m
    have hconst : ∀ t, f t = f 0 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have := congr_fun hf t
        simp only [Nat.zero_add, Function.iterate_one, fdiff] at this
        linarith
    simp [hconst, mul_comm]
  | succ J ih =>
    intro f hf m
    have hf' : fdiff^[J + 1] (fdiff f) = fun _ => 0 := by
      rwa [← Function.iterate_succ_apply]
    have hstep : ∀ t, f t = f 0 + ∑ u ∈ range t, fdiff f u := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Finset.sum_range_succ, ← add_assoc, ← iht]
        simp [fdiff]
    have hval : ∀ t, f t = f 0 + ∑ d ∈ range (J + 1), fdiff^[d + 1] f 0 * (t.choose (d + 1) : ℤ) := by
      intro t
      rw [hstep t, ih (fdiff f) hf' t]
      simp_rw [← Function.iterate_succ_apply]
    have hsum_choose : ∀ d m : ℕ,
        ∑ t ∈ range m, (t.choose d : ℤ) = (m.choose (d + 1) : ℤ) := by
      intro d m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, Nat.choose_succ_succ]
        push_cast; ring
    calc ∑ t ∈ range m, f t
        = ∑ t ∈ range m, (f 0 + ∑ d ∈ range (J + 1), fdiff^[d + 1] f 0 * (t.choose (d + 1) : ℤ)) := by
            apply sum_congr rfl; intro t _; exact hval t
      _ = (m : ℤ) * f 0 + ∑ d ∈ range (J + 1), fdiff^[d + 1] f 0 * ∑ t ∈ range m, (t.choose (d + 1) : ℤ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            congr 1
            rw [Finset.sum_comm]
            apply sum_congr rfl
            intro d _
            rw [← Finset.mul_sum]
      _ = f 0 * (m.choose 1 : ℤ) +
            ∑ d ∈ range (J + 1), fdiff^[d + 1] f 0 * (m.choose (d + 2) : ℤ) := by
            simp only [Nat.choose_one_right, hsum_choose]
            ring
      _ = ∑ d ∈ range (J + 2), fdiff^[d] f 0 * (m.choose (d + 1) : ℤ) := by
            symm
            rw [Finset.sum_range_succ', add_comm]
            rfl

/-- Matrix expansion of `G (t * π + i) - G i` when `M ^ π = 1 + c • A`. -/
lemma G_shift_expand (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
    (π : ℕ) (c : ℤ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hM : M ^ π = 1 + c • A)
    (m t i : ℕ) (htm : t < m) :
    G (t * π + i) = G i +
      ∑ j ∈ Ico 1 (m + 1), (t.choose j : ℤ) * c ^ j * ((A ^ j).mulVec ![G i, G (i + 1)] 0) := by
  have hpow : M ^ (t * π) = (c • A + 1) ^ t := by rw [mul_comm, pow_mul, hM, add_comm]
  have hcomm : Commute (c • A) (1 : Matrix (Fin 2) (Fin 2) ℤ) := Commute.one_right _
  rw [hcomm.add_pow] at hpow
  have hvec := congr_fun (M_pow_mul_vec G hG (t * π) i) 0
  rw [Nat.add_comm i (t * π), hpow] at hvec
  have hsum_vec : (∑ j ∈ range (t + 1), (c • A) ^ j * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (t - j) *
      (t.choose j : Matrix (Fin 2) (Fin 2) ℤ)).mulVec ![G i, G (i + 1)] 0 =
      ∑ j ∈ range (t + 1), (t.choose j : ℤ) * c ^ j * ((A ^ j).mulVec ![G i, G (i + 1)] 0) := by
    have hrefl : ∑ j ∈ range (t + 1), (c • A) ^ j * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (t - j) *
        (t.choose j : Matrix (Fin 2) (Fin 2) ℤ) =
        ∑ j ∈ range (t + 1), ((t.choose j : ℤ) * c ^ j) • A ^ j := by
      have hsp : ∀ k : ℕ, (c • A) ^ k = (c ^ k) • A ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      apply sum_congr rfl
      intro j _
      rw [one_pow, mul_one, hsp j, Matrix.smul_mul, ← Nat.cast_comm (t.choose j) (A ^ j),
        ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, mul_comm]
    rw [hrefl, Matrix.sum_mulVec, Finset.sum_apply]
    apply sum_congr rfl
    intro j _
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [hsum_vec] at hvec
  have hsplit : ∑ j ∈ range (t + 1), (t.choose j : ℤ) * c ^ j * ((A ^ j).mulVec ![G i, G (i + 1)] 0) =
      G i + ∑ j ∈ Ico 1 (m + 1), (t.choose j : ℤ) * c ^ j * ((A ^ j).mulVec ![G i, G (i + 1)] 0) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ t + 1)]
    simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      one_mul, Matrix.one_mulVec, Matrix.cons_val_zero]
    congr 1
    apply Finset.sum_subset (Finset.Ico_subset_Ico_right (by omega))
    intro j hj hnot
    have hjt : t < j := by
      simp only [mem_Ico] at hj hnot; omega
    rw [Nat.choose_eq_zero_of_lt hjt]; simp
  rw [hsplit] at hvec
  exact hvec.symm

/-- **Fundamental Block Congruence Theorem (odd primes `q`):**
If `M^π = I + q^s • A` (`s ≥ 1`) and `q` is an odd prime, then for EVERY `p ≥ 1`, `m ≥ 1`,
and Fibonacci-type sequence `G`:
`q ^ (v_q(m) + s + v_q(p)) ∣ ∑_{i=0}^{mπ - 1} G_i^p - m · ∑_{i=0}^{π - 1} G_i^p`. -/
theorem block_congr_odd (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
    {q π s m p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hs : 1 ≤ s) (hp : 1 ≤ p)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hM : M ^ π = 1 + ((q : ℤ) ^ s) • A) :
    (q : ℤ) ^ (padicValNat q m + s + padicValNat q p) ∣
      win G p (m * π) 0 - (m : ℤ) * win G p π 0 := by
  classical
  have hblocks : win G p (m * π) 0 = ∑ i ∈ range π, ∑ t ∈ range m, G (t * π + i) ^ p := by
    rw [win_eq, Finset.sum_comm]
    simp only [Nat.zero_add]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
  have hsingle : (m : ℤ) * win G p π 0 = ∑ i ∈ range π, ∑ _t ∈ range m, G i ^ p := by
    rw [win_eq, Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp [Finset.sum_const]
  rw [hblocks, hsingle, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  let H : ℕ → ℤ := fun j => (A ^ j).mulVec ![G i, G (i + 1)] 0
  let Δ : ℕ → ℤ := fun t => ∑ j ∈ Ico 1 (m + 1), (t.choose j : ℤ) * ((q : ℤ) ^ s) ^ j * H j
  have hGshift : ∀ t ∈ range m, G (t * π + i) = G i + Δ t := by
    intro t ht
    exact G_shift_expand G hG π ((q : ℤ) ^ s) A hM m t i (mem_range.mp ht)
  have hrewrite : ∑ t ∈ range m, (G (t * π + i) ^ p - G i ^ p) =
      ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * G i ^ (p - l) * ∑ t ∈ range m, (Δ t) ^ l := by
    calc ∑ t ∈ range m, (G (t * π + i) ^ p - G i ^ p)
        = ∑ t ∈ range m, ((G i + Δ t) ^ p - G i ^ p) := by
            apply sum_congr rfl; intro t ht; rw [hGshift t ht]
      _ = ∑ t ∈ range m, ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * G i ^ (p - l) * (Δ t) ^ l := by
            apply sum_congr rfl; intro t _
            exact add_pow_sub_pow (G i) (Δ t) p hp
      _ = ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * G i ^ (p - l) * ∑ t ∈ range m, (Δ t) ^ l := by
            rw [Finset.sum_comm]
            apply sum_congr rfl; intro l _; rw [← Finset.mul_sum]
  rw [hrewrite]
  apply Finset.dvd_sum
  intro l hl
  have hl1 : 1 ≤ l := (mem_Ico.mp hl).1
  have hlp : l ≤ p := Nat.lt_succ_iff.mp (mem_Ico.mp hl).2
  have hpow_expand : ∀ t, (Δ t) ^ l =
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin l => Ico 1 (m + 1)),
        ((q : ℤ) ^ (s * ∑ u : Fin l, σ u)) * (∏ u : Fin l, H (σ u)) *
          (∏ u : Fin l, (t.choose (σ u) : ℤ)) := by
    intro t
    dsimp only [Δ]
    have hpc : (∑ j ∈ Ico 1 (m + 1), (t.choose j : ℤ) * ((q : ℤ) ^ s) ^ j * H j) ^ l =
        ∏ _u : Fin l, ∑ j ∈ Ico 1 (m + 1), (t.choose j : ℤ) * ((q : ℤ) ^ s) ^ j * H j := by
      simp [Finset.prod_const]
    rw [hpc, Finset.prod_univ_sum]
    apply sum_congr rfl
    intro σ _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hqpow : ∏ u : Fin l, ((q : ℤ) ^ s) ^ (σ u) = (q : ℤ) ^ (s * ∑ u : Fin l, σ u) := by
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
    rw [hqpow]; ring
  simp_rw [hpow_expand]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.dvd_sum
  intro σ hσ
  have hσ_mem : ∀ u : Fin l, 1 ≤ σ u := fun u => (mem_Ico.mp (Fintype.mem_piFinset.mp hσ u)).1
  set J := ∑ u : Fin l, σ u
  have hlJ : l ≤ J := by
    calc l = ∑ _u : Fin l, 1 := by simp
      _ ≤ ∑ u : Fin l, σ u := Finset.sum_le_sum (fun u _ => hσ_mem u)
  let g : ℕ → ℤ := fun t => ∏ u : Fin l, (t.choose (σ u) : ℤ)
  have hg_zero : fdiff^[J + 1] g = fun _ => 0 := fdiff_prod_choose_eq_zero Finset.univ σ
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hl1⟩ : Fin l))
    have h1 : 1 ≤ σ ⟨0, hl1⟩ := hσ_mem ⟨0, hl1⟩
    rw [Nat.choose_eq_zero_of_lt h1]; rfl
  have hsum_g : ∑ t ∈ range m, g t = ∑ d ∈ Ico 1 (J + 1), fdiff^[d] g 0 * (m.choose (d + 1) : ℤ) := by
    rw [sum_eq_sum_fdiff J g hg_zero m, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ J + 1)]
    simp [hg0]
  have hpull : (p.choose l : ℤ) * G i ^ (p - l) *
      ∑ t ∈ range m, (q : ℤ) ^ (s * J) * (∏ u : Fin l, H (σ u)) * g t =
      ∑ d ∈ Ico 1 (J + 1),
        ((p.choose l : ℤ) * (q : ℤ) ^ (s * J) * (m.choose (d + 1) : ℤ)) *
          (G i ^ (p - l) * (∏ u : Fin l, H (σ u)) * fdiff^[d] g 0) := by
    rw [← Finset.mul_sum, hsum_g, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl; intro d _; ring
  rw [hpull]
  apply Finset.dvd_sum
  intro d hd
  have hd1 : 1 ≤ d := (mem_Ico.mp hd).1
  have hdJ : d ≤ J := Nat.lt_succ_iff.mp (mem_Ico.mp hd).2
  apply dvd_mul_of_dvd_left
  have hc1 : (q : ℤ) ^ (padicValNat q p - padicValNat q l) ∣ (p.choose l : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_choose hq hp hl1 hlp)
  have hc2 : (q : ℤ) ^ (padicValNat q m - padicValNat q (d + 1)) ∣ (m.choose (d + 1) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_choose_of_zero hq (by omega))
  have hmul : (q : ℤ) ^ ((padicValNat q p - padicValNat q l) + s * J +
      (padicValNat q m - padicValNat q (d + 1))) ∣
      (p.choose l : ℤ) * (q : ℤ) ^ (s * J) * (m.choose (d + 1) : ℤ) := by
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul hc1 (dvd_refl _)) hc2
  have hvsum : padicValNat q l + padicValNat q (d + 1) ≤ J - 1 :=
    padicValNat_sum_le_odd hq hq2 hl1 hlJ hd1 hdJ
  have hexp : padicValNat q m + s + padicValNat q p ≤
      (padicValNat q p - padicValNat q l) + s * J + (padicValNat q m - padicValNat q (d + 1)) := by
    have hJ1 : 1 ≤ J := le_trans hl1 hlJ
    have h1 : 1 * (J - 1) ≤ s * (J - 1) := Nat.mul_le_mul_right _ hs
    have hmulJ : s * J = s + s * (J - 1) := by
      have : J = 1 + (J - 1) := by omega
      conv_lhs => rw [this, Nat.mul_add, mul_one]
    omega
  exact dvd_trans (pow_dvd_pow (q : ℤ) hexp) hmul

/-! ## Part 5: Rank of apparition `α(q)`, Pisano period `π(q)`, Matrix LTE, and Pairing -/

/-- Exact divisibility of differences `D_n` by odd prime powers once `q ∣ g`. -/
lemma diff_iff_odd (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
    {g : ℕ} (hg : ∀ m : ℤ, m ∣ (g : ℤ) ↔ m ∣ Zs G k 0 ∧ m ∣ Zs G k 1)
    {n0 : ℕ} (hn0 : ∀ m : ℤ, m ∣ Zs G k n0 ∧ m ∣ Zs G k (n0 + 1) → m ∣ (g : ℤ))
    {q p e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hp : 1 ≤ p)
    (hGn0 : ¬ (q : ℤ) ∣ G n0) (hGn1 : ¬ (q : ℤ) ∣ G (n0 + 1))
    (hqg : (q : ℤ) ∣ (g : ℤ)) :
    (∀ n, (q : ℤ) ^ e ∣ G (n + k) ^ p - G n ^ p) ↔
      (q : ℤ) ^ e ∣ (g : ℤ) * (q : ℤ) ^ padicValNat q p := by
  set a := padicValNat q p
  have hZ1 : ∀ n, (q : ℤ) ∣ Zs G k n :=
    dvd_Z_of_dvd G hG k q ((hg q).mp hqg).1 ((hg q).mp hqg).2
  constructor
  · intro hD
    by_cases he : e ≤ a
    · exact dvd_mul_of_dvd_right (pow_dvd_pow (q : ℤ) he) (g : ℤ)
    · have he1 : 1 ≤ e - a := by omega
      have hge : e = (e - a) + a := by omega
      rw [hge, pow_add]
      apply mul_dvd_mul_right
      apply hn0
      constructor
      · exact (lte_odd_exact hq hq2 hp he1 (G n0) (Zs G k n0) hGn0 (hZ1 n0)).mp
          (by rw [← hge]; simpa [Zs] using hD n0)
      · exact (lte_odd_exact hq hq2 hp he1 (G (n0 + 1)) (Zs G k (n0 + 1)) hGn1 (hZ1 (n0 + 1))).mp
          (by rw [← hge]; simpa [Zs] using hD (n0 + 1))
  · intro hdiv n
    by_cases he : e ≤ a
    · have h1 := lte_odd_ge hq hq2 hp (by omega : 1 ≤ 1) (G n) (Zs G k n) (by simpa using hZ1 n)
      have h2 : (q : ℤ) ^ e ∣ (q : ℤ) ^ (1 + a) := pow_dvd_pow (q : ℤ) (by omega)
      simpa [Zs] using dvd_trans h2 h1
    · have he1 : 1 ≤ e - a := by omega
      have hge : e = (e - a) + a := by omega
      have hqa_ne : ((q : ℤ) ^ a) ≠ 0 := pow_ne_zero a (by exact_mod_cast hq.ne_zero)
      have hg_dvd : (q : ℤ) ^ (e - a) ∣ (g : ℤ) := by
        rw [hge, pow_add] at hdiv
        exact (mul_dvd_mul_iff_right hqa_ne).mp hdiv
      have hZn : (q : ℤ) ^ (e - a) ∣ Zs G k n :=
        dvd_Z_of_dvd G hG k _ ((hg _).mp hg_dvd).1 ((hg _).mp hg_dvd).2 n
      have h1 := lte_odd_ge hq hq2 hp he1 (G n) (Zs G k n) hZn
      rw [← hge] at h1
      simpa [Zs] using h1

/-- Exact divisibility of differences `D_n` by powers of `2` once `2 ∣ g`. -/
lemma diff_iff_two (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
    {g : ℕ} (hg : ∀ m : ℤ, m ∣ (g : ℤ) ↔ m ∣ Zs G k 0 ∧ m ∣ Zs G k 1)
    {n0 : ℕ} (hn0 : ∀ m : ℤ, m ∣ Zs G k n0 ∧ m ∣ Zs G k (n0 + 1) → m ∣ (g : ℤ))
    {p e : ℕ} (hp : Odd p)
    (hGn0 : ¬ (2 : ℤ) ∣ G n0) (hGn1 : ¬ (2 : ℤ) ∣ G (n0 + 1))
    (h2g : (2 : ℤ) ∣ (g : ℤ)) :
    (∀ n, (2 : ℤ) ^ e ∣ G (n + k) ^ p - G n ^ p) ↔ (2 : ℤ) ^ e ∣ (g : ℤ) := by
  have hZ1 : ∀ n, (2 : ℤ) ∣ Zs G k n :=
    dvd_Z_of_dvd G hG k 2 ((hg 2).mp h2g).1 ((hg 2).mp h2g).2
  constructor
  · intro hD
    apply hn0
    exact ⟨(lte_two_exact hp (G n0) (Zs G k n0) hGn0 (hZ1 n0)).mp (by simpa [Zs] using hD n0),
           (lte_two_exact hp (G (n0 + 1)) (Zs G k (n0 + 1)) hGn1 (hZ1 (n0 + 1))).mp
             (by simpa [Zs] using hD (n0 + 1))⟩
  · intro hdiv n
    have hZn : (2 : ℤ) ^ e ∣ Zs G k n :=
      dvd_Z_of_dvd G hG k _ ((hg _).mp hdiv).1 ((hg _).mp hdiv).2 n
    exact dvd_trans hZn (sub_dvd_pow_sub_pow _ _ p)

/-- Matrix equivalence: `m ∣ baseF k` iff `M^k = 1 + m • A` for some `A`. -/
lemma M_pow_eq_one_add_iff (k : ℕ) (m : ℤ) :
    m ∣ (baseF k : ℤ) ↔ ∃ A : Matrix (Fin 2) (Fin 2) ℤ, M ^ k = 1 + m • A := by
  rw [F_hg]
  constructor
  · rintro ⟨h0, h1⟩
    simp only [Zs, Nat.zero_add, Nat.add_comm 1 k, F, Nat.fib_zero, Nat.fib_one,
      Nat.cast_zero, Nat.cast_one, sub_zero] at h0 h1
    obtain ⟨a, ha⟩ := h0
    obtain ⟨b, hb⟩ := h1
    refine ⟨!![b - a, a; a, b], ?_⟩
    rw [M_pow_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F] <;> linarith
  · rintro ⟨A, hA⟩
    rw [M_pow_entries] at hA
    have h01 := congr_fun (congr_fun hA 0) 1
    have h11 := congr_fun (congr_fun hA 1) 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, zero_add] at h01 h11
    refine ⟨?_, ?_⟩
    · simp only [Zs, Nat.zero_add, F, Nat.fib_zero, Nat.cast_zero, sub_zero]
      exact ⟨A 0 1, by simpa [F] using h01⟩
    · simp only [Zs, Nat.add_comm 1 k, F, Nat.fib_one, Nat.cast_one]
      exact ⟨A 1 1, by simp only [F] at h11; linarith⟩

/-- Existence of a positive Pisano period for every prime `q`. -/
lemma exists_pisano (q : ℕ) (hq : q.Prime) : ∃ k, 0 < k ∧ (q : ℤ) ∣ (baseF k : ℤ) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let f : Fin (q * q + 1) → ZMod q × ZMod q := fun i => ((F i.1 : ZMod q), (F (i.1 + 1) : ZMod q))
  have hcard : Fintype.card (ZMod q × ZMod q) < Fintype.card (Fin (q * q + 1)) := by
    simp [ZMod.card]
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  wlog hlt : a.1 < b.1 generalizing a b
  · exact this b a hab.symm hfab.symm hne.symm (by omega)
  have h0 : (q : ℤ) ∣ F b.1 - F a.1 := by
    have h1 := congr_arg Prod.fst hfab
    have : ((F b.1 - F a.1 : ℤ) : ZMod q) = 0 := by
      simp only [Int.cast_sub]; exact sub_eq_zero.mpr (by simpa [f] using h1.symm)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp this
  have h1 : (q : ℤ) ∣ F (b.1 + 1) - F (a.1 + 1) := by
    have h2 := congr_arg Prod.snd hfab
    have : ((F (b.1 + 1) - F (a.1 + 1) : ℤ) : ZMod q) = 0 := by
      simp only [Int.cast_sub]; exact sub_eq_zero.mpr (by simpa [f] using h2.symm)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp this
  set k := b.1 - a.1
  have hkpos : 0 < k := by omega
  have hback : ∀ n : ℕ, (q : ℤ) ∣ F (n + k) - F n ∧ (q : ℤ) ∣ F (n + 1 + k) - F (n + 1) →
      (q : ℤ) ∣ F k - F 0 ∧ (q : ℤ) ∣ F (1 + k) - F 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rintro ⟨ha1, ha2⟩
      apply ih
      refine ⟨?_, ha1⟩
      have hrec : F (n + k) - F n = (F (n + 1 + 1 + k) - F (n + 1 + 1)) - (F (n + 1 + k) - F (n + 1)) := by
        have h1 := F_rec (n + k)
        have h2 := F_rec n
        rw [show n + 1 + 1 + k = n + k + 2 by omega, show n + 1 + k = n + k + 1 by omega]
        linarith
      rw [hrec]; exact dvd_sub ha2 ha1
  have hba : a.1 + k = b.1 := by omega
  have hba1 : a.1 + 1 + k = b.1 + 1 := by omega
  have hres := hback a.1 ⟨by rw [hba]; exact h0, by rw [hba1]; exact h1⟩
  refine ⟨k, hkpos, (F_hg k q).mpr ?_⟩
  exact ⟨by simpa [Zs] using hres.1, by simpa [Zs] using hres.2⟩

lemma exists_alpha (q : ℕ) (hq : q.Prime) : ∃ k, 0 < k ∧ (q : ℤ) ∣ F k := by
  obtain ⟨k, hk, hbf⟩ := exists_pisano q hq
  refine ⟨k, hk, ?_⟩
  have h0 := ((F_hg k q).mp hbf).1
  simpa [Zs, F] using h0

/-- The Pisano period `π(q)`: least positive `k` with `q ∣ baseF k`. -/
noncomputable def pisano (q : ℕ) : ℕ :=
  if h : q.Prime then Nat.find (exists_pisano q h) else 1

/-- The rank of apparition `α(q)`: least positive `k` with `q ∣ F k`. -/
noncomputable def alpha (q : ℕ) : ℕ :=
  if h : q.Prime then Nat.find (exists_alpha q h) else 1

lemma pisano_spec {q : ℕ} (hq : q.Prime) : 0 < pisano q ∧ (q : ℤ) ∣ (baseF (pisano q) : ℤ) := by
  simp only [pisano, dif_pos hq]
  exact Nat.find_spec (exists_pisano q hq)

lemma pisano_min {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hbf : (q : ℤ) ∣ (baseF k : ℤ)) :
    pisano q ≤ k := by
  simp only [pisano, dif_pos hq]
  exact Nat.find_min' (exists_pisano q hq) ⟨hk, hbf⟩

lemma alpha_spec {q : ℕ} (hq : q.Prime) : 0 < alpha q ∧ (q : ℤ) ∣ F (alpha q) := by
  simp only [alpha, dif_pos hq]
  exact Nat.find_spec (exists_alpha q hq)

lemma alpha_min {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hFk : (q : ℤ) ∣ F k) :
    alpha q ≤ k := by
  simp only [alpha, dif_pos hq]
  exact Nat.find_min' (exists_alpha q hq) ⟨hk, hFk⟩

lemma baseF_dvd_add_iff {a b : ℕ} {m : ℤ} (ha : m ∣ (baseF a : ℤ)) :
    m ∣ (baseF (a + b) : ℤ) ↔ m ∣ (baseF b : ℤ) := by
  simp only [M_pow_eq_one_add_iff] at ha ⊢
  obtain ⟨A, hA⟩ := ha
  have hsub : ∀ X : Matrix (Fin 2) (Fin 2) ℤ,
      (∃ B, M ^ a * X = 1 + m • B) ↔ (∃ B, X = 1 + m • B) := by
    intro X
    rw [hA, add_mul, one_mul, Matrix.smul_mul]
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨B - A * X, ?_⟩
      calc X = (X + m • (A * X)) - m • (A * X) := by abel
        _ = (1 + m • B) - m • (A * X) := by rw [hB]
        _ = 1 + m • (B - A * X) := by rw [smul_sub]; abel
    · rintro ⟨B, rfl⟩
      refine ⟨B + A * (1 + m • B), ?_⟩
      rw [smul_add]; abel
  rw [pow_add]
  exact hsub (M ^ b)

lemma baseF_dvd_mul {a : ℕ} {m : ℤ} (ha : m ∣ (baseF a : ℤ)) (d : ℕ) :
    m ∣ (baseF (d * a) : ℤ) := by
  induction d with
  | zero => simp [baseF]
  | succ d ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    exact (baseF_dvd_add_iff ha).mpr ih

/-- `q ∣ baseF k ↔ pisano q ∣ k`. -/
theorem pisano_dvd_iff {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (q : ℤ) ∣ (baseF k : ℤ) ↔ pisano q ∣ k := by
  have hsp := pisano_spec hq
  constructor
  · intro hk
    have hdiv : (q : ℤ) ∣ (baseF (k % pisano q) : ℤ) := by
      have heq : k = pisano q * (k / pisano q) + k % pisano q := (Nat.div_add_mod k (pisano q)).symm
      rw [heq, mul_comm] at hk
      exact (baseF_dvd_add_iff (baseF_dvd_mul hsp.2 (k / pisano q))).mp hk
    by_contra hnd
    have hrpos : 0 < k % pisano q := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hlt : k % pisano q < pisano q := Nat.mod_lt k hsp.1
    have hle := pisano_min hq hrpos hdiv
    omega
  · rintro ⟨d, rfl⟩
    rw [mul_comm]
    exact baseF_dvd_mul hsp.2 d

/-- `q ∣ F k ↔ alpha q ∣ k`. -/
theorem alpha_dvd_iff {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (q : ℤ) ∣ F k ↔ alpha q ∣ k := by
  have hsp := alpha_spec hq
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hstep : ∀ a b : ℕ, (q : ℤ) ∣ F a → ((q : ℤ) ∣ F (a + b) ↔ (q : ℤ) ∣ F b) := by
    intro a b hFa
    have hadd := add_law F F_rec b a
    have hnot : ¬ (q : ℤ) ∣ F (a + 1) := by
      intro hFa1
      have hc := cassini_F a
      have hd1 : (q : ℤ) ∣ (-1 : ℤ) ^ a := by
        rw [← hc]
        exact dvd_sub (dvd_sub (dvd_pow hFa1 (by norm_num)) (dvd_mul_of_dvd_left hFa _))
          (dvd_pow hFa (by norm_num))
      have hd1' : (q : ℤ) ∣ 1 := by
        rcases Nat.even_or_odd a with he | ho
        · rwa [he.neg_one_pow] at hd1
        · rw [ho.neg_one_pow] at hd1; exact dvd_neg.mp hd1
      exact hqp.not_dvd_one hd1'
    have hcongr : (q : ℤ) ∣ F (a + b) - F (a + 1) * F b := by
      have h1 := add_law F F_rec a b
      rw [Nat.add_comm b a] at h1
      have : F (a + b) - F (a + 1) * F b = F a * (F (b + 1) - F b) := by linarith
      rw [this]; exact dvd_mul_of_dvd_left hFa _
    constructor
    · intro hab
      have hmul : (q : ℤ) ∣ F (a + 1) * F b := by
        have : F (a + 1) * F b = F (a + b) - (F (a + b) - F (a + 1) * F b) := by ring
        rw [this]; exact dvd_sub hab hcongr
      exact (hqp.dvd_or_dvd hmul).resolve_left hnot
    · intro hb
      have : F (a + b) = (F (a + b) - F (a + 1) * F b) + F (a + 1) * F b := by ring
      rw [this]; exact dvd_add hcongr (dvd_mul_of_dvd_right hb _)
  have hmul : ∀ d : ℕ, (q : ℤ) ∣ F (d * alpha q) := by
    intro d
    induction d with
    | zero => simp [F]
    | succ d ih =>
      rw [Nat.succ_mul, Nat.add_comm]
      exact (hstep (alpha q) (d * alpha q) hsp.2).mpr ih
  constructor
  · intro hFk
    have hrem : (q : ℤ) ∣ F (k % alpha q) := by
      have heq : k = alpha q * (k / alpha q) + k % alpha q := (Nat.div_add_mod k (alpha q)).symm
      rw [heq, mul_comm] at hFk
      exact (hstep _ _ (hmul (k / alpha q))).mp hFk
    by_contra hnd
    have hrpos : 0 < k % alpha q := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
    have hlt : k % alpha q < alpha q := Nat.mod_lt k hsp.1
    have hle := alpha_min hq hrpos hrem
    omega
  · rintro ⟨d, rfl⟩
    rw [mul_comm]; exact hmul d

/-- **Matrix LTE for `baseF` at odd primes `q`:**
If `1 ≤ padicValNat q (baseF k)` and `1 ≤ m`, then
`padicValNat q (baseF (m * k)) = padicValNat q m + padicValNat q (baseF k)`. -/
theorem padicValNat_baseF_mul_odd {q k m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hs : 1 ≤ padicValNat q (baseF k)) :
    padicValNat q (baseF (m * k)) = padicValNat q m + padicValNat q (baseF k) := by
  have : Fact q.Prime := ⟨hq⟩
  set s := padicValNat q (baseF k)
  set r := padicValNat q m
  have hbk_pos : 0 < baseF k := baseF_pos k hk
  have hbmk_pos : 0 < baseF (m * k) := baseF_pos (m * k) (Nat.mul_pos hm hk)
  have hqs_dvd : (q : ℤ) ^ s ∣ (baseF k : ℤ) := Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
  obtain ⟨A, hA⟩ := (M_pow_eq_one_add_iff k ((q : ℤ) ^ s)).mp hqs_dvd
  -- Expand M^(m*k) - 1 = m * q^s • A + ∑_{j=2}^m C(m,j) * q^(j*s) • A^j
  have hexp : M ^ (m * k) - 1 - ((m : ℤ) * (q : ℤ) ^ s) • A =
      ∑ j ∈ Ico 2 (m + 1), ((m.choose j : ℤ) * ((q : ℤ) ^ s) ^ j) • A ^ j := by
    have hpow : M ^ (m * k) = ((q : ℤ) ^ s • A + 1) ^ m := by
      rw [mul_comm, pow_mul, hA, add_comm]
    have hcomm : Commute (((q : ℤ) ^ s) • A) (1 : Matrix (Fin 2) (Fin 2) ℤ) := Commute.one_right _
    rw [hpow, hcomm.add_pow]
    have hsp : ∀ j : ℕ, (((q : ℤ) ^ s) • A) ^ j = (((q : ℤ) ^ s) ^ j) • A ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hterm : ∑ j ∈ range (m + 1), (((q : ℤ) ^ s) • A) ^ j * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (m - j) *
        (m.choose j : Matrix (Fin 2) (Fin 2) ℤ) =
        ∑ j ∈ range (m + 1), ((m.choose j : ℤ) * ((q : ℤ) ^ s) ^ j) • A ^ j := by
      apply sum_congr rfl
      intro j _
      rw [one_pow, mul_one, hsp j, Matrix.smul_mul, ← Nat.cast_comm (m.choose j) (A ^ j),
        ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, mul_comm]
    rw [hterm]
    by_cases hm1 : m = 1
    · subst hm1; simp [Finset.sum_range_succ]
    · have h2 : 2 ≤ m + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ h2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one, one_smul, Nat.choose_one_right, pow_one]
      abel
  -- Every entry of the RHS is divisible by q^(r + s + 1)
  have hrhs_dvd : ∀ i j : Fin 2,
      (q : ℤ) ^ (r + s + 1) ∣ (M ^ (m * k) - 1 - ((m : ℤ) * (q : ℤ) ^ s) • A) i j := by
    intro i j
    rw [hexp, Matrix.sum_apply]
    apply Finset.dvd_sum
    intro t ht
    have ht2 : 2 ≤ t := (mem_Ico.mp ht).1
    have htm : t ≤ m := Nat.lt_succ_iff.mp (mem_Ico.mp ht).2
    simp only [Matrix.smul_apply, smul_eq_mul]
    apply dvd_mul_of_dvd_left
    have hc : (q : ℤ) ^ (r - padicValNat q t) ∣ (m.choose t : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_choose hq hm (by omega) htm)
    have hmul : (q : ℤ) ^ ((r - padicValNat q t) + s * t) ∣
        (m.choose t : ℤ) * ((q : ℤ) ^ s) ^ t := by
      rw [pow_add, ← pow_mul]
      exact mul_dvd_mul hc (dvd_refl _)
    have hvt : padicValNat q t ≤ t - 2 := padicValNat_le_sub_two hq hq2 ht2
    have hle : r + s + 1 ≤ (r - padicValNat q t) + s * t := by
      have hst : s + (t - 1) ≤ s * t := by
        have h1 : 1 * (t - 1) ≤ s * (t - 1) := Nat.mul_le_mul_right _ hs
        have h2 : s * t = s + s * (t - 1) := by
          have : t = 1 + (t - 1) := by omega
          conv_lhs => rw [this, Nat.mul_add, mul_one]
        omega
      omega
    exact dvd_trans (pow_dvd_pow (q : ℤ) hle) hmul
  -- Lower bound: q^(r + s) ∣ baseF (m * k)
  have hge : r + s ≤ padicValNat q (baseF (m * k)) := by
    rw [← padicValNat_dvd_iff_le hbmk_pos.ne']
    rw [← Int.natCast_dvd_natCast, F_hg]
    have hqr : (q : ℤ) ^ r ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
    have hmqs : (q : ℤ) ^ (r + s) ∣ (m : ℤ) * (q : ℤ) ^ s := by
      rw [pow_add]; exact mul_dvd_mul hqr (dvd_refl _)
    have hent : ∀ i j : Fin 2, (q : ℤ) ^ (r + s) ∣ (M ^ (m * k) - 1) i j := by
      intro i j
      have h1 := dvd_trans (pow_dvd_pow (q : ℤ) (by omega : r + s ≤ r + s + 1)) (hrhs_dvd i j)
      have h2 : (q : ℤ) ^ (r + s) ∣ (((m : ℤ) * (q : ℤ) ^ s) • A) i j := by
        simp only [Matrix.smul_apply, smul_eq_mul]
        exact dvd_mul_of_dvd_left hmqs _
      have heq : (M ^ (m * k) - 1) i j =
          (M ^ (m * k) - 1 - ((m : ℤ) * (q : ℤ) ^ s) • A) i j +
            (((m : ℤ) * (q : ℤ) ^ s) • A) i j := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact dvd_add h1 h2
    have h01 := hent 0 1
    have h11 := hent 1 1
    rw [M_pow_entries] at h01 h11
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_eq, sub_zero] at h01 h11
    exact ⟨by simpa [Zs, F] using h01, by simpa [Zs, F, Nat.add_comm 1 (m * k)] using h11⟩
  -- Upper bound: ¬ q^(r + s + 1) ∣ baseF (m * k)
  have hle : padicValNat q (baseF (m * k)) ≤ r + s := by
    by_contra hgt
    push Not at hgt
    have hd : (q : ℤ) ^ (r + s + 1) ∣ (baseF (m * k) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans (pow_dvd_pow q hgt) pow_padicValNat_dvd)
    have hF01 : (q : ℤ) ^ (r + s + 1) ∣ (M ^ (m * k) - 1) 0 1 := by
      have h0 := ((F_hg (m * k) _).mp hd).1
      rw [M_pow_entries]
      simpa [Zs, F] using h0
    have hF11 : (q : ℤ) ^ (r + s + 1) ∣ (M ^ (m * k) - 1) 1 1 := by
      have h1 := ((F_hg (m * k) _).mp hd).2
      rw [M_pow_entries]
      simpa [Zs, F, Nat.add_comm 1 (m * k)] using h1
    have hA_dvd : ∀ i j : Fin 2, (q : ℤ) ^ (r + s + 1) ∣ (M ^ (m * k) - 1) i j → (q : ℤ) ∣ A i j := by
      intro i j hij
      have h1 : (q : ℤ) ^ (r + s + 1) ∣ (m : ℤ) * (q : ℤ) ^ s * A i j := by
        have heq : (m : ℤ) * (q : ℤ) ^ s * A i j =
            (M ^ (m * k) - 1) i j - (M ^ (m * k) - 1 - ((m : ℤ) * (q : ℤ) ^ s) • A) i j := by
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [heq]; exact dvd_sub hij (hrhs_dvd i j)
      obtain ⟨m', hm'⟩ : q ^ r ∣ m := pow_padicValNat_dvd
      have hm'nd : ¬ q ∣ m' := by
        intro hqm'
        obtain ⟨u, rfl⟩ := hqm'
        have : q ^ (r + 1) ∣ m := ⟨u, by rw [hm', pow_succ]; ring⟩
        have := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mp this
        omega
      have h2 : (q : ℤ) ^ (r + s) * (q : ℤ) ∣ (q : ℤ) ^ (r + s) * ((m' : ℤ) * A i j) := by
        rw [← pow_succ]
        convert h1 using 1
        rw [hm', pow_add]; push_cast; ring
      have hqrs_ne : ((q : ℤ) ^ (r + s)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne_zero)
      have h3 : (q : ℤ) ∣ (m' : ℤ) * A i j := (mul_dvd_mul_iff_left hqrs_ne).mp h2
      have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      exact (hqp.dvd_or_dvd h3).resolve_left (fun h => hm'nd (Int.natCast_dvd_natCast.mp h))
    have hA01 := hA_dvd 0 1 hF01
    have hA11 := hA_dvd 1 1 hF11
    have hbs1 : (q : ℤ) ^ (s + 1) ∣ (baseF k : ℤ) := by
      rw [F_hg]
      have h01 := congr_fun (congr_fun hA 0) 1
      have h11 := congr_fun (congr_fun hA 1) 1
      rw [M_pow_entries] at h01 h11
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, zero_add] at h01 h11
      refine ⟨?_, ?_⟩
      · simp only [Zs, Nat.zero_add, F, Nat.fib_zero, Nat.cast_zero, sub_zero]
        rw [show (Nat.fib k : ℤ) = (q : ℤ) ^ s * A 0 1 by simpa [F] using h01, pow_succ]
        exact mul_dvd_mul_left _ hA01
      · simp only [Zs, Nat.add_comm 1 k, F, Nat.fib_one, Nat.cast_one]
        rw [show (Nat.fib (k + 1) : ℤ) - 1 = (q : ℤ) ^ s * A 1 1 by
          have : F (k + 1) = 1 + (q : ℤ) ^ s * A 1 1 := h11
          simp only [F] at this; linarith, pow_succ]
        exact mul_dvd_mul_left _ hA11
    have hle' := (padicValNat_dvd_iff_le hbk_pos.ne').mp (Int.natCast_dvd_natCast.mp hbs1)
    omega
  omega

/-- Exact identity `F (2 * m) = F m * L m`. -/
lemma F_two_mul (m : ℕ) : F (2 * m) = F m * L m := by
  have h := add_law F F_rec m m
  rw [show m + m = 2 * m by omega] at h
  rw [h, luc_from_fib m]
  ring

/-- Exact identity `F (m + 1) * L m - F (2 * m + 1) = (-1)^m`. -/
lemma F_two_mul_add_one (m : ℕ) : F (m + 1) * L m - F (2 * m + 1) = (-1 : ℤ) ^ m := by
  have h := add_law F F_rec (m + 1) m
  rw [show m + (m + 1) = 2 * m + 1 by omega] at h
  have h2 := F_rec m
  have hc := cassini_F m
  have hl := luc_from_fib m
  rw [h, hl]
  have h3 : F (m + 1 + 1) = F m + F (m + 1) := F_rec m
  rw [h3]
  linarith

/-- If `q` is a prime and `alpha q % 4 = 2`, then `pisano q = alpha q`. -/
theorem pisano_eq_alpha_of_mod_four_eq_two {q : ℕ} (hq : q.Prime)
    (hal : alpha q % 4 = 2) : pisano q = alpha q := by
  have hsp_a := alpha_spec hq
  have hsp_p := pisano_spec hq
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  set m := alpha q / 2
  have hm_eq : alpha q = 2 * m := by omega
  have hm_odd : Odd m := ⟨m / 2, by omega⟩
  have hnot_Fm : ¬ (q : ℤ) ∣ F m := by
    intro hFm
    have hle := alpha_min hq (by omega : 0 < m) hFm
    omega
  have hLm : (q : ℤ) ∣ L m := by
    have h2m : (q : ℤ) ∣ F m * L m := by rw [← F_two_mul, ← hm_eq]; exact hsp_a.2
    exact (hqp.dvd_or_dvd h2m).resolve_left hnot_Fm
  have hFa1 : (q : ℤ) ∣ F (alpha q + 1) - 1 := by
    have h := F_two_mul_add_one m
    rw [hm_odd.neg_one_pow, ← hm_eq] at h
    have : F (alpha q + 1) - 1 = F (m + 1) * L m := by linarith
    rw [this]; exact dvd_mul_of_dvd_right hLm _
  have hbf : (q : ℤ) ∣ (baseF (alpha q) : ℤ) := by
    rw [F_hg]
    exact ⟨by simpa [Zs, F] using hsp_a.2, by simpa [Zs, F, Nat.add_comm 1 (alpha q)] using hFa1⟩
  have hle1 : pisano q ≤ alpha q := pisano_min hq hsp_a.1 hbf
  have hle2 : alpha q ≤ pisano q := by
    have hFp : (q : ℤ) ∣ F (pisano q) := by
      have h0 := ((F_hg (pisano q) q).mp hsp_p.2).1
      simpa [Zs, F] using h0
    exact alpha_min hq hsp_p.1 hFp
  omega

/-- For any odd prime `q` with `alpha q % 4 ≠ 2`, `pisano q` is even and
`M ^ (pisano q / 2) ≡ -1 (mod q ^ padicValNat q (baseF (pisano q)))`. -/
theorem half_pisano_neg_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hal : alpha q % 4 ≠ 2) :
    2 ∣ pisano q ∧
      ∀ (G : ℕ → ℤ), (∀ n, G (n + 2) = G n + G (n + 1)) →
        ∀ i, (q : ℤ) ^ padicValNat q (baseF (pisano q)) ∣ G (i + pisano q / 2) + G i := by
  have hsp_a := alpha_spec hq
  have hsp_p := pisano_spec hq
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hnot2 : ¬ (q : ℤ) ∣ 2 := fun hd =>
    hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (Int.natCast_dvd_natCast.mp hd))
  -- Step 1: find h > 0 with 2 * h = pisano q and (M^h + 1) entries divisible by q
  have hhalf : ∃ h : ℕ, 2 * h = pisano q ∧ ∀ r c : Fin 2, (q : ℤ) ∣ (M ^ h + 1) r c := by
    by_cases heven : alpha q % 2 = 0
    · -- alpha q % 4 = 0, so alpha q = 2 * m with m even
      set m := alpha q / 2
      have hm_eq : alpha q = 2 * m := by omega
      have hm_even : Even m := ⟨m / 2, by omega⟩
      have hnot_Fm : ¬ (q : ℤ) ∣ F m := by
        intro hFm; have := alpha_min hq (by omega : 0 < m) hFm; omega
      have hLm : (q : ℤ) ∣ L m := by
        have h2m : (q : ℤ) ∣ F m * L m := by rw [← F_two_mul, ← hm_eq]; exact hsp_a.2
        exact (hqp.dvd_or_dvd h2m).resolve_left hnot_Fm
      have hFa1 : (q : ℤ) ∣ F (alpha q + 1) + 1 := by
        have h := F_two_mul_add_one m
        rw [hm_even.neg_one_pow, ← hm_eq] at h
        have : F (alpha q + 1) + 1 = F (m + 1) * L m := by linarith
        rw [this]; exact dvd_mul_of_dvd_right hLm _
      have hMa : ∀ r c : Fin 2, (q : ℤ) ∣ (M ^ alpha q + 1) r c := by
        intro r c
        rw [M_pow_entries]
        fin_cases r <;> fin_cases c <;> simp
        · have : F (alpha q + 1) - F (alpha q) + 1 = (F (alpha q + 1) + 1) - F (alpha q) := by ring
          rw [this]; exact dvd_sub hFa1 hsp_a.2
        · exact hsp_a.2
        · exact hsp_a.2
        · exact hFa1
      -- M^(2*alpha q) ≡ 1 (mod q), so pisano q ∣ 2 * alpha q
      have h2a_bf : (q : ℤ) ∣ (baseF (2 * alpha q) : ℤ) := by
        rw [M_pow_eq_one_add_iff]
        have hB : ∃ B : Matrix (Fin 2) (Fin 2) ℤ, M ^ alpha q = -1 + (q : ℤ) • B := by
          refine ⟨Matrix.of (fun r c => ((M ^ alpha q + 1) r c) / (q : ℤ)), ?_⟩
          ext r c
          have hdiv := Int.mul_ediv_cancel' (hMa r c)
          rw [Matrix.add_apply] at hdiv
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.of_apply]
          linarith
        obtain ⟨B, hB⟩ := hB
        refine ⟨-2 • B + (q : ℤ) • (B * B), ?_⟩
        rw [two_mul, pow_add, hB]
        ext r c
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
        fin_cases r <;> fin_cases c <;> simp <;> ring
      have hp_dvd : pisano q ∣ 2 * alpha q := (pisano_dvd_iff hq _).mp h2a_bf
      have ha_dvd : alpha q ∣ pisano q := by
        rw [← alpha_dvd_iff hq]
        have h0 := ((F_hg (pisano q) q).mp hsp_p.2).1
        simpa [Zs, F] using h0
      have hne_a : pisano q ≠ alpha q := by
        intro heq
        have h1 := ((F_hg (pisano q) q).mp hsp_p.2).2
        rw [heq] at h1
        have hsub : (q : ℤ) ∣ F (alpha q + 1) - 1 := by simpa [Zs, F, Nat.add_comm 1 (alpha q)] using h1
        have : (2 : ℤ) = (F (alpha q + 1) + 1) - (F (alpha q + 1) - 1) := by ring
        exact hnot2 (by rw [this]; exact dvd_sub hFa1 hsub)
      obtain ⟨d, hd⟩ := ha_dvd
      have hd2 : d ∣ 2 := by
        obtain ⟨e, he⟩ := hp_dvd
        have h1 : alpha q * (d * e) = alpha q * 2 := by nlinarith
        have h2 : d * e = 2 := Nat.eq_of_mul_eq_mul_left hsp_a.1 h1
        exact ⟨e, h2.symm⟩
      have hd_eq : d = 2 := by
        have hle := Nat.le_of_dvd (by norm_num) hd2
        have hd0 : d ≠ 0 := fun h => by rw [h, mul_zero] at hd; have := hsp_p.1; omega
        have hd1 : d ≠ 1 := fun h => hne_a (by rw [hd, h, mul_one])
        omega
      exact ⟨alpha q, by rw [hd, hd_eq, mul_comm], hMa⟩
    · -- alpha q is odd: F (alpha q + 1)^2 ≡ -1 (mod q), so M^(2*alpha q) ≡ -1, pisano = 4*alpha q
      have ha_odd : Odd (alpha q) := ⟨alpha q / 2, by omega⟩
      have hc_sq : (q : ℤ) ∣ F (alpha q + 1) ^ 2 + 1 := by
        have hc := cassini_F (alpha q)
        rw [ha_odd.neg_one_pow] at hc
        have : F (alpha q + 1) ^ 2 + 1 = F (alpha q) * (F (alpha q + 1) + F (alpha q)) := by linarith
        rw [this]; exact dvd_mul_of_dvd_left hsp_a.2 _
      have hM2a : ∀ r c : Fin 2, (q : ℤ) ∣ (M ^ (2 * alpha q) + 1) r c := by
        have h1 : ∀ r c : Fin 2, (q : ℤ) ∣ (M ^ alpha q - F (alpha q + 1) • 1) r c := by
          intro r c
          rw [M_pow_entries, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          fin_cases r <;> fin_cases c <;> simp
          · exact hsp_a.2
          · exact hsp_a.2
          · exact hsp_a.2
        have hB : ∃ B : Matrix (Fin 2) (Fin 2) ℤ, M ^ alpha q = F (alpha q + 1) • 1 + (q : ℤ) • B := by
          refine ⟨Matrix.of (fun r c => ((M ^ alpha q - F (alpha q + 1) • 1) r c) / (q : ℤ)), ?_⟩
          ext r c
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
          rw [Int.mul_ediv_cancel' (h1 r c), Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        obtain ⟨B, hB⟩ := hB
        intro r c
        rw [two_mul, pow_add, hB]
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, Fin.sum_univ_two]
        fin_cases r <;> fin_cases c <;> simp
        · have : (F (alpha q + 1) + (q : ℤ) * B 0 0) * (F (alpha q + 1) + (q : ℤ) * B 0 0) +
              (q : ℤ) * B 0 1 * ((q : ℤ) * B 1 0) + 1 =
              (F (alpha q + 1) ^ 2 + 1) + (q : ℤ) * (2 * F (alpha q + 1) * B 0 0 +
                (q : ℤ) * B 0 0 * B 0 0 + (q : ℤ) * B 0 1 * B 1 0) := by ring
          rw [this]; exact dvd_add hc_sq (dvd_mul_right _ _)
        · have : (F (alpha q + 1) + (q : ℤ) * B 0 0) * ((q : ℤ) * B 0 1) +
              (q : ℤ) * B 0 1 * (F (alpha q + 1) + (q : ℤ) * B 1 1) =
              (q : ℤ) * (2 * F (alpha q + 1) * B 0 1 + (q : ℤ) * B 0 0 * B 0 1 +
                (q : ℤ) * B 0 1 * B 1 1) := by ring
          rw [this]; exact dvd_mul_right _ _
        · have : (q : ℤ) * B 1 0 * (F (alpha q + 1) + (q : ℤ) * B 0 0) +
              (F (alpha q + 1) + (q : ℤ) * B 1 1) * ((q : ℤ) * B 1 0) =
              (q : ℤ) * (2 * F (alpha q + 1) * B 1 0 + (q : ℤ) * B 1 0 * B 0 0 +
                (q : ℤ) * B 1 1 * B 1 0) := by ring
          rw [this]; exact dvd_mul_right _ _
        · have : (q : ℤ) * B 1 0 * ((q : ℤ) * B 0 1) +
              (F (alpha q + 1) + (q : ℤ) * B 1 1) * (F (alpha q + 1) + (q : ℤ) * B 1 1) + 1 =
              (F (alpha q + 1) ^ 2 + 1) + (q : ℤ) * (2 * F (alpha q + 1) * B 1 1 +
                (q : ℤ) * B 1 0 * B 0 1 + (q : ℤ) * B 1 1 * B 1 1) := by ring
          rw [this]; exact dvd_add hc_sq (dvd_mul_right _ _)
      -- M^(4*alpha q) ≡ 1 (mod q), so pisano q ∣ 4 * alpha q
      have h4a_bf : (q : ℤ) ∣ (baseF (4 * alpha q) : ℤ) := by
        rw [M_pow_eq_one_add_iff]
        have hB : ∃ B : Matrix (Fin 2) (Fin 2) ℤ, M ^ (2 * alpha q) = -1 + (q : ℤ) • B := by
          refine ⟨Matrix.of (fun r c => ((M ^ (2 * alpha q) + 1) r c) / (q : ℤ)), ?_⟩
          ext r c
          have hdiv := Int.mul_ediv_cancel' (hM2a r c)
          rw [Matrix.add_apply] at hdiv
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
            Matrix.of_apply]
          linarith
        obtain ⟨B, hB⟩ := hB
        refine ⟨-2 • B + (q : ℤ) • (B * B), ?_⟩
        rw [show 4 * alpha q = 2 * alpha q + 2 * alpha q by omega, pow_add, hB]
        ext r c
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
        fin_cases r <;> fin_cases c <;> simp <;> ring
      have hp_dvd : pisano q ∣ 4 * alpha q := (pisano_dvd_iff hq _).mp h4a_bf
      have ha_dvd : alpha q ∣ pisano q := by
        rw [← alpha_dvd_iff hq]
        have h0 := ((F_hg (pisano q) q).mp hsp_p.2).1
        simpa [Zs, F] using h0
      have hne_2a : ¬ pisano q ∣ 2 * alpha q := by
        intro hdvd
        have hbf := (pisano_dvd_iff hq _).mpr hdvd
        have h1 := ((F_hg (2 * alpha q) q).mp hbf).2
        have hsub : (q : ℤ) ∣ F (2 * alpha q + 1) - 1 := by
          simpa [Zs, F, Nat.add_comm 1 (2 * alpha q)] using h1
        have hadd := hM2a 1 1
        rw [M_pow_entries] at hadd
        simp only [Matrix.add_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
          Matrix.one_apply_eq] at hadd
        have : (2 : ℤ) = (F (2 * alpha q + 1) + 1) - (F (2 * alpha q + 1) - 1) := by ring
        exact hnot2 (by rw [this]; exact dvd_sub hadd hsub)
      obtain ⟨d, hd⟩ := ha_dvd
      have hd4 : d ∣ 4 := by
        obtain ⟨e, he⟩ := hp_dvd
        have h1 : alpha q * (d * e) = alpha q * 4 := by nlinarith
        have h2 : d * e = 4 := Nat.eq_of_mul_eq_mul_left hsp_a.1 h1
        exact ⟨e, h2.symm⟩
      have hd_eq : d = 4 := by
        have hle := Nat.le_of_dvd (by norm_num) hd4
        have hd0 : d ≠ 0 := fun h => by rw [h, mul_zero] at hd; have := hsp_p.1; omega
        have hd1 : d ≠ 1 := fun h => hne_2a ⟨2, by rw [hd, h]; ring⟩
        have hd2 : d ≠ 2 := fun h => hne_2a ⟨1, by rw [hd, h]; ring⟩
        have hd3 : d ≠ 3 := fun h => by rw [h] at hd4; norm_num at hd4
        omega
      exact ⟨2 * alpha q, by rw [hd, hd_eq]; ring, hM2a⟩
  obtain ⟨h, hh2, hMh_modq⟩ := hhalf
  have h2dvd : 2 ∣ pisano q := ⟨h, hh2.symm⟩
  have hh_eq : pisano q / 2 = h := by omega
  refine ⟨h2dvd, ?_⟩
  rw [hh_eq]
  -- Step 2: Lift M^h + 1 ≡ 0 (mod q) to mod q^s via det(M^h - 1) ≡ 4 (mod q)
  have : Fact q.Prime := ⟨hq⟩
  set s := padicValNat q (baseF (pisano q))
  have hqs_bf : (q : ℤ) ^ s ∣ (baseF (pisano q) : ℤ) :=
    Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
  obtain ⟨A, hA⟩ := (M_pow_eq_one_add_iff (pisano q) ((q : ℤ) ^ s)).mp hqs_bf
  set D : Matrix (Fin 2) (Fin 2) ℤ := M ^ h - 1
  have hD_prod : D * (M ^ h + 1) = ((q : ℤ) ^ s) • A := by
    have : D * (M ^ h + 1) = M ^ (2 * h) - 1 := by
      dsimp only [D]
      rw [two_mul, pow_add]
      noncomm_ring
    rw [this, hh2, hA]
    abel
  have hD_det_mod : (q : ℤ) ∣ D.det - 4 := by
    have hd00 : (q : ℤ) ∣ D 0 0 + 2 := by
      have := hMh_modq 0 0
      simpa [D, Matrix.sub_apply, Matrix.add_apply, show ((M ^ h) 0 0 - 1) + 2 = (M ^ h) 0 0 + 1 by ring] using this
    have hd11 : (q : ℤ) ∣ D 1 1 + 2 := by
      have := hMh_modq 1 1
      simpa [D, Matrix.sub_apply, Matrix.add_apply, show ((M ^ h) 1 1 - 1) + 2 = (M ^ h) 1 1 + 1 by ring] using this
    have hd01 : (q : ℤ) ∣ D 0 1 := by
      have := hMh_modq 0 1
      simpa [D, Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] using this
    have hd10 : (q : ℤ) ∣ D 1 0 := by
      have := hMh_modq 1 0
      simpa [D, Matrix.sub_apply, Matrix.add_apply,
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] using this
    rw [Matrix.det_fin_two]
    have : D 0 0 * D 1 1 - D 0 1 * D 1 0 - 4 =
        (D 0 0 + 2) * D 1 1 - 2 * (D 1 1 + 2) - D 0 1 * D 1 0 := by ring
    rw [this]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left hd00 _) (dvd_mul_of_dvd_right hd11 2))
      (dvd_mul_of_dvd_left hd01 _)
  have hD_det_nd : ¬ (q : ℤ) ∣ D.det := by
    intro hdiv
    have h4 : (q : ℤ) ∣ 4 := by
      have : (4 : ℤ) = D.det - (D.det - 4) := by ring
      rw [this]; exact dvd_sub hdiv hD_det_mod
    have h2 : (q : ℤ) ∣ 2 := hqp.dvd_of_dvd_pow (show (q : ℤ) ∣ (2 : ℤ) ^ 2 by norm_num; exact h4)
    exact hnot2 h2
  have hMh_qs : ∀ r c : Fin 2, (q : ℤ) ^ s ∣ (M ^ h + 1) r c := by
    have hadj : D.det • (M ^ h + 1) = ((q : ℤ) ^ s) • (D.adjugate * A) := by
      have h1 : D.adjugate * (D * (M ^ h + 1)) = D.adjugate * (((q : ℤ) ^ s) • A) := by
        rw [hD_prod]
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul] at h1
      exact h1
    have hcop : IsCoprime ((q : ℤ) ^ s) D.det := (hqp.coprime_iff_not_dvd.mpr hD_det_nd).pow_left
    intro r c
    have hrc := congr_fun (congr_fun hadj r) c
    simp only [Matrix.smul_apply, smul_eq_mul] at hrc
    have hd : (q : ℤ) ^ s ∣ D.det * (M ^ h + 1) r c := ⟨(D.adjugate * A) r c, hrc⟩
    exact hcop.dvd_of_dvd_mul_left hd
  -- Apply (M^h + 1) to ![G i, G (i + 1)]
  intro G hG i
  have hvec := congr_fun (M_pow_mul_vec G hG h i) 0
  have heq : G (i + h) + G i = ((M ^ h + 1).mulVec ![G i, G (i + 1)]) 0 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, hvec]
    simp
  rw [heq]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact dvd_add (dvd_mul_of_dvd_left (hMh_qs 0 0) _) (dvd_mul_of_dvd_left (hMh_qs 0 1) _)

/-- **Pairing Theorem (`α(q) ≢ 2 mod 4`):**
For every odd prime `q` with `α(q) % 4 ≠ 2`, every odd `p`, and every Fibonacci-type sequence `G`:
`q ^ (v_q(baseF(π(q))) + v_q(p)) ∣ win G p (π(q)) 0`.
Note: This includes `q = 5` for Fibonacci (since `α(5) = 5 ≡ 1 mod 4`) and even Wall–Sun–Sun primes! -/
theorem win_pisano_dvd_of_alpha_mod_four_ne_two (G : ℕ → ℤ)
    (hG : ∀ n, G (n + 2) = G n + G (n + 1))
    {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hp : Odd p) (hal : alpha q % 4 ≠ 2) :
    (q : ℤ) ^ (padicValNat q (baseF (pisano q)) + padicValNat q p) ∣ win G p (pisano q) 0 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨h2dvd, hpair⟩ := half_pisano_neg_one hq hq2 hal
  set h := pisano q / 2
  have hh2 : pisano q = h + h := by omega
  have hs1 : 1 ≤ padicValNat q (baseF (pisano q)) := by
    have hsp := pisano_spec hq
    have hpos := baseF_pos (pisano q) hsp.1
    exact (padicValNat_dvd_iff_le hpos.ne').mp (by simpa using Int.natCast_dvd_natCast.mp hsp.2)
  have hp1 : 1 ≤ p := by obtain ⟨t, rfl⟩ := hp; omega
  conv_rhs => rw [win_eq, hh2, Finset.sum_range_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro i _
  simp only [Nat.zero_add]
  have hodd_neg : (-G i) ^ p = -(G i ^ p) := hp.neg_pow (G i)
  have hrewrite : G i ^ p + G (h + i) ^ p = ((-G i) + (G (i + h) + G i)) ^ p - (-G i) ^ p := by
    rw [Nat.add_comm h i, hodd_neg]; ring
  rw [hrewrite]
  exact lte_odd_ge hq hq2 hp1 hs1 (-G i) (G (i + h) + G i) (hpair G hG i)

/-! ## Part 6: Prime `q = 2` (all odd `p ≥ 3`, both sequences) and `q = 5` for Lucas -/

lemma pisano_two : pisano 2 = 3 := by
  have hle : pisano 2 ≤ 3 := pisano_min Nat.prime_two (by decide) (by decide : (2 : ℤ) ∣ (baseF 3 : ℤ))
  have hsp := pisano_spec Nat.prime_two
  have h1 : ¬ (2 : ℤ) ∣ (baseF 1 : ℤ) := by decide
  have h2 : ¬ (2 : ℤ) ∣ (baseF 2 : ℤ) := by decide
  have hne1 : pisano 2 ≠ 1 := fun h => h1 (by rw [← h]; exact hsp.2)
  have hne2 : pisano 2 ≠ 2 := fun h => h2 (by rw [← h]; exact hsp.2)
  omega

lemma two_dvd_baseF_iff (k : ℕ) : (2 : ℤ) ∣ (baseF k : ℤ) ↔ 3 ∣ k := by
  have h := pisano_dvd_iff Nat.prime_two k
  rw [pisano_two] at h
  simpa using h

lemma two_dvd_baseL_iff (k : ℕ) : (2 : ℤ) ∣ (baseL k : ℤ) ↔ 3 ∣ k := by
  have h := baseF_dvd_iff_baseL_dvd (by decide : (2 : ℕ) ≠ 5) Nat.prime_two k 1
  simpa [two_dvd_baseF_iff] using h.symm

def B6 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 2, 3]

lemma M_pow_six : M ^ 6 = 1 + (4 : ℤ) • B6 := by
  rw [M_pow_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

lemma padicValNat_two_le_two_mul_sub_three {t : ℕ} (ht : 2 ≤ t) :
    padicValNat 2 t ≤ 2 * t - 3 := by
  match t with
  | 2 => norm_num
  | n + 3 =>
    apply padicValNat_le_of_pow_le Nat.prime_two (by omega)
    have h2 : ∀ k, k + 3 < 2 ^ (2 * k + 4) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, pow_add]
        omega
    calc n + 3 < 2 ^ (2 * n + 4) := h2 n
      _ = 2 ^ (2 * (n + 3) - 3 + 1) := by rfl

lemma padicValNat_two_d_le {J d : ℕ} (hJ : 2 ≤ J) (hd : d ≤ J) :
    padicValNat 2 (d + 1) ≤ 2 * J - 2 := by
  match J with
  | 2 =>
    apply padicValNat_le_of_pow_le Nat.prime_two (by omega)
    calc d + 1 ≤ 3 := by omega
      _ < 2 ^ 3 := by norm_num
  | n + 3 =>
    apply padicValNat_le_of_pow_le Nat.prime_two (by omega)
    have h2 : ∀ k, k + 4 < 2 ^ (2 * k + 5) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [show 2 * (k + 1) + 5 = (2 * k + 5) + 2 by omega, pow_add]
        omega
    calc d + 1 ≤ n + 4 := by omega
      _ < 2 ^ (2 * n + 5) := h2 n

lemma padicValNat_baseF_six_mul {m : ℕ} (hm : 1 ≤ m) :
    padicValNat 2 (baseF (6 * m)) = padicValNat 2 m + 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r := padicValNat 2 m
  have hb_pos : 0 < baseF (6 * m) := baseF_pos (6 * m) (by omega)
  have hexp : M ^ (6 * m) - 1 - ((m : ℤ) * 4) • B6 =
      ∑ j ∈ Ico 2 (m + 1), ((m.choose j : ℤ) * (4 : ℤ) ^ j) • B6 ^ j := by
    have hpow : M ^ (6 * m) = ((4 : ℤ) • B6 + 1) ^ m := by
      rw [pow_mul, M_pow_six, add_comm]
    have hcomm : Commute ((4 : ℤ) • B6) (1 : Matrix (Fin 2) (Fin 2) ℤ) := Commute.one_right _
    rw [hpow, hcomm.add_pow]
    have hsp : ∀ j : ℕ, ((4 : ℤ) • B6) ^ j = ((4 : ℤ) ^ j) • B6 ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hterm : ∑ j ∈ range (m + 1), ((4 : ℤ) • B6) ^ j * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (m - j) *
        (m.choose j : Matrix (Fin 2) (Fin 2) ℤ) =
        ∑ j ∈ range (m + 1), ((m.choose j : ℤ) * (4 : ℤ) ^ j) • B6 ^ j := by
      apply sum_congr rfl
      intro j _
      rw [one_pow, mul_one, hsp j, Matrix.smul_mul, ← Nat.cast_comm (m.choose j) (B6 ^ j),
        ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, mul_comm]
    rw [hterm]
    by_cases hm1 : m = 1
    · subst hm1; simp [Finset.sum_range_succ]
    · have h2 : 2 ≤ m + 1 := by omega
      rw [← Finset.sum_range_add_sum_Ico _ h2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, pow_zero, mul_one, one_smul, Nat.choose_one_right, pow_one]
      abel
  have hrhs_dvd : ∀ i j : Fin 2,
      (2 : ℤ) ^ (r + 3) ∣ (M ^ (6 * m) - 1 - ((m : ℤ) * 4) • B6) i j := by
    intro i j
    rw [hexp, Matrix.sum_apply]
    apply Finset.dvd_sum
    intro t ht
    have ht2 : 2 ≤ t := (mem_Ico.mp ht).1
    have htm : t ≤ m := Nat.lt_succ_iff.mp (mem_Ico.mp ht).2
    simp only [Matrix.smul_apply, smul_eq_mul]
    apply dvd_mul_of_dvd_left
    have hc : (2 : ℤ) ^ (r - padicValNat 2 t) ∣ (m.choose t : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_choose Nat.prime_two hm (by omega) htm)
    have h4t : (4 : ℤ) ^ t = (2 : ℤ) ^ (2 * t) := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
    rw [h4t]
    have hmul : (2 : ℤ) ^ ((r - padicValNat 2 t) + 2 * t) ∣
        (m.choose t : ℤ) * (2 : ℤ) ^ (2 * t) := by
      rw [pow_add]; exact mul_dvd_mul hc (dvd_refl _)
    have hvt := padicValNat_two_le_two_mul_sub_three ht2
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hmul
  have hge : r + 2 ≤ padicValNat 2 (baseF (6 * m)) := by
    rw [← padicValNat_dvd_iff_le hb_pos.ne', ← Int.natCast_dvd_natCast, F_hg]
    have h2r : (2 : ℤ) ^ r ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
    have hm4 : (2 : ℤ) ^ (r + 2) ∣ (m : ℤ) * 4 := by
      rw [pow_add]; exact mul_dvd_mul h2r (by norm_num)
    have hent : ∀ i j : Fin 2, (2 : ℤ) ^ (r + 2) ∣ (M ^ (6 * m) - 1) i j := by
      intro i j
      have h1 := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r + 2 ≤ r + 3)) (hrhs_dvd i j)
      have h2 : (2 : ℤ) ^ (r + 2) ∣ (((m : ℤ) * 4) • B6) i j := by
        simp only [Matrix.smul_apply, smul_eq_mul]; exact dvd_mul_of_dvd_left hm4 _
      have heq : (M ^ (6 * m) - 1) i j =
          (M ^ (6 * m) - 1 - ((m : ℤ) * 4) • B6) i j + (((m : ℤ) * 4) • B6) i j := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact dvd_add h1 h2
    have h01 := hent 0 1
    have h11 := hent 1 1
    rw [M_pow_entries] at h01 h11
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_eq, sub_zero] at h01 h11
    exact ⟨by simpa [Zs, F] using h01, by simpa [Zs, F, Nat.add_comm 1 (6 * m)] using h11⟩
  have hle : padicValNat 2 (baseF (6 * m)) ≤ r + 2 := by
    by_contra hgt
    push Not at hgt
    have hd : (2 : ℤ) ^ (r + 3) ∣ (baseF (6 * m) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans (pow_dvd_pow 2 hgt) pow_padicValNat_dvd)
    have hF11 : (2 : ℤ) ^ (r + 3) ∣ (M ^ (6 * m) - 1) 1 1 := by
      have h1 := ((F_hg (6 * m) _).mp hd).2
      rw [M_pow_entries]
      simpa [Zs, F, Nat.add_comm 1 (6 * m)] using h1
    have hB11 : (2 : ℤ) ^ (r + 3) ∣ (m : ℤ) * 4 * B6 1 1 := by
      have heq : (m : ℤ) * 4 * B6 1 1 =
          (M ^ (6 * m) - 1) 1 1 - (M ^ (6 * m) - 1 - ((m : ℤ) * 4) • B6) 1 1 := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq]; exact dvd_sub hF11 (hrhs_dvd 1 1)
    have hB11_val : B6 1 1 = 3 := rfl
    rw [hB11_val] at hB11
    obtain ⟨m', hm'⟩ : 2 ^ r ∣ m := pow_padicValNat_dvd
    have hm'nd : ¬ 2 ∣ m' := by
      intro h2m'
      obtain ⟨u, rfl⟩ := h2m'
      have : 2 ^ (r + 1) ∣ m := ⟨u, by rw [hm', pow_succ]; ring⟩
      have := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mp this
      omega
    have h2 : (2 : ℤ) ^ (r + 2) * 2 ∣ (2 : ℤ) ^ (r + 2) * ((m' : ℤ) * 3) := by
      rw [← pow_succ]
      convert hB11 using 1
      rw [hm', pow_add]; push_cast; ring
    have hne : ((2 : ℤ) ^ (r + 2)) ≠ 0 := by positivity
    have h3 : (2 : ℤ) ∣ (m' : ℤ) * 3 := (mul_dvd_mul_iff_left hne).mp h2
    have h2p : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_two
    rcases h2p.dvd_or_dvd h3 with hdm | hd3
    · exact hm'nd (Int.natCast_dvd_natCast.mp hdm)
    · norm_num at hd3
  omega

/-- Block congruence at `q = 2` for `k = 6 * m`:
`2^(v_2(m) + 2) ∣ win G p (6 * m) 0 - m * win G p 6 0` whenever `G` is a Fibonacci-type
sequence with `2 ∣ G 0` and `¬ 2 ∣ G 1` (covers both `F` and `L`) and `p` is odd. -/
theorem block_congr_two (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
    (hG0 : (2 : ℤ) ∣ G 0) (hG1 : ¬ (2 : ℤ) ∣ G 1)
    {m p : ℕ} (hp : Odd p) :
    (2 : ℤ) ^ (padicValNat 2 m + 2) ∣ win G p (6 * m) 0 - (m : ℤ) * win G p 6 0 := by
  classical
  have hp1 : 1 ≤ p := by obtain ⟨t, rfl⟩ := hp; omega
  have hblocks : win G p (6 * m) 0 = ∑ i ∈ range 6, ∑ t ∈ range m, G (t * 6 + i) ^ p := by
    rw [win_eq, mul_comm 6 m, Finset.sum_comm]
    simp only [Nat.zero_add]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      symm; rw [Finset.sum_range_succ]
  have hsingle : (m : ℤ) * win G p 6 0 = ∑ i ∈ range 6, ∑ _t ∈ range m, G i ^ p := by
    rw [win_eq, Finset.mul_sum]
    apply sum_congr rfl; intro i _; simp [Finset.sum_const]
  rw [hblocks, hsingle, ← Finset.sum_sub_distrib]
  -- Separate the J = 1 linear term (l = 1, j = 1) from all J ≥ 2 terms!
  let H : ℕ → ℕ → ℤ := fun i j => (B6 ^ j).mulVec ![G i, G (i + 1)] 0
  let Δ : ℕ → ℕ → ℤ := fun i t => ∑ j ∈ Ico 1 (m + 1), (t.choose j : ℤ) * (4 : ℤ) ^ j * H i j
  have hGshift : ∀ i, ∀ t ∈ range m, G (t * 6 + i) = G i + Δ i t := by
    intro i t ht
    exact G_shift_expand G hG 6 4 B6 M_pow_six m t i (mem_range.mp ht)
  -- Split off the linear term 4 * C(m, 2) * p * ∑_{i=0}^5 G i ^ (p - 1) * H i 1
  let linSum : ℤ := (p : ℤ) * 4 * (m.choose 2 : ℤ) * ∑ i ∈ range 6, G i ^ (p - 1) * H i 1
  have hlin_dvd : (2 : ℤ) ^ (padicValNat 2 m + 2) ∣ linSum := by
    have hH_mod2 : ∀ i, (2 : ℤ) ∣ H i 1 - G i := by
      intro i
      have : H i 1 = G i + 2 * G (i + 1) := by
        simp [H, B6, Matrix.mulVec, dotProduct]
      rw [this]; exact ⟨G (i + 1), by ring⟩
    have hG_even_sum : (2 : ℤ) ∣ ∑ i ∈ range 6, G i ^ p := by
      have hG_mod : (2 : ℤ) ∣ G 0 ∧ (2 : ℤ) ∣ G 1 - 1 := by
        refine ⟨hG0, ?_⟩
        obtain ⟨u, hu | hu⟩ := Int.even_or_odd' (G 1)
        · exact absurd (by rw [hu]; exact dvd_mul_right 2 u) hG1
        · exact ⟨u, by linarith⟩
      have hG2 : (2 : ℤ) ∣ G 2 - 1 := by
        have := hG 0; have : G 2 - 1 = G 0 + (G 1 - 1) := by linarith
        rw [this]; exact dvd_add hG_mod.1 hG_mod.2
      have hG3 : (2 : ℤ) ∣ G 3 := by
        have := hG 1; have : G 3 = (G 1 - 1) + (G 2 - 1) + 2 := by linarith
        rw [this]; exact dvd_add (dvd_add hG_mod.2 hG2) (dvd_refl 2)
      have hG4 : (2 : ℤ) ∣ G 4 - 1 := by
        have := hG 2; have : G 4 - 1 = (G 2 - 1) + G 3 := by linarith
        rw [this]; exact dvd_add hG2 hG3
      have hG5 : (2 : ℤ) ∣ G 5 - 1 := by
        have := hG 3; have : G 5 - 1 = G 3 + (G 4 - 1) := by linarith
        rw [this]; exact dvd_add hG3 hG4
      have hpow0 : ∀ a : ℤ, (2 : ℤ) ∣ a → (2 : ℤ) ∣ a ^ p := fun a ha => dvd_pow ha (by omega)
      have hpow1 : ∀ a : ℤ, (2 : ℤ) ∣ a - 1 → (2 : ℤ) ∣ a ^ p - 1 := fun a ha => by
        simpa [one_pow] using dvd_trans ha (sub_dvd_pow_sub_pow a 1 p)
      rw [show range 6 = {0, 1, 2, 3, 4, 5} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      have : G 0 ^ p + (G 1 ^ p + (G 2 ^ p + (G 3 ^ p + (G 4 ^ p + G 5 ^ p)))) =
          G 0 ^ p + G 3 ^ p + (G 1 ^ p - 1) + (G 2 ^ p - 1) + (G 4 ^ p - 1) + (G 5 ^ p - 1) + 4 := by ring
      rw [this]
      exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (hpow0 _ hG_mod.1) (hpow0 _ hG3))
        (hpow1 _ hG_mod.2)) (hpow1 _ hG2)) (hpow1 _ hG4)) (hpow1 _ hG5)) (by norm_num)
    have hsum_even : (2 : ℤ) ∣ ∑ i ∈ range 6, G i ^ (p - 1) * H i 1 := by
      have hdiff : (2 : ℤ) ∣ (∑ i ∈ range 6, G i ^ (p - 1) * H i 1) - (∑ i ∈ range 6, G i ^ p) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.dvd_sum; intro i _
        have h1 : G i ^ (p - 1) * H i 1 - G i ^ p = G i ^ (p - 1) * (H i 1 - G i) := by
          have : G i ^ p = G i ^ (p - 1) * G i := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
          rw [this]; ring
        rw [h1]; exact dvd_mul_of_dvd_right (hH_mod2 i) _
      have : ∑ i ∈ range 6, G i ^ (p - 1) * H i 1 =
          ((∑ i ∈ range 6, G i ^ (p - 1) * H i 1) - (∑ i ∈ range 6, G i ^ p)) +
            ∑ i ∈ range 6, G i ^ p := by ring
      rw [this]; exact dvd_add hdiff hG_even_sum
    have hc2 : (2 : ℤ) ^ (padicValNat 2 m - 1) ∣ (m.choose 2 : ℤ) := by
      have h := pow_dvd_choose_of_zero (q := 2) (n := m) (j := 2) Nat.prime_two (by norm_num)
      have hv2 : padicValNat 2 2 = 1 := by norm_num
      rw [hv2] at h
      exact Int.natCast_dvd_natCast.mpr h
    have hmul : (2 : ℤ) ^ (2 + (padicValNat 2 m - 1) + 1) ∣ linSum := by
      dsimp only [linSum]
      have h1 : (2 : ℤ) ^ 2 * (2 : ℤ) ^ (padicValNat 2 m - 1) * 2 ∣
          4 * (m.choose 2 : ℤ) * (∑ i ∈ range 6, G i ^ (p - 1) * H i 1) :=
        mul_dvd_mul (mul_dvd_mul (by norm_num) hc2) hsum_even
      have h2 := dvd_mul_of_dvd_right h1 (p : ℤ)
      rw [pow_add, pow_add, pow_one]
      have hring : (p : ℤ) * 4 * (m.choose 2 : ℤ) * (∑ i ∈ range 6, G i ^ (p - 1) * H i 1) =
          (p : ℤ) * (4 * (m.choose 2 : ℤ) * (∑ i ∈ range 6, G i ^ (p - 1) * H i 1)) := by ring
      rw [hring]; exact h2
    have hle : padicValNat 2 m + 2 ≤ 2 + (padicValNat 2 m - 1) + 1 := by omega
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hle) hmul
  -- Show the remainder (difference minus linSum) is divisible by 2^(v_2(m) + 2)
  have hrem_dvd : (2 : ℤ) ^ (padicValNat 2 m + 2) ∣
      (∑ i ∈ range 6, ((∑ t ∈ range m, G (t * 6 + i) ^ p) - ∑ _t ∈ range m, G i ^ p)) - linSum := by
    have hlin_split : linSum = ∑ i ∈ range 6, (p : ℤ) * G i ^ (p - 1) * (4 * (m.choose 2 : ℤ) * H i 1) := by
      dsimp only [linSum]; rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [hlin_split, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← Finset.sum_sub_distrib]
    have hrewrite : ∑ t ∈ range m, (G (t * 6 + i) ^ p - G i ^ p) =
        ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * G i ^ (p - l) * ∑ t ∈ range m, (Δ i t) ^ l := by
      calc ∑ t ∈ range m, (G (t * 6 + i) ^ p - G i ^ p)
          = ∑ t ∈ range m, ((G i + Δ i t) ^ p - G i ^ p) := by
              apply sum_congr rfl; intro t ht; rw [hGshift i t ht]
        _ = ∑ t ∈ range m, ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * G i ^ (p - l) * (Δ i t) ^ l := by
              apply sum_congr rfl; intro t _; exact add_pow_sub_pow (G i) (Δ i t) p hp1
        _ = ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * G i ^ (p - l) * ∑ t ∈ range m, (Δ i t) ^ l := by
              rw [Finset.sum_comm]; apply sum_congr rfl; intro l _; rw [← Finset.mul_sum]
    rw [hrewrite]
    -- Split off l = 1 from l ∈ Ico 1 (p + 1)
    have hsplit_l : ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * G i ^ (p - l) * ∑ t ∈ range m, (Δ i t) ^ l -
        (p : ℤ) * G i ^ (p - 1) * (4 * (m.choose 2 : ℤ) * H i 1) =
        (p : ℤ) * G i ^ (p - 1) * (∑ t ∈ range m, Δ i t - 4 * (m.choose 2 : ℤ) * H i 1) +
        ∑ l ∈ Ico 2 (p + 1), (p.choose l : ℤ) * G i ^ (p - l) * ∑ t ∈ range m, (Δ i t) ^ l := by
      by_cases hp1' : p = 1
      · subst hp1'; simp
      · have h1 := (Finset.sum_Ico_consecutive
          (fun l => (p.choose l : ℤ) * G i ^ (p - l) * ∑ t ∈ range m, (Δ i t) ^ l)
          (by omega : 1 ≤ 2) (by omega : 2 ≤ p + 1)).symm
        rw [h1]; simp [Nat.choose_one_right]; ring
    rw [hsplit_l]
    apply dvd_add
    · -- l = 1, j ≥ 2 part
      apply dvd_mul_of_dvd_right
      dsimp only [Δ]
      rw [Finset.sum_comm]
      have hsum_j : ∀ j : ℕ, ∑ t ∈ range m, (t.choose j : ℤ) * (4 : ℤ) ^ j * H i j =
          (m.choose (j + 1) : ℤ) * (4 : ℤ) ^ j * H i j := by
        intro j
        have hsc : ∀ n : ℕ, ∑ t ∈ range n, (t.choose j : ℤ) = (n.choose (j + 1) : ℤ) := by
          intro n
          induction n with
          | zero => simp
          | succ n ihn => rw [Finset.sum_range_succ, ihn, Nat.choose_succ_succ]; push_cast; ring
        have : ∑ t ∈ range m, (t.choose j : ℤ) * (4 : ℤ) ^ j * H i j =
            (∑ t ∈ range m, (t.choose j : ℤ)) * ((4 : ℤ) ^ j * H i j) := by
          rw [Finset.sum_mul]; apply sum_congr rfl; intro t _; ring
        rw [this, hsc m]; ring
      simp_rw [hsum_j]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hsplit_j := (Finset.sum_Ico_consecutive
          (fun j => (m.choose (j + 1) : ℤ) * (4 : ℤ) ^ j * H i j)
          (by omega : 1 ≤ 2) (by omega : 2 ≤ m + 1)).symm
        rw [hsplit_j]
        simp only [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
        have hcancel : (m.choose 2 : ℤ) * 4 * H i 1 +
            (∑ j ∈ Ico 2 (m + 1), (m.choose (j + 1) : ℤ) * (4 : ℤ) ^ j * H i j) -
            4 * (m.choose 2 : ℤ) * H i 1 =
            ∑ j ∈ Ico 2 (m + 1), (m.choose (j + 1) : ℤ) * (4 : ℤ) ^ j * H i j := by ring
        rw [hcancel]
        apply Finset.dvd_sum
        intro j hj
        have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
        apply dvd_mul_of_dvd_left
        have hc : (2 : ℤ) ^ (padicValNat 2 m - padicValNat 2 (j + 1)) ∣ (m.choose (j + 1) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (pow_dvd_choose_of_zero Nat.prime_two (by omega))
        have h4j : (4 : ℤ) ^ j = (2 : ℤ) ^ (2 * j) := by
          rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
        rw [h4j]
        have hmul : (2 : ℤ) ^ ((padicValNat 2 m - padicValNat 2 (j + 1)) + 2 * j) ∣
            (m.choose (j + 1) : ℤ) * (2 : ℤ) ^ (2 * j) := by
          rw [pow_add]; exact mul_dvd_mul hc (dvd_refl _)
        have hv := padicValNat_two_d_le hj2 (le_refl j)
        exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hmul
    · -- l ≥ 2 part (every tuple σ has J = ∑ σ u ≥ l ≥ 2!)
      apply Finset.dvd_sum
      intro l hl
      have hl2 : 2 ≤ l := (mem_Ico.mp hl).1
      apply dvd_mul_of_dvd_right
      have hpow_expand : ∀ t, (Δ i t) ^ l =
          ∑ σ ∈ Fintype.piFinset (fun _ : Fin l => Ico 1 (m + 1)),
            ((4 : ℤ) ^ (∑ u : Fin l, σ u)) * (∏ u : Fin l, H i (σ u)) *
              (∏ u : Fin l, (t.choose (σ u) : ℤ)) := by
        intro t
        dsimp only [Δ]
        have hpc : (∑ j ∈ Ico 1 (m + 1), (t.choose j : ℤ) * (4 : ℤ) ^ j * H i j) ^ l =
            ∏ _u : Fin l, ∑ j ∈ Ico 1 (m + 1), (t.choose j : ℤ) * (4 : ℤ) ^ j * H i j := by
          simp [Finset.prod_const]
        rw [hpc, Finset.prod_univ_sum]
        apply sum_congr rfl; intro σ _
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
      simp_rw [hpow_expand]
      rw [Finset.sum_comm]
      apply Finset.dvd_sum
      intro σ hσ
      have hσ_mem : ∀ u : Fin l, 1 ≤ σ u := fun u => (mem_Ico.mp (Fintype.mem_piFinset.mp hσ u)).1
      set J := ∑ u : Fin l, σ u
      have hlJ : l ≤ J := by
        calc l = ∑ _u : Fin l, 1 := by simp
          _ ≤ ∑ u : Fin l, σ u := Finset.sum_le_sum (fun u _ => hσ_mem u)
      have hJ2 : 2 ≤ J := le_trans hl2 hlJ
      let g : ℕ → ℤ := fun t => ∏ u : Fin l, (t.choose (σ u) : ℤ)
      have hg_zero : fdiff^[J + 1] g = fun _ => 0 := fdiff_prod_choose_eq_zero Finset.univ σ
      have hg0 : g 0 = 0 := by
        dsimp only [g]
        apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin l))
        have h1 : 1 ≤ σ ⟨0, by omega⟩ := hσ_mem ⟨0, by omega⟩
        rw [Nat.choose_eq_zero_of_lt h1]; rfl
      have hsum_g : ∑ t ∈ range m, g t = ∑ d ∈ Ico 1 (J + 1), fdiff^[d] g 0 * (m.choose (d + 1) : ℤ) := by
        rw [sum_eq_sum_fdiff J g hg_zero m, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ J + 1)]
        simp [hg0]
      have hpull : ∑ t ∈ range m, (4 : ℤ) ^ J * (∏ u : Fin l, H i (σ u)) * g t =
          ∑ d ∈ Ico 1 (J + 1),
            ((4 : ℤ) ^ J * (m.choose (d + 1) : ℤ)) * ((∏ u : Fin l, H i (σ u)) * fdiff^[d] g 0) := by
        rw [← Finset.mul_sum, hsum_g, Finset.mul_sum]
        apply sum_congr rfl; intro d _; ring
      rw [hpull]
      apply Finset.dvd_sum
      intro d hd
      have hdJ : d ≤ J := Nat.lt_succ_iff.mp (mem_Ico.mp hd).2
      apply dvd_mul_of_dvd_left
      have hc : (2 : ℤ) ^ (padicValNat 2 m - padicValNat 2 (d + 1)) ∣ (m.choose (d + 1) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (pow_dvd_choose_of_zero Nat.prime_two (by omega))
      have h4J : (4 : ℤ) ^ J = (2 : ℤ) ^ (2 * J) := by
        rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul]
      rw [h4J]
      have hmul : (2 : ℤ) ^ (2 * J + (padicValNat 2 m - padicValNat 2 (d + 1))) ∣
          (2 : ℤ) ^ (2 * J) * (m.choose (d + 1) : ℤ) := by
        rw [pow_add]; exact mul_dvd_mul (dvd_refl _) hc
      have hv := padicValNat_two_d_le hJ2 hdJ
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hmul
  have htot : (∑ i ∈ range 6, ((∑ t ∈ range m, G (t * 6 + i) ^ p) - ∑ _t ∈ range m, G i ^ p)) =
      ((∑ i ∈ range 6, ((∑ t ∈ range m, G (t * 6 + i) ^ p) - ∑ _t ∈ range m, G i ^ p)) - linSum) + linSum := by
    ring
  rw [htot]; exact dvd_add hrem_dvd hlin_dvd

lemma win_six_mod_four_F {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) :
    (4 : ℤ) ∣ win F p 6 0 - 2 := by
  have hp2 : 2 ≤ p := by omega
  have h2p : (4 : ℤ) ∣ (2 : ℤ) ^ p :=
    dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ 2 by norm_num) (pow_dvd_pow 2 hp2)
  have h3p : (4 : ℤ) ∣ (3 : ℤ) ^ p + 1 := by
    have h1 : (4 : ℤ) ∣ (3 : ℤ) - (-1) := by norm_num
    have h2 := dvd_trans h1 (sub_dvd_pow_sub_pow 3 (-1) p)
    rw [hp.neg_one_pow] at h2; simpa using h2
  have h5p : (4 : ℤ) ∣ (5 : ℤ) ^ p - 1 := by
    simpa [one_pow] using dvd_trans (show (4 : ℤ) ∣ (5 : ℤ) - 1 by norm_num)
      (sub_dvd_pow_sub_pow 5 1 p)
  rw [win_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add]
  have hf : F 0 = 0 ∧ F 1 = 1 ∧ F 2 = 1 ∧ F 3 = 2 ∧ F 4 = 3 ∧ F 5 = 5 := by decide
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2, zero_pow (by omega), one_pow]
  have : (0 : ℤ) + 1 + 1 + 2 ^ p + 3 ^ p + 5 ^ p - 2 = 2 ^ p + (3 ^ p + 1) + (5 ^ p - 1) := by ring
  rw [this]; exact dvd_add (dvd_add h2p h3p) h5p

lemma win_six_mod_four_L {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) :
    (4 : ℤ) ∣ win L p 6 0 - 2 := by
  have hp2 : 2 ≤ p := by omega
  have h2p : (4 : ℤ) ∣ (2 : ℤ) ^ p :=
    dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ 2 by norm_num) (pow_dvd_pow 2 hp2)
  have h4p : (4 : ℤ) ∣ (4 : ℤ) ^ p := dvd_pow (dvd_refl 4) (by omega)
  have hneg1 : ∀ a : ℤ, (4 : ℤ) ∣ a + 1 → (4 : ℤ) ∣ a ^ p + 1 := by
    intro a ha
    have h2 := dvd_trans (show (4 : ℤ) ∣ a - (-1) by simpa using ha) (sub_dvd_pow_sub_pow a (-1) p)
    rw [hp.neg_one_pow] at h2; simpa using h2
  rw [win_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [zero_add]
  have hl : L 0 = 2 ∧ L 1 = 1 ∧ L 2 = 3 ∧ L 3 = 4 ∧ L 4 = 7 ∧ L 5 = 11 := by decide
  rw [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2, one_pow]
  have : (2 : ℤ) ^ p + 1 + 3 ^ p + 4 ^ p + 7 ^ p + 11 ^ p - 2 =
      2 ^ p + 4 ^ p + (3 ^ p + 1) + (7 ^ p + 1) + (11 ^ p + 1) - 4 := by ring
  rw [this]
  exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_add h2p h4p) (hneg1 3 (by norm_num)))
    (hneg1 7 (by norm_num))) (hneg1 11 (by norm_num))) (dvd_refl 4)

/-- **Complete `q = 2` Theorem for ALL odd `p ≥ 3` and ALL `k ≥ 1` (both `F` and `L`):**
`(∀ n, 2^e ∣ win G p k n) ↔ 2^(e + [6 ∣ k]) ∣ g`. -/
theorem two_adic_odd (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
    {g : ℕ} (hg : ∀ m : ℤ, m ∣ (g : ℤ) ↔ m ∣ Zs G k 0 ∧ m ∣ Zs G k 1)
    (hg' : ∀ m : ℤ, m ∣ Zs G k 1 ∧ m ∣ Zs G k 2 → m ∣ (g : ℤ))
    (hg_base : ∀ e, (2 : ℤ) ^ e ∣ (g : ℤ) ↔ (2 : ℤ) ^ e ∣ (baseF k : ℤ))
    (hG0 : (2 : ℤ) ∣ G 0) (hG1 : ¬ (2 : ℤ) ∣ G 1) (hG2 : ¬ (2 : ℤ) ∣ G 2)
    {p : ℕ} (hp : Odd p) (hwin6 : (4 : ℤ) ∣ win G p 6 0 - 2)
    (hu1 : (∀ n, (2 : ℤ) ∣ G (n + k) ^ p - G n ^ p) → (2 : ℤ) ∣ (g : ℤ))
    (hk : 1 ≤ k) (e : ℕ) :
    (∀ n, (2 : ℤ) ^ e ∣ win G p k n) ↔
      (2 : ℤ) ^ (e + if 6 ∣ k then 1 else 0) ∣ (g : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp1 : 1 ≤ p := by obtain ⟨t, rfl⟩ := hp; omega
  by_cases he0 : e = 0
  · subst he0
    simp only [pow_zero, one_dvd, implies_true, zero_add, true_iff]
    split_ifs with h6
    · have h1 := (hg_base 1).mpr (by rw [pow_one, two_dvd_baseF_iff]; exact dvd_trans (by norm_num : 3 ∣ 6) h6)
      exact h1
    · simp
  have he1 : 1 ≤ e := by omega
  by_cases h3 : 3 ∣ k
  · have h2g : (2 : ℤ) ∣ (g : ℤ) := by
      have := (hg_base 1).mpr (by rw [pow_one, two_dvd_baseF_iff]; exact h3)
      simpa using this
    rw [dvd_all_win_iff, diff_iff_two G hG hg hg' hp hG1 hG2 h2g]
    by_cases h6 : 6 ∣ k
    · simp only [if_pos h6]
      obtain ⟨m, rfl⟩ := h6
      have hm1 : 1 ≤ m := by omega
      have hvf : padicValNat 2 (baseF (6 * m)) = padicValNat 2 m + 2 := padicValNat_baseF_six_mul hm1
      have hbc := block_congr_two G hG hG0 hG1 (m := m) hp
      set r := padicValNat 2 m
      have h2r_m : (2 : ℤ) ^ r ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
      have h2_win6 : (2 : ℤ) ∣ win G p 6 0 := by
        have : win G p 6 0 = (win G p 6 0 - 2) + 2 := by ring
        rw [this]; exact dvd_add (dvd_trans (by norm_num : (2 : ℤ) ∣ 4) hwin6) (dvd_refl 2)
      have hwin_r1 : (2 : ℤ) ^ (r + 1) ∣ win G p (6 * m) 0 := by
        have h1 : (2 : ℤ) ^ (r + 1) ∣ (m : ℤ) * win G p 6 0 := by
          rw [pow_succ]; exact mul_dvd_mul h2r_m h2_win6
        have h2 := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : r + 1 ≤ r + 2)) hbc
        have : win G p (6 * m) 0 = (win G p (6 * m) 0 - (m : ℤ) * win G p 6 0) + (m : ℤ) * win G p 6 0 := by ring
        rw [this]; exact dvd_add h2 h1
      have hwin_not_r2 : ¬ (2 : ℤ) ^ (r + 2) ∣ win G p (6 * m) 0 := by
        intro hdiv
        have hm_win6 : (2 : ℤ) ^ (r + 2) ∣ (m : ℤ) * win G p 6 0 := by
          have : (m : ℤ) * win G p 6 0 = win G p (6 * m) 0 - (win G p (6 * m) 0 - (m : ℤ) * win G p 6 0) := by ring
          rw [this]; exact dvd_sub hdiv hbc
        have hm2 : (2 : ℤ) ^ (r + 2) ∣ (m : ℤ) * 2 := by
          have hsub : (2 : ℤ) ^ (r + 2) ∣ (m : ℤ) * (win G p 6 0 - 2) := by
            rw [pow_add]; exact mul_dvd_mul h2r_m (by simpa using hwin6)
          have : (m : ℤ) * 2 = (m : ℤ) * win G p 6 0 - (m : ℤ) * (win G p 6 0 - 2) := by ring
          rw [this]; exact dvd_sub hm_win6 hsub
        have hmr1 : (2 : ℤ) ^ (r + 1) ∣ (m : ℤ) := by
          have hne : (2 : ℤ) ≠ 0 := by norm_num
          have : (2 : ℤ) ^ (r + 1) * 2 ∣ (m : ℤ) * 2 := by simpa [pow_succ] using hm2
          exact (mul_dvd_mul_iff_right hne).mp this
        have hmr1_nat : 2 ^ (r + 1) ∣ m := Int.natCast_dvd_natCast.mp (by push_cast; exact hmr1)
        have hle := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mp hmr1_nat
        change r + 1 ≤ r at hle
        omega
      have hbf_pos : 0 < baseF (6 * m) := baseF_pos (6 * m) (by omega)
      have hge_iff : ∀ t, (2 : ℤ) ^ t ∣ (g : ℤ) ↔ t ≤ r + 2 := by
        intro t
        rw [hg_base t]
        have hcast : ((2 : ℤ) ^ t ∣ (baseF (6 * m) : ℤ)) ↔ 2 ^ t ∣ baseF (6 * m) := by
          rw [← Int.natCast_dvd_natCast]; push_cast; rfl
        rw [hcast, padicValNat_dvd_iff_le hbf_pos.ne', hvf]
      rw [hge_iff e, hge_iff (e + 1)]
      constructor
      · rintro ⟨hw, _⟩
        by_contra hgt
        push Not at hgt
        exact hwin_not_r2 (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hw)
      · intro hle
        exact ⟨dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hwin_r1, by omega⟩
    · -- 3 ∣ k and ¬ 6 ∣ k: v_2(g) = 1 and 2 ∣ win G p k 0
      simp only [if_neg h6, add_zero]
      have hnot4 : ¬ (2 : ℤ) ^ 2 ∣ (g : ℤ) := by
        rw [hg_base 2]
        obtain ⟨u, rfl⟩ := h3
        have hu_odd : u % 2 = 1 := by omega
        have heq : 3 * u = 6 * (u / 2) + 3 := by omega
        rw [heq]
        have h6_4 : (4 : ℤ) ∣ (baseF 6 : ℤ) := by decide
        have hmul : (4 : ℤ) ∣ (baseF ((u / 2) * 6) : ℤ) := baseF_dvd_mul h6_4 (u / 2)
        rw [mul_comm 6 (u / 2)]
        have hiff := baseF_dvd_add_iff hmul (b := 3)
        norm_num at hiff ⊢
        rw [hiff]; decide
      have h2win : (2 : ℤ) ∣ win G p k 0 := by
        obtain ⟨u, rfl⟩ := h3
        have h3_dvd : ∀ n, (2 : ℤ) ∣ G (n + 3) - G n := by
          have h2_3 : (2 : ℤ) ∣ (baseF 3 : ℤ) := by decide
          obtain ⟨A3, hA3⟩ := (M_pow_eq_one_add_iff 3 2).mp h2_3
          intro n
          have hv := congr_fun (M_pow_mul_vec G hG 3 n) 0
          rw [hA3, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul] at hv
          simp only [Matrix.cons_val_zero] at hv
          exact ⟨(A3.mulVec ![G n, G (n + 1)]) 0, by linarith⟩
        have hwin3 : (2 : ℤ) ∣ win G p 3 0 := by
          have hG1' : (2 : ℤ) ∣ G 1 - 1 := by
            obtain ⟨t, ht | ht⟩ := Int.even_or_odd' (G 1)
            · exact absurd (by rw [ht]; exact dvd_mul_right 2 t) hG1
            · exact ⟨t, by linarith⟩
          have hG2' : (2 : ℤ) ∣ G 2 - 1 := by
            obtain ⟨t, ht | ht⟩ := Int.even_or_odd' (G 2)
            · exact absurd (by rw [ht]; exact dvd_mul_right 2 t) hG2
            · exact ⟨t, by linarith⟩
          rw [win_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_zero]
          simp only [zero_add]
          have : G 0 ^ p + G 1 ^ p + G 2 ^ p = G 0 ^ p + (G 1 ^ p - 1) + (G 2 ^ p - 1) + 2 := by ring
          rw [this]
          exact dvd_add (dvd_add (dvd_add (dvd_pow hG0 (by omega))
            (by simpa [one_pow] using dvd_trans hG1' (sub_dvd_pow_sub_pow _ 1 p)))
            (by simpa [one_pow] using dvd_trans hG2' (sub_dvd_pow_sub_pow _ 1 p))) (dvd_refl 2)
        have hcongr : ∀ t, (2 : ℤ) ∣ win G p 3 (t + 3) - win G p 3 t := by
          intro t
          rw [win_eq, win_eq, ← Finset.sum_sub_distrib]
          apply Finset.dvd_sum; intro j _
          rw [show t + 3 + j = (t + j) + 3 by omega]
          exact dvd_trans (h3_dvd (t + j)) (sub_dvd_pow_sub_pow _ _ p)
        have hwin3_mul : ∀ t, (2 : ℤ) ∣ win G p 3 (3 * t) := by
          intro t
          induction t with
          | zero => simpa using hwin3
          | succ t iht =>
            rw [Nat.mul_succ]
            have : win G p 3 (3 * t + 3) = (win G p 3 (3 * t + 3) - win G p 3 (3 * t)) + win G p 3 (3 * t) := by ring
            rw [this]; exact dvd_add (hcongr (3 * t)) iht
        suffices ∀ v : ℕ, (2 : ℤ) ∣ win G p (3 * v) 0 from this u
        intro v
        induction v with
        | zero => simp [win]
        | succ v ihv =>
          have hadd : win G p (3 * (v + 1)) 0 = win G p (3 * v) 0 + win G p 3 (3 * v) := by
            rw [Nat.mul_succ, win_eq, win_eq, win_eq, Finset.sum_range_add]
            simp only [Nat.zero_add]
          rw [hadd]; exact dvd_add ihv (hwin3_mul v)
      constructor
      · exact And.right
      · intro hge
        have he_eq : e = 1 := by
          by_contra hne
          exact hnot4 (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ e)) hge)
        subst he_eq
        exact ⟨by simpa using h2win, hge⟩
  · -- ¬ 3 ∣ k: ¬ 2 ∣ g, so both sides are false!
    have hnot2 : ¬ (2 : ℤ) ∣ (g : ℤ) := by
      intro h2g
      have h1 : (2 : ℤ) ∣ (baseF k : ℤ) := by simpa using (hg_base 1).mp (by simpa using h2g)
      exact h3 ((two_dvd_baseF_iff k).mp h1)
    constructor
    · intro hwin
      have h2e : (2 : ℤ) ∣ (2 : ℤ) ^ e := dvd_pow_self 2 he0
      have hD : ∀ n, (2 : ℤ) ∣ G (n + k) ^ p - G n ^ p := fun n =>
        dvd_trans h2e (((dvd_all_win_iff G p k _).mp hwin).2 n)
      exact absurd (hu1 hD) hnot2
    · intro hge
      have h2e : (2 : ℤ) ∣ (2 : ℤ) ^ (e + if 6 ∣ k then 1 else 0) := dvd_pow_self 2 (by omega)
      exact absurd (dvd_trans h2e hge) hnot2

/-! ### Part 6b: Prime `q = 5` for Lucas (all odd `p ≥ 3`, all `k ≥ 1`) -/

lemma luc_add_two_add (i : ℕ) : L (i + 2) + L i = 5 * F (i + 1) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      have hL1 : L (m + 2 + 2) = L (m + 2) + L (m + 1 + 2) := by
        rw [show m + 2 + 2 = (m + 2) + 2 by omega, L_rec (m + 2), show m + 2 + 1 = m + 1 + 2 by omega]
      have hL2 : L (m + 2) = L m + L (m + 1) := L_rec m
      have hF : F (m + 2 + 1) = F (m + 1) + F (m + 1 + 1) := by
        rw [show m + 2 + 1 = (m + 1) + 2 by omega, F_rec (m + 1)]
      linarith

lemma five_dvd_baseL_add_four (k : ℕ) : (5 : ℤ) ∣ (baseL (k + 4) : ℤ) ↔ (5 : ℤ) ∣ (baseL k : ℤ) := by
  have h4 : ∀ n, (5 : ℤ) ∣ Zs L 4 n :=
    dvd_Z_of_dvd L L_rec 4 5 (by decide) (by decide)
  rw [L_hg, L_hg]
  have e0 : Zs L (k + 4) 0 - Zs L k 0 = Zs L 4 k := by simp [Zs]
  have e1 : Zs L (k + 4) 1 - Zs L k 1 = Zs L 4 (k + 1) := by
    simp only [Zs]
    rw [show 1 + (k + 4) = k + 1 + 4 by omega, show 1 + k = k + 1 by omega]
    ring
  have hsub0 : (5 : ℤ) ∣ Zs L (k + 4) 0 ↔ (5 : ℤ) ∣ Zs L k 0 := by
    constructor
    · intro h; have : Zs L k 0 = Zs L (k + 4) 0 - Zs L 4 k := by linarith
      rw [this]; exact dvd_sub h (h4 k)
    · intro h; have : Zs L (k + 4) 0 = Zs L k 0 + Zs L 4 k := by linarith
      rw [this]; exact dvd_add h (h4 k)
  have hsub1 : (5 : ℤ) ∣ Zs L (k + 4) 1 ↔ (5 : ℤ) ∣ Zs L k 1 := by
    constructor
    · intro h; have : Zs L k 1 = Zs L (k + 4) 1 - Zs L 4 (k + 1) := by linarith
      rw [this]; exact dvd_sub h (h4 (k + 1))
    · intro h; have : Zs L (k + 4) 1 = Zs L k 1 + Zs L 4 (k + 1) := by linarith
      rw [this]; exact dvd_add h (h4 (k + 1))
  rw [hsub0, hsub1]

lemma five_dvd_baseL_iff (k : ℕ) : (5 : ℤ) ∣ (baseL k : ℤ) ↔ 4 ∣ k := by
  have hred : ∀ n, (5 : ℤ) ∣ (baseL n : ℤ) ↔ (5 : ℤ) ∣ (baseL (n % 4) : ℤ) := by
    intro n
    have hmul : ∀ q r, (5 : ℤ) ∣ (baseL (4 * q + r) : ℤ) ↔ (5 : ℤ) ∣ (baseL r : ℤ) := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show 4 * (q + 1) + r = (4 * q + r) + 4 by omega, five_dvd_baseL_add_four, ih]
    conv_lhs => rw [← Nat.div_add_mod n 4]
    exact hmul (n / 4) (n % 4)
  rw [hred]
  have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
  have h0 : (5 : ℤ) ∣ (baseL 0 : ℤ) := by decide
  have h1 : ¬ (5 : ℤ) ∣ (baseL 1 : ℤ) := by decide
  have h2 : ¬ (5 : ℤ) ∣ (baseL 2 : ℤ) := by decide
  have h3 : ¬ (5 : ℤ) ∣ (baseL 3 : ℤ) := by decide
  rw [Nat.dvd_iff_mod_eq_zero]
  interval_cases (k % 4) <;> simp [h0, h1, h2, h3]

def A20 : Matrix (Fin 2) (Fin 2) ℤ := !![836, 1353; 1353, 2189]

lemma M_pow_twenty : M ^ 20 = 1 + (5 : ℤ) • A20 := by
  rw [M_pow_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def lucPair : ℕ → ℤ × ℤ
  | 0 => (2, 1)
  | n + 1 => let p := lucPair n; (p.2, p.1 + p.2)

lemma lucPair_eq (n : ℕ) : lucPair n = (L n, L (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lucPair, ih, Prod.mk.injEq, true_and]
    rw [L_rec n]

lemma L_20_val : L 20 = 15127 ∧ L 21 = 24476 := by
  have h := lucPair_eq 20
  have hv : lucPair 20 = (15127, 24476) := by decide
  rw [hv] at h
  exact Prod.mk.inj h

lemma L_10_val : L 10 = 123 ∧ L 11 = 199 := by
  have h := lucPair_eq 10
  have hv : lucPair 10 = (123, 199) := by decide
  rw [hv] at h
  exact Prod.mk.inj h

lemma Zs_L_20_dvd_25 : ∀ n, (25 : ℤ) ∣ Zs L 20 n := by
  apply dvd_Z_of_dvd L L_rec 20 25
  · simp only [Zs, Nat.zero_add, L_20_val.1, show L 0 = 2 from rfl]; norm_num
  · simp only [Zs, Nat.add_comm 1 20, L_20_val.2, show L 1 = 1 from rfl]; norm_num

lemma A20_mulVec_L_dvd_five (i : ℕ) :
    ∀ j : ℕ, 1 ≤ j → (5 : ℤ) ∣ ((A20 ^ j).mulVec ![L i, L (i + 1)]) 0 ∧
      (5 : ℤ) ∣ ((A20 ^ j).mulVec ![L i, L (i + 1)]) 1 := by
  have hbase : (5 : ℤ) ∣ (A20.mulVec ![L i, L (i + 1)]) 0 ∧
      (5 : ℤ) ∣ (A20.mulVec ![L i, L (i + 1)]) 1 := by
    have h25 : ∀ n, (25 : ℤ) ∣ Zs L 20 n := Zs_L_20_dvd_25
    have hvec := M_pow_mul_vec L L_rec 20 i
    rw [M_pow_twenty, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hvec
    have h0 := congr_fun hvec 0
    have h1 := congr_fun hvec 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h0 h1
    have d0 : (5 : ℤ) * 5 ∣ (5 : ℤ) * (A20.mulVec ![L i, L (i + 1)]) 0 := by
      have := h25 i
      unfold Zs at this; rw [show 5 * (A20.mulVec ![L i, L (i + 1)]) 0 = L (i + 20) - L i by linarith]
      simpa using this
    have d1 : (5 : ℤ) * 5 ∣ (5 : ℤ) * (A20.mulVec ![L i, L (i + 1)]) 1 := by
      have := h25 (i + 1)
      unfold Zs at this
      rw [show 5 * (A20.mulVec ![L i, L (i + 1)]) 1 = L (i + 1 + 20) - L (i + 1) by
        rw [show i + 1 + 20 = i + 20 + 1 by omega]; linarith]
      simpa using this
    exact ⟨(mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp d0,
           (mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp d1⟩
  intro j hj
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
  clear hj
  induction j' with
  | zero => simpa using hbase
  | succ j' ih =>
    rw [show j' + 1 + 1 = (j' + 1) + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec]
    set v := (A20 ^ (j' + 1)).mulVec ![L i, L (i + 1)]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact ⟨dvd_add (dvd_mul_of_dvd_right ih.1 _) (dvd_mul_of_dvd_right ih.2 _),
           dvd_add (dvd_mul_of_dvd_right ih.1 _) (dvd_mul_of_dvd_right ih.2 _)⟩

lemma padicValNat_baseL_twenty_mul {t : ℕ} (ht : 1 ≤ t) :
    padicValNat 5 (baseL (20 * t)) = padicValNat 5 t + 2 := by
  have h5p : Nat.Prime 5 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨h5p⟩
  set r := padicValNat 5 t
  have hb_pos : 0 < baseL (20 * t) := baseL_pos (20 * t) (by omega)
  -- Expand (M^(20*t) - 1).mulVec ![2, 1] = 5*t * A20.mulVec ![2,1] + ∑_{j=2}^t C(t,j)*5^j*(A20^j.mulVec ![2,1])
  have hexp : ∀ idx : Fin 2,
      ((M ^ (20 * t) - 1).mulVec ![L 0, L 1]) idx - (t : ℤ) * 5 * (A20.mulVec ![L 0, L 1]) idx =
      ∑ j ∈ Ico 2 (t + 1), (t.choose j : ℤ) * (5 : ℤ) ^ j * ((A20 ^ j).mulVec ![L 0, L 1]) idx := by
    intro idx
    have hpow : M ^ (20 * t) = ((5 : ℤ) • A20 + 1) ^ t := by
      rw [pow_mul, M_pow_twenty, add_comm]
    have hcomm : Commute ((5 : ℤ) • A20) (1 : Matrix (Fin 2) (Fin 2) ℤ) := Commute.one_right _
    have hsp : ∀ j : ℕ, ((5 : ℤ) • A20) ^ j = ((5 : ℤ) ^ j) • A20 ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmat : M ^ (20 * t) - 1 - ((t : ℤ) * 5) • A20 =
        ∑ j ∈ Ico 2 (t + 1), ((t.choose j : ℤ) * (5 : ℤ) ^ j) • A20 ^ j := by
      rw [hpow, hcomm.add_pow]
      have hterm : ∑ j ∈ range (t + 1), ((5 : ℤ) • A20) ^ j * (1 : Matrix (Fin 2) (Fin 2) ℤ) ^ (t - j) *
          (t.choose j : Matrix (Fin 2) (Fin 2) ℤ) =
          ∑ j ∈ range (t + 1), ((t.choose j : ℤ) * (5 : ℤ) ^ j) • A20 ^ j := by
        apply sum_congr rfl; intro j _
        rw [one_pow, mul_one, hsp j, Matrix.smul_mul, ← Nat.cast_comm (t.choose j) (A20 ^ j),
          ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ, smul_smul, mul_comm]
      rw [hterm]
      by_cases ht1 : t = 1
      · subst ht1; simp [Finset.sum_range_succ]
      · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ t + 1)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
          Nat.cast_one, pow_zero, mul_one, one_smul, Nat.choose_one_right, pow_one]
        abel
    have hv := congr_fun (congr_arg (fun B => B.mulVec ![L 0, L 1]) hmat) idx
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec] at hv
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Matrix.smul_mulVec] at hv
    simpa [mul_assoc] using hv
  have htail_dvd : ∀ idx : Fin 2,
      (5 : ℤ) ^ (r + 3) ∣ ((M ^ (20 * t) - 1).mulVec ![L 0, L 1]) idx -
        (t : ℤ) * 5 * (A20.mulVec ![L 0, L 1]) idx := by
    intro idx
    rw [hexp idx]
    apply Finset.dvd_sum
    intro j hj
    have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
    have hc : (5 : ℤ) ^ (r - padicValNat 5 j) ∣ (t.choose j : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_choose h5p ht (by omega) hjt)
    have hvec5 : (5 : ℤ) ∣ ((A20 ^ j).mulVec ![L 0, L 1]) idx := by
      fin_cases idx
      · exact (A20_mulVec_L_dvd_five 0 j (by omega)).1
      · exact (A20_mulVec_L_dvd_five 0 j (by omega)).2
    have hmul : (5 : ℤ) ^ ((r - padicValNat 5 j) + j + 1) ∣
        (t.choose j : ℤ) * (5 : ℤ) ^ j * ((A20 ^ j).mulVec ![L 0, L 1]) idx := by
      rw [pow_add, pow_add, pow_one]
      exact mul_dvd_mul (mul_dvd_mul hc (dvd_refl _)) hvec5
    have hvj : padicValNat 5 j ≤ j - 2 := padicValNat_le_sub_two h5p (by decide) hj2
    exact dvd_trans (pow_dvd_pow (5 : ℤ) (by omega)) hmul
  have hvec_eq : ((M ^ (20 * t) - 1).mulVec ![L 0, L 1]) 0 = Zs L (20 * t) 0 ∧
      ((M ^ (20 * t) - 1).mulVec ![L 0, L 1]) 1 = Zs L (20 * t) 1 := by
    have h := M_pow_mul_vec L L_rec (20 * t) 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h]
    constructor
    · simp [Zs]
    · simp [Zs, Nat.add_comm 1 (20 * t)]
  have hA20_val : (A20.mulVec ![L 0, L 1]) 0 = 3025 ∧ (A20.mulVec ![L 0, L 1]) 1 = 4895 := by
    constructor <;> decide
  have hge : r + 2 ≤ padicValNat 5 (baseL (20 * t)) := by
    rw [← padicValNat_dvd_iff_le hb_pos.ne', ← Int.natCast_dvd_natCast, L_hg, ← hvec_eq.1, ← hvec_eq.2]
    have h5r : (5 : ℤ) ^ r ∣ (t : ℤ) := Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
    have hlead : ∀ idx : Fin 2, (5 : ℤ) ^ (r + 2) ∣ (t : ℤ) * 5 * (A20.mulVec ![L 0, L 1]) idx := by
      intro idx
      rw [pow_add, show (5 : ℤ) ^ 2 = 5 * 5 by norm_num, mul_assoc]
      have h5v : (5 : ℤ) ∣ (A20.mulVec ![L 0, L 1]) idx := by
        fin_cases idx <;> simp [hA20_val]
      simpa [mul_assoc] using mul_dvd_mul h5r (mul_dvd_mul (dvd_refl 5) h5v)
    constructor
    · have h1 := dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : r + 2 ≤ r + 3)) (htail_dvd 0)
      have := dvd_add h1 (hlead 0); simpa using this
    · have h1 := dvd_trans (pow_dvd_pow (5 : ℤ) (by omega : r + 2 ≤ r + 3)) (htail_dvd 1)
      have := dvd_add h1 (hlead 1); simpa using this
  have hle : padicValNat 5 (baseL (20 * t)) ≤ r + 2 := by
    by_contra hgt
    push Not at hgt
    have hd : (5 : ℤ) ^ (r + 3) ∣ (baseL (20 * t) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (dvd_trans (pow_dvd_pow 5 hgt) pow_padicValNat_dvd)
    have hZ1 : (5 : ℤ) ^ (r + 3) ∣ ((M ^ (20 * t) - 1).mulVec ![L 0, L 1]) 1 := by
      rw [hvec_eq.2]; exact ((L_hg (20 * t) _).mp hd).2
    have hlead1 : (5 : ℤ) ^ (r + 3) ∣ (t : ℤ) * 5 * 4895 := by
      rw [← hA20_val.2]
      have : (t : ℤ) * 5 * (A20.mulVec ![L 0, L 1]) 1 =
          ((M ^ (20 * t) - 1).mulVec ![L 0, L 1]) 1 -
          (((M ^ (20 * t) - 1).mulVec ![L 0, L 1]) 1 - (t : ℤ) * 5 * (A20.mulVec ![L 0, L 1]) 1) := by ring
      rw [this]; exact dvd_sub hZ1 (htail_dvd 1)
    obtain ⟨t', ht'⟩ : 5 ^ r ∣ t := pow_padicValNat_dvd
    have ht'nd : ¬ 5 ∣ t' := by
      intro h5t'
      obtain ⟨u, rfl⟩ := h5t'
      have : 5 ^ (r + 1) ∣ t := ⟨u, by rw [ht', pow_succ]; ring⟩
      have := (padicValNat_dvd_iff_le (by omega : t ≠ 0)).mp this
      omega
    have h2 : (5 : ℤ) ^ (r + 2) * 5 ∣ (5 : ℤ) ^ (r + 2) * ((t' : ℤ) * 979) := by
      rw [← pow_succ]
      convert hlead1 using 1
      rw [ht', pow_add]; push_cast; ring
    have hne : ((5 : ℤ) ^ (r + 2)) ≠ 0 := by positivity
    have h3 : (5 : ℤ) ∣ (t' : ℤ) * 979 := (mul_dvd_mul_iff_left hne).mp h2
    have h5p' : Prime (5 : ℤ) := Nat.prime_iff_prime_int.mp h5p
    rcases h5p'.dvd_or_dvd h3 with hdt | hd979
    · exact ht'nd (Int.natCast_dvd_natCast.mp hdt)
    · norm_num at hd979
  omega

/-- Block congruence for Lucas at `q = 5`, `k = 20 * t`:
`5^(v_5(t) + 2 + v_5(p)) ∣ win L p (20 * t) 0 - t * win L p 20 0`. -/
theorem block_congr_luc_five {t p : ℕ} (hp : 1 ≤ p) :
    (5 : ℤ) ^ (padicValNat 5 t + 2 + padicValNat 5 p) ∣
      win L p (20 * t) 0 - (t : ℤ) * win L p 20 0 := by
  classical
  have h5p : Nat.Prime 5 := by norm_num
  have hblocks : win L p (20 * t) 0 = ∑ i ∈ range 20, ∑ u ∈ range t, L (u * 20 + i) ^ p := by
    rw [win_eq, mul_comm 20 t, Finset.sum_comm]
    simp only [Nat.zero_add]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      symm; rw [Finset.sum_range_succ]
  have hsingle : (t : ℤ) * win L p 20 0 = ∑ i ∈ range 20, ∑ _u ∈ range t, L i ^ p := by
    rw [win_eq, Finset.mul_sum]
    apply sum_congr rfl; intro i _; simp [Finset.sum_const]
  rw [hblocks, hsingle, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  let H : ℕ → ℤ := fun j => (A20 ^ j).mulVec ![L i, L (i + 1)] 0
  let Δ : ℕ → ℤ := fun u => ∑ j ∈ Ico 1 (t + 1), (u.choose j : ℤ) * (5 : ℤ) ^ j * H j
  have hLshift : ∀ u ∈ range t, L (u * 20 + i) = L i + Δ u := by
    intro u hu
    exact G_shift_expand L L_rec 20 5 A20 M_pow_twenty t u i (mem_range.mp hu)
  have hrewrite : ∑ u ∈ range t, (L (u * 20 + i) ^ p - L i ^ p) =
      ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * L i ^ (p - l) * ∑ u ∈ range t, (Δ u) ^ l := by
    calc ∑ u ∈ range t, (L (u * 20 + i) ^ p - L i ^ p)
        = ∑ u ∈ range t, ((L i + Δ u) ^ p - L i ^ p) := by
            apply sum_congr rfl; intro u hu; rw [hLshift u hu]
      _ = ∑ u ∈ range t, ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * L i ^ (p - l) * (Δ u) ^ l := by
            apply sum_congr rfl; intro u _; exact add_pow_sub_pow (L i) (Δ u) p hp
      _ = ∑ l ∈ Ico 1 (p + 1), (p.choose l : ℤ) * L i ^ (p - l) * ∑ u ∈ range t, (Δ u) ^ l := by
            rw [Finset.sum_comm]; apply sum_congr rfl; intro l _; rw [← Finset.mul_sum]
  rw [hrewrite]
  apply Finset.dvd_sum
  intro l hl
  have hl1 : 1 ≤ l := (mem_Ico.mp hl).1
  have hlp : l ≤ p := Nat.lt_succ_iff.mp (mem_Ico.mp hl).2
  have hpow_expand : ∀ u, (Δ u) ^ l =
      ∑ σ ∈ Fintype.piFinset (fun _ : Fin l => Ico 1 (t + 1)),
        ((5 : ℤ) ^ (∑ v : Fin l, σ v)) * (∏ v : Fin l, H (σ v)) *
          (∏ v : Fin l, (u.choose (σ v) : ℤ)) := by
    intro u
    dsimp only [Δ]
    have hpc : (∑ j ∈ Ico 1 (t + 1), (u.choose j : ℤ) * (5 : ℤ) ^ j * H j) ^ l =
        ∏ _v : Fin l, ∑ j ∈ Ico 1 (t + 1), (u.choose j : ℤ) * (5 : ℤ) ^ j * H j := by
      simp [Finset.prod_const]
    rw [hpc, Finset.prod_univ_sum]
    apply sum_congr rfl; intro σ _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; ring
  simp_rw [hpow_expand]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.dvd_sum
  intro σ hσ
  have hσ_mem : ∀ v : Fin l, 1 ≤ σ v := fun v => (mem_Ico.mp (Fintype.mem_piFinset.mp hσ v)).1
  set J := ∑ v : Fin l, σ v
  have hlJ : l ≤ J := by
    calc l = ∑ _v : Fin l, 1 := by simp
      _ ≤ ∑ v : Fin l, σ v := Finset.sum_le_sum (fun v _ => hσ_mem v)
  have hHprod : (5 : ℤ) ^ l ∣ ∏ v : Fin l, H (σ v) := by
    have h1 : ∀ v : Fin l, (5 : ℤ) ∣ H (σ v) := fun v => (A20_mulVec_L_dvd_five i (σ v) (hσ_mem v)).1
    have h2 : (∏ _v : Fin l, (5 : ℤ)) ∣ ∏ v : Fin l, H (σ v) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun v _ => h1 v)
    simpa [Finset.prod_const] using h2
  let g : ℕ → ℤ := fun u => ∏ v : Fin l, (u.choose (σ v) : ℤ)
  have hg_zero : fdiff^[J + 1] g = fun _ => 0 := fdiff_prod_choose_eq_zero Finset.univ σ
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, hl1⟩ : Fin l))
    rw [Nat.choose_eq_zero_of_lt (hσ_mem ⟨0, hl1⟩)]; rfl
  have hsum_g : ∑ u ∈ range t, g u = ∑ d ∈ Ico 1 (J + 1), fdiff^[d] g 0 * (t.choose (d + 1) : ℤ) := by
    rw [sum_eq_sum_fdiff J g hg_zero t, ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ J + 1)]
    simp [hg0]
  have hpull : (p.choose l : ℤ) * L i ^ (p - l) *
      ∑ u ∈ range t, (5 : ℤ) ^ J * (∏ v : Fin l, H (σ v)) * g u =
      ∑ d ∈ Ico 1 (J + 1),
        ((p.choose l : ℤ) * (5 : ℤ) ^ J * (∏ v : Fin l, H (σ v)) * (t.choose (d + 1) : ℤ)) *
          (L i ^ (p - l) * fdiff^[d] g 0) := by
    rw [← Finset.mul_sum, hsum_g, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl; intro d _; ring
  rw [hpull]
  apply Finset.dvd_sum
  intro d hd
  have hd1 : 1 ≤ d := (mem_Ico.mp hd).1
  have hdJ : d ≤ J := Nat.lt_succ_iff.mp (mem_Ico.mp hd).2
  apply dvd_mul_of_dvd_left
  have hc1 : (5 : ℤ) ^ (padicValNat 5 p - padicValNat 5 l) ∣ (p.choose l : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_choose h5p hp hl1 hlp)
  have hc2 : (5 : ℤ) ^ (padicValNat 5 t - padicValNat 5 (d + 1)) ∣ (t.choose (d + 1) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (pow_dvd_choose_of_zero h5p (by omega))
  have hmul : (5 : ℤ) ^ ((padicValNat 5 p - padicValNat 5 l) + J + l +
      (padicValNat 5 t - padicValNat 5 (d + 1))) ∣
      (p.choose l : ℤ) * (5 : ℤ) ^ J * (∏ v : Fin l, H (σ v)) * (t.choose (d + 1) : ℤ) := by
    rw [pow_add, pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hc1 (dvd_refl _)) hHprod) hc2
  have hvsum : padicValNat 5 l + padicValNat 5 (d + 1) ≤ J - 1 :=
    padicValNat_sum_le_odd h5p (by decide) hl1 hlJ hd1 hdJ
  exact dvd_trans (pow_dvd_pow (5 : ℤ) (by omega)) hmul

/-- **Complete `q = 5` Theorem for Lucas (ALL odd `p ≥ 3`, ALL `k ≥ 1`):**
`(∀ n, 5^e ∣ win L p k n) ↔ 5^e ∣ baseL k * 5^[4 ∣ k ? v_5(p) : 0]`. -/
theorem five_adic_luc_odd {p : ℕ} (hp : Odd p) {k : ℕ} (hk : 1 ≤ k) (e : ℕ) :
    (∀ n, (5 : ℤ) ^ e ∣ win L p k n) ↔
      (5 : ℤ) ^ e ∣ (baseL k : ℤ) * (5 : ℤ) ^ (if 4 ∣ k then padicValNat 5 p else 0) := by
  have h5p : Nat.Prime 5 := by norm_num
  have : Fact (Nat.Prime 5) := ⟨h5p⟩
  have hp1 : 1 ≤ p := by obtain ⟨t, rfl⟩ := hp; omega
  by_cases he0 : e = 0
  · subst he0; simp
  by_cases h4 : 4 ∣ k
  · simp only [if_pos h4]
    have h5g : (5 : ℤ) ∣ (baseL k : ℤ) := (five_dvd_baseL_iff k).mpr h4
    have hdiff := diff_iff_odd L L_rec (L_hg k) (fun m hm => (L_hg k m).mpr hm)
      h5p (by decide) hp1 (by decide : ¬ (5 : ℤ) ∣ L 0) (by decide : ¬ (5 : ℤ) ∣ L 1) h5g
      (e := e)
    simp only [Nat.cast_ofNat] at hdiff
    rw [dvd_all_win_iff, hdiff]
    -- Show 5 ^ (v_5(baseL k) + v_5(p)) ∣ win L p k 0!
    have hwin_full : (5 : ℤ) ^ (padicValNat 5 (baseL k) + padicValNat 5 p) ∣ win L p k 0 := by
      by_cases h20 : 20 ∣ k
      · obtain ⟨t, rfl⟩ := h20
        have ht1 : 1 ≤ t := by omega
        rw [padicValNat_baseL_twenty_mul ht1]
        have h25_pair : ∀ i, (25 : ℤ) ∣ L (i + 10) + L i := by
          intro i
          induction i using Nat.strong_induction_on with
          | _ i ih =>
            match i with
            | 0 => simp only [Nat.zero_add, L_10_val.1, show L 0 = 2 from rfl]; norm_num
            | 1 => simp only [show 1 + 10 = 11 by omega, L_10_val.2, show L 1 = 1 from rfl]; norm_num
            | m + 2 =>
              rw [show m + 2 + 10 = (m + 10) + 2 by omega, L_rec (m + 10), L_rec m]
              have h1 := ih m (by omega)
              have h2 := ih (m + 1) (by omega)
              have : L (m + 10) + L (m + 10 + 1) + (L m + L (m + 1)) =
                  (L (m + 10) + L m) + (L (m + 1 + 10) + L (m + 1)) := by
                rw [show m + 1 + 10 = m + 10 + 1 by omega]; ring
              rw [this]; exact dvd_add h1 h2
        have hwin20 : (5 : ℤ) ^ (2 + padicValNat 5 p) ∣ win L p 20 0 := by
          rw [win_eq, show (20 : ℕ) = 10 + 10 by norm_num, Finset.sum_range_add,
            ← Finset.sum_add_distrib]
          apply Finset.dvd_sum; intro i _
          simp only [Nat.zero_add]
          have hodd_neg : (-L i) ^ p = -(L i ^ p) := hp.neg_pow (L i)
          have hrw : L i ^ p + L (10 + i) ^ p = ((-L i) + (L (i + 10) + L i)) ^ p - (-L i) ^ p := by
            rw [Nat.add_comm 10 i, hodd_neg]; ring
          rw [hrw]
          exact lte_odd_ge h5p (by decide) hp1 (by norm_num : 1 ≤ 2) (-L i) (L (i + 10) + L i)
            (by simpa using h25_pair i)
        have hbc := block_congr_luc_five (t := t) hp1
        have h5t : (5 : ℤ) ^ padicValNat 5 t ∣ (t : ℤ) :=
          Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
        have hmul : (5 : ℤ) ^ (padicValNat 5 t + 2 + padicValNat 5 p) ∣ (t : ℤ) * win L p 20 0 := by
          rw [add_assoc, pow_add]
          exact mul_dvd_mul h5t hwin20
        have : win L p (20 * t) 0 = (win L p (20 * t) 0 - (t : ℤ) * win L p 20 0) + (t : ℤ) * win L p 20 0 := by ring
        rw [this]; exact dvd_add hbc hmul
      · -- 4 ∣ k and ¬ 20 ∣ k: v_5(baseL k) = 1, and pair i with i + 2 via L (i+2) + L i = 5 * F (i+1)
        obtain ⟨m, rfl⟩ := h4
        have hm_not5 : ¬ 5 ∣ m := fun ⟨u, hu⟩ => h20 ⟨u, by rw [hu]; ring⟩
        have hnot25 : ¬ (25 : ℤ) ∣ (baseL (4 * m) : ℤ) := by
          have h20_25 : ∀ n, (25 : ℤ) ∣ Zs L 20 n := Zs_L_20_dvd_25
          have hstep20 : ∀ n, (25 : ℤ) ∣ (baseL (n + 20) : ℤ) ↔ (25 : ℤ) ∣ (baseL n : ℤ) := by
            intro n; rw [L_hg, L_hg]
            have e0 : Zs L (n + 20) 0 - Zs L n 0 = Zs L 20 n := by simp [Zs]
            have e1 : Zs L (n + 20) 1 - Zs L n 1 = Zs L 20 (n + 1) := by
              simp only [Zs]
              rw [show 1 + (n + 20) = n + 1 + 20 by omega, show 1 + n = n + 1 by omega]
              ring
            have s0 : (25 : ℤ) ∣ Zs L (n + 20) 0 ↔ (25 : ℤ) ∣ Zs L n 0 :=
              ⟨fun h => by rw [show Zs L n 0 = Zs L (n + 20) 0 - Zs L 20 n by linarith]; exact dvd_sub h (h20_25 n),
               fun h => by rw [show Zs L (n + 20) 0 = Zs L n 0 + Zs L 20 n by linarith]; exact dvd_add h (h20_25 n)⟩
            have s1 : (25 : ℤ) ∣ Zs L (n + 20) 1 ↔ (25 : ℤ) ∣ Zs L n 1 :=
              ⟨fun h => by rw [show Zs L n 1 = Zs L (n + 20) 1 - Zs L 20 (n + 1) by linarith]; exact dvd_sub h (h20_25 (n + 1)),
               fun h => by rw [show Zs L (n + 20) 1 = Zs L n 1 + Zs L 20 (n + 1) by linarith]; exact dvd_add h (h20_25 (n + 1))⟩
            rw [s0, s1]
          have hred : ∀ q r, (25 : ℤ) ∣ (baseL (20 * q + r) : ℤ) ↔ (25 : ℤ) ∣ (baseL r : ℤ) := by
            intro q r
            induction q with
            | zero => simp
            | succ q ih => rw [show 20 * (q + 1) + r = (20 * q + r) + 20 by omega, hstep20, ih]
          have hmeq : 4 * m = 20 * (m / 5) + 4 * (m % 5) := by omega
          rw [hmeq, hred]
          have hcheck : ∀ r : ℕ, (25 : ℤ) ∣ (baseL r : ℤ) ↔ (25 : ℤ) ∣ (lucPair r).1 - 2 ∧ (25 : ℤ) ∣ (lucPair r).2 - 1 := by
            intro r; rw [L_hg, lucPair_eq]; simp [Zs, Nat.add_comm 1 r, show L 0 = 2 from rfl, show L 1 = 1 from rfl]
          have hm5 : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
            have := Nat.mod_lt m (by norm_num : 0 < 5)
            have hne0 : m % 5 ≠ 0 := fun h => hm_not5 (Nat.dvd_of_mod_eq_zero h)
            omega
          rcases hm5 with h | h | h | h <;> rw [h, hcheck] <;> decide
        have hv1 : padicValNat 5 (baseL (4 * m)) = 1 := by
          have hb_pos := baseL_pos (4 * m) hk
          have hge1 : 1 ≤ padicValNat 5 (baseL (4 * m)) :=
            (padicValNat_dvd_iff_le hb_pos.ne').mp (by simpa using Int.natCast_dvd_natCast.mp h5g)
          have hlt2 : ¬ 2 ≤ padicValNat 5 (baseL (4 * m)) := by
            intro h2
            have hd2 : 5 ^ 2 ∣ baseL (4 * m) := (padicValNat_dvd_iff_le hb_pos.ne').mpr h2
            exact hnot25 (by simpa using Int.natCast_dvd_natCast.mpr hd2)
          omega
        rw [hv1]
        have hblock4 : ∀ n, (5 : ℤ) ^ (1 + padicValNat 5 p) ∣ win L p 4 n := by
          intro n
          rw [win_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_zero]
          simp only [zero_add, Nat.add_zero]
          have hpair : ∀ i, (5 : ℤ) ^ (1 + padicValNat 5 p) ∣ L i ^ p + L (i + 2) ^ p := by
            intro i
            have hodd_neg : (-L i) ^ p = -(L i ^ p) := hp.neg_pow (L i)
            have hrw : L i ^ p + L (i + 2) ^ p = ((-L i) + (L (i + 2) + L i)) ^ p - (-L i) ^ p := by
              rw [hodd_neg]; ring
            rw [hrw]
            exact lte_odd_ge h5p (by decide) hp1 (le_refl 1) (-L i) (L (i + 2) + L i)
              (by rw [pow_one, luc_add_two_add]; exact dvd_mul_right 5 _)
          have hre : L n ^ p + L (n + 1) ^ p + L (n + 2) ^ p + L (n + 3) ^ p =
              (L n ^ p + L (n + 2) ^ p) + (L (n + 1) ^ p + L (n + 1 + 2) ^ p) := by
            rw [show n + 1 + 2 = n + 3 by omega]; ring
          rw [hre]; exact dvd_add (hpair n) (hpair (n + 1))
        suffices ∀ u, (5 : ℤ) ^ (1 + padicValNat 5 p) ∣ win L p (4 * u) 0 from this m
        intro u
        induction u with
        | zero => simp [win]
        | succ u ihu =>
          have hadd : win L p (4 * (u + 1)) 0 = win L p (4 * u) 0 + win L p 4 (4 * u) := by
            rw [Nat.mul_succ, win_eq, win_eq, win_eq, Finset.sum_range_add]; simp only [Nat.zero_add]
          rw [hadd]; exact dvd_add ihu (hblock4 (4 * u))
    constructor
    · exact And.right
    · intro hge
      refine ⟨?_, hge⟩
      have hb_pos := baseL_pos k hk
      have hcast : ((5 : ℤ) ^ e ∣ (baseL k : ℤ) * (5 : ℤ) ^ padicValNat 5 p) ↔
          5 ^ e ∣ baseL k * 5 ^ padicValNat 5 p := by
        rw [← Int.natCast_dvd_natCast]; push_cast; rfl
      have hle : e ≤ padicValNat 5 (baseL k) + padicValNat 5 p := by
        have h1 := hcast.mp hge
        have hne : baseL k * 5 ^ padicValNat 5 p ≠ 0 := by positivity
        have h2 := (padicValNat_dvd_iff_le hne).mp h1
        rw [padicValNat.mul hb_pos.ne' (by positivity), padicValNat.prime_pow] at h2
        exact h2
      exact dvd_trans (pow_dvd_pow (5 : ℤ) hle) hwin_full
  · -- ¬ 4 ∣ k: ¬ 5 ∣ baseL k, both sides false
    simp only [if_neg h4, pow_zero, mul_one]
    have hnot5 : ¬ (5 : ℤ) ∣ (baseL k : ℤ) := fun h => h4 ((five_dvd_baseL_iff k).mp h)
    constructor
    · intro hwin
      have h5e : (5 : ℤ) ∣ (5 : ℤ) ^ e := dvd_pow_self 5 he0
      have hD : ∀ n, (5 : ℤ) ∣ L (n + k) ^ p - L n ^ p := fun n =>
        dvd_trans h5e (((dvd_all_win_iff L p k _).mp hwin).2 n)
      exact absurd (luc_u1_five hp k hD) hnot5
    · intro hge
      have h5e : (5 : ℤ) ∣ (5 : ℤ) ^ e := dvd_pow_self 5 he0
      exact absurd (dvd_trans h5e hge) hnot5

/-! ## Part 7: Complete General Odd-Power Master Theorems & Refutation of the `α`-Rule -/

/-- Exact gain exponent at prime `q` for odd `p ≥ 3` (when `q ∣ baseF k`). -/
noncomputable def gainExpF (p q : ℕ) : ℕ :=
  if q = 2 then 0
  else if alpha q % 4 = 2 then
    min (padicValNat q p)
      (padicValNat q (∑ i ∈ range (alpha q), Nat.fib i ^ p) - padicValNat q (baseF (alpha q)))
  else padicValNat q p

/-- Exact loss exponent at prime `q` for odd `p ≥ 3` and `k ≥ 1` (when `q ∣ baseF k`). -/
noncomputable def lossExpF (p k q : ℕ) : ℕ :=
  if q = 2 then (if 6 ∣ k then 1 else 0)
  else if alpha q % 4 = 2 then
    padicValNat q (baseF (alpha q)) - padicValNat q (∑ i ∈ range (alpha q), Nat.fib i ^ p)
  else 0

/-- Total gain factor for Fibonacci `p`-th powers. -/
noncomputable def gainF (p k : ℕ) : ℕ :=
  ∏ q ∈ (baseF k).primeFactors, q ^ gainExpF p q

/-- Total loss factor for Fibonacci `p`-th powers. -/
noncomputable def lossF (p k : ℕ) : ℕ :=
  ∏ q ∈ (baseF k).primeFactors, q ^ lossExpF p k q

lemma alpha_ge_two {q : ℕ} (hq : q.Prime) : 2 ≤ alpha q := by
  have hsp := alpha_spec hq
  have hne1 : alpha q ≠ 1 := by
    intro h1
    have hd := hsp.2; rw [h1] at hd
    have hF1 : F 1 = 1 := rfl
    rw [hF1] at hd
    exact (Nat.prime_iff_prime_int.mp hq).not_dvd_one hd
  omega

lemma win_alpha_fib_pos {q p : ℕ} (hq : q.Prime) :
    0 < ∑ i ∈ range (alpha q), Nat.fib i ^ p := by
  have h1 : 1 ∈ range (alpha q) := mem_range.mpr (by have := alpha_ge_two hq; omega)
  have hle : Nat.fib 1 ^ p ≤ ∑ i ∈ range (alpha q), Nat.fib i ^ p :=
    Finset.single_le_sum (f := fun i => Nat.fib i ^ p) (fun i _ => Nat.zero_le _) h1
  simp only [Nat.fib_one, one_pow] at hle
  omega

/-- **Master Prime-Power Theorem (Fibonacci, ALL odd `p ≥ 3`, ALL `k ≥ 1`, ALL primes `q`):**
Unconditional exact characterization of `(∀ n, q^e ∣ ∑_{i=n}^{n+k-1} F_i^p)` for EVERY prime `q`. -/
theorem fib_odd_prime_pow {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (∀ n, (q : ℤ) ^ e ∣ win F p k n) ↔
      if q ∣ baseF k then
        e + lossExpF p k q ≤ padicValNat q (baseF k) + gainExpF p q
      else e = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hp1 : 1 ≤ p := by omega
  have hbk_pos : 0 < baseF k := baseF_pos k hk
  by_cases hq2 : q = 2
  · subst hq2
    have h2 := two_adic_odd F F_rec (F_hg k) (fun m hm => (F_hg' k m).mpr hm)
      (fun _ => Iff.rfl) (by decide) (by decide) (by decide) hp (win_six_mod_four_F hp hp3)
      (fib_u1 Nat.prime_two hp k) hk e
    simp only [Nat.cast_ofNat]
    rw [h2]
    have hcast : ∀ t, ((2 : ℤ) ^ t ∣ (baseF k : ℤ)) ↔ t ≤ padicValNat 2 (baseF k) := by
      intro t
      have hc : ((2 : ℤ) ^ t ∣ (baseF k : ℤ)) ↔ 2 ^ t ∣ baseF k := by
        rw [← Int.natCast_dvd_natCast]; push_cast; rfl
      rw [hc, padicValNat_dvd_iff_le hbk_pos.ne']
    rw [hcast]
    simp only [gainExpF, lossExpF, if_true, add_zero]
    by_cases hd2 : 2 ∣ baseF k
    · simp [hd2]
    · simp only [if_neg hd2]
      have hv0 : padicValNat 2 (baseF k) = 0 := padicValNat.eq_zero_of_not_dvd hd2
      have hnot6 : ¬ 6 ∣ k := fun h6 => hd2 (by
        have h1 : (2 : ℤ) ∣ (baseF k : ℤ) := (two_dvd_baseF_iff k).mpr (dvd_trans (by norm_num) h6)
        exact Int.natCast_dvd_natCast.mp (by simpa using h1))
      simp [hv0, hnot6]
  · -- Odd prime q
    by_cases hqg : q ∣ baseF k
    · simp only [if_pos hqg]
      have hqgZ : (q : ℤ) ∣ (baseF k : ℤ) := Int.natCast_dvd_natCast.mpr hqg
      have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
      have hnotF1 : ¬ (q : ℤ) ∣ F 1 := by simpa [F] using hqp.not_dvd_one
      have hnotF2 : ¬ (q : ℤ) ∣ F 2 := by simpa [F] using hqp.not_dvd_one
      have hdiff := diff_iff_odd F F_rec (F_hg k) (fun m hm => (F_hg' k m).mpr hm)
        hq hq2 hp1 hnotF1 hnotF2 hqgZ (e := e)
      rw [dvd_all_win_iff, hdiff]
      -- Write k = m * pisano q with m ≥ 1
      have hpi_dvd : pisano q ∣ k := (pisano_dvd_iff hq k).mp hqgZ
      obtain ⟨m, rfl⟩ := hpi_dvd
      have hpi_sp := pisano_spec hq
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hk; omega
      have hbpi_pos : 0 < baseF (pisano q) := baseF_pos (pisano q) hpi_sp.1
      set s := padicValNat q (baseF (pisano q))
      set r := padicValNat q m
      set a := padicValNat q p
      have hs1 : 1 ≤ s :=
        (padicValNat_dvd_iff_le hbpi_pos.ne').mp (by simpa using Int.natCast_dvd_natCast.mp hpi_sp.2)
      have hf_eq : padicValNat q (baseF (pisano q * m)) = r + s := by
        rw [mul_comm]; exact padicValNat_baseF_mul_odd hq hq2 hpi_sp.1 hm1 hs1
      have hqs_bf : (q : ℤ) ^ s ∣ (baseF (pisano q) : ℤ) :=
        Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
      obtain ⟨A, hA⟩ := (M_pow_eq_one_add_iff (pisano q) ((q : ℤ) ^ s)).mp hqs_bf
      have hbc : (q : ℤ) ^ (r + s + a) ∣ win F p (pisano q * m) 0 - (m : ℤ) * win F p (pisano q) 0 := by
        rw [mul_comm]
        exact block_congr_odd F F_rec hq hq2 hs1 hp1 A hA
      have hdiff_iff : ((q : ℤ) ^ e ∣ (baseF (pisano q * m) : ℤ) * (q : ℤ) ^ a) ↔ e ≤ r + s + a := by
        have hc : ((q : ℤ) ^ e ∣ (baseF (pisano q * m) : ℤ) * (q : ℤ) ^ a) ↔
            q ^ e ∣ baseF (pisano q * m) * q ^ a := by
          rw [← Int.natCast_dvd_natCast]; push_cast; rfl
        have hqa_ne : q ^ a ≠ 0 := pow_ne_zero _ hq.ne_zero
        rw [hc, padicValNat_dvd_iff_le (mul_ne_zero hbk_pos.ne' hqa_ne),
          padicValNat.mul hbk_pos.ne' hqa_ne, padicValNat.prime_pow, hf_eq]
      rw [hdiff_iff, hf_eq]
      by_cases hal : alpha q % 4 = 2
      · -- Case α(q) ≡ 2 (mod 4): pisano q = alpha q
        simp only [gainExpF, lossExpF, if_neg hq2, if_pos hal]
        have hpi_eq : pisano q = alpha q := pisano_eq_alpha_of_mod_four_eq_two hq hal
        set W : ℕ := ∑ i ∈ range (alpha q), Nat.fib i ^ p
        have hW_pos : 0 < W := win_alpha_fib_pos hq
        have hW_cast : win F p (pisano q) 0 = (W : ℤ) := by
          rw [hpi_eq, win_eq]; simp [W, F]
        set w := padicValNat q W
        have hs_eq : padicValNat q (baseF (alpha q)) = s := by rw [← hpi_eq]
        rw [hs_eq]
        -- Since r + s + a ≥ e, q^e ∣ win F p (pisano q * m) 0 ↔ q^e ∣ m * W ↔ e ≤ r + w!
        have hwin_iff : e ≤ r + s + a → ((q : ℤ) ^ e ∣ win F p (pisano q * m) 0 ↔ e ≤ r + w) := by
          intro hle
          have hbc_e : (q : ℤ) ^ e ∣ win F p (pisano q * m) 0 - (m : ℤ) * (W : ℤ) := by
            rw [← hW_cast]
            exact dvd_trans (pow_dvd_pow (q : ℤ) hle) hbc
          have hiff : (q : ℤ) ^ e ∣ win F p (pisano q * m) 0 ↔ (q : ℤ) ^ e ∣ (m : ℤ) * (W : ℤ) := by
            constructor
            · intro h
              have : (m : ℤ) * (W : ℤ) = win F p (pisano q * m) 0 - (win F p (pisano q * m) 0 - (m : ℤ) * (W : ℤ)) := by ring
              rw [this]; exact dvd_sub h hbc_e
            · intro h
              have : win F p (pisano q * m) 0 = (win F p (pisano q * m) 0 - (m : ℤ) * (W : ℤ)) + (m : ℤ) * (W : ℤ) := by ring
              rw [this]; exact dvd_add hbc_e h
          rw [hiff]
          have hc : ((q : ℤ) ^ e ∣ (m : ℤ) * (W : ℤ)) ↔ q ^ e ∣ m * W := by
            rw [← Int.natCast_dvd_natCast]; push_cast; rfl
          rw [hc, padicValNat_dvd_iff_le (by positivity),
            padicValNat.mul (by omega) hW_pos.ne']
        constructor
        · rintro ⟨hw, hle⟩
          have hrw := (hwin_iff hle).mp hw
          omega
        · intro hbound
          have hle : e ≤ r + s + a := by omega
          exact ⟨(hwin_iff hle).mpr (by omega), hle⟩
      · -- Case α(q) ≢ 2 (mod 4): pairing theorem gives q^(s + a) ∣ win F p (pisano q) 0!
        simp only [gainExpF, lossExpF, if_neg hq2, if_neg hal, add_zero]
        have hpair := win_pisano_dvd_of_alpha_mod_four_ne_two F F_rec hq hq2 hp hal
        have hqr_m : (q : ℤ) ^ r ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
        have hwin_full : (q : ℤ) ^ (r + s + a) ∣ win F p (pisano q * m) 0 := by
          have hmul : (q : ℤ) ^ (r + s + a) ∣ (m : ℤ) * win F p (pisano q) 0 := by
            rw [add_assoc, pow_add]
            exact mul_dvd_mul hqr_m hpair
          have : win F p (pisano q * m) 0 =
              (win F p (pisano q * m) 0 - (m : ℤ) * win F p (pisano q) 0) +
                (m : ℤ) * win F p (pisano q) 0 := by ring
          rw [this]; exact dvd_add hbc hmul
        constructor
        · exact And.right
        · intro hle
          exact ⟨dvd_trans (pow_dvd_pow (q : ℤ) hle) hwin_full, hle⟩
    · -- q ∤ baseF k: by fib_u1, e = 0
      simp only [if_neg hqg]
      constructor
      · intro hwin
        by_contra he0
        have hqe : (q : ℤ) ∣ (q : ℤ) ^ e := dvd_pow_self (q : ℤ) he0
        have hD : ∀ n, (q : ℤ) ∣ F (n + k) ^ p - F n ^ p := fun n =>
          dvd_trans hqe (((dvd_all_win_iff F p k _).mp hwin).2 n)
        exact hqg (Int.natCast_dvd_natCast.mp (fib_u1 hq hp k hD))
      · intro he0; subst he0; intro n; simp

lemma padicValNat_prod_prime_pow (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) (f : ℕ → ℕ)
    {q : ℕ} (hq : q.Prime) :
    padicValNat q (∏ r ∈ S, r ^ f r) = if q ∈ S then f q else 0 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_p : a.Prime := hS a (mem_insert_self a S)
    have hS_p : ∀ r ∈ S, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hprod_ne : ∏ r ∈ S, r ^ f r ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (hS_p r hr).ne_zero)
    rw [Finset.prod_insert ha, padicValNat.mul (pow_ne_zero _ ha_p.ne_zero) hprod_ne,
      ih hS_p]
    by_cases hqa : q = a
    · subst hqa
      rw [padicValNat.prime_pow, if_pos (mem_insert_self q S), if_neg ha, add_zero]
    · have hnd : ¬ q ∣ a ^ f a := by
        intro hd
        have hqa' : q ∣ a := hq.dvd_of_dvd_pow hd
        exact hqa ((Nat.prime_dvd_prime_iff_eq hq ha_p).mp hqa')
      rw [padicValNat.eq_zero_of_not_dvd hnd, zero_add]
      by_cases hqS : q ∈ S
      · simp [hqa, hqS]
      · simp [hqa, hqS]

lemma lossF_pos (p k : ℕ) : 0 < lossF p k := by
  unfold lossF
  apply Finset.prod_pos
  intro q hq
  exact pow_pos (Nat.prime_of_mem_primeFactors hq).pos _

lemma gainF_pos (p k : ℕ) : 0 < gainF p k := by
  unfold gainF
  apply Finset.prod_pos
  intro q hq
  exact pow_pos (Nat.prime_of_mem_primeFactors hq).pos _

/-- **Exactness of division:** `lossF p k ∣ baseF k` for ALL `p : ℕ` and ALL `k ≥ 1`. -/
theorem fib_odd_exact (p : ℕ) (k : ℕ) (hk : 1 ≤ k) :
    lossF p k ∣ baseF k := by
  have hbk_pos : 0 < baseF k := baseF_pos k hk
  have hloss_pos : 0 < lossF p k := lossF_pos p k
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q e hq hqe
  have : Fact q.Prime := ⟨hq⟩
  have hle := (padicValNat_dvd_iff_le hloss_pos.ne').mp hqe
  rw [lossF, padicValNat_prod_prime_pow _ (fun r hr => Nat.prime_of_mem_primeFactors hr) _ hq] at hle
  rw [padicValNat_dvd_iff_le hbk_pos.ne']
  by_cases hmem : q ∈ (baseF k).primeFactors
  · rw [if_pos hmem] at hle
    have hqg : q ∣ baseF k := Nat.dvd_of_mem_primeFactors hmem
    -- Show lossExpF p k q ≤ padicValNat q (baseF k)
    have hbound : lossExpF p k q ≤ padicValNat q (baseF k) := by
      unfold lossExpF
      by_cases hq2 : q = 2
      · subst hq2
        simp only [if_true]
        split_ifs with h6
        · have h1 : 1 ≤ padicValNat 2 (baseF k) :=
            (padicValNat_dvd_iff_le hbk_pos.ne').mp (by simpa using hqg)
          exact h1
        · omega
      · simp only [if_neg hq2]
        split_ifs with hal
        · have hpi_dvd : pisano q ∣ k := (pisano_dvd_iff hq k).mp (Int.natCast_dvd_natCast.mpr hqg)
          obtain ⟨m, rfl⟩ := hpi_dvd
          have hpi_sp := pisano_spec hq
          have hm1 : 1 ≤ m := by
            by_contra h0; have hm0 : m = 0 := by omega
            subst hm0; simp at hk
          have hbpi_pos : 0 < baseF (pisano q) := baseF_pos (pisano q) hpi_sp.1
          have hs1 : 1 ≤ padicValNat q (baseF (pisano q)) :=
            (padicValNat_dvd_iff_le hbpi_pos.ne').mp (by simpa using Int.natCast_dvd_natCast.mp hpi_sp.2)
          have hf_eq : padicValNat q (baseF (pisano q * m)) =
              padicValNat q m + padicValNat q (baseF (pisano q)) := by
            rw [mul_comm]; exact padicValNat_baseF_mul_odd hq hq2 hpi_sp.1 hm1 hs1
          have hpi_eq : pisano q = alpha q := pisano_eq_alpha_of_mod_four_eq_two hq hal
          rw [hf_eq, hpi_eq]
          omega
        · omega
    omega
  · rw [if_neg hmem] at hle
    omega

/-- **MAIN THEOREM (Fibonacci, ALL odd `p ≥ 3`, ALL `k ≥ 1`, ALL `d : ℕ`):**
For EVERY odd `p ≥ 3`, EVERY `k ≥ 1`, and EVERY `d : ℕ`:
`(∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ p) ↔ d ∣ baseF k * gainF p k / lossF p k`. -/
theorem fib_odd_gcd (p : ℕ) (hp : Odd p) (hp3 : 3 ≤ p) (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ p) ↔
      d ∣ baseF k * gainF p k / lossF p k := by
  have hdiv : lossF p k ∣ baseF k * gainF p k :=
    dvd_mul_of_dvd_left (fib_odd_exact p k hk) _
  have hloss_pos : 0 < lossF p k := lossF_pos p k
  have hgain_pos : 0 < gainF p k := gainF_pos p k
  have hbk_pos : 0 < baseF k := baseF_pos k hk
  have hN : ∀ q e : ℕ, q ^ e ∣ baseF k * gainF p k / lossF p k ↔
      q ^ e * lossF p k ∣ baseF k * gainF p k := by
    intro q e
    conv_rhs => rw [← Nat.div_mul_cancel hdiv]
    exact (Nat.mul_dvd_mul_iff_right hloss_pos).symm
  have hpp : ∀ q e : ℕ, q.Prime →
      ((∀ n, q ^ e ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ p) ↔
        q ^ e * lossF p k ∣ baseF k * gainF p k) := by
    intro q e hq
    have : Fact q.Prime := ⟨hq⟩
    have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ p : ℕ) : ℤ) = win F p k n := by
      intro n; simp [win, F]
    have hwin_nat : (∀ n, q ^ e ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ p) ↔
        (∀ n, (q : ℤ) ^ e ∣ win F p k n) := by
      constructor
      · intro h n; rw [← hc]; exact_mod_cast h n
      · intro h n; have := h n; rw [← hc] at this; exact_mod_cast this
    rw [hwin_nat, fib_odd_prime_pow hp hp3 hk hq e]
    -- Compare right-hand side with q^e * lossF p k ∣ baseF k * gainF p k
    have hrhs : (q ^ e * lossF p k ∣ baseF k * gainF p k) ↔
        if q ∣ baseF k then e + lossExpF p k q ≤ padicValNat q (baseF k) + gainExpF p q else e = 0 := by
      have hne_l : q ^ e * lossF p k ≠ 0 := mul_ne_zero (pow_ne_zero _ hq.ne_zero) hloss_pos.ne'
      have hne_r : baseF k * gainF p k ≠ 0 := mul_ne_zero hbk_pos.ne' hgain_pos.ne'
      have hmem_iff : q ∈ (baseF k).primeFactors ↔ q ∣ baseF k := by
        simp [Nat.mem_primeFactors, hq, hbk_pos.ne']
      have hvl : padicValNat q (q ^ e * lossF p k) =
          e + if q ∣ baseF k then lossExpF p k q else 0 := by
        rw [padicValNat.mul (pow_ne_zero _ hq.ne_zero) hloss_pos.ne', padicValNat.prime_pow,
          lossF, padicValNat_prod_prime_pow _ (fun r hr => Nat.prime_of_mem_primeFactors hr) _ hq]
        simp only [hmem_iff]
      have hvr : padicValNat q (baseF k * gainF p k) =
          padicValNat q (baseF k) + if q ∣ baseF k then gainExpF p q else 0 := by
        rw [padicValNat.mul hbk_pos.ne' hgain_pos.ne', gainF,
          padicValNat_prod_prime_pow _ (fun r hr => Nat.prime_of_mem_primeFactors hr) _ hq]
        simp only [hmem_iff]
      constructor
      · intro hdvd
        have hle := (padicValNat_dvd_iff_le hne_r).mp (dvd_trans (pow_padicValNat_dvd (p := q)) hdvd)
        rw [hvl, hvr] at hle
        by_cases hqg : q ∣ baseF k
        · simp only [if_pos hqg] at hle ⊢; exact hle
        · simp only [if_neg hqg, add_zero] at hle ⊢
          have hv0 : padicValNat q (baseF k) = 0 := padicValNat.eq_zero_of_not_dvd hqg
          omega
      · intro hcond
        rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        intro r t hr hrt
        have : Fact r.Prime := ⟨hr⟩
        by_cases hrq : r = q
        · subst hrq
          have h1 := (padicValNat_dvd_iff_le hne_l).mp hrt
          rw [padicValNat_dvd_iff_le hne_r, hvr]
          rw [hvl] at h1
          by_cases hrg : r ∣ baseF k
          · simp only [if_pos hrg] at h1 hcond ⊢; omega
          · simp only [if_neg hrg, add_zero] at h1 hcond ⊢; omega
        · have hcop : Nat.Coprime (r ^ t) (q ^ e) :=
            ((hr.coprime_iff_not_dvd).mpr (fun hd =>
              hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd))).pow t e
          have hrt_loss : r ^ t ∣ lossF p k := hcop.dvd_of_dvd_mul_left hrt
          exact dvd_trans hrt_loss hdiv
    exact hrhs.symm
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  constructor
  · intro h q e hq hqe
    rw [hN, ← hpp q e hq]
    exact fun n => (Nat.dvd_iff_prime_pow_dvd_dvd _ d).mp (h n) q e hq hqe
  · intro h n
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q e hq hqe
    exact ((hpp q e hq).mpr ((hN q e).mp (h q e hq hqe))) n

/-- **Master Prime-Power Theorem for Lucas (ALL odd `p ≥ 3`, ALL `k ≥ 1`, EVERY prime `q ∣ baseL k`):**
Whenever `q ∣ baseL k`, the exact `q`-adic valuation of `𝒢_L^p(k)` is completely determined:
* `q = 2`: `e + [6 ∣ k] ≤ v_2(baseL k)`;
* `q = 5`: `e ≤ v_5(baseL k) + v_5(p)`;
* `q ≠ 2, 5` with `α(q) % 4 ≠ 2`: `e ≤ v_q(baseL k) + v_q(p)`;
* `q ≠ 2, 5` with `α(q) % 4 = 2`: exact block formula with `W_L(α(q))`. -/
theorem luc_odd_prime_pow_of_dvd {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {q : ℕ} (hq : q.Prime) (hqg : q ∣ baseL k) (e : ℕ) :
    (∀ n, (q : ℤ) ^ e ∣ win L p k n) ↔
      if q = 2 then e + (if 6 ∣ k then 1 else 0) ≤ padicValNat 2 (baseL k)
      else if q = 5 then e ≤ padicValNat 5 (baseL k) + padicValNat 5 p
      else if alpha q % 4 = 2 then
        e + (padicValNat q (baseF (alpha q)) - padicValNat q (∑ i ∈ range (alpha q), luc i ^ p)) ≤
          padicValNat q (baseL k) +
            min (padicValNat q p)
              (padicValNat q (∑ i ∈ range (alpha q), luc i ^ p) - padicValNat q (baseF (alpha q)))
      else e ≤ padicValNat q (baseL k) + padicValNat q p := by
  have : Fact q.Prime := ⟨hq⟩
  have hp1 : 1 ≤ p := by omega
  have hbl_pos : 0 < baseL k := baseL_pos k hk
  by_cases hq2 : q = 2
  · subst hq2
    simp only [if_true, Nat.cast_ofNat]
    have h2 := two_adic_odd L L_rec (L_hg k) (fun m hm => (L_hg' k m).mpr hm)
      (fun t => (baseF_dvd_iff_baseL_dvd (by decide : 2 ≠ 5) Nat.prime_two k t).symm)
      (by decide) (by decide) (by decide) hp (win_six_mod_four_L hp hp3)
      (luc_u1_two hp k) hk e
    rw [h2]
    set t := e + if 6 ∣ k then 1 else 0
    have hc : ((2 : ℤ) ^ t ∣ (baseL k : ℤ)) ↔ 2 ^ t ∣ baseL k := by
      rw [← Int.natCast_dvd_natCast]; push_cast; rfl
    rw [hc, padicValNat_dvd_iff_le hbl_pos.ne']
  by_cases hq5 : q = 5
  · subst hq5
    simp only [if_neg hq2, if_true, Nat.cast_ofNat]
    have h4 : 4 ∣ k := (five_dvd_baseL_iff k).mp (Int.natCast_dvd_natCast.mpr hqg)
    have h5 := five_adic_luc_odd hp hk e
    rw [h5, if_pos h4]
    have hc : ((5 : ℤ) ^ e ∣ (baseL k : ℤ) * (5 : ℤ) ^ padicValNat 5 p) ↔
        5 ^ e ∣ baseL k * 5 ^ padicValNat 5 p := by
      rw [← Int.natCast_dvd_natCast]; push_cast; rfl
    rw [hc, padicValNat_dvd_iff_le (by positivity), padicValNat.mul hbl_pos.ne' (by positivity),
      padicValNat.prime_pow]
  -- Odd prime q ≠ 2, 5
  simp only [if_neg hq2, if_neg hq5]
  have hqgZ : (q : ℤ) ∣ (baseL k : ℤ) := Int.natCast_dvd_natCast.mpr hqg
  have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hnotL0 : ¬ (q : ℤ) ∣ L 0 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
    (Int.natCast_dvd_natCast.mp (by simpa [L, luc] using h)))
  have hnotL1 : ¬ (q : ℤ) ∣ L 1 := by simpa [L, luc] using hqp.not_dvd_one
  have hdiff := diff_iff_odd L L_rec (L_hg k) (fun m hm => (L_hg k m).mpr hm)
    hq hq2 hp1 hnotL0 hnotL1 hqgZ (e := e)
  rw [dvd_all_win_iff, hdiff]
  -- Same q-adic valuation for baseL k and baseF k since q ≠ 5
  have hv_eq : padicValNat q (baseL k) = padicValNat q (baseF k) := by
    have hbk_pos : 0 < baseF k := baseF_pos k hk
    have hiff : ∀ t, t ≤ padicValNat q (baseL k) ↔ t ≤ padicValNat q (baseF k) := by
      intro t
      rw [← padicValNat_dvd_iff_le hbl_pos.ne', ← padicValNat_dvd_iff_le hbk_pos.ne']
      have h1 := (baseF_dvd_iff_baseL_dvd hq5 hq k t).symm
      simpa [← Int.natCast_dvd_natCast] using h1
    exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
  have hqgF : (q : ℤ) ∣ (baseF k : ℤ) := by
    simpa using (baseF_dvd_iff_baseL_dvd hq5 hq k 1).mpr (by simpa using hqgZ)
  have hpi_dvd : pisano q ∣ k := (pisano_dvd_iff hq k).mp hqgF
  obtain ⟨m, rfl⟩ := hpi_dvd
  have hpi_sp := pisano_spec hq
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; simp at hk
  have hbpi_pos : 0 < baseF (pisano q) := baseF_pos (pisano q) hpi_sp.1
  set s := padicValNat q (baseF (pisano q))
  set r := padicValNat q m
  set a := padicValNat q p
  have hs1 : 1 ≤ s :=
    (padicValNat_dvd_iff_le hbpi_pos.ne').mp (by simpa using Int.natCast_dvd_natCast.mp hpi_sp.2)
  have hf_eq : padicValNat q (baseL (pisano q * m)) = r + s := by
    rw [hv_eq, mul_comm]; exact padicValNat_baseF_mul_odd hq hq2 hpi_sp.1 hm1 hs1
  have hqs_bf : (q : ℤ) ^ s ∣ (baseF (pisano q) : ℤ) :=
    Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
  obtain ⟨A, hA⟩ := (M_pow_eq_one_add_iff (pisano q) ((q : ℤ) ^ s)).mp hqs_bf
  have hbc : (q : ℤ) ^ (r + s + a) ∣ win L p (pisano q * m) 0 - (m : ℤ) * win L p (pisano q) 0 := by
    rw [mul_comm]; exact block_congr_odd L L_rec hq hq2 hs1 hp1 A hA
  have hdiff_iff : ((q : ℤ) ^ e ∣ (baseL (pisano q * m) : ℤ) * (q : ℤ) ^ a) ↔ e ≤ r + s + a := by
    have hc : ((q : ℤ) ^ e ∣ (baseL (pisano q * m) : ℤ) * (q : ℤ) ^ a) ↔
        q ^ e ∣ baseL (pisano q * m) * q ^ a := by
      rw [← Int.natCast_dvd_natCast]; push_cast; rfl
    have hqa_ne : q ^ a ≠ 0 := pow_ne_zero _ hq.ne_zero
    rw [hc, padicValNat_dvd_iff_le (mul_ne_zero hbl_pos.ne' hqa_ne),
      padicValNat.mul hbl_pos.ne' hqa_ne, padicValNat.prime_pow, hf_eq]
  rw [hdiff_iff, hf_eq]
  by_cases hal : alpha q % 4 = 2
  · simp only [if_pos hal]
    have hpi_eq : pisano q = alpha q := pisano_eq_alpha_of_mod_four_eq_two hq hal
    set W : ℕ := ∑ i ∈ range (alpha q), luc i ^ p
    have hW_pos : 0 < W := by
      have h0 : 0 ∈ range (alpha q) := mem_range.mpr (alpha_spec hq).1
      have hle : luc 0 ^ p ≤ W :=
        Finset.single_le_sum (f := fun i => luc i ^ p) (fun i _ => Nat.zero_le _) h0
      have : 1 ≤ luc 0 ^ p := one_le_pow₀ (by decide)
      omega
    have hW_cast : win L p (pisano q) 0 = (W : ℤ) := by
      rw [hpi_eq, win_eq]; simp [W, L]
    set w := padicValNat q W
    have hs_eq : padicValNat q (baseF (alpha q)) = s := by rw [← hpi_eq]
    rw [hs_eq]
    have hwin_iff : e ≤ r + s + a → ((q : ℤ) ^ e ∣ win L p (pisano q * m) 0 ↔ e ≤ r + w) := by
      intro hle
      have hbc_e : (q : ℤ) ^ e ∣ win L p (pisano q * m) 0 - (m : ℤ) * (W : ℤ) := by
        rw [← hW_cast]; exact dvd_trans (pow_dvd_pow (q : ℤ) hle) hbc
      have hiff : (q : ℤ) ^ e ∣ win L p (pisano q * m) 0 ↔ (q : ℤ) ^ e ∣ (m : ℤ) * (W : ℤ) := by
        constructor
        · intro h
          rw [show (m : ℤ) * (W : ℤ) = win L p (pisano q * m) 0 - (win L p (pisano q * m) 0 - (m : ℤ) * (W : ℤ)) by ring]
          exact dvd_sub h hbc_e
        · intro h
          rw [show win L p (pisano q * m) 0 = (win L p (pisano q * m) 0 - (m : ℤ) * (W : ℤ)) + (m : ℤ) * (W : ℤ) by ring]
          exact dvd_add hbc_e h
      rw [hiff]
      have hc : ((q : ℤ) ^ e ∣ (m : ℤ) * (W : ℤ)) ↔ q ^ e ∣ m * W := by
        rw [← Int.natCast_dvd_natCast]; push_cast; rfl
      rw [hc, padicValNat_dvd_iff_le (by positivity),
        padicValNat.mul (by omega) hW_pos.ne']
    constructor
    · rintro ⟨hw, hle⟩; have := (hwin_iff hle).mp hw; omega
    · intro hbound; have hle : e ≤ r + s + a := by omega
      exact ⟨(hwin_iff hle).mpr (by omega), hle⟩
  · simp only [if_neg hal]
    have hpair := win_pisano_dvd_of_alpha_mod_four_ne_two L L_rec hq hq2 hp hal
    have hqr_m : (q : ℤ) ^ r ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr pow_padicValNat_dvd
    have hwin_full : (q : ℤ) ^ (r + s + a) ∣ win L p (pisano q * m) 0 := by
      have hmul : (q : ℤ) ^ (r + s + a) ∣ (m : ℤ) * win L p (pisano q) 0 := by
        rw [add_assoc, pow_add]; exact mul_dvd_mul hqr_m hpair
      rw [show win L p (pisano q * m) 0 =
          (win L p (pisano q * m) 0 - (m : ℤ) * win L p (pisano q) 0) + (m : ℤ) * win L p (pisano q) 0 by ring]
      exact dvd_add hbc hmul
    constructor
    · exact And.right
    · intro hle; exact ⟨dvd_trans (pow_dvd_pow (q : ℤ) hle) hwin_full, hle⟩

/-! ## Part 8: Machine-checked refutation of the conjectured `α`-rule at `p = 189, q = 911, k = 70` -/

/-- Fast pair recursion computing `(F n mod m, F (n+1) mod m)` in `ZMod m`. -/
def fibPairMod (m : ℕ) : ℕ → ZMod m × ZMod m
  | 0 => (0, 1)
  | n + 1 => let p := fibPairMod m n; (p.2, p.1 + p.2)

lemma fibPairMod_eq (m n : ℕ) : fibPairMod m n = ((F n : ZMod m), (F (n + 1) : ZMod m)) := by
  induction n with
  | zero => simp [fibPairMod, F]
  | succ n ih =>
    simp only [fibPairMod, ih, Prod.mk.injEq, true_and]
    rw [F_rec n]; push_cast; rfl

lemma fib_dvd_iff_pairMod (m n : ℕ) : (m : ℤ) ∣ F n ↔ (fibPairMod m n).1 = 0 := by
  rw [fibPairMod_eq, ← ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma baseF_dvd_iff_pairMod (m k : ℕ) :
    (m : ℤ) ∣ (baseF k : ℤ) ↔ (fibPairMod m k).1 = 0 ∧ (fibPairMod m k).2 = 1 := by
  rw [F_hg, fibPairMod_eq]
  simp only [Zs, Nat.zero_add, Nat.add_comm 1 k, F, Nat.fib_zero, Nat.fib_one,
    Nat.cast_zero, Nat.cast_one, sub_zero]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [sub_eq_zero]

private def pow189 (x : ZMod 911) : ZMod 911 :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  let x32 := x16 * x16
  let x64 := x32 * x32
  let x128 := x64 * x64
  x * x4 * x8 * x16 * x32 * x128

private lemma pow189_eq (x : ZMod 911) : pow189 x = x ^ 189 := by
  dsimp only [pow189]; ring

private def fibPowSum911 : ℕ → ZMod 911 × ZMod 911 × ZMod 911
  | 0 => (0, 1, 0)
  | n + 1 =>
    let (a, b, acc) := fibPowSum911 n
    (b, a + b, acc + pow189 a)

private lemma fibPowSum911_eq (n : ℕ) :
    fibPowSum911 n = ((F n : ZMod 911), (F (n + 1) : ZMod 911),
      ∑ i ∈ range n, (F i : ZMod 911) ^ 189) := by
  induction n with
  | zero => simp [fibPowSum911, F]
  | succ n ih =>
    simp only [fibPowSum911, ih, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · rw [F_rec n]; push_cast; rfl
    · rw [Finset.sum_range_succ, pow189_eq]

private lemma fibPairMod_911_ne : ∀ j ∈ Ico 1 70, (fibPairMod 911 j).1 ≠ 0 := by decide

private lemma fibPowSum911_70 : (fibPowSum911 70).2.2 = 0 := by decide

/-- **Machine-checked counterexample to the conjectured `α`-rule (`p = 189`, `q = 911`, `k = 70`):**
* `911` is prime;
* `α(911) = 70 ≡ 2 (mod 4)`, `70 ∣ 70`, and `189 mod (911 - 1) = 189 ≥ 35 = α(911) / 2`;
* `v_911(baseF 70) = 1`, so the conjectured `α`-rule predicts `911` is a loss prime
  (i.e. `911 ∤ 𝒢_F^189(70)`);
* **YET** `911` divides **every** window `∑ i ∈ Ico n (n + 70), Nat.fib i ^ 189`! -/
theorem counterexample_p189_q911 :
    Nat.Prime 911 ∧
    alpha 911 = 70 ∧
    padicValNat 911 (baseF 70) = 1 ∧
    189 % (911 - 1) ≥ 70 / 2 ∧
    (∀ n, 911 ∣ ∑ i ∈ Finset.Ico n (n + 70), Nat.fib i ^ 189) := by
  have h911 : Nat.Prime 911 := by norm_num
  have : Fact (Nat.Prime 911) := ⟨h911⟩
  have hα : alpha 911 = 70 := by
    have h70 : (911 : ℤ) ∣ F 70 := (fib_dvd_iff_pairMod 911 70).mpr (by decide)
    have hle : alpha 911 ≤ 70 := alpha_min h911 (by norm_num) h70
    have hsp := alpha_spec h911
    by_contra hlt
    have hmem : alpha 911 ∈ Ico 1 70 := mem_Ico.mpr ⟨hsp.1, by omega⟩
    exact fibPairMod_911_ne (alpha 911) hmem ((fib_dvd_iff_pairMod 911 (alpha 911)).mp hsp.2)
  have hbf1 : (911 : ℤ) ∣ (baseF 70 : ℤ) := (baseF_dvd_iff_pairMod 911 70).mpr (by decide)
  have hbf2 : ¬ ((911 * 911 : ℕ) : ℤ) ∣ (baseF 70 : ℤ) := by
    rw [baseF_dvd_iff_pairMod]; decide
  have hv1 : padicValNat 911 (baseF 70) = 1 := by
    have hpos := baseF_pos 70 (by norm_num)
    have hge1 : 1 ≤ padicValNat 911 (baseF 70) :=
      (padicValNat_dvd_iff_le hpos.ne').mp (by simpa using Int.natCast_dvd_natCast.mp hbf1)
    have hlt2 : ¬ 2 ≤ padicValNat 911 (baseF 70) := by
      intro h2
      have hd2 : 911 ^ 2 ∣ baseF 70 := (padicValNat_dvd_iff_le hpos.ne').mpr h2
      have : ((911 * 911 : ℕ) : ℤ) ∣ (baseF 70 : ℤ) := by
        rw [show 911 * 911 = 911 ^ 2 by norm_num]; exact Int.natCast_dvd_natCast.mpr hd2
      exact hbf2 this
    omega
  have hwin0 : (911 : ℤ) ∣ win F 189 70 0 := by
    change ((911 : ℕ) : ℤ) ∣ win F 189 70 0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, win_eq]
    have heq : ((∑ i ∈ range 70, F (0 + i) ^ 189 : ℤ) : ZMod 911) = (fibPowSum911 70).2.2 := by
      rw [fibPowSum911_eq]
      push_cast
      apply sum_congr rfl; intro i _; rw [Nat.zero_add]
    rw [heq]; exact fibPowSum911_70
  have hall : ∀ n, 911 ∣ ∑ i ∈ Finset.Ico n (n + 70), Nat.fib i ^ 189 := by
    have hZ : ∀ n, (911 : ℤ) ∣ win F 189 70 n := by
      rw [dvd_all_win_iff]
      refine ⟨hwin0, fun n => ?_⟩
      have hZn : (911 : ℤ) ∣ Zs F 70 n :=
        dvd_Z_of_dvd F F_rec 70 911 ((F_hg 70 911).mp hbf1).1 ((F_hg 70 911).mp hbf1).2 n
      exact dvd_trans hZn (sub_dvd_pow_sub_pow _ _ 189)
    intro n
    have h := hZ n
    have hc : ((∑ i ∈ Finset.Ico n (n + 70), Nat.fib i ^ 189 : ℕ) : ℤ) = win F 189 70 n := by
      simp [win, F]
    rw [← hc] at h
    exact Int.natCast_dvd_natCast.mp h
  exact ⟨h911, hα, hv1, by norm_num, hall⟩

end FibOddPowers

#print axioms FibOddPowers.fib_odd_gcd
#print axioms FibOddPowers.fib_odd_exact
#print axioms FibOddPowers.fib_odd_prime_pow
#print axioms FibOddPowers.luc_odd_prime_pow_of_dvd
#print axioms FibOddPowers.counterexample_p189_q911






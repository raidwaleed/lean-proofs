import Mathlib

/-!
Author: Raidh Shaaz Waleed (GitHub: raidwaleed). Written with AI assistance (Claude).
Not refereed. Accompanying note: `README.md` in this folder.
-/

/-! The definition below is copied verbatim from google-deepmind/formal-conjectures
(`FormalConjecturesForMathlib/Algebra/GCDMonoid/Finset.lean`), so that this file compiles against
Mathlib alone. Inside that repository, delete this block and import the module instead. -/
namespace Finset
/-- The least common multiple of ${n+1, \dotsc, n+k}$. -/
def lcmInterval {α : Type*} [CommSemiring α] [NormalizedGCDMonoid α]
    [Preorder α] [LocallyFiniteOrder α] (n k : α) : α := (Finset.Ioc n (n + k)).lcm id
end Finset

/-!
# Erdős 677, unequal lengths: no coincidence when the later block is longer

`Finset.lcmInterval n k` is `lcm (n+1, …, n+k)`.  We prove

  `lcmInterval n k ≠ lcmInterval m l`  whenever `1 ≤ k < l ≤ 6` and `m ≥ n + k`.

Proof: with `P n k = (n+1)⋯(n+k)`, `F n k = lcmInterval n k`, one has
(i) `F n k ∣ P n k`;  (ii) `P n l ∣ F n l * G l`, `G l = ∏_{j<l} j!`
(pairwise `gcd (a, a+d) ∣ d`);  (iii) `P` is monotone in `n`.
A coincidence gives `P m l ≤ F n k * G l ≤ P m k * G l`, hence `m + l ≤ G l`;
for the finitely many `m ≤ G l - l` a kernel-evaluated check finishes.
Also: the four known coincidences and the `420` copies, by `decide`.
-/

namespace Erdos677Unequal

/-- `F n k = lcm (n+1, …, n+k)`, built from the bottom. -/
def F : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => Nat.lcm (n + 1) (F (n + 1) k)

/-- `P n k = (n+1) ⋯ (n+k)`. -/
def P : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, k + 1 => (n + 1) * P (n + 1) k

/-- `G j = ∏_{i<j} i!` (`G (j+1) = G j * j!`). -/
def G : ℕ → ℕ
  | 0 => 1
  | j + 1 => G j * j.factorial

/-- product of `gcd a (b+1+i)`, `i < j`. -/
def D (a : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | b, j + 1 => Nat.gcd a (b + 1) * D a (b + 1) j

theorem lcmInterval_eq (n k : ℕ) : (Finset.Ioc n (n + k)).lcm id = F n k := by
  induction k generalizing n with
  | zero => simp [F]
  | succ k ih =>
    have h : Finset.Ioc n (n + (k + 1)) = insert (n + 1) (Finset.Ioc (n + 1) (n + 1 + k)) := by
      ext t; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [h, Finset.lcm_insert, ih]
    rfl

theorem P_pos (n k : ℕ) : 0 < P n k := by
  induction k generalizing n with
  | zero => simp [P]
  | succ k ih => simp only [P]; exact Nat.mul_pos (Nat.succ_pos n) (ih _)

theorem F_dvd_P (n k : ℕ) : F n k ∣ P n k := by
  induction k generalizing n with
  | zero => simp [F, P]
  | succ k ih =>
    simp only [F, P]
    exact (Nat.lcm_dvd_mul _ _).trans (mul_dvd_mul_left _ (ih _))

theorem F_pos (n k : ℕ) : 0 < F n k := by
  induction k generalizing n with
  | zero => simp [F]
  | succ k ih => simp only [F]; exact Nat.lcm_pos (Nat.succ_pos n) (ih _)

theorem P_mono (k : ℕ) {n n' : ℕ} (h : n ≤ n') : P n k ≤ P n' k := by
  induction k generalizing n n' with
  | zero => simp [P]
  | succ k ih =>
    simp only [P]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

theorem P_succ (n k : ℕ) : P n (k + 1) = P n k * (n + k + 1) := by
  induction k generalizing n with
  | zero => simp [P]
  | succ k ih =>
    rw [P, ih (n + 1), P]
    ring

theorem P_le_succ (n k : ℕ) : P n k ≤ P n (k + 1) := by
  rw [P_succ]; exact Nat.le_mul_of_pos_right _ (by omega)

theorem P_mono_idx (n : ℕ) {k j : ℕ} (h : k ≤ j) : P n k ≤ P n j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (P_le_succ _ _)

/-- `gcd a (lcm-block) ∣ D`. -/
theorem gcd_F_dvd (a : ℕ) (j : ℕ) : ∀ b, Nat.gcd a (F b j) ∣ D a b j := by
  induction j with
  | zero => intro b; simp [F, D]
  | succ j ih =>
    intro b
    simp only [F, D]
    exact (Nat.gcd_dvd_gcd_of_dvd_right a (Nat.lcm_dvd_mul _ _)).trans
      ((_root_.gcd_mul_dvd_mul_gcd a _ _).trans (mul_dvd_mul_left _ (ih _)))

theorem D_dvd (a j : ℕ) : ∀ t, t.factorial * D a (a + t) j ∣ (t + j).factorial := by
  induction j with
  | zero => intro t; simp [D]
  | succ j ih =>
    intro t
    have hg : Nat.gcd a (a + t + 1) ∣ t + 1 := by
      have h1 : Nat.gcd a (a + t + 1) ∣ a := Nat.gcd_dvd_left _ _
      have h2 : Nat.gcd a (a + t + 1) ∣ a + (t + 1) := by
        rw [← Nat.add_assoc]; exact Nat.gcd_dvd_right _ _
      exact (Nat.dvd_add_right h1).mp h2
    have h3 := ih (t + 1)
    have e1 : D a (a + t) (j + 1) = Nat.gcd a (a + t + 1) * D a (a + (t + 1)) j := by
      simp only [D]; rw [← Nat.add_assoc]
    rw [e1]
    have e2 : t + (j + 1) = t + 1 + j := by omega
    rw [e2]
    calc t.factorial * (Nat.gcd a (a + t + 1) * D a (a + (t + 1)) j)
        ∣ t.factorial * ((t + 1) * D a (a + (t + 1)) j) :=
          mul_dvd_mul_left _ (mul_dvd_mul_right hg _)
      _ = (t + 1).factorial * D a (a + (t + 1)) j := by
          rw [Nat.factorial_succ]; ring
      _ ∣ (t + 1 + j).factorial := h3

theorem gcd_block_dvd (a j : ℕ) : Nat.gcd a (F a j) ∣ j.factorial := by
  have h := D_dvd a j 0
  simp only [Nat.factorial_zero, one_mul, Nat.add_zero, Nat.zero_add] at h
  exact (gcd_F_dvd a j a).trans h

/-- main divisibility: `P n j ∣ F n j * G j`. -/
theorem P_dvd (j : ℕ) : ∀ n, P n j ∣ F n j * G j := by
  induction j with
  | zero => intro n; simp [P, F, G]
  | succ j ih =>
    intro n
    -- a = n+1, L = F (n+1) j
    have key : (n + 1) * F (n + 1) j ∣ F n (j + 1) * j.factorial := by
      have e : Nat.lcm (n + 1) (F (n + 1) j) * Nat.gcd (n + 1) (F (n + 1) j)
          = (n + 1) * F (n + 1) j := Nat.lcm_mul_gcd _ _
      rw [← e]
      exact mul_dvd_mul_left _ (gcd_block_dvd (n + 1) j)
    calc P n (j + 1) = (n + 1) * P (n + 1) j := rfl
      _ ∣ (n + 1) * (F (n + 1) j * G j) := mul_dvd_mul_left _ (ih (n + 1))
      _ = ((n + 1) * F (n + 1) j) * G j := by ring
      _ ∣ (F n (j + 1) * j.factorial) * G j := mul_dvd_mul_right key _
      _ = F n (j + 1) * G (j + 1) := by simp only [G]; ring

/-- key consequences of a coincidence. -/
theorem key {k l m n : ℕ} (hkl : k < l) (h : n + k ≤ m) (heq : F n k = F m l) :
    F m l ≤ P (m - k) k ∧ m + l ≤ G l := by
  have hFP : F n k ≤ P n k := Nat.le_of_dvd (P_pos _ _) (F_dvd_P n k)
  have hPn : P n k ≤ P (m - k) k := P_mono k (by omega)
  have h1 : F m l ≤ P (m - k) k := by rw [← heq]; exact hFP.trans hPn
  refine ⟨h1, ?_⟩
  have hdiv := P_dvd l m
  have hGpos : 0 < G l := by
    have : ∀ j, 0 < G j := by
      intro j; induction j with
      | zero => simp [G]
      | succ j ih => simp only [G]; exact Nat.mul_pos ih (Nat.factorial_pos _)
    exact this l
  have hle : P m l ≤ F m l * G l := Nat.le_of_dvd (Nat.mul_pos (F_pos _ _) hGpos) hdiv
  have h2 : P m l ≤ P m k * G l :=
    hle.trans (Nat.mul_le_mul_right _ (h1.trans (P_mono k (by omega))))
  -- P m l ≥ P m k * (m + l)
  obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  have h3 : P m (j + 1) ≥ P m k * (m + (j + 1)) := by
    rw [P_succ]
    have : P m k ≤ P m j := P_mono_idx m (by omega)
    calc P m k * (m + (j + 1)) = P m k * (m + j + 1) := by ring
      _ ≤ P m j * (m + j + 1) := Nat.mul_le_mul_right _ this
  have h4 : P m k * (m + (j + 1)) ≤ P m k * G (j + 1) := h3.trans h2
  exact Nat.le_of_mul_le_mul_left h4 (P_pos _ _)

/-- the finite check -/
def chk (k l B : ℕ) : Bool :=
  (List.range (B + 1)).all fun m =>
    decide (m < k) || decide (P (m - k) k < F m l) ||
      (List.range (m - k + 1)).all fun n => F n k != F m l

theorem chk_sound {k l B : ℕ} (hk : chk k l B = true) (hkl : k < l) (hB : G l - l ≤ B)
    {m n : ℕ} (h : n + k ≤ m) (heq : F n k = F m l) : False := by
  obtain ⟨h1, h2⟩ := key hkl h heq
  have hm : m ≤ B := by omega
  unfold chk at hk
  rw [List.all_eq_true] at hk
  have := hk m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    bne_iff_ne, ne_eq] at this
  rcases this with (h3 | h3) | h3
  · omega
  · omega
  · exact h3 n (by omega) heq

theorem lcmInterval_eq' (n k : ℕ) : Finset.lcmInterval n k = F n k := lcmInterval_eq n k

theorem noco {k l : ℕ} (hkl : k < l) (B : ℕ) (hB : G l - l ≤ B) (hk : chk k l B = true)
    (m n : ℕ) (h : m ≥ n + k) : Finset.lcmInterval n k ≠ Finset.lcmInterval m l := by
  rw [lcmInterval_eq', lcmInterval_eq']
  intro heq
  exact chk_sound hk hkl hB h heq

/-! ## (A) -/

theorem erdos_677_two_three (m n : ℕ) (h : m ≥ n + 2) :
    Finset.lcmInterval n 2 ≠ Finset.lcmInterval m 3 :=
  noco (by omega) 10 (by decide) (by decide +kernel) m n h

/-! ## (B), (C): all `1 ≤ k < l ≤ 6` -/

theorem chk_all : (chk 1 2 (G 2 - 2) && chk 1 3 (G 3 - 3) && chk 2 3 (G 3 - 3)
    && chk 1 4 (G 4 - 4) && chk 2 4 (G 4 - 4) && chk 3 4 (G 4 - 4)
    && chk 1 5 (G 5 - 5) && chk 2 5 (G 5 - 5) && chk 3 5 (G 5 - 5) && chk 4 5 (G 5 - 5)
    && chk 1 6 (G 6 - 6) && chk 2 6 (G 6 - 6) && chk 3 6 (G 6 - 6) && chk 4 6 (G 6 - 6)
    && chk 5 6 (G 6 - 6)) = true := by decide +kernel

theorem erdos_677_shorter_first (k l m n : ℕ) (hk : 1 ≤ k) (hkl : k < l) (hl : l ≤ 6)
    (h : m ≥ n + k) : Finset.lcmInterval n k ≠ Finset.lcmInterval m l := by
  have H := chk_all
  simp only [Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c12, c13⟩, c23⟩, c14⟩, c24⟩, c34⟩, c15⟩, c25⟩, c35⟩, c45⟩, c16⟩, c26⟩, c36⟩, c46⟩, c56⟩ := H
  interval_cases l <;> interval_cases k <;> first
    | omega
    | exact noco (by omega) _ le_rfl c12 m n h
    | exact noco (by omega) _ le_rfl c13 m n h
    | exact noco (by omega) _ le_rfl c23 m n h
    | exact noco (by omega) _ le_rfl c14 m n h
    | exact noco (by omega) _ le_rfl c24 m n h
    | exact noco (by omega) _ le_rfl c34 m n h
    | exact noco (by omega) _ le_rfl c15 m n h
    | exact noco (by omega) _ le_rfl c25 m n h
    | exact noco (by omega) _ le_rfl c35 m n h
    | exact noco (by omega) _ le_rfl c45 m n h
    | exact noco (by omega) _ le_rfl c16 m n h
    | exact noco (by omega) _ le_rfl c26 m n h
    | exact noco (by omega) _ le_rfl c36 m n h
    | exact noco (by omega) _ le_rfl c46 m n h
    | exact noco (by omega) _ le_rfl c56 m n h

/-! ## Calibration: the finite check can fail (known coincidences, earlier block longer) -/

theorem chk_control_32 : chk 3 2 50 = false := by decide +kernel
theorem chk_control_42 : chk 4 2 50 = false := by decide +kernel
theorem chk_control_equal : chk 2 3 0 = true := by decide +kernel

/-! ## (D) the known coincidences (earlier block longer), and the `420` copies -/

theorem coincidence_4_3_13_2 : Finset.lcmInterval 4 3 = Finset.lcmInterval 13 2 := by
  rw [lcmInterval_eq', lcmInterval_eq']; decide +kernel

theorem coincidence_153_3_1363_2 : Finset.lcmInterval 153 3 = Finset.lcmInterval 1363 2 := by
  rw [lcmInterval_eq', lcmInterval_eq']; decide +kernel

theorem coincidence_3_4_19_2 : Finset.lcmInterval 3 4 = Finset.lcmInterval 19 2 := by
  rw [lcmInterval_eq', lcmInterval_eq']; decide +kernel

theorem coincidence_8_4_43_2 : Finset.lcmInterval 8 4 = Finset.lcmInterval 43 2 := by
  rw [lcmInterval_eq', lcmInterval_eq']; decide +kernel

theorem values_of_coincidences :
    Finset.lcmInterval 4 3 = 210 ∧ Finset.lcmInterval 153 3 = 1861860 ∧
    Finset.lcmInterval 3 4 = 420 ∧ Finset.lcmInterval 8 4 = 1980 := by
  simp only [lcmInterval_eq']; decide +kernel

/-- the `420` copies: `lcm(1..7) = lcm(2..7) = lcm(3..7) = lcm(4..7) = lcm(20,21) = 420`. -/
theorem copies_420 :
    Finset.lcmInterval 0 7 = Finset.lcmInterval 19 2 ∧ Finset.lcmInterval 1 6 = Finset.lcmInterval 19 2 ∧
    Finset.lcmInterval 2 5 = Finset.lcmInterval 19 2 ∧ Finset.lcmInterval 3 4 = Finset.lcmInterval 19 2 ∧
    Finset.lcmInterval 19 2 = 420 := by
  simp only [lcmInterval_eq']; decide +kernel

end Erdos677Unequal

#print axioms Erdos677Unequal.erdos_677_two_three
#print axioms Erdos677Unequal.erdos_677_shorter_first
#print axioms Erdos677Unequal.chk_control_32
#print axioms Erdos677Unequal.chk_control_42
#print axioms Erdos677Unequal.chk_control_equal
#print axioms Erdos677Unequal.coincidence_4_3_13_2
#print axioms Erdos677Unequal.coincidence_153_3_1363_2
#print axioms Erdos677Unequal.coincidence_3_4_19_2
#print axioms Erdos677Unequal.coincidence_8_4_43_2
#print axioms Erdos677Unequal.values_of_coincidences
#print axioms Erdos677Unequal.copies_420

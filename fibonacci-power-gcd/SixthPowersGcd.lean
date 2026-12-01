import Mathlib

/-!
# The gcd of all sums of `k` consecutive sixth powers of Fibonacci (and Lucas) numbers

Main results (paper proof: `PROOF6.md`):

* `FibSixth.fib_sixth_gcd (k d : ℕ)`:
  `(∀ n, d ∣ ∑ i ∈ Ico n (n + k), fib i ^ 6) ↔
     d ∣ (if Even k then fib k / 2 ^ [6 ∣ k] else gcd 2 (fib k))`.
* `FibSixth.luc_sixth_gcd`: the same for Lucas numbers with `5 * fib k` in place of `fib k`
  for even `k`.
* `FibSixth.fib_sq_gcd`, `FibSixth.luc_sq_gcd`: the gcd for squares (windows from `n ≥ 0`):
  `𝒢²_F(k) = F_k`, `𝒢²_L(k) = 5F_k` for even `k`, and `gcd(2, F_k)` for odd `k`. Mbirika–Spilker
  (Fib. Quart. 60 (2022)) treat squares; this closed form was fitted from our own table and is not
  checked line by line against their printed corollaries.
* `FibSixth.fib_sixth_eq_sq`, `FibSixth.luc_sixth_eq_sq`: the sixth-power theorems restated with the
  squares closed form on the right; together with `fib_sq_gcd`, `luc_sq_gcd` this is
  `𝒢⁶ = 𝒢² / 2^[6 ∣ k]`.

Here `[P]` is `if P then 1 else 0`. The statements hold for every `k`. No `sorry`, no
`native_decide`, no extra axioms (see `#print axioms` at the end); finite facts modulo 2, 3, 4, 5,
16 and 25 are checked by `decide`. Checked with Lean 4.33.1 and Mathlib at commit
`0df444a360eaa60ab8c11dca51a86af692955474`. Certificates: `checks/certs6.py`.

Author: Raidh Shaaz Waleed (GitHub: raidwaleed). Written with AI assistance (Claude).
-/

open Finset

namespace FibSixth

/-! ## Definitions -/

def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => luc n + luc (n + 1)

def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)
def L (n : ℕ) : ℤ := (luc n : ℤ)

lemma F_rec (n : ℕ) : F (n + 2) = F n + F (n + 1) := by simp [F, Nat.fib_add_two]
lemma L_rec (n : ℕ) : L (n + 2) = L n + L (n + 1) := by simp [L, luc]

lemma F0 : F 0 = 0 := by simp [F]
lemma F1 : F 1 = 1 := by simp [F]
lemma F2 : F 2 = 1 := by simp [F]
lemma F3 : F 3 = 2 := by norm_num [F]
lemma F4 : F 4 = 3 := by norm_num [F]
lemma F5 : F 5 = 5 := by norm_num [F]
lemma F6 : F 6 = 8 := by norm_num [F, Nat.fib_add_two]
lemma F7 : F 7 = 13 := by norm_num [F, Nat.fib_add_two]
lemma L0 : L 0 = 2 := rfl
lemma L1 : L 1 = 1 := rfl
lemma L2 : L 2 = 3 := rfl
lemma L3 : L 3 = 4 := rfl
lemma L4 : L 4 = 7 := rfl
lemma L5 : L 5 = 11 := rfl
lemma L6 : L 6 = 18 := rfl
lemma L7 : L 7 = 29 := rfl

/-- `Ψ(x,y)`, with `Ψ(y, x+y) − Ψ(x, y) = 4x⁶`. -/
def Psi {R : Type*} [CommRing R] (x y : R) : R :=
  -4 * x ^ 6 + 2 * x ^ 5 * y + 5 * x ^ 4 * y ^ 2 - 5 * x ^ 2 * y ^ 4 + 2 * x * y ^ 5

/-- For even `k`: `G(n+k)⁶ − G(n)⁶ = F_k · E(F_{k−1}, F_k, G_n, G_{n+1})`. -/
def E {R : Type*} [CommRing R] (a b Y Yp : R) : R := -Y^6*a^5 + Y^6*a^4*b - Y^6*a^3 + Y^6*a^2*b - Y^6*a + Y^6*b + 6*Y^5*Yp*a^5 + 15*Y^4*Yp^2*a^4*b + 20*Y^3*Yp^3*a^3*b^2 + 15*Y^2*Yp^4*a^2*b^3 + 6*Y*Yp^5*a*b^4 + Yp^6*b^5

/-- For even `k`: `4 · Σ_{i<k} F_i⁶ = F_k · HF(F_{k−1}, F_k)`. -/
def HF {R : Type*} [CommRing R] (a b : R) : R := 2 * a ^ 5 + 5 * a ^ 4 * b - 5 * a ^ 2 * b ^ 3 + 2 * a * b ^ 4

/-- For even `k`: `4 · Σ_{i<k} L_i⁶ = F_k · HL(F_{k−1}, F_k)`. -/
def HL {R : Type*} [CommRing R] (a b : R) : R := 154*a^5 + 417*a^4*b + 80*a^3*b^2 + 128*a^3 - 545*a^2*b^3 - 128*a^2*b + 26*a*b^4 + 128*a + 128*b^5 - 128*b

/-- `D(a, b, y, y') = (a y + b y')⁶ − y⁶`. -/
def D6 {R : Type*} [CommRing R] (a b y yp : R) : R := (a * y + b * yp) ^ 6 - y ^ 6

def win (G : ℕ → ℤ) (k n : ℕ) : ℤ := ∑ i ∈ Ico n (n + k), G i ^ 6

lemma dvd_congr_sub {m a b : ℤ} (h : m ∣ a - b) : m ∣ a ↔ m ∣ b :=
  ⟨fun h' => by simpa using dvd_sub h' h, fun h' => by simpa using dvd_add h h'⟩

lemma win_eq (G : ℕ → ℤ) (k n : ℕ) : win G k n = ∑ i ∈ range k, G (n + i) ^ 6 := by
  unfold win; rw [sum_Ico_eq_sum_range]; simp

lemma win_succ (G : ℕ → ℤ) (k n : ℕ) :
    win G k (n + 1) - win G k n = G (n + k) ^ 6 - G n ^ 6 := by
  rw [win_eq, win_eq, ← sum_sub_distrib]
  have h := sum_range_sub (fun i => G (n + i) ^ 6) k
  simp only [add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [show n + 1 + i = n + (i + 1) by ring]

lemma dvd_all_win_iff (G : ℕ → ℤ) (k : ℕ) (m : ℤ) :
    (∀ n, m ∣ win G k n) ↔ m ∣ win G k 0 ∧ ∀ n, m ∣ G (n + k) ^ 6 - G n ^ 6 := by
  constructor
  · intro h
    exact ⟨h 0, fun n => by rw [← win_succ]; exact dvd_sub (h _) (h _)⟩
  · rintro ⟨h0, hD⟩ n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have e : win G k (n + 1) = win G k n + (G (n + k) ^ 6 - G n ^ 6) := by
        have := win_succ G k n; linarith
      rw [e]; exact dvd_add ih (hD n)

/-! ## Cassini, the shift, and the first-window identities -/

lemma cassini (j : ℕ) : F j ^ 2 + F j * F (j + 1) - F (j + 1) ^ 2 = (-1) ^ (j + 1) := by
  induction j with
  | zero => simp [F]
  | succ j ih =>
    rw [show j + 1 + 1 = j + 2 by ring, F_rec j, pow_succ]
    linear_combination (-1 : ℤ) * ih

lemma cas_even (j : ℕ) (hk : Even (j + 1)) : F j ^ 2 + F j * F (j + 1) - F (j + 1) ^ 2 = 1 := by
  rw [cassini, hk.neg_one_pow]

lemma cas_odd (j : ℕ) (hk : ¬ Even (j + 1)) : F j ^ 2 + F j * F (j + 1) - F (j + 1) ^ 2 = -1 := by
  rw [cassini, (Nat.not_even_iff_odd.mp hk).neg_one_pow]

section Rec

variable (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
include hG

lemma shift (j : ℕ) : ∀ n, G (n + (j + 1)) = F j * G n + F (j + 1) * G (n + 1) := by
  induction j with
  | zero => intro n; simp [F]
  | succ j ih =>
    intro n
    rw [show n + (j + 1 + 1) = (n + 1) + (j + 1) by ring, ih (n + 1), hG n,
      show j + 1 + 1 = j + 2 by ring, F_rec j]
    ring

lemma sum6 (k : ℕ) : 4 * ∑ i ∈ range k, G i ^ 6 = Psi (G k) (G (k + 1)) - Psi (G 0) (G 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, show k + 1 + 1 = k + 2 by ring, hG k]
    unfold Psi; ring

lemma win_zero (k : ℕ) : 4 * win G k 0 = Psi (G k) (G (k + 1)) - Psi (G 0) (G 1) := by
  rw [win_eq]; simpa using sum6 G hG k

lemma D_shift (j n : ℕ) :
    G (n + (j + 1)) ^ 6 - G n ^ 6 = D6 (F j) (F (j + 1)) (G n) (G (n + 1)) := by
  rw [shift G hG j n]; rfl

lemma D_even (j n : ℕ) (hk : Even (j + 1)) :
    G (n + (j + 1)) ^ 6 - G n ^ 6 = F (j + 1) * E (F j) (F (j + 1)) (G n) (G (n + 1)) := by
  have hcas := cas_even j hk
  rw [shift G hG j n]
  unfold E
  linear_combination (G n ^ 6 * F j ^ 4 + G n ^ 6 * F j ^ 2 + G n ^ 6) * hcas

end Rec

lemma L_succ (j : ℕ) : L (j + 1) = 2 * F j + F (j + 1) := by
  have h := shift L L_rec j 0
  rw [zero_add, L0, L1] at h
  rw [h]; ring

lemma L_succ2 (j : ℕ) : L (j + 2) = F j + 3 * F (j + 1) := by
  have h := shift L L_rec j 1
  rw [show 1 + (j + 1) = j + 2 by ring, L1, L2] at h
  rw [h]; ring

lemma F_W (j : ℕ) : 4 * win F (j + 1) 0 = F (j + 1) * HF (F j) (F (j + 1)) := by
  rw [win_zero F F_rec, show j + 1 + 1 = j + 2 by ring, F_rec j, F0, F1]
  unfold Psi HF; ring

lemma L_W (j : ℕ) (hk : Even (j + 1)) : 4 * win L (j + 1) 0 = F (j + 1) * HL (F j) (F (j + 1)) := by
  have hcas := cas_even j hk
  rw [win_zero L L_rec, show j + 1 + 1 = j + 2 by ring, L_succ, L_succ2, L0, L1]
  unfold Psi HL
  linear_combination (-128 * F j ^ 4 - 128 * F j ^ 2 - 128) * hcas

lemma L_W_any (j : ℕ) : 4 * win L (j + 1) 0 =
    Psi (2 * F j + F (j + 1)) (F j + 3 * F (j + 1)) - Psi (2 : ℤ) 1 := by
  rw [win_zero L L_rec, show j + 1 + 1 = j + 2 by ring, L_succ, L_succ2, L0, L1]

lemma F_W_any (j : ℕ) : 4 * win F (j + 1) 0 = Psi (F (j + 1)) (F j + F (j + 1)) - Psi (0 : ℤ) 1 := by
  rw [win_zero F F_rec, show j + 1 + 1 = j + 2 by ring, F_rec j, F0, F1]

/-! ## The coefficient argument -/

lemma coprime_of_coprime_pow {q c d : ℤ} (h : IsCoprime q c) (hd : d ∣ c ^ 10) : IsCoprime q d :=
  IsCoprime.of_isCoprime_of_dvd_right (h.pow_right (n := 10)) hd

lemma F_coef (j : ℕ) (q : ℤ) (hq : IsCoprime q 30)
    (hD : ∀ n, q ∣ F (n + (j + 1)) ^ 6 - F n ^ 6) : q ∣ F (j + 1) ∧ q ∣ F j ^ 6 - 1 := by
  have d : ∀ n, q ∣ (F j * F n + F (j + 1) * F (n + 1)) ^ 6 - F n ^ 6 := fun n => by
    rw [← shift F F_rec j n]; exact hD n
  obtain ⟨c0, h0⟩ := d 0
  obtain ⟨c1, h1⟩ := d 1
  obtain ⟨c2, h2⟩ := d 2
  obtain ⟨c3, h3⟩ := d 3
  obtain ⟨c4, h4⟩ := d 4
  obtain ⟨c5, h5⟩ := d 5
  obtain ⟨c6, h6⟩ := d 6
  simp only [Nat.reduceAdd, F0, F1, F2, F3, F4, F5, F6, F7] at h0 h1 h2 h3 h4 h5 h6
  set a := F j
  set b := F (j + 1)
  have k1 : (1) * (a ^ 6 - 1) = q * ((13) * c0 + (104) * c1 + (-260) * c2 + (-260) * c3 + (104) * c4 + (13) * c5 + (-1) * c6) := by
    linear_combination (13) * h0 + (104) * h1 + (-260) * h2 + (-260) * h3 + (104) * h4 + (13) * h5 + (-1) * h6
  have k2 : (720) * (a ^ 5 * b) = q * ((-6251) * c0 + (-37528) * c1 + (109420) * c2 + (104220) * c3 + (-42520) * c4 + (-5276) * c5 + (407) * c6) := by
    linear_combination (-6251) * h0 + (-37528) * h1 + (109420) * h2 + (104220) * h3 + (-42520) * h4 + (-5276) * h5 + (407) * h6
  have hc1 : IsCoprime q ((1)) := coprime_of_coprime_pow hq ⟨30 ^ 10 / ((1)), by norm_num⟩
  have hc2 : IsCoprime q ((720)) := coprime_of_coprime_pow hq ⟨30 ^ 10 / ((720)), by norm_num⟩
  have g1 : q ∣ a ^ 6 - 1 := hc1.dvd_of_dvd_mul_left ⟨_, k1⟩
  have g2 : q ∣ a ^ 5 * b := hc2.dvd_of_dvd_mul_left ⟨_, k2⟩
  refine ⟨?_, g1⟩
  have : b = a * (a ^ 5 * b) - b * (a ^ 6 - 1) := by ring
  rw [this]; exact dvd_sub (dvd_mul_of_dvd_right g2 _) (dvd_mul_of_dvd_right g1 _)

lemma L_coef (j : ℕ) (q : ℤ) (hq : IsCoprime q 30)
    (hD : ∀ n, q ∣ L (n + (j + 1)) ^ 6 - L n ^ 6) : q ∣ F (j + 1) ∧ q ∣ F j ^ 6 - 1 := by
  have d : ∀ n, q ∣ (F j * L n + F (j + 1) * L (n + 1)) ^ 6 - L n ^ 6 := fun n => by
    rw [← shift L L_rec j n]; exact hD n
  obtain ⟨c0, h0⟩ := d 0
  obtain ⟨c1, h1⟩ := d 1
  obtain ⟨c2, h2⟩ := d 2
  obtain ⟨c3, h3⟩ := d 3
  obtain ⟨c4, h4⟩ := d 4
  obtain ⟨c5, h5⟩ := d 5
  obtain ⟨c6, h6⟩ := d 6
  simp only [Nat.reduceAdd, L0, L1, L2, L3, L4, L5, L6, L7] at h0 h1 h2 h3 h4 h5 h6
  set a := F j
  set b := F (j + 1)
  have k1 : (-156250) * (a ^ 6 - 1) = q * ((-20097) * c0 + (-53592) * c1 + (200970) * c2 + (172260) * c3 + (-73080) * c4 + (-8932) * c5 + (693) * c6) := by
    linear_combination (-20097) * h0 + (-53592) * h1 + (200970) * h2 + (172260) * h3 + (-73080) * h4 + (-8932) * h5 + (693) * h6
  have k2 : (-11250000) * (a ^ 5 * b) = q * ((849603) * c0 + (3337448) * c1 + (-11510580) * c2 + (-10235340) * c3 + (4285320) * c4 + (526468) * c5 + (-40767) * c6) := by
    linear_combination (849603) * h0 + (3337448) * h1 + (-11510580) * h2 + (-10235340) * h3 + (4285320) * h4 + (526468) * h5 + (-40767) * h6
  have hc1 : IsCoprime q ((-156250)) := coprime_of_coprime_pow hq ⟨30 ^ 10 / ((-156250)), by norm_num⟩
  have hc2 : IsCoprime q ((-11250000)) := coprime_of_coprime_pow hq ⟨30 ^ 10 / ((-11250000)), by norm_num⟩
  have g1 : q ∣ a ^ 6 - 1 := hc1.dvd_of_dvd_mul_left ⟨_, k1⟩
  have g2 : q ∣ a ^ 5 * b := hc2.dvd_of_dvd_mul_left ⟨_, k2⟩
  refine ⟨?_, g1⟩
  have : b = a * (a ^ 5 * b) - b * (a ^ 6 - 1) := by ring
  rw [this]; exact dvd_sub (dvd_mul_of_dvd_right g2 _) (dvd_mul_of_dvd_right g1 _)

/-! ## Finite checks over `ZMod` (all by `decide`) -/

lemma z3F : ∀ a b : ZMod 3, a ^ 2 + a * b - b ^ 2 = 1 → b = 0 → HF a b ≠ 0 := by
  unfold HF; decide
lemma z3L : ∀ a b : ZMod 3, a ^ 2 + a * b - b ^ 2 = 1 → b = 0 → HL a b ≠ 0 := by
  unfold HL; decide
lemma z5F : ∀ a b : ZMod 5, a ^ 2 + a * b - b ^ 2 = 1 → b = 0 → E a b 1 1 ≠ 0 := by
  unfold E; decide
lemma z3Lb : ∀ a b : ZMod 3, a ^ 2 + a * b - b ^ 2 = 1 → D6 a b 2 1 = 0 → D6 a b 1 3 = 0 →
    D6 a b 3 4 = 0 → b = 0 := by
  unfold D6; decide
lemma z3Lodd : ∀ a b : ZMod 3, a ^ 2 + a * b - b ^ 2 = -1 → D6 a b 2 1 = 0 → D6 a b 1 3 = 0 →
    D6 a b 3 4 = 0 → False := by
  unfold D6; decide
lemma z5Lodd : ∀ a b : ZMod 5, a ^ 2 + a * b - b ^ 2 = -1 → D6 a b 2 1 = 0 → D6 a b 1 3 = 0 →
    D6 a b 3 4 = 0 → False := by
  unfold D6; decide
lemma z25L : ∀ a b : ZMod 25, a ^ 2 + a * b - b ^ 2 = 1 → E a b 2 1 ≠ 0 ∨ E a b 1 3 ≠ 0 := by
  unfold E; decide
lemma z5LE : ∀ a b y : ZMod 5, a ^ 2 + a * b - b ^ 2 = 1 → E a b y (3 * y) = 0 := by
  unfold E; decide
lemma z5LH : ∀ a b : ZMod 5, a ^ 2 + a * b - b ^ 2 = 1 → HL a b = 0 := by
  unfold HL; decide
lemma z4F : ∀ a b : ZMod 4, b = 0 → a ^ 2 + a * b - b ^ 2 = 1 → HF a b = 2 := by
  unfold HF; decide
lemma z4L : ∀ a b : ZMod 4, b = 0 → a ^ 2 + a * b - b ^ 2 = 1 → HL a b = 2 := by
  unfold HL; decide
lemma z2odd : ∀ a b : ZMod 2, b = 0 → a ^ 2 + a * b - b ^ 2 = -1 → a = 1 := by decide
lemma z16F : ∀ a : ZMod 16, (a = 1 ∨ a = 5 ∨ a = 9 ∨ a = 13) → Psi 2 (a + 2) - Psi 0 1 = 8 := by
  unfold Psi; decide
lemma z16L : ∀ a : ZMod 16, (a = 1 ∨ a = 5 ∨ a = 9 ∨ a = 13) →
    Psi (2 * a + 2) (a + 3 * 2) - Psi 2 1 = 8 := by
  unfold Psi; decide

/-- Casting a divisibility to `ZMod`. -/
lemma dvd_iff_zmod (m : ℕ) [NeZero m] (x : ℤ) : (m : ℤ) ∣ x ↔ (x : ZMod m) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x m).symm

lemma cast_E (m : ℕ) (a b y yp : ℤ) : ((E a b y yp : ℤ) : ZMod m) = E (a : ZMod m) b y yp := by
  unfold E; push_cast; ring
lemma cast_HF (m : ℕ) (a b : ℤ) : ((HF a b : ℤ) : ZMod m) = HF (a : ZMod m) b := by
  unfold HF; push_cast; ring
lemma cast_HL (m : ℕ) (a b : ℤ) : ((HL a b : ℤ) : ZMod m) = HL (a : ZMod m) b := by
  unfold HL; push_cast; ring
lemma cast_D6 (m : ℕ) (a b y yp : ℤ) : ((D6 a b y yp : ℤ) : ZMod m) = D6 (a : ZMod m) b y yp := by
  unfold D6; push_cast; ring
lemma cast_Psi (m : ℕ) (x y : ℤ) : ((Psi x y : ℤ) : ZMod m) = Psi (x : ZMod m) y := by
  unfold Psi; push_cast; ring
lemma cast_cas (m : ℕ) (a b c : ℤ) (h : a ^ 2 + a * b - b ^ 2 = c) :
    (a : ZMod m) ^ 2 + a * b - b ^ 2 = c := by
  have := congrArg (fun t : ℤ => (t : ZMod m)) h; push_cast at this; exact this

/-! ## Small helpers -/

lemma coprime_pow_of_not_dvd {p : ℤ} (hp : Prime p) {a : ℤ} (h : ¬ p ∣ a) (e : ℕ) :
    IsCoprime (p ^ e) a :=
  ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr h).pow_left

lemma int_prime (p : ℕ) (hp : p.Prime) : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp

lemma isCoprime_prime_of_ne {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (e f : ℕ) :
    IsCoprime ((p : ℤ) ^ e) ((r : ℤ) ^ f) :=
  (Nat.Coprime.isCoprime ((Nat.coprime_primes hp hr).mpr hne)).pow

lemma cop_pow_four {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (e : ℕ) : IsCoprime ((p : ℤ) ^ e) 4 := by
  have := isCoprime_prime_of_ne hp Nat.prime_two h2 e 2
  norm_num at this; exact this

lemma cop_pow_30 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (e : ℕ) :
    IsCoprime ((p : ℤ) ^ e) 30 := by
  have a := isCoprime_prime_of_ne hp Nat.prime_two h2 e 1
  have b := isCoprime_prime_of_ne hp Nat.prime_three h3 e 1
  have c := isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 5) h5 e 1
  have := (a.mul_right b).mul_right c
  norm_num at this; exact this

lemma dvd_of_pow_dvd_pow6 {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 1 ≤ e) {x : ℤ}
    (h : (p : ℤ) ^ e ∣ x ^ 6) : (p : ℤ) ∣ x :=
  (int_prime p hp).dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ (by omega)) h)

lemma not_dvd_two_int {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have : p ∣ 2 := by exact_mod_cast h
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)

/-- A prime power dividing `x·u` with `u` prime to `p` divides `x`. -/
lemma cancel_unit {p : ℕ} (hp : p.Prime) (m : ℕ) [NeZero m] (hm : m = p) (e : ℕ) {x u : ℤ}
    (hu : (u : ZMod m) ≠ 0) (h : (p : ℤ) ^ e ∣ x * u) : (p : ℤ) ^ e ∣ x := by
  subst hm
  have hnd : ¬ (m : ℤ) ∣ u := fun hd => hu ((dvd_iff_zmod m u).mp hd)
  exact (coprime_pow_of_not_dvd (int_prime m hp) hnd e).dvd_of_dvd_mul_right h

/-- If `m ∣ F_P` and `m ∣ F_{P-1} − 1`, any Fibonacci-type sequence is `P`-periodic modulo `m`. -/
lemma period (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (j : ℕ) (m : ℤ)
    (h1 : m ∣ F (j + 1)) (h0 : m ∣ F j - 1) (k : ℕ) : m ∣ G k - G (k % (j + 1)) := by
  have hstep : ∀ n, m ∣ G (n + (j + 1)) - G n := by
    intro n
    rw [shift G hG j n]
    have : F j * G n + F (j + 1) * G (n + 1) - G n = (F j - 1) * G n + F (j + 1) * G (n + 1) := by
      ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)
  have key : ∀ q r, m ∣ G (r + (j + 1) * q) - G r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have e : G (r + (j + 1) * (q + 1)) - G r
          = (G (r + (j + 1) * q + (j + 1)) - G (r + (j + 1) * q)) + (G (r + (j + 1) * q) - G r) := by
        rw [show r + (j + 1) * (q + 1) = r + (j + 1) * q + (j + 1) by ring]; ring
      rw [e]; exact dvd_add (hstep _) ih
  have := key (k / (j + 1)) (k % (j + 1))
  rwa [Nat.mod_add_div] at this

lemma F_even_iff (k : ℕ) : (2 : ℤ) ∣ F k ↔ 3 ∣ k := by
  have h := period F F_rec 2 2 (by norm_num [F]) (by norm_num [F]) k
  simp only [Nat.reduceAdd] at h
  rw [dvd_congr_sub h, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 3 > 0 by norm_num)
  generalize k % 3 = r at hr ⊢
  interval_cases r <;> norm_num [F0, F1, F2]

lemma eight_dvd (k : ℕ) (h6 : 6 ∣ k) : (8 : ℤ) ∣ F k := by
  have := Nat.fib_dvd 6 k h6
  unfold F; exact_mod_cast dvd_trans (by decide : 8 ∣ Nat.fib 6) this

lemma L_mod5 (n : ℕ) : (5 : ℤ) ∣ L (n + 1) - 3 * L n := by
  have h := period L L_rec 19 5 (by norm_num [F, Nat.fib_add_two]) (by norm_num [F, Nat.fib_add_two]) n
  have h' := period L L_rec 19 5 (by norm_num [F, Nat.fib_add_two]) (by norm_num [F, Nat.fib_add_two])
    (n + 1)
  simp only [Nat.reduceAdd] at h h'
  have e : L (n + 1) - 3 * L n = (L (n + 1) - L ((n + 1) % 20)) - 3 * (L n - L (n % 20))
      + (L ((n + 1) % 20) - 3 * L (n % 20)) := by ring
  rw [e]
  refine dvd_add (dvd_sub h' (dvd_mul_of_dvd_right h _)) ?_
  have hr := Nat.mod_lt n (show 20 > 0 by norm_num)
  have hs : (n + 1) % 20 = (n % 20 + 1) % 20 := by omega
  rw [hs]
  generalize n % 20 = r at hr ⊢
  interval_cases r <;> norm_num [L, luc]

/-- For odd `k` with `3 ∣ k`: `F_{k−1} ≡ 1, 5, 9, 13` and `F_k ≡ 2 (mod 16)`. -/
lemma ab16 (j : ℕ) (hj : (j + 1) % 6 = 3) :
    ∃ r : ℤ, (r = 1 ∨ r = 5 ∨ r = 9 ∨ r = 13) ∧ (16 : ℤ) ∣ F j - r ∧ (16 : ℤ) ∣ F (j + 1) - 2 := by
  have p0 := period F F_rec 23 16 (by norm_num [F, Nat.fib_add_two]) (by norm_num [F, Nat.fib_add_two]) j
  have p1 := period F F_rec 23 16 (by norm_num [F, Nat.fib_add_two]) (by norm_num [F, Nat.fib_add_two]) (j + 1)
  simp only [Nat.reduceAdd] at p0 p1
  have hr : j % 24 = 2 ∨ j % 24 = 8 ∨ j % 24 = 14 ∨ j % 24 = 20 := by omega
  have hs : (j + 1) % 24 = j % 24 + 1 := by omega
  rw [hs] at p1
  have v : F 2 = 1 ∧ F 3 = 2 ∧ F 8 = 21 ∧ F 9 = 34 ∧ F 14 = 377 ∧ F 15 = 610 ∧ F 20 = 6765 ∧
      F 21 = 10946 := by norm_num [F, Nat.fib_add_two]
  obtain ⟨v2, v3, v8, v9, v14, v15, v20, v21⟩ := v
  rcases hr with h | h | h | h <;> rw [h] at p0 p1 <;> obtain ⟨c0, h0⟩ := p0 <;> obtain ⟨c1, h1⟩ := p1
  · rw [v2] at h0; rw [show (2 : ℕ) + 1 = 3 from rfl, v3] at h1
    exact ⟨1, by norm_num, ⟨c0, by linarith⟩, ⟨c1, by linarith⟩⟩
  · rw [v8] at h0; rw [show (8 : ℕ) + 1 = 9 from rfl, v9] at h1
    exact ⟨5, by norm_num, ⟨c0 + 1, by linarith⟩, ⟨c1 + 2, by linarith⟩⟩
  · rw [v14] at h0; rw [show (14 : ℕ) + 1 = 15 from rfl, v15] at h1
    exact ⟨9, by norm_num, ⟨c0 + 23, by linarith⟩, ⟨c1 + 38, by linarith⟩⟩
  · rw [v20] at h0; rw [show (20 : ℕ) + 1 = 21 from rfl, v21] at h1
    exact ⟨13, by norm_num, ⟨c0 + 422, by linarith⟩, ⟨c1 + 684, by linarith⟩⟩

/-! ## Prime powers, even `k` -/

section EvenK

variable (j : ℕ) (hk : Even (j + 1))
include hk

/-- Shared "⇐": a modulus prime to 4 that divides `F_k` divides every window (even `k`). -/
lemma back (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (H : ℤ)
    (hW : 4 * win G (j + 1) 0 = F (j + 1) * H) (m : ℤ) (hm : IsCoprime m 4) (hb : m ∣ F (j + 1)) :
    ∀ n, m ∣ win G (j + 1) n :=
  (dvd_all_win_iff G _ m).mpr ⟨hm.dvd_of_dvd_mul_left (by rw [hW]; exact dvd_mul_of_dvd_left hb _),
    fun n => by rw [D_even G hG j n hk]; exact dvd_mul_of_dvd_left hb _⟩

/-- The `2`-adic case (even `k`, `6 ∣ k`): `2^e ∣` all windows iff `2^(e+1) ∣ F_k`. -/
lemma two_even (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (H : ℤ)
    (hW : 4 * win G (j + 1) 0 = F (j + 1) * H) (hH : ∃ t, H = 2 + 4 * t) (e : ℕ) :
    (∀ n, (2 : ℤ) ^ e ∣ win G (j + 1) n) ↔ (2 : ℤ) ^ (e + 1) ∣ F (j + 1) := by
  obtain ⟨t, rfl⟩ := hH
  have hodd : IsCoprime ((2 : ℤ) ^ (e + 1)) (1 + 2 * t) := by
    apply coprime_pow_of_not_dvd Int.prime_two
    intro h; obtain ⟨c, hc⟩ := h; omega
  rw [dvd_all_win_iff]
  constructor
  · rintro ⟨hW0, -⟩
    have h4 : (2 : ℤ) ^ (e + 2) ∣ 4 * win G (j + 1) 0 := by
      rw [pow_add, mul_comm]; exact mul_dvd_mul (by norm_num) hW0
    rw [hW, show F (j + 1) * (2 + 4 * t) = (F (j + 1) * (1 + 2 * t)) * 2 by ring,
      show e + 2 = (e + 1) + 1 by ring, pow_succ] at h4
    exact hodd.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_right (by norm_num)).mp h4)
  · intro hb
    refine ⟨?_, fun n => ?_⟩
    · have h4 : (2 : ℤ) ^ (e + 2) ∣ 4 * win G (j + 1) 0 := by
        rw [hW, show F (j + 1) * (2 + 4 * t) = (F (j + 1) * (1 + 2 * t)) * 2 by ring,
          show e + 2 = (e + 1) + 1 by ring, pow_succ]
        exact mul_dvd_mul (dvd_mul_of_dvd_left hb _) dvd_rfl
      rw [pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num, mul_comm] at h4
      exact (mul_dvd_mul_iff_left (by norm_num)).mp h4
    · rw [D_even G hG j n hk]
      exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow 2 (by omega)) hb) _

end EvenK

/-- `F_k` is divisible by `2^[6 ∣ k]`. -/
lemma two_j_dvd (k : ℕ) : (2 : ℤ) ^ (if 6 ∣ k then 1 else 0) ∣ F k := by
  split_ifs with h
  · simpa using dvd_trans (by norm_num : (2 : ℤ) ∣ 8) (eight_dvd k h)
  · simp

lemma fib_even (j p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hk : Even (j + 1)) :
    (∀ n, (p : ℤ) ^ e ∣ win F (j + 1) n) ↔
      (p : ℤ) ^ e * 2 ^ (if 6 ∣ j + 1 then 1 else 0) ∣ F (j + 1) := by
  have hcas := cas_even j hk
  have hW := F_W j
  have D0 : ∀ m : ℤ, m ∣ win F (j + 1) 1 - win F (j + 1) 0 → m ∣ F (j + 1) ^ 6 := by
    intro m h; rw [win_succ, zero_add, F0] at h; simpa using h
  by_cases hp2 : p = 2
  · subst hp2
    push_cast
    by_cases h6 : 6 ∣ j + 1
    · have h8 := eight_dvd _ h6
      have hH : ∃ t, HF (F j) (F (j + 1)) = 2 + 4 * t := by
        have h4 : ((HF (F j) (F (j + 1)) - 2 : ℤ) : ZMod 4) = 0 := by
          push_cast; rw [cast_HF]
          rw [z4F _ _ ((dvd_iff_zmod 4 _).mp (dvd_trans (by norm_num) h8)) (cast_cas 4 _ _ _ hcas)]
          ring
        obtain ⟨t, ht⟩ := (dvd_iff_zmod 4 _).mpr h4
        exact ⟨t, by push_cast at ht; linarith⟩
      rw [two_even j hk F F_rec _ hW hH e]
      simp [h6, pow_succ]
    · simp only [h6, if_false, pow_zero, mul_one]
      constructor
      · intro hall
        have h2b : (2 : ℤ) ∣ F (j + 1) := Int.prime_two.dvd_of_dvd_pow
          (D0 2 (dvd_sub (dvd_trans (dvd_pow_self 2 (by omega)) (hall 1))
            (dvd_trans (dvd_pow_self 2 (by omega)) (hall 0))))
        exact absurd (by have := (F_even_iff _).mp h2b; obtain ⟨r, hr⟩ := hk; omega) h6
      · intro hb
        have := (F_even_iff _).mp (dvd_trans (dvd_pow_self 2 (by omega)) hb)
        exact absurd (by obtain ⟨r, hr⟩ := hk; omega) h6
  have hR : (p : ℤ) ^ e * 2 ^ (if 6 ∣ j + 1 then 1 else 0) ∣ F (j + 1) ↔ (p : ℤ) ^ e ∣ F (j + 1) :=
    ⟨fun h => dvd_trans (dvd_mul_right _ _) h, fun h =>
      (by exact_mod_cast isCoprime_prime_of_ne hp Nat.prime_two hp2 e _ :
        IsCoprime ((p : ℤ) ^ e) ((2 : ℤ) ^ (if 6 ∣ j + 1 then 1 else 0))).mul_dvd h (two_j_dvd _)⟩
  rw [hR]
  refine ⟨fun hall => ?_, fun hb => back j hk F F_rec _ hW _ (cop_pow_four hp hp2 e) hb⟩
  have hD : ∀ n, (p : ℤ) ^ e ∣ F (n + (j + 1)) ^ 6 - F n ^ 6 := ((dvd_all_win_iff F _ _).mp hall).2
  have hpb : (p : ℤ) ∣ F (j + 1) := dvd_of_pow_dvd_pow6 hp he (by simpa [F0] using hD 0)
  by_cases hp3 : p = 3
  · subst hp3
    have hW0 : (3 : ℤ) ^ e ∣ F (j + 1) * HF (F j) (F (j + 1)) := by
      rw [← hW]; exact dvd_mul_of_dvd_right ((dvd_all_win_iff F _ _).mp hall).1 _
    refine cancel_unit hp 3 rfl e ?_ (by exact_mod_cast hW0)
    rw [cast_HF]
    exact z3F _ _ (cast_cas 3 _ _ _ hcas) ((dvd_iff_zmod 3 _).mp (by exact_mod_cast hpb))
  by_cases hp5 : p = 5
  · subst hp5
    have h1 := hD 1
    rw [D_even F F_rec j 1 hk, F1, F2] at h1
    refine cancel_unit hp 5 rfl e ?_ (by exact_mod_cast h1)
    rw [cast_E]; push_cast
    exact z5F _ _ (cast_cas 5 _ _ _ hcas) ((dvd_iff_zmod 5 _).mp (by exact_mod_cast hpb))
  exact (F_coef j _ (cop_pow_30 hp hp2 hp3 hp5 e) hD).1

/-- From `2 ∣ (2a + b)⁶ − 64` to `2 ∣ b`. -/
lemma two_dvd_b_luc (a b : ℤ) (h : (2 : ℤ) ∣ D6 a b 2 1) : (2 : ℤ) ∣ b := by
  unfold D6 at h
  have h1 : (2 : ℤ) ∣ (a * 2 + b * 1) ^ 6 - b ^ 6 := by
    have := sub_dvd_pow_sub_pow (a * 2 + b * 1) b 6
    exact dvd_trans ⟨a, by ring⟩ this
  have h2 : (2 : ℤ) ∣ b ^ 6 := by
    have e6 : b ^ 6 = ((a * 2 + b * 1) ^ 6 - 2 ^ 6) - ((a * 2 + b * 1) ^ 6 - b ^ 6) + 2 ^ 6 := by ring
    rw [e6]; exact dvd_add (dvd_sub h h1) (by norm_num)
  exact Int.prime_two.dvd_of_dvd_pow h2

/-- `5^e ∣ b·E` with `25 ∤ E` gives `5^(e−1) ∣ b`. -/
lemma five_cancel (e : ℕ) (he : 1 ≤ e) {b E : ℤ} (hE : (E : ZMod 25) ≠ 0) (h : (5 : ℤ) ^ e ∣ b * E) :
    (5 : ℤ) ^ (e - 1) ∣ b := by
  have p5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  by_cases h5 : (5 : ℤ) ∣ E
  · obtain ⟨E', rfl⟩ := h5
    have hE' : ¬ (5 : ℤ) ∣ E' := by
      rintro ⟨c, rfl⟩
      apply hE
      have : ((5 * (5 * c) : ℤ) : ZMod 25) = 0 := by
        rw [show (5 * (5 * c) : ℤ) = 25 * c by ring]; push_cast
        rw [show (25 : ZMod 25) = 0 from rfl, zero_mul]
      exact this
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [pow_succ, show b * (5 * E') = b * E' * 5 by ring] at h
    have h' := (mul_dvd_mul_iff_right (by norm_num : (5 : ℤ) ≠ 0)).mp h
    simpa using (coprime_pow_of_not_dvd p5 hE' e').dvd_of_dvd_mul_right h'
  · exact dvd_trans (pow_dvd_pow 5 (by omega)) ((coprime_pow_of_not_dvd p5 h5 e).dvd_of_dvd_mul_right h)

lemma luc_even (j p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hk : Even (j + 1)) :
    (∀ n, (p : ℤ) ^ e ∣ win L (j + 1) n) ↔
      (p : ℤ) ^ e * 2 ^ (if 6 ∣ j + 1 then 1 else 0) ∣ 5 * F (j + 1) := by
  have hcas := cas_even j hk
  have hW := L_W j hk
  have hDs : ∀ n, L (n + (j + 1)) ^ 6 - L n ^ 6 = D6 (F j) (F (j + 1)) (L n) (L (n + 1)) :=
    fun n => D_shift L L_rec j n
  have hDn : ∀ m : ℤ, (∀ n, m ∣ win L (j + 1) n) → ∀ n, m ∣ D6 (F j) (F (j + 1)) (L n) (L (n + 1)) :=
    fun m hall n => by rw [← hDs]; exact ((dvd_all_win_iff L _ _).mp hall).2 n
  by_cases hp2 : p = 2
  · subst hp2
    push_cast
    have c5 : IsCoprime ((2 : ℤ) ^ e * 2 ^ (if 6 ∣ j + 1 then 1 else 0)) 5 := by
      rw [← pow_add]; exact (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)).pow_left
    rw [show ((2 : ℤ) ^ e * 2 ^ (if 6 ∣ j + 1 then 1 else 0) ∣ 5 * F (j + 1)) ↔
        ((2 : ℤ) ^ e * 2 ^ (if 6 ∣ j + 1 then 1 else 0) ∣ F (j + 1)) from
      ⟨c5.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩]
    by_cases h6 : 6 ∣ j + 1
    · have h8 := eight_dvd _ h6
      have hH : ∃ t, HL (F j) (F (j + 1)) = 2 + 4 * t := by
        have h4 : ((HL (F j) (F (j + 1)) - 2 : ℤ) : ZMod 4) = 0 := by
          push_cast; rw [cast_HL]
          rw [z4L _ _ ((dvd_iff_zmod 4 _).mp (dvd_trans (by norm_num) h8)) (cast_cas 4 _ _ _ hcas)]
          ring
        obtain ⟨t, ht⟩ := (dvd_iff_zmod 4 _).mpr h4
        exact ⟨t, by push_cast at ht; linarith⟩
      rw [two_even j hk L L_rec _ hW hH e]
      simp [h6, pow_succ]
    · simp only [h6, if_false, pow_zero, mul_one]
      constructor
      · intro hall
        have h2b := two_dvd_b_luc _ _ (by
          have := hDn 2 (fun n => dvd_trans (dvd_pow_self 2 (by omega)) (hall n)) 0
          simpa [L0, L1] using this)
        exact absurd (by have := (F_even_iff _).mp h2b; obtain ⟨r, hr⟩ := hk; omega) h6
      · intro hb
        have := (F_even_iff _).mp (dvd_trans (dvd_pow_self 2 (by omega)) hb)
        exact absurd (by obtain ⟨r, hr⟩ := hk; omega) h6
  have c2 : IsCoprime ((p : ℤ) ^ e) ((2 : ℤ) ^ (if 6 ∣ j + 1 then 1 else 0)) := by
    exact_mod_cast isCoprime_prime_of_ne hp Nat.prime_two hp2 e _
  have hR : (p : ℤ) ^ e * 2 ^ (if 6 ∣ j + 1 then 1 else 0) ∣ 5 * F (j + 1) ↔
      (p : ℤ) ^ e ∣ 5 * F (j + 1) :=
    ⟨fun h => dvd_trans (dvd_mul_right _ _) h, fun h =>
      c2.mul_dvd h (dvd_mul_of_dvd_right (two_j_dvd _) _)⟩
  rw [hR]
  by_cases hp5 : p = 5
  · subst hp5
    push_cast
    have hR5 : (5 : ℤ) ^ e ∣ 5 * F (j + 1) ↔ (5 : ℤ) ^ (e - 1) ∣ F (j + 1) := by
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      rw [pow_succ, mul_comm (5 : ℤ) (F (j + 1)), mul_dvd_mul_iff_right (by norm_num)]
      simp
    rw [hR5]
    constructor
    · intro hall
      have d0 := hDn _ hall 0
      have d1 := hDn _ hall 1
      rw [← hDs, D_even L L_rec j 0 hk] at d0
      rw [← hDs, D_even L L_rec j 1 hk] at d1
      simp only [zero_add, Nat.reduceAdd, L0, L1, L2] at d0 d1
      rcases z25L _ _ (cast_cas 25 _ _ _ hcas) with h | h
      · exact five_cancel e he (by rw [cast_E]; push_cast; exact h) d0
      · exact five_cancel e he (by rw [cast_E]; push_cast; exact h) d1
    · intro hb
      refine (dvd_all_win_iff L _ _).mpr ⟨?_, fun n => ?_⟩
      · have h5 : (5 : ℤ) ∣ HL (F j) (F (j + 1)) := by
          refine (dvd_iff_zmod 5 _).mpr ?_
          rw [cast_HL]; exact z5LH _ _ (cast_cas 5 _ _ _ hcas)
        have h4 : (5 : ℤ) ^ e ∣ 4 * win L (j + 1) 0 := by
          rw [hW, show e = (e - 1) + 1 by omega, pow_succ]; exact mul_dvd_mul hb h5
        have c4 : IsCoprime ((5 : ℤ) ^ e) 4 := by
          have := cop_pow_four (p := 5) (by norm_num) (by norm_num) e; exact_mod_cast this
        exact c4.dvd_of_dvd_mul_left h4
      · rw [D_even L L_rec j n hk, show e = (e - 1) + 1 by omega, pow_succ]
        refine mul_dvd_mul hb ?_
        refine (dvd_iff_zmod 5 _).mpr ?_
        rw [cast_E]
        have h3 : ((L (n + 1) : ℤ) : ZMod 5) = 3 * (L n : ZMod 5) := by
          have := (dvd_iff_zmod 5 _).mp (L_mod5 n); push_cast at this
          exact sub_eq_zero.mp this
        rw [h3]; exact z5LE _ _ _ (cast_cas 5 _ _ _ hcas)
  have hR' : (p : ℤ) ^ e ∣ 5 * F (j + 1) ↔ (p : ℤ) ^ e ∣ F (j + 1) := by
    have c5 : IsCoprime ((p : ℤ) ^ e) 5 := by
      have := isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 5) hp5 e 1; simpa using this
    exact ⟨c5.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  rw [hR']
  refine ⟨fun hall => ?_, fun hb => back j hk L L_rec _ hW _ (cop_pow_four hp hp2 e) hb⟩
  by_cases hp3 : p = 3
  · subst hp3
    have hd : ∀ n, (3 : ℤ) ∣ D6 (F j) (F (j + 1)) (L n) (L (n + 1)) := fun n =>
      dvd_trans (dvd_pow_self (3 : ℤ) (show e ≠ 0 by omega)) (by exact_mod_cast hDn _ hall n)
    have z : ∀ n, (D6 (F j : ZMod 3) (F (j + 1)) (L n) (L (n + 1))) = 0 := fun n => by
      rw [← cast_D6]; exact (dvd_iff_zmod 3 _).mp (hd n)
    have hb3 := z3Lb _ _ (cast_cas 3 _ _ _ hcas) (by simpa [L0, L1] using z 0)
      (by simpa [L1, L2] using z 1) (by simpa [L2, L3] using z 2)
    have hW0 : (3 : ℤ) ^ e ∣ F (j + 1) * HL (F j) (F (j + 1)) := by
      rw [← hW]; exact dvd_mul_of_dvd_right (by exact_mod_cast ((dvd_all_win_iff L _ _).mp hall).1) _
    refine cancel_unit hp 3 rfl e ?_ (by exact_mod_cast hW0)
    rw [cast_HL]; exact z3L _ _ (cast_cas 3 _ _ _ hcas) hb3
  exact (L_coef j _ (cop_pow_30 hp hp2 hp3 hp5 e) (fun n => by rw [hDs]; exact hDn _ hall n)).1

/-! ## Prime powers, odd `k` -/

lemma pow_two_dvd_iff_one (e : ℕ) (he : 1 ≤ e) (W : ℤ) (hW : (16 : ℤ) ∣ 4 * W - 8) :
    (2 : ℤ) ^ e ∣ W ↔ e = 1 := by
  obtain ⟨c, hc⟩ := hW
  have hW' : W = 4 * c + 2 := by linarith
  constructor
  · intro h
    by_contra hne
    have h4 : (4 : ℤ) ∣ W := dvd_trans (by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) h
    obtain ⟨d, hd⟩ := h4; omega
  · rintro rfl; exact ⟨2 * c + 1, by rw [hW']; ring⟩

lemma odd_D_even (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (j : ℕ) (hk : ¬ Even (j + 1))
    (hb : (2 : ℤ) ∣ F (j + 1)) (n : ℕ) : (2 : ℤ) ∣ G (n + (j + 1)) ^ 6 - G n ^ 6 := by
  have hcas := cas_odd j hk
  have ha : (2 : ℤ) ∣ F j - 1 := by
    refine (dvd_iff_zmod 2 _).mpr ?_; push_cast
    rw [z2odd _ _ ((dvd_iff_zmod 2 _).mp hb) (cast_cas 2 _ _ _ hcas)]; ring
  have h1 : (2 : ℤ) ∣ G (n + (j + 1)) - G n := by
    rw [shift G hG j n, show F j * G n + F (j + 1) * G (n + 1) - G n
      = (F j - 1) * G n + F (j + 1) * G (n + 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  exact dvd_trans h1 (sub_dvd_pow_sub_pow _ _ 6)

lemma F_odd16 (j : ℕ) (hj : (j + 1) % 6 = 3) : (16 : ℤ) ∣ 4 * win F (j + 1) 0 - 8 := by
  obtain ⟨r, hr, ha, hb⟩ := ab16 j hj
  rw [F_W_any]; refine (dvd_iff_zmod 16 _).mpr ?_
  push_cast
  rw [cast_Psi, cast_Psi]
  push_cast
  have ea : ((F j : ℤ) : ZMod 16) = (r : ZMod 16) := by
    have := (dvd_iff_zmod 16 _).mp ha; push_cast at this; exact sub_eq_zero.mp this
  have eb : ((F (j + 1) : ℤ) : ZMod 16) = 2 := by
    have := (dvd_iff_zmod 16 _).mp hb; push_cast at this; exact sub_eq_zero.mp this
  rw [ea, eb]
  have := z16F (r : ZMod 16) (by rcases hr with rfl | rfl | rfl | rfl <;> simp)
  rw [this]; ring

lemma L_odd16 (j : ℕ) (hj : (j + 1) % 6 = 3) : (16 : ℤ) ∣ 4 * win L (j + 1) 0 - 8 := by
  obtain ⟨r, hr, ha, hb⟩ := ab16 j hj
  rw [L_W_any]; refine (dvd_iff_zmod 16 _).mpr ?_
  push_cast
  rw [cast_Psi, cast_Psi]
  have ea : ((F j : ℤ) : ZMod 16) = (r : ZMod 16) := by
    have := (dvd_iff_zmod 16 _).mp ha; push_cast at this; exact sub_eq_zero.mp this
  have eb : ((F (j + 1) : ℤ) : ZMod 16) = 2 := by
    have := (dvd_iff_zmod 16 _).mp hb; push_cast at this; exact sub_eq_zero.mp this
  push_cast
  rw [ea, eb]
  have := z16L (r : ZMod 16) (by rcases hr with rfl | rfl | rfl | rfl <;> simp)
  rw [this]; norm_num

lemma fib_odd (j p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hk : ¬ Even (j + 1)) :
    (∀ n, (p : ℤ) ^ e ∣ win F (j + 1) n) ↔ (p = 2 ∧ e = 1 ∧ (2 : ℤ) ∣ F (j + 1)) := by
  have hcas := cas_odd j hk
  constructor
  · intro hall
    have hD : ∀ n, (p : ℤ) ^ e ∣ F (n + (j + 1)) ^ 6 - F n ^ 6 := ((dvd_all_win_iff F _ _).mp hall).2
    have hpb : (p : ℤ) ∣ F (j + 1) := dvd_of_pow_dvd_pow6 hp he (by simpa [F0] using hD 0)
    by_cases hp2 : p = 2
    · subst hp2
      refine ⟨rfl, ?_, by exact_mod_cast hpb⟩
      have h3 := (F_even_iff _).mp (by exact_mod_cast hpb)
      have hj : (j + 1) % 6 = 3 := by
        have := Nat.not_even_iff_odd.mp hk; obtain ⟨r, hr⟩ := this; omega
      exact (pow_two_dvd_iff_one e he _ (F_odd16 j hj)).mp (by exact_mod_cast hall 0)
    · exfalso
      have h1 : (p : ℤ) ∣ (F j + F (j + 1)) ^ 6 - 1 := by
        have := dvd_trans (dvd_pow_self _ (by omega)) (hD 1)
        rwa [show 1 + (j + 1) = j + 2 by ring, F_rec j, F1, one_pow] at this
      apply not_dvd_two_int hp hp2
      set a := F j
      set b := F (j + 1)
      have key : (2 : ℤ) = -((a + b) ^ 6 - 1) + b * (6 * a ^ 5 + 15 * a ^ 4 * b + 20 * a ^ 3 * b ^ 2
          + 15 * a ^ 2 * b ^ 3 + 6 * a * b ^ 4 + b ^ 5 + (b - a) * (a ^ 4 - a ^ 2 + 1)) := by
        linear_combination (a ^ 4 - a ^ 2 + 1) * hcas
      rw [key]; exact dvd_add (dvd_neg.mpr h1) (dvd_mul_of_dvd_left hpb _)
  · rintro ⟨rfl, rfl, hb⟩
    have h3 := (F_even_iff _).mp hb
    have hj : (j + 1) % 6 = 3 := by
      have := Nat.not_even_iff_odd.mp hk; obtain ⟨r, hr⟩ := this; omega
    refine (dvd_all_win_iff F _ _).mpr ⟨?_, fun n => by simpa using odd_D_even F F_rec j hk hb n⟩
    simpa using (pow_two_dvd_iff_one 1 le_rfl _ (F_odd16 j hj)).mpr rfl

lemma luc_odd (j p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hk : ¬ Even (j + 1)) :
    (∀ n, (p : ℤ) ^ e ∣ win L (j + 1) n) ↔ (p = 2 ∧ e = 1 ∧ (2 : ℤ) ∣ F (j + 1)) := by
  have hcas := cas_odd j hk
  have hDs : ∀ n, L (n + (j + 1)) ^ 6 - L n ^ 6 = D6 (F j) (F (j + 1)) (L n) (L (n + 1)) :=
    fun n => D_shift L L_rec j n
  constructor
  · intro hall
    have hD : ∀ n, (p : ℤ) ^ e ∣ L (n + (j + 1)) ^ 6 - L n ^ 6 := ((dvd_all_win_iff L _ _).mp hall).2
    have hd : ∀ n, (p : ℤ) ∣ D6 (F j) (F (j + 1)) (L n) (L (n + 1)) := fun n => by
      rw [← hDs]; exact dvd_trans (dvd_pow_self _ (by omega)) (hD n)
    by_cases hp2 : p = 2
    · subst hp2
      have hb : (2 : ℤ) ∣ F (j + 1) := two_dvd_b_luc _ _ (by simpa [L0, L1] using hd 0)
      refine ⟨rfl, ?_, hb⟩
      have h3 := (F_even_iff _).mp hb
      have hj : (j + 1) % 6 = 3 := by
        have := Nat.not_even_iff_odd.mp hk; obtain ⟨r, hr⟩ := this; omega
      exact (pow_two_dvd_iff_one e he _ (L_odd16 j hj)).mp (by exact_mod_cast hall 0)
    · exfalso
      have z : ∀ (m : ℕ) [NeZero m], m = p → ∀ n,
          (D6 (F j : ZMod m) (F (j + 1)) (L n) (L (n + 1))) = 0 := by
        intro m _ hm n; subst hm; rw [← cast_D6]; exact (dvd_iff_zmod _ _).mp (hd n)
      by_cases hp3 : p = 3
      · exact z3Lodd _ _ (cast_cas 3 _ _ _ hcas) (by simpa [L0, L1] using z 3 hp3.symm 0)
          (by simpa [L1, L2] using z 3 hp3.symm 1) (by simpa [L2, L3] using z 3 hp3.symm 2)
      by_cases hp5 : p = 5
      · exact z5Lodd _ _ (cast_cas 5 _ _ _ hcas) (by simpa [L0, L1] using z 5 hp5.symm 0)
          (by simpa [L1, L2] using z 5 hp5.symm 1) (by simpa [L2, L3] using z 5 hp5.symm 2)
      obtain ⟨hb, ha⟩ := L_coef j _ (cop_pow_30 hp hp2 hp3 hp5 e) hD
      apply not_dvd_two_int hp hp2
      have hb' := dvd_trans (dvd_pow_self _ (by omega)) hb
      have ha' := dvd_trans (dvd_pow_self _ (by omega)) ha
      set a := F j
      set b := F (j + 1)
      have key : (2 : ℤ) = b * ((b - a) * (a ^ 4 - a ^ 2 + 1)) - (a ^ 6 - 1) := by
        linear_combination (a ^ 4 - a ^ 2 + 1) * hcas
      rw [key]; exact dvd_sub (dvd_mul_of_dvd_left hb' _) ha'
  · rintro ⟨rfl, rfl, hb⟩
    have h3 := (F_even_iff _).mp hb
    have hj : (j + 1) % 6 = 3 := by
      have := Nat.not_even_iff_odd.mp hk; obtain ⟨r, hr⟩ := this; omega
    refine (dvd_all_win_iff L _ _).mpr ⟨?_, fun n => by simpa using odd_D_even L L_rec j hk hb n⟩
    simpa using (pow_two_dvd_iff_one 1 le_rfl _ (L_odd16 j hj)).mpr rfl

/-! ## From prime powers to all divisors -/

lemma pp_to_all (S : ℕ → ℕ) (N : ℕ)
    (h : ∀ p e : ℕ, p.Prime → 1 ≤ e → ((∀ n, p ^ e ∣ S n) ↔ p ^ e ∣ N)) (d : ℕ) :
    (∀ n, d ∣ S n) ↔ d ∣ N := by
  have h' : ∀ p e : ℕ, p.Prime → ((∀ n, p ^ e ∣ S n) ↔ p ^ e ∣ N) := by
    intro p e hp
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · exact h p e hp he
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  constructor
  · intro hS p e hp hpe
    exact (h' p e hp).mp fun n => (Nat.dvd_iff_prime_pow_dvd_dvd (S n) d).mp (hS n) p e hp hpe
  · intro hN n
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hpe
    exact (h' p e hp).mpr (hN p e hp hpe) n

lemma gcd2_iff (p e m : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    p ^ e ∣ Nat.gcd 2 m ↔ (p = 2 ∧ e = 1 ∧ (2 : ℤ) ∣ (m : ℤ)) := by
  constructor
  · intro h
    have h2 : p ^ e ∣ 2 := dvd_trans h (Nat.gcd_dvd_left 2 m)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (dvd_trans (dvd_pow_self p (by omega)) h2)
    subst hp2
    have he1 : e ≤ 1 := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp (by simpa using h2)
    refine ⟨rfl, by omega, ?_⟩
    have : 2 ∣ m := dvd_trans (dvd_trans (dvd_pow_self 2 (by omega)) h) (Nat.gcd_dvd_right 2 m)
    exact_mod_cast this
  · rintro ⟨rfl, rfl, h⟩
    simpa using Nat.dvd_gcd (dvd_refl 2) (by exact_mod_cast h)

lemma two_j_fib (k : ℕ) : 2 ^ (if 6 ∣ k then 1 else 0) ∣ Nat.fib k := by
  split_ifs with h
  · exact dvd_trans (by decide : 2 ^ 1 ∣ 8) (dvd_trans (by decide : 8 ∣ Nat.fib 6) (Nat.fib_dvd 6 k h))
  · simp

/-! ## Main theorems -/

/-- **Sixth powers (Fibonacci).** For all `k, d`: `d` divides every sum of `k` consecutive sixth
powers of Fibonacci numbers iff `d` divides `F_k / 2^[6 ∣ k]` (even `k`) or `gcd(2, F_k)` (odd `k`). -/
theorem fib_sixth_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 6) ↔
      d ∣ (if Even k then Nat.fib k / 2 ^ (if 6 ∣ k then 1 else 0) else Nat.gcd 2 (Nat.fib k)) := by
  rcases k with _ | j
  · simp
  apply pp_to_all
  intro p e hp he
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + (j + 1)), Nat.fib i ^ 6 : ℕ) : ℤ) = win F (j + 1) n := by
    intro n; simp [win, F]
  have hcast : (∀ n, p ^ e ∣ ∑ i ∈ Finset.Ico n (n + (j + 1)), Nat.fib i ^ 6) ↔
      ∀ n, (p : ℤ) ^ e ∣ win F (j + 1) n := by
    constructor
    · intro hn n; rw [← hc]; exact_mod_cast hn n
    · intro hn n; have := hn n; rw [← hc] at this; exact_mod_cast this
  rw [hcast]
  by_cases hk : Even (j + 1)
  · rw [if_pos hk, Nat.dvd_div_iff_mul_dvd (two_j_fib (j + 1)), fib_even j p e hp he hk, mul_comm ((p : ℤ) ^ e)]
    unfold F; constructor <;> intro h <;> exact_mod_cast h
  · rw [if_neg hk, fib_odd j p e hp he hk, gcd2_iff p e _ hp he]; rfl

/-- **Sixth powers (Lucas).** For all `k, d`: `d` divides every sum of `k` consecutive sixth powers
of Lucas numbers iff `d` divides `5 F_k / 2^[6 ∣ k]` (even `k`) or `gcd(2, F_k)` (odd `k`). -/
theorem luc_sixth_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), luc i ^ 6) ↔
      d ∣ (if Even k then 5 * Nat.fib k / 2 ^ (if 6 ∣ k then 1 else 0)
        else Nat.gcd 2 (Nat.fib k)) := by
  rcases k with _ | j
  · simp
  apply pp_to_all
  intro p e hp he
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + (j + 1)), luc i ^ 6 : ℕ) : ℤ) = win L (j + 1) n := by
    intro n; simp [win, L]
  have hcast : (∀ n, p ^ e ∣ ∑ i ∈ Finset.Ico n (n + (j + 1)), luc i ^ 6) ↔
      ∀ n, (p : ℤ) ^ e ∣ win L (j + 1) n := by
    constructor
    · intro hn n; rw [← hc]; exact_mod_cast hn n
    · intro hn n; have := hn n; rw [← hc] at this; exact_mod_cast this
  rw [hcast]
  by_cases hk : Even (j + 1)
  · rw [if_pos hk, Nat.dvd_div_iff_mul_dvd (dvd_mul_of_dvd_right (two_j_fib (j + 1)) 5),
      luc_even j p e hp he hk, mul_comm ((p : ℤ) ^ e)]
    unfold F; constructor <;> intro h <;> exact_mod_cast h
  · rw [if_neg hk, luc_odd j p e hp he hk, gcd2_iff p e _ hp he]; rfl

/-! ## Squares and `𝒢⁶ = 𝒢² / 2^[6 ∣ k]` -/

def win2 (G : ℕ → ℤ) (k n : ℕ) : ℤ := ∑ i ∈ Ico n (n + k), G i ^ 2

lemma win2_eq (G : ℕ → ℤ) (k n : ℕ) : win2 G k n = ∑ i ∈ range k, G (n + i) ^ 2 := by
  unfold win2; rw [sum_Ico_eq_sum_range]; simp

lemma win2_succ (G : ℕ → ℤ) (k n : ℕ) :
    win2 G k (n + 1) - win2 G k n = G (n + k) ^ 2 - G n ^ 2 := by
  rw [win2_eq, win2_eq, ← sum_sub_distrib]
  have h := sum_range_sub (fun i => G (n + i) ^ 2) k
  simp only [add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [show n + 1 + i = n + (i + 1) by ring]

lemma dvd_all_win2_iff (G : ℕ → ℤ) (k : ℕ) (m : ℤ) :
    (∀ n, m ∣ win2 G k n) ↔ m ∣ win2 G k 0 ∧ ∀ n, m ∣ G (n + k) ^ 2 - G n ^ 2 := by
  constructor
  · intro h
    exact ⟨h 0, fun n => by rw [← win2_succ]; exact dvd_sub (h _) (h _)⟩
  · rintro ⟨h0, hD⟩ n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have e : win2 G k (n + 1) = win2 G k n + (G (n + k) ^ 2 - G n ^ 2) := by
        have := win2_succ G k n; linarith
      rw [e]; exact dvd_add ih (hD n)

lemma sum2 (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ) :
    ∑ i ∈ range k, G i ^ 2 = (G k * G (k + 1) - G k ^ 2) - (G 0 * G 1 - G 0 ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, show k + 1 + 1 = k + 2 by ring, hG k]; ring

lemma F_W2 (j : ℕ) : win2 F (j + 1) 0 = F j * F (j + 1) := by
  rw [win2_eq]; simp only [zero_add]
  rw [sum2 F F_rec, show j + 1 + 1 = j + 2 by ring, F_rec j, F0, F1]; ring

lemma L_W2 (j : ℕ) : win2 L (j + 1) 0 =
    3 * F j * F (j + 1) - 2 * F j ^ 2 + 2 * F (j + 1) ^ 2 + 2 := by
  rw [win2_eq]; simp only [zero_add]
  rw [sum2 L L_rec, show j + 1 + 1 = j + 2 by ring, L_succ, L_succ2, L0, L1]; ring

lemma D2_shift (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (j n : ℕ) :
    G (n + (j + 1)) ^ 2 - G n ^ 2 = (F j * G n + F (j + 1) * G (n + 1)) ^ 2 - G n ^ 2 := by
  rw [shift G hG j n]

lemma cop_ab (j : ℕ) : IsCoprime (F j) (F (j + 1)) := by
  have h := cassini j
  rcases neg_one_pow_eq_or ℤ (j + 1) with h1 | h1 <;> rw [h1] at h
  · exact ⟨F j + F (j + 1), -F (j + 1), by linear_combination h⟩
  · exact ⟨-(F j + F (j + 1)), F (j + 1), by linear_combination -h⟩

lemma odd_D2_even (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (j : ℕ) (hk : ¬ Even (j + 1))
    (hb : (2 : ℤ) ∣ F (j + 1)) (n : ℕ) : (2 : ℤ) ∣ G (n + (j + 1)) ^ 2 - G n ^ 2 := by
  have hcas := cas_odd j hk
  have ha : (2 : ℤ) ∣ F j - 1 := by
    refine (dvd_iff_zmod 2 _).mpr ?_; push_cast
    rw [z2odd _ _ ((dvd_iff_zmod 2 _).mp hb) (cast_cas 2 _ _ _ hcas)]; ring
  have h1 : (2 : ℤ) ∣ G (n + (j + 1)) - G n := by
    rw [shift G hG j n, show F j * G n + F (j + 1) * G (n + 1) - G n
      = (F j - 1) * G n + F (j + 1) * G (n + 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  exact dvd_trans h1 (sub_dvd_pow_sub_pow _ _ 2)

/-- For odd `k` with `3 ∣ k`: `F_{k−1}` is odd and `F_k ≡ 2 (mod 4)`. -/
lemma ab4 (j : ℕ) (hj : (j + 1) % 6 = 3) : ∃ c d : ℤ, F j = 2 * c + 1 ∧ F (j + 1) = 4 * d + 2 := by
  obtain ⟨r, hr, ha, hb⟩ := ab16 j hj
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨8 * u + (r - 1) / 2, 4 * v, ?_, by linarith⟩
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num <;> linarith

lemma pow_two_dvd_iff_one' (e : ℕ) (he : 1 ≤ e) (W c : ℤ) (hW : W = 4 * c + 2) :
    (2 : ℤ) ^ e ∣ W ↔ e = 1 := by
  constructor
  · intro h
    by_contra hne
    have h4 : (4 : ℤ) ∣ W := dvd_trans (by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) h
    obtain ⟨d, hd⟩ := h4; omega
  · rintro rfl; exact ⟨2 * c + 1, by rw [hW]; ring⟩

lemma fib_sq_even (j p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hk : Even (j + 1)) :
    (∀ n, (p : ℤ) ^ e ∣ win2 F (j + 1) n) ↔ (p : ℤ) ^ e ∣ F (j + 1) := by
  have hcas := cas_even j hk
  rw [dvd_all_win2_iff, F_W2]
  constructor
  · rintro ⟨hW, hD⟩
    have h0 := hD 0
    rw [zero_add, F0] at h0
    have hpb : (p : ℤ) ∣ F (j + 1) := (int_prime p hp).dvd_of_dvd_pow
      (dvd_trans (dvd_pow_self (p : ℤ) (show e ≠ 0 by omega)) (by simpa using h0))
    have hpa : ¬ (p : ℤ) ∣ F j := fun hpa =>
      (int_prime p hp).not_isUnit ((cop_ab j).isUnit_of_dvd' hpa hpb)
    exact (coprime_pow_of_not_dvd (int_prime p hp) hpa e).dvd_of_dvd_mul_left hW
  · intro hb
    refine ⟨dvd_mul_of_dvd_right hb _, fun n => ?_⟩
    rw [D2_shift F F_rec j n]
    have : (F j * F n + F (j + 1) * F (n + 1)) ^ 2 - F n ^ 2
        = F (j + 1) * ((F (j + 1) - F j) * F n ^ 2 + 2 * F j * F n * F (n + 1)
          + F (j + 1) * F (n + 1) ^ 2) := by linear_combination F n ^ 2 * hcas
    rw [this]; exact dvd_mul_of_dvd_left hb _

lemma luc_sq_even (j p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hk : Even (j + 1)) :
    (∀ n, (p : ℤ) ^ e ∣ win2 L (j + 1) n) ↔ (p : ℤ) ^ e ∣ 5 * F (j + 1) := by
  have hcas := cas_even j hk
  set a := F j with ha_def
  set b := F (j + 1) with hb_def
  have hW : win2 L (j + 1) 0 = 5 * a * b := by rw [L_W2]; linear_combination (-2) * hcas
  have hDn : ∀ n, L (n + (j + 1)) ^ 2 - L n ^ 2
      = b * ((b - a) * L n ^ 2 + 2 * a * L n * L (n + 1) + b * L (n + 1) ^ 2) := by
    intro n; rw [D2_shift L L_rec j n]; linear_combination L n ^ 2 * hcas
  have hD0 : L (0 + (j + 1)) ^ 2 - L 0 ^ 2 = 5 * b ^ 2 := by rw [hDn, L0, L1]; ring
  have hD1 : L (1 + (j + 1)) ^ 2 - L 1 ^ 2 = 5 * b * (a + 2 * b) := by rw [hDn, L1, L2]; ring
  have p5 : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  rw [dvd_all_win2_iff, hW]
  by_cases hp5 : p = 5
  · subst hp5
    push_cast
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have five : (5 : ℤ) ≠ 0 := by norm_num
    have hR : (5 : ℤ) ^ (e' + 1) ∣ 5 * b ↔ (5 : ℤ) ^ e' ∣ b := by
      rw [pow_succ, mul_comm (5 : ℤ) b]; exact mul_dvd_mul_iff_right five
    rw [hR]
    constructor
    · rintro ⟨hW0, hD⟩
      have hab : (5 : ℤ) ^ e' ∣ a * b := by
        rw [pow_succ, show 5 * a * b = a * b * 5 by ring] at hW0
        exact (mul_dvd_mul_iff_right five).mp hW0
      have hb2 : (5 : ℤ) ^ e' ∣ b ^ 2 := by
        have h0 := hD 0
        rw [hD0, pow_succ, show 5 * b ^ 2 = b ^ 2 * 5 by ring] at h0
        exact (mul_dvd_mul_iff_right five).mp h0
      by_cases h5b : (5 : ℤ) ∣ b
      · have h5a : ¬ (5 : ℤ) ∣ a := fun h => p5.not_isUnit ((cop_ab j).isUnit_of_dvd' h h5b)
        exact (coprime_pow_of_not_dvd p5 h5a e').dvd_of_dvd_mul_left hab
      · have hc := coprime_pow_of_not_dvd p5 (a := b ^ 2) (fun h => h5b (p5.dvd_of_dvd_pow h)) e'
        have h1 : (5 : ℤ) ^ e' ∣ 1 := hc.dvd_of_dvd_mul_right (by simpa using hb2)
        exact dvd_trans h1 (one_dvd _)
    · intro hb'
      refine ⟨?_, fun n => ?_⟩
      · rw [pow_succ, show 5 * a * b = a * b * 5 by ring]
        exact mul_dvd_mul (dvd_mul_of_dvd_right hb' a) dvd_rfl
      · rw [hDn, pow_succ]
        refine mul_dvd_mul hb' ((dvd_iff_zmod 5 _).mpr ?_)
        have h3 : ((L (n + 1) : ℤ) : ZMod 5) = 3 * (L n : ZMod 5) := by
          have := (dvd_iff_zmod 5 _).mp (L_mod5 n); push_cast at this
          exact sub_eq_zero.mp this
        have h5 : (5 : ZMod 5) = 0 := rfl
        push_cast; rw [h3]
        linear_combination ((a : ZMod 5) + 2 * (b : ZMod 5)) * (L n : ZMod 5) ^ 2 * h5
  · have c5 : IsCoprime ((p : ℤ) ^ e) 5 := by
      have := isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 5) hp5 e 1; simpa using this
    rw [show (p : ℤ) ^ e ∣ 5 * b ↔ (p : ℤ) ^ e ∣ b from
      ⟨c5.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩]
    constructor
    · rintro ⟨hW0, hD⟩
      have h0 := hD 0
      rw [hD0] at h0
      have h0' : (p : ℤ) ∣ 5 * b ^ 2 := dvd_trans (dvd_pow_self (p : ℤ) (show e ≠ 0 by omega)) h0
      have hpb : (p : ℤ) ∣ b := by
        rcases (int_prime p hp).dvd_or_dvd h0' with h | h
        · exfalso
          have : p ∣ 5 := by exact_mod_cast h
          exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp this)
        · exact (int_prime p hp).dvd_of_dvd_pow h
      have hpa : ¬ (p : ℤ) ∣ a := fun hpa =>
        (int_prime p hp).not_isUnit ((cop_ab j).isUnit_of_dvd' hpa hpb)
      have h1 : (p : ℤ) ^ e ∣ a * b := c5.dvd_of_dvd_mul_left (by rw [← mul_assoc]; exact hW0)
      exact (coprime_pow_of_not_dvd (int_prime p hp) hpa e).dvd_of_dvd_mul_left h1
    · intro hb
      exact ⟨dvd_mul_of_dvd_right hb _, fun n => by rw [hDn]; exact dvd_mul_of_dvd_left hb _⟩

lemma fib_sq_odd (j p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hk : ¬ Even (j + 1)) :
    (∀ n, (p : ℤ) ^ e ∣ win2 F (j + 1) n) ↔ (p = 2 ∧ e = 1 ∧ (2 : ℤ) ∣ F (j + 1)) := by
  have hcas := cas_odd j hk
  constructor
  · intro hall
    have hD := ((dvd_all_win2_iff F _ _).mp hall).2
    have hpb : (p : ℤ) ∣ F (j + 1) := (int_prime p hp).dvd_of_dvd_pow
      (dvd_trans (dvd_pow_self (p : ℤ) (show e ≠ 0 by omega)) (by simpa [F0] using hD 0))
    by_cases hp2 : p = 2
    · subst hp2
      refine ⟨rfl, ?_, by exact_mod_cast hpb⟩
      have h3 := (F_even_iff _).mp (by exact_mod_cast hpb)
      have hj : (j + 1) % 6 = 3 := by
        have := Nat.not_even_iff_odd.mp hk; obtain ⟨r, hr⟩ := this; omega
      obtain ⟨c, d, hc, hd⟩ := ab4 j hj
      refine (pow_two_dvd_iff_one' e he _ (2 * c * d + c + d) ?_).mp (by exact_mod_cast hall 0)
      rw [F_W2, hc, hd]; ring
    · exfalso
      have h1 : (p : ℤ) ∣ (F j + F (j + 1)) ^ 2 - 1 := by
        have := dvd_trans (dvd_pow_self _ (by omega)) (hD 1)
        rwa [show 1 + (j + 1) = j + 2 by ring, F_rec j, F1, one_pow] at this
      apply not_dvd_two_int hp hp2
      have key : (2 : ℤ) = -((F j + F (j + 1)) ^ 2 - 1) + F (j + 1) * (F j + 2 * F (j + 1)) := by
        linear_combination hcas
      rw [key]; exact dvd_add (dvd_neg.mpr h1) (dvd_mul_of_dvd_left hpb _)
  · rintro ⟨rfl, rfl, hb⟩
    have h3 := (F_even_iff _).mp hb
    have hj : (j + 1) % 6 = 3 := by
      have := Nat.not_even_iff_odd.mp hk; obtain ⟨r, hr⟩ := this; omega
    obtain ⟨c, d, hc, hd⟩ := ab4 j hj
    refine (dvd_all_win2_iff F _ _).mpr ⟨?_, fun n => by simpa using odd_D2_even F F_rec j hk hb n⟩
    exact ⟨4 * c * d + 2 * c + 2 * d + 1, by rw [F_W2, hc, hd]; ring⟩

lemma luc_sq_odd (j p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) (hk : ¬ Even (j + 1)) :
    (∀ n, (p : ℤ) ^ e ∣ win2 L (j + 1) n) ↔ (p = 2 ∧ e = 1 ∧ (2 : ℤ) ∣ F (j + 1)) := by
  have hcas := cas_odd j hk
  set a := F j with ha_def
  set b := F (j + 1) with hb_def
  have hW : win2 L (j + 1) 0 = 5 * a * b + 4 := by rw [L_W2]; linear_combination (-2) * hcas
  have hD0 : L (0 + (j + 1)) ^ 2 - L 0 ^ 2 = 5 * b ^ 2 - 8 := by
    rw [D2_shift L L_rec j 0, L0, L1]; linear_combination 4 * hcas
  have hD1 : L (1 + (j + 1)) ^ 2 - L 1 ^ 2 = 5 * a * b + 10 * b ^ 2 - 2 := by
    rw [D2_shift L L_rec j 1, L1, L2]; linear_combination hcas
  constructor
  · intro hall
    have hW0 := hall 0
    have hD := ((dvd_all_win2_iff L _ _).mp hall).2
    have d0 := dvd_trans (dvd_pow_self (p : ℤ) (show e ≠ 0 by omega)) (hD 0)
    have d1 := dvd_trans (dvd_pow_self (p : ℤ) (show e ≠ 0 by omega)) (hD 1)
    have w := dvd_trans (dvd_pow_self (p : ℤ) (show e ≠ 0 by omega)) hW0
    rw [hD0] at d0; rw [hD1] at d1; rw [hW] at w
    by_cases hp2 : p = 2
    · subst hp2
      have hb : (2 : ℤ) ∣ b := by
        have : (2 : ℤ) ∣ 5 * b ^ 2 := by
          have := dvd_add d0 (by norm_num : ((2 : ℕ) : ℤ) ∣ 8); simpa using this
        exact Int.prime_two.dvd_of_dvd_pow
          ((Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num) : IsCoprime (2 : ℤ) 5).dvd_of_dvd_mul_left this)
      refine ⟨rfl, ?_, hb⟩
      have h3 := (F_even_iff _).mp hb
      have hj : (j + 1) % 6 = 3 := by
        have := Nat.not_even_iff_odd.mp hk; obtain ⟨r, hr⟩ := this; omega
      obtain ⟨c, d, hc, hd⟩ := ab4 j hj
      refine (pow_two_dvd_iff_one' e he _ (10 * c * d + 5 * c + 5 * d + 3) ?_).mp
        (by exact_mod_cast hW0)
      rw [hW, ha_def, hb_def, hc, hd]; ring
    · exfalso
      have h10 : (p : ℤ) ∣ 10 := by
        have : (10 : ℤ) = -2 * (5 * b ^ 2 - 8) - (5 * a * b + 4) + (5 * a * b + 10 * b ^ 2 - 2) := by ring
        rw [this]; exact dvd_add (dvd_sub (dvd_mul_of_dvd_right d0 _) w) d1
      have hp5 : p = 5 := by
        have : p ∣ 10 := by exact_mod_cast h10
        rcases (Nat.Prime.dvd_mul hp).mp (show p ∣ 2 * 5 by simpa using this) with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
        · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h
      subst hp5
      have : (5 : ℤ) ∣ 8 := by
        have := dvd_sub (dvd_mul_of_dvd_left (dvd_refl (5 : ℤ)) (b ^ 2)) (by exact_mod_cast d0)
        simp at this
      norm_num at this
  · rintro ⟨rfl, rfl, hb⟩
    have h3 := (F_even_iff _).mp hb
    have hj : (j + 1) % 6 = 3 := by
      have := Nat.not_even_iff_odd.mp hk; obtain ⟨r, hr⟩ := this; omega
    obtain ⟨c, d, hc, hd⟩ := ab4 j hj
    refine (dvd_all_win2_iff L _ _).mpr ⟨?_, fun n => by simpa using odd_D2_even L L_rec j hk hb n⟩
    exact ⟨20 * c * d + 10 * c + 10 * d + 7, by
      simp only [pow_one]; rw [hW, ha_def, hb_def, hc, hd]; push_cast; ring⟩

/-- **Squares (Fibonacci).** `d` divides every sum of `k` consecutive Fibonacci
squares iff `d ∣ F_k` (even `k`) or `d ∣ gcd(2, F_k)` (odd `k`). -/
theorem fib_sq_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 2) ↔
      d ∣ (if Even k then Nat.fib k else Nat.gcd 2 (Nat.fib k)) := by
  rcases k with _ | j
  · simp
  apply pp_to_all
  intro p e hp he
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + (j + 1)), Nat.fib i ^ 2 : ℕ) : ℤ) = win2 F (j + 1) n := by
    intro n; simp [win2, F]
  have hcast : (∀ n, p ^ e ∣ ∑ i ∈ Finset.Ico n (n + (j + 1)), Nat.fib i ^ 2) ↔
      ∀ n, (p : ℤ) ^ e ∣ win2 F (j + 1) n := by
    constructor
    · intro hn n; rw [← hc]; exact_mod_cast hn n
    · intro hn n; have := hn n; rw [← hc] at this; exact_mod_cast this
  rw [hcast]
  by_cases hk : Even (j + 1)
  · rw [if_pos hk, fib_sq_even j p e hp he hk]; unfold F; constructor <;> intro h <;> exact_mod_cast h
  · rw [if_neg hk, fib_sq_odd j p e hp he hk, gcd2_iff p e _ hp he]; rfl

/-- **Squares (Lucas).** `d` divides every sum of `k` consecutive Lucas squares iff
`d ∣ 5F_k` (even `k`) or `d ∣ gcd(2, F_k)` (odd `k`). -/
theorem luc_sq_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), luc i ^ 2) ↔
      d ∣ (if Even k then 5 * Nat.fib k else Nat.gcd 2 (Nat.fib k)) := by
  rcases k with _ | j
  · simp
  apply pp_to_all
  intro p e hp he
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + (j + 1)), luc i ^ 2 : ℕ) : ℤ) = win2 L (j + 1) n := by
    intro n; simp [win2, L]
  have hcast : (∀ n, p ^ e ∣ ∑ i ∈ Finset.Ico n (n + (j + 1)), luc i ^ 2) ↔
      ∀ n, (p : ℤ) ^ e ∣ win2 L (j + 1) n := by
    constructor
    · intro hn n; rw [← hc]; exact_mod_cast hn n
    · intro hn n; have := hn n; rw [← hc] at this; exact_mod_cast this
  rw [hcast]
  by_cases hk : Even (j + 1)
  · rw [if_pos hk, luc_sq_even j p e hp he hk]; unfold F; constructor <;> intro h <;> exact_mod_cast h
  · rw [if_neg hk, luc_sq_odd j p e hp he hk, gcd2_iff p e _ hp he]; rfl

/-- **`𝒢⁶ = 𝒢² / 2^[6 ∣ k]` (Fibonacci).** -/
theorem fib_sixth_eq_sq (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 6) ↔
      d ∣ (if Even k then Nat.fib k else Nat.gcd 2 (Nat.fib k)) / 2 ^ (if 6 ∣ k then 1 else 0) := by
  rw [fib_sixth_gcd]
  by_cases hk : Even k
  · simp only [hk, if_true]
  · have h6 : ¬ 6 ∣ k := fun h => hk (by obtain ⟨r, hr⟩ := h; exact ⟨3 * r, by omega⟩)
    simp [hk, h6]

/-- **`𝒢⁶ = 𝒢² / 2^[6 ∣ k]` (Lucas).** -/
theorem luc_sixth_eq_sq (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), luc i ^ 6) ↔
      d ∣ (if Even k then 5 * Nat.fib k else Nat.gcd 2 (Nat.fib k)) / 2 ^ (if 6 ∣ k then 1 else 0) := by
  rw [luc_sixth_gcd]
  by_cases hk : Even k
  · simp only [hk, if_true]
  · have h6 : ¬ 6 ∣ k := fun h => hk (by obtain ⟨r, hr⟩ := h; exact ⟨3 * r, by omega⟩)
    simp [hk, h6]

end FibSixth

#print axioms FibSixth.fib_sixth_gcd
#print axioms FibSixth.luc_sixth_gcd
#print axioms FibSixth.fib_sq_gcd
#print axioms FibSixth.luc_sq_gcd
#print axioms FibSixth.fib_sixth_eq_sq
#print axioms FibSixth.luc_sixth_eq_sq

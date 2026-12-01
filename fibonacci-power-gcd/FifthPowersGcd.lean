import Mathlib

/-!
# The gcd of all sums of `k` consecutive fifth powers of Fibonacci (and Lucas) numbers

Main results (paper proof: `PROOF5.md`):

* `FibFifth.fib_fifth_gcd (k d : ℕ)`:
  `(∀ n, d ∣ ∑ i ∈ Ico n (n + k), fib i ^ 5) ↔
     d ∣ baseF k * 5 ^ [20 ∣ k] / (2 ^ [6 ∣ k] * 11 ^ [10 ∣ k])`,
  where `baseF k = gcd (fib (k+1) - 1) (fib (k+2) - 1)` is Guyer–Mbirika's `F(k)`.
* `FibFifth.luc_fifth_gcd`: the same for Lucas numbers, with `baseL k` and `5 ^ [4 ∣ k]`.
* `fib_fifth_exact`, `luc_fifth_exact`: the division is exact.

Here `[P]` is `if P then 1 else 0`. The statements hold for every `k` (for `k = 0` both sides
are trivially true). No `sorry`, no `native_decide`, no extra axioms (see `#print axioms` at the
end). Checked with Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`.

Author: Raidh Shaaz Waleed (GitHub: raidwaleed). Written with AI assistance (Claude).
-/

open Finset

namespace FibFifth

/-! ## Part 1: generic facts about sequences with `G (n+2) = G n + G (n+1)` over `ℤ` -/

/-- `Ψ(x,y)`, with `Ψ(y, x+y) − Ψ(x, y) = 22 x⁵`. -/
def Psi (x y : ℤ) : ℤ :=
  -15 * x ^ 5 + 30 * x ^ 4 * y + 20 * x ^ 3 * y ^ 2 - 30 * x ^ 2 * y ^ 3 - 5 * x * y ^ 4 + 7 * y ^ 5

/-- `(y+z)⁵ − y⁵ = z · Q(y,z)`. -/
def Q (y z : ℤ) : ℤ := 5 * y ^ 4 + 10 * y ^ 3 * z + 10 * y ^ 2 * z ^ 2 + 5 * y * z ^ 3 + z ^ 4

/-- The invariant `c(x,y) = y² − xy − x²`. -/
def cInv (x y : ℤ) : ℤ := y ^ 2 - x * y - x ^ 2

/-- The gradient of `Ψ` at `(y, y')`. -/
def gx (y y' : ℤ) : ℤ := -75 * y ^ 4 + 120 * y ^ 3 * y' + 60 * y ^ 2 * y' ^ 2 - 60 * y * y' ^ 3 - 5 * y' ^ 4
def gy (y y' : ℤ) : ℤ := 30 * y ^ 4 + 40 * y ^ 3 * y' - 90 * y ^ 2 * y' ^ 2 - 20 * y * y' ^ 3 + 35 * y' ^ 4

/-- Second-order remainders of `Ψ(y+z₀, y'+z₁) − Ψ(y, y')`. -/
def r00 (y yp z0 z1 : ℤ) : ℤ :=
  -150*y^3 + 180*y^2*yp - 150*y^2*z0 + 180*y^2*z1 + 60*y*yp^2 + 120*y*yp*z0 + 120*y*yp*z1
  - 75*y*z0^2 + 120*y*z0*z1 + 60*y*z1^2 - 30*yp^3 + 20*yp^2*z0 - 90*yp^2*z1 + 30*yp*z0^2
  + 40*yp*z0*z1 - 90*yp*z1^2 - 15*z0^3 + 30*z0^2*z1 + 20*z0*z1^2 - 30*z1^3
def r01 (y yp z1 : ℤ) : ℤ :=
  120*y^3 + 120*y^2*yp + 60*y^2*z1 - 180*y*yp^2 - 180*y*yp*z1 - 60*y*z1^2 - 20*yp^3
  - 30*yp^2*z1 - 20*yp*z1^2 - 5*z1^3
def r11 (y yp z1 : ℤ) : ℤ :=
  20*y^3 - 90*y^2*yp - 30*y^2*z1 - 30*y*yp^2 - 20*y*yp*z1 - 5*y*z1^2 + 70*yp^3 + 70*yp^2*z1
  + 35*yp*z1^2 + 7*z1^3

/-- Window of `k` consecutive fifth powers starting at `n`. -/
def win (G : ℕ → ℤ) (k n : ℕ) : ℤ := ∑ i ∈ Ico n (n + k), G i ^ 5

/-- `Zₙ = G(n+k) − G(n)`. -/
def Zs (G : ℕ → ℤ) (k n : ℕ) : ℤ := G (n + k) - G n

lemma dvd_congr_sub {m a b : ℤ} (h : m ∣ a - b) : m ∣ a ↔ m ∣ b :=
  ⟨fun h' => by simpa using dvd_sub h' h, fun h' => by simpa using dvd_add h h'⟩

lemma win_eq (G : ℕ → ℤ) (k n : ℕ) : win G k n = ∑ i ∈ range k, G (n + i) ^ 5 := by
  unfold win; rw [sum_Ico_eq_sum_range]; simp

lemma win_succ (G : ℕ → ℤ) (k n : ℕ) :
    win G k (n + 1) - win G k n = G (n + k) ^ 5 - G n ^ 5 := by
  rw [win_eq, win_eq, ← sum_sub_distrib]
  have h := sum_range_sub (fun i => G (n + i) ^ 5) k
  simp only [add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [show n + 1 + i = n + (i + 1) by ring]

/-- A modulus divides every window iff it divides the first window and every difference
`G(n+k)⁵ − G(n)⁵`. -/
lemma dvd_all_win_iff (G : ℕ → ℤ) (k : ℕ) (m : ℤ) :
    (∀ n, m ∣ win G k n) ↔ m ∣ win G k 0 ∧ ∀ n, m ∣ G (n + k) ^ 5 - G n ^ 5 := by
  constructor
  · intro h
    exact ⟨h 0, fun n => by rw [← win_succ]; exact dvd_sub (h _) (h _)⟩
  · rintro ⟨h0, hD⟩ n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have e : win G k (n + 1) = win G k n + (G (n + k) ^ 5 - G n ^ 5) := by
        have := win_succ G k n; linarith
      rw [e]; exact dvd_add ih (hD n)

lemma quint_diff (y z : ℤ) : (y + z) ^ 5 - y ^ 5 = z * Q y z := by unfold Q; ring

lemma D_eq (G : ℕ → ℤ) (k n : ℕ) : G (n + k) ^ 5 - G n ^ 5 = Zs G k n * Q (G n) (Zs G k n) := by
  rw [← quint_diff]; unfold Zs; ring_nf

lemma D_dvd_of_Z (G : ℕ → ℤ) (k : ℕ) (m : ℤ) (n : ℕ) (h : m ∣ Zs G k n) :
    m ∣ G (n + k) ^ 5 - G n ^ 5 := by
  rw [D_eq]; exact dvd_mul_of_dvd_left h _

lemma Zs_zero (G : ℕ → ℤ) (k : ℕ) : Zs G k 0 = G k - G 0 := by simp [Zs]
lemma Zs_one (G : ℕ → ℤ) (k : ℕ) : Zs G k 1 = G (k + 1) - G 1 := by simp [Zs, Nat.add_comm 1 k]

section Rec

variable (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
include hG

lemma sum_fifth (k : ℕ) :
    22 * ∑ i ∈ range k, G i ^ 5 = Psi (G k) (G (k + 1)) - Psi (G 0) (G 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, show k + 1 + 1 = k + 2 by ring, hG k]
    unfold Psi; ring

lemma win_zero (k : ℕ) : 22 * win G k 0 = Psi (G k) (G (k + 1)) - Psi (G 0) (G 1) := by
  rw [win_eq]; simpa using sum_fifth G hG k

lemma inv_k (k : ℕ) : cInv (G k) (G (k + 1)) = (-1) ^ k * cInv (G 0) (G 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by ring, hG k, pow_succ, mul_assoc, mul_comm (-1 : ℤ), ← mul_assoc,
      ← ih]
    unfold cInv; ring

lemma Z_rec (k n : ℕ) :
    G (n + 2 + k) - G (n + 2) = (G (n + k) - G n) + (G (n + 1 + k) - G (n + 1)) := by
  rw [show n + 2 + k = n + k + 2 by ring, show n + 1 + k = n + k + 1 by ring, hG (n + k), hG n]
  ring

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
    have e : G (r + P * q + P) - G r =
        (G (r + P * q + P) - G (r + P * q)) + (G (r + P * q) - G r) := by ring
    rw [e]; exact dvd_add h ih

lemma mod_reduce (P : ℕ) (m : ℤ) (h0 : m ∣ G (0 + P) - G 0) (h1 : m ∣ G (1 + P) - G 1)
    (k j : ℕ) : m ∣ G (k + j) - G (k % P + j) := by
  have h := period_mod G hG P m h0 h1 (k % P + j) (k / P)
  rwa [show k % P + j + P * (k / P) = k + j by have := Nat.mod_add_div k P; omega] at h

lemma lin3 (m : ℕ) : G (m + 3) = G m + 2 * G (m + 1) := by
  have h1 := hG m
  have h2 := hG (m + 1)
  rw [show m + 1 + 2 = m + 3 by ring, show m + 1 + 1 = m + 2 by ring] at h2
  linarith

lemma lin4 (m : ℕ) : G (m + 4) = 2 * G m + 3 * G (m + 1) := by
  have h1 := hG m
  have h3 := lin3 G hG m
  have h2 := hG (m + 2)
  rw [show m + 2 + 2 = m + 4 by ring, show m + 2 + 1 = m + 3 by ring] at h2
  linarith

lemma lin5 (m : ℕ) : G (m + 5) = 3 * G m + 5 * G (m + 1) := by
  have h3 := lin3 G hG m
  have h4 := lin4 G hG m
  have h2 := hG (m + 3)
  rw [show m + 3 + 2 = m + 5 by ring, show m + 3 + 1 = m + 4 by ring] at h2
  linarith

lemma Zs_two (k : ℕ) : Zs G k 2 = Zs G k 0 + Zs G k 1 := by
  have := Z_rec G hG k 0; simp only [Zs] at *; simpa using this

lemma dvd_Zs_all (k : ℕ) (m : ℤ) (h0 : m ∣ Zs G k 0) (h1 : m ∣ Zs G k 1) : ∀ n, m ∣ Zs G k n :=
  dvd_Z_of_dvd G hG k m h0 h1

/-- The exact first-window expansion around `(G 0, G 1)`. -/
lemma expand22 (k : ℕ) : 22 * win G k 0 =
    gx (G 0) (G 1) * Zs G k 0 + gy (G 0) (G 1) * Zs G k 1
      + Zs G k 0 * Zs G k 0 * r00 (G 0) (G 1) (Zs G k 0) (Zs G k 1)
      + Zs G k 0 * Zs G k 1 * r01 (G 0) (G 1) (Zs G k 1)
      + Zs G k 1 * Zs G k 1 * r11 (G 0) (G 1) (Zs G k 1) := by
  have hx : G k = G 0 + Zs G k 0 := by rw [Zs_zero]; ring
  have hx' : G (k + 1) = G 1 + Zs G k 1 := by rw [Zs_one]; ring
  rw [win_zero G hG, hx, hx']
  unfold Psi gx gy r00 r01 r11; ring

/-- The coefficient argument (generic part): determinant `150`. -/
lemma coef (k : ℕ) (q : ℤ) (hq : IsCoprime q 150) (hD : ∀ n, q ∣ G (n + k) ^ 5 - G n ^ 5) :
    q ∣ G k * G (k + 1) ^ 4 - G 0 * G 1 ^ 4 := by
  have v2 : G 2 = G 0 + G 1 := by simpa using hG 0
  have v3 : G 3 = G 0 + 2 * G 1 := by simpa using lin3 G hG 0
  have v4 : G 4 = 2 * G 0 + 3 * G 1 := by simpa using lin4 G hG 0
  have v5 : G 5 = 3 * G 0 + 5 * G 1 := by simpa using lin5 G hG 0
  obtain ⟨c0, h0⟩ := hD 0
  obtain ⟨c1, h1⟩ := hD 1
  obtain ⟨c2, h2⟩ := hD 2
  obtain ⟨c3, h3⟩ := hD 3
  obtain ⟨c4, h4⟩ := hD 4
  obtain ⟨c5, h5⟩ := hD 5
  rw [zero_add] at h0
  rw [Nat.add_comm 1 k] at h1
  rw [Nat.add_comm 2 k, hG k, v2] at h2
  rw [Nat.add_comm 3 k, lin3 G hG k, v3] at h3
  rw [Nat.add_comm 4 k, lin4 G hG k, v4] at h4
  rw [Nat.add_comm 5 k, lin5 G hG k, v5] at h5
  have key : 150 * (G k * G (k + 1) ^ 4 - G 0 * G 1 ^ 4) =
      q * (6 * c0 - 185 * c1 - 90 * c2 + 90 * c3 + 15 * c4 - 2 * c5) := by
    linear_combination 6 * h0 - 185 * h1 - 90 * h2 + 90 * h3 + 15 * h4 - 2 * h5
  exact hq.dvd_of_dvd_mul_left ⟨_, key⟩

end Rec

/-! ## Local lemmas -/

lemma int_dvd_iff_zmod (p : ℕ) [NeZero p] (a : ℤ) : (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm

lemma coprime_pow_of_not_dvd {p : ℤ} (hp : Prime p) {a : ℤ} (h : ¬ p ∣ a) (e : ℕ) :
    IsCoprime (p ^ e) a :=
  ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr h).pow_left

lemma prime_five : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
lemma prime_eleven : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

lemma Q_not_two (y z : ℤ) (hy : ¬ (2 : ℤ) ∣ y) : ¬ (2 : ℤ) ∣ Q y z := by
  have key : ∀ a b : ZMod 2, a ≠ 0 →
      5 * a ^ 4 + 10 * a ^ 3 * b + 10 * a ^ 2 * b ^ 2 + 5 * a * b ^ 3 + b ^ 4 ≠ 0 := by decide
  have hy' : ((y : ℤ) : ZMod 2) ≠ 0 := fun h => hy (by exact_mod_cast (int_dvd_iff_zmod 2 y).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 2 _).mp (by exact_mod_cast h)
  unfold Q at h'; push_cast at h'
  exact key _ _ hy' h'

lemma Q_not_three (y z : ℤ) (hy : ¬ (3 : ℤ) ∣ y) : ¬ (3 : ℤ) ∣ Q y z := by
  have key : ∀ a b : ZMod 3, a ≠ 0 →
      5 * a ^ 4 + 10 * a ^ 3 * b + 10 * a ^ 2 * b ^ 2 + 5 * a * b ^ 3 + b ^ 4 ≠ 0 := by decide
  have hy' : ((y : ℤ) : ZMod 3) ≠ 0 := fun h => hy (by exact_mod_cast (int_dvd_iff_zmod 3 y).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 3 _).mp (by exact_mod_cast h)
  unfold Q at h'; push_cast at h'
  exact key _ _ hy' h'

lemma zQ_not_five (y z : ℤ) (hz : ¬ (5 : ℤ) ∣ z) : ¬ (5 : ℤ) ∣ z * Q y z := by
  have key : ∀ a b : ZMod 5, b ≠ 0 →
      b * (5 * a ^ 4 + 10 * a ^ 3 * b + 10 * a ^ 2 * b ^ 2 + 5 * a * b ^ 3 + b ^ 4) ≠ 0 := by
    decide
  have hz' : ((z : ℤ) : ZMod 5) ≠ 0 := fun h => hz (by exact_mod_cast (int_dvd_iff_zmod 5 z).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 5 _).mp (by exact_mod_cast h)
  unfold Q at h'; push_cast at h'
  exact key _ _ hz' h'

lemma R_not_five (y t : ℤ) (hy : ¬ (5 : ℤ) ∣ y) :
    ¬ (5 : ℤ) ∣ y ^ 4 + 10 * y ^ 3 * t + 50 * y ^ 2 * t ^ 2 + 125 * y * t ^ 3 + 125 * t ^ 4 := by
  have key : ∀ a b : ZMod 5, a ≠ 0 →
      a ^ 4 + 10 * a ^ 3 * b + 50 * a ^ 2 * b ^ 2 + 125 * a * b ^ 3 + 125 * b ^ 4 ≠ 0 := by decide
  have hy' : ((y : ℤ) : ZMod 5) ≠ 0 := fun h => hy (by exact_mod_cast (int_dvd_iff_zmod 5 y).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 5 _).mp (by exact_mod_cast h)
  push_cast at h'
  exact key _ _ hy' h'

/-- (V2) -/
lemma V2 (y z : ℤ) (hy : ¬ (2 : ℤ) ∣ y) (e : ℕ) (h : (2 : ℤ) ^ e ∣ z * Q y z) : (2 : ℤ) ^ e ∣ z :=
  (coprime_pow_of_not_dvd Int.prime_two (Q_not_two y z hy) e).dvd_of_dvd_mul_right h

/-- (V3) -/
lemma V3 (y z : ℤ) (hy : ¬ (3 : ℤ) ∣ y) (e : ℕ) (h : (3 : ℤ) ^ e ∣ z * Q y z) : (3 : ℤ) ^ e ∣ z :=
  (coprime_pow_of_not_dvd Int.prime_three (Q_not_three y z hy) e).dvd_of_dvd_mul_right h

/-- (V5): the gain at `5`. -/
lemma V5 (y z : ℤ) (hy : ¬ (5 : ℤ) ∣ y) (e : ℕ) (he : 1 ≤ e) (h : (5 : ℤ) ^ e ∣ z * Q y z) :
    (5 : ℤ) ∣ z ∧ (5 : ℤ) ^ (e - 1) ∣ z := by
  have h5 : (5 : ℤ) ∣ z * Q y z := dvd_trans (dvd_pow_self 5 (by omega)) h
  have hz : (5 : ℤ) ∣ z := by
    by_contra hz; exact zQ_not_five y z hz h5
  refine ⟨hz, ?_⟩
  obtain ⟨t, rfl⟩ := hz
  have e25 : 5 * t * Q y (5 * t) =
      5 * (5 * t) * (y ^ 4 + 10 * y ^ 3 * t + 50 * y ^ 2 * t ^ 2 + 125 * y * t ^ 3 + 125 * t ^ 4) := by
    unfold Q; ring
  rw [e25] at h
  have h2 := (coprime_pow_of_not_dvd prime_five (R_not_five y t hy) e).dvd_of_dvd_mul_right h
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ, mul_comm _ (5 : ℤ)] at h2
  simpa using (mul_dvd_mul_iff_left (by norm_num : (5 : ℤ) ≠ 0)).mp h2

lemma five_dvd_Q (y z : ℤ) (hz : (5 : ℤ) ∣ z) : (5 : ℤ) ∣ Q y z := by
  obtain ⟨t, rfl⟩ := hz
  exact ⟨y ^ 4 + 10 * y ^ 3 * t + 50 * y ^ 2 * t ^ 2 + 125 * y * t ^ 3 + 125 * t ^ 4, by unfold Q; ring⟩

lemma pow_sq_dvd (r : ℤ) (e : ℕ) (he : 1 ≤ e) {a b : ℤ} (ha : r ^ e ∣ a) (hb : r ^ e ∣ b) :
    r ^ (e + 1) ∣ a * b :=
  dvd_trans (pow_dvd_pow r (by omega : e + 1 ≤ e + e)) (by rw [pow_add]; exact mul_dvd_mul ha hb)

lemma isCoprime_prime_of_ne {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r) (e f : ℕ) :
    IsCoprime ((p : ℤ) ^ e) ((r : ℤ) ^ f) :=
  (Nat.Coprime.isCoprime ((Nat.coprime_primes hp hr).mpr hne)).pow

lemma dvd_mul_cop {A B X : ℤ} (hAB : IsCoprime A B) (hB : B ∣ X) : A * B ∣ X ↔ A ∣ X :=
  ⟨fun h => dvd_trans (dvd_mul_right _ _) h, fun h => hAB.mul_dvd h hB⟩

lemma dvd_mul_cop_right {A C X : ℤ} (h : IsCoprime A C) : A ∣ X * C ↔ A ∣ X :=
  ⟨h.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

/-! ## Part 2: the prime-by-prime analysis -/

section Seeds

variable (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ)
include hG

/-- Every modulus dividing `Z₀, Z₁` divides `22 · W₀`. -/
lemma dvd_22win_of (m : ℤ) (h0 : m ∣ Zs G k 0) (h1 : m ∣ Zs G k 1) : m ∣ 22 * win G k 0 := by
  rw [expand22 G hG]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0 _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0 _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _)

lemma windows_of_dvd_Z (q : ℤ) (hq : IsCoprime q 22) (h0 : q ∣ Zs G k 0) (h1 : q ∣ Zs G k 1) :
    ∀ n, q ∣ win G k n :=
  (dvd_all_win_iff G k q).mpr ⟨hq.dvd_of_dvd_mul_left (dvd_22win_of G hG k q h0 h1),
    fun n => D_dvd_of_Z G k q n (dvd_Zs_all G hG k q h0 h1 n)⟩

/-- The gain at `5`: if `5 ∣ Z₀, Z₁` and `5^f ∣ Z₀, Z₁` then `5^(f+1)` divides every window. -/
lemma windows_five (f : ℕ) (h50 : (5 : ℤ) ∣ Zs G k 0) (h51 : (5 : ℤ) ∣ Zs G k 1)
    (hf0 : (5 : ℤ) ^ f ∣ Zs G k 0) (hf1 : (5 : ℤ) ^ f ∣ Zs G k 1) :
    ∀ n, (5 : ℤ) ^ (f + 1) ∣ win G k n := by
  have g5x : (5 : ℤ) ∣ gx (G 0) (G 1) :=
    ⟨-15 * G 0 ^ 4 + 24 * G 0 ^ 3 * G 1 + 12 * G 0 ^ 2 * G 1 ^ 2 - 12 * G 0 * G 1 ^ 3 - G 1 ^ 4,
      by unfold gx; ring⟩
  have g5y : (5 : ℤ) ∣ gy (G 0) (G 1) :=
    ⟨6 * G 0 ^ 4 + 8 * G 0 ^ 3 * G 1 - 18 * G 0 ^ 2 * G 1 ^ 2 - 4 * G 0 * G 1 ^ 3 + 7 * G 1 ^ 4,
      by unfold gy; ring⟩
  have s00 : (5 : ℤ) ^ (f + 1) ∣ Zs G k 0 * Zs G k 0 := by rw [pow_succ]; exact mul_dvd_mul hf0 h50
  have s01 : (5 : ℤ) ^ (f + 1) ∣ Zs G k 0 * Zs G k 1 := by rw [pow_succ]; exact mul_dvd_mul hf0 h51
  have s11 : (5 : ℤ) ^ (f + 1) ∣ Zs G k 1 * Zs G k 1 := by rw [pow_succ]; exact mul_dvd_mul hf1 h51
  refine (dvd_all_win_iff G k _).mpr ⟨?_, fun n => ?_⟩
  · have cop : IsCoprime ((5 : ℤ) ^ (f + 1)) 22 :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)).pow_left
    apply cop.dvd_of_dvd_mul_left
    rw [expand22 G hG]
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) (dvd_mul_of_dvd_left s00 _))
      (dvd_mul_of_dvd_left s01 _)) (dvd_mul_of_dvd_left s11 _)
    · rw [pow_succ, mul_comm (5 ^ f) 5]; exact mul_dvd_mul g5x hf0
    · rw [pow_succ, mul_comm (5 ^ f) 5]; exact mul_dvd_mul g5y hf1
  · rw [D_eq, pow_succ]
    exact mul_dvd_mul (dvd_Zs_all G hG k _ hf0 hf1 n)
      (five_dvd_Q _ _ (dvd_Zs_all G hG k 5 h50 h51 n))

/-- Lemma 7 (the `2`-adic first window). -/
lemma two_adic_W0 (e : ℕ) (he : 1 ≤ e) (h0 : (2 : ℤ) ^ e ∣ Zs G k 0) (h1 : (2 : ℤ) ^ e ∣ Zs G k 1)
    (ha0 : (2 : ℤ) ∣ gx (G 0) (G 1) - 1) (ha1 : (2 : ℤ) ∣ gy (G 0) (G 1) - 1) :
    (2 : ℤ) ^ e ∣ win G k 0 ↔ (2 : ℤ) ^ (e + 1) ∣ Zs G k 0 + Zs G k 1 := by
  have step : (2 : ℤ) ^ e ∣ win G k 0 ↔ (2 : ℤ) ^ (e + 1) ∣ 22 * win G k 0 := by
    have c11 : IsCoprime ((2 : ℤ) ^ e) 11 := (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)).pow_left
    rw [show (22 : ℤ) * win G k 0 = 2 * (win G k 0 * 11) by ring, pow_succ, mul_comm _ (2 : ℤ),
      mul_dvd_mul_iff_left (by norm_num), dvd_mul_cop_right c11]
  rw [step]
  apply dvd_congr_sub
  rw [expand22 G hG]
  have key : gx (G 0) (G 1) * Zs G k 0 + gy (G 0) (G 1) * Zs G k 1
      + Zs G k 0 * Zs G k 0 * r00 (G 0) (G 1) (Zs G k 0) (Zs G k 1)
      + Zs G k 0 * Zs G k 1 * r01 (G 0) (G 1) (Zs G k 1)
      + Zs G k 1 * Zs G k 1 * r11 (G 0) (G 1) (Zs G k 1) - (Zs G k 0 + Zs G k 1) =
      (gx (G 0) (G 1) - 1) * Zs G k 0 + (gy (G 0) (G 1) - 1) * Zs G k 1
      + Zs G k 0 * Zs G k 0 * r00 (G 0) (G 1) (Zs G k 0) (Zs G k 1)
      + Zs G k 0 * Zs G k 1 * r01 (G 0) (G 1) (Zs G k 1)
      + Zs G k 1 * Zs G k 1 * r11 (G 0) (G 1) (Zs G k 1) := by ring
  rw [key]
  have l0 : (2 : ℤ) ^ (e + 1) ∣ (gx (G 0) (G 1) - 1) * Zs G k 0 := by
    rw [pow_succ, mul_comm _ (2 : ℤ)]; exact mul_dvd_mul ha0 h0
  have l1 : (2 : ℤ) ^ (e + 1) ∣ (gy (G 0) (G 1) - 1) * Zs G k 1 := by
    rw [pow_succ, mul_comm _ (2 : ℤ)]; exact mul_dvd_mul ha1 h1
  exact dvd_add (dvd_add (dvd_add (dvd_add l0 l1)
    (dvd_mul_of_dvd_left (pow_sq_dvd 2 e he h0 h0) _))
    (dvd_mul_of_dvd_left (pow_sq_dvd 2 e he h0 h1) _))
    (dvd_mul_of_dvd_left (pow_sq_dvd 2 e he h1 h1) _)

/-- The linearised invariant: for even `k`, `(−G₁ − 2G₀) Z₀ + (2G₁ − G₀) Z₁` equals a quadratic
in `Z₀, Z₁`. -/
lemma inv_lin (hk : Even k) : (-G 1 - 2 * G 0) * Zs G k 0 + (2 * G 1 - G 0) * Zs G k 1 =
    -(Zs G k 1 * Zs G k 1 - Zs G k 0 * Zs G k 1 - Zs G k 0 * Zs G k 0) := by
  have hinv := inv_k G hG k
  rw [hk.neg_one_pow, one_mul] at hinv
  have hx : G k = G 0 + Zs G k 0 := by rw [Zs_zero]; ring
  have hx' : G (k + 1) = G 1 + Zs G k 1 := by rw [Zs_one]; ring
  rw [hx, hx'] at hinv
  unfold cInv at hinv; linear_combination hinv

/-- Lemma 8. -/
lemma two_adic_Z0 (e : ℕ) (he : 1 ≤ e) (hk : Even k) (h0 : (2 : ℤ) ^ e ∣ Zs G k 0)
    (h1 : (2 : ℤ) ^ e ∣ Zs G k 1) (hb0 : ¬ (2 : ℤ) ∣ -G 1 - 2 * G 0) (hb1 : (2 : ℤ) ∣ 2 * G 1 - G 0) :
    (2 : ℤ) ^ (e + 1) ∣ Zs G k 0 := by
  have key : (-G 1 - 2 * G 0) * Zs G k 0 =
      -((2 * G 1 - G 0) * Zs G k 1 + (Zs G k 1 * Zs G k 1 - Zs G k 0 * Zs G k 1 - Zs G k 0 * Zs G k 0)) := by
    linear_combination inv_lin G hG k hk
  have hd : (2 : ℤ) ^ (e + 1) ∣ (-G 1 - 2 * G 0) * Zs G k 0 := by
    rw [key]
    refine dvd_neg.mpr (dvd_add ?_ (dvd_sub (dvd_sub ?_ ?_) ?_))
    · rw [pow_succ, mul_comm _ (2 : ℤ)]; exact mul_dvd_mul hb1 h1
    · exact pow_sq_dvd 2 e he h1 h1
    · exact pow_sq_dvd 2 e he h0 h1
    · exact pow_sq_dvd 2 e he h0 h0
  exact (coprime_pow_of_not_dvd Int.prime_two hb0 (e + 1)).dvd_of_dvd_mul_left hd

/-- The `11`-adic lemma (the loss at `11`). -/
lemma eleven_adic (e : ℕ) (he : 1 ≤ e) (hk : Even k) (h0 : (11 : ℤ) ^ e ∣ Zs G k 0)
    (h1 : (11 : ℤ) ^ e ∣ Zs G k 1)
    (hdet : ¬ (11 : ℤ) ∣ gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0))
    (hW : (11 : ℤ) ^ e ∣ win G k 0) :
    (11 : ℤ) ^ (e + 1) ∣ Zs G k 0 ∧ (11 : ℤ) ^ (e + 1) ∣ Zs G k 1 := by
  set u := gx (G 0) (G 1) * Zs G k 0 + gy (G 0) (G 1) * Zs G k 1 with hu
  set w := (-G 1 - 2 * G 0) * Zs G k 0 + (2 * G 1 - G 0) * Zs G k 1 with hw
  have h22 : (11 : ℤ) ^ (e + 1) ∣ 22 * win G k 0 := by
    rw [pow_succ, show (22 : ℤ) * win G k 0 = win G k 0 * 2 * 11 by ring]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hW _) dvd_rfl
  have hu' : (11 : ℤ) ^ (e + 1) ∣ u := by
    have hq : (11 : ℤ) ^ (e + 1) ∣ Zs G k 0 * Zs G k 0 * r00 (G 0) (G 1) (Zs G k 0) (Zs G k 1)
        + Zs G k 0 * Zs G k 1 * r01 (G 0) (G 1) (Zs G k 1)
        + Zs G k 1 * Zs G k 1 * r11 (G 0) (G 1) (Zs G k 1) :=
      dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_sq_dvd 11 e he h0 h0) _)
        (dvd_mul_of_dvd_left (pow_sq_dvd 11 e he h0 h1) _))
        (dvd_mul_of_dvd_left (pow_sq_dvd 11 e he h1 h1) _)
    have e22 : 22 * win G k 0 - (Zs G k 0 * Zs G k 0 * r00 (G 0) (G 1) (Zs G k 0) (Zs G k 1)
        + Zs G k 0 * Zs G k 1 * r01 (G 0) (G 1) (Zs G k 1)
        + Zs G k 1 * Zs G k 1 * r11 (G 0) (G 1) (Zs G k 1)) = u := by
      rw [expand22 G hG, hu]; ring
    rw [← e22]; exact dvd_sub h22 hq
  have hw' : (11 : ℤ) ^ (e + 1) ∣ w := by
    rw [hw, inv_lin G hG k hk]
    exact dvd_neg.mpr (dvd_sub (dvd_sub (pow_sq_dvd 11 e he h1 h1) (pow_sq_dvd 11 e he h0 h1))
      (pow_sq_dvd 11 e he h0 h0))
  have cop := coprime_pow_of_not_dvd prime_eleven hdet (e + 1)
  constructor
  · apply cop.dvd_of_dvd_mul_left
    have : (gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0)) * Zs G k 0 =
        (2 * G 1 - G 0) * u - gy (G 0) (G 1) * w := by rw [hu, hw]; ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hu' _) (dvd_mul_of_dvd_right hw' _)
  · apply cop.dvd_of_dvd_mul_left
    have : (gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0)) * Zs G k 1 =
        gx (G 0) (G 1) * w - (-G 1 - 2 * G 0) * u := by rw [hu, hw]; ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hw' _) (dvd_mul_of_dvd_right hu' _)

end Seeds

/-- The generic prime-power theorem, with the sequence-specific facts as hypotheses.
`j = [6 ∣ k]`, `l = [10 ∣ k]`, and `i = [c]` where `5 ∣ g ↔ c`. -/
theorem pp_main (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ) (g : ℤ) (c : Prop)
    [Decidable c]
    (hg : ∀ m, m ∣ g ↔ m ∣ Zs G k 0 ∧ m ∣ Zs G k 1)
    (hbig : ∀ p e : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → 1 ≤ e →
      (∀ n, (p : ℤ) ^ e ∣ G (n + k) ^ 5 - G n ^ 5) → (p : ℤ) ^ e ∣ g)
    (h5 : ∀ e : ℕ, 1 ≤ e → (∀ n, (5 : ℤ) ^ e ∣ G (n + k) ^ 5 - G n ^ 5) →
      (5 : ℤ) ∣ g ∧ (5 : ℤ) ^ (e - 1) ∣ g)
    (h2 : ∀ e : ℕ, (∀ n, (2 : ℤ) ^ e ∣ G (n + k) ^ 5 - G n ^ 5) → (2 : ℤ) ^ e ∣ g)
    (L2 : (2 : ℤ) ∣ g ↔ 3 ∣ k) (L5 : (5 : ℤ) ∣ g ↔ c) (L11 : (11 : ℤ) ∣ g ↔ 10 ∣ k)
    (L4 : k % 6 = 3 → ¬ (4 : ℤ) ∣ Zs G k 0 ∧ (4 : ℤ) ∣ Zs G k 0 + Zs G k 1)
    (ha0 : (2 : ℤ) ∣ gx (G 0) (G 1) - 1) (ha1 : (2 : ℤ) ∣ gy (G 0) (G 1) - 1)
    (hb0 : ¬ (2 : ℤ) ∣ -G 1 - 2 * G 0) (hb1 : (2 : ℤ) ∣ 2 * G 1 - G 0)
    (hdet : ¬ (11 : ℤ) ∣ gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0))
    (p e : ℕ) (hp : p.Prime) :
    (∀ n, (p : ℤ) ^ e ∣ win G k n) ↔
      (p : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) ∣
        g * 5 ^ (if c then 1 else 0) := by
  have h2j : (2 : ℤ) ^ (if 6 ∣ k then 1 else 0) ∣ g := by
    split_ifs with h6
    · simpa using L2.mpr (dvd_trans (by norm_num) h6)
    · simp
  have h11l : (11 : ℤ) ^ (if 10 ∣ k then 1 else 0) ∣ g := by
    split_ifs with h10
    · simpa using L11.mpr h10
    · simp
  have cop2_11 : ∀ a b : ℕ, IsCoprime ((2 : ℤ) ^ a) ((11 : ℤ) ^ b) := fun a b => by
    exact_mod_cast isCoprime_prime_of_ne Nat.prime_two (by norm_num : Nat.Prime 11) (by norm_num) a b
  have cop2_5 : ∀ a b : ℕ, IsCoprime ((2 : ℤ) ^ a) ((5 : ℤ) ^ b) := fun a b => by
    exact_mod_cast isCoprime_prime_of_ne Nat.prime_two (by norm_num : Nat.Prime 5) (by norm_num) a b
  have cop11_5 : ∀ a b : ℕ, IsCoprime ((11 : ℤ) ^ a) ((5 : ℤ) ^ b) := fun a b => by
    exact_mod_cast isCoprime_prime_of_ne (by norm_num : Nat.Prime 11) (by norm_num : Nat.Prime 5)
      (by norm_num) a b
  have hM : (2 : ℤ) ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) ∣ g :=
    (cop2_11 _ _).mul_dvd h2j h11l
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero, one_mul, isUnit_one, IsUnit.dvd, implies_true, true_iff]
    exact dvd_mul_of_dvd_left hM _
  have hW := dvd_all_win_iff G k
  by_cases hp2 : p = 2
  · subst hp2
    push_cast
    have hR : (2 : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) ∣
        g * 5 ^ (if c then 1 else 0) ↔ (2 : ℤ) ^ e * 2 ^ (if 6 ∣ k then 1 else 0) ∣ g := by
      rw [← mul_assoc, ← pow_add, dvd_mul_cop (cop2_11 _ _) (dvd_mul_of_dvd_left h11l _)]
      exact dvd_mul_cop_right (cop2_5 _ _)
    rw [hR, hW]
    constructor
    · rintro ⟨hW0, hD⟩
      have hg2 := (hg _).mp (h2 e hD)
      have h7 := (two_adic_W0 G hG k e he hg2.1 hg2.2 ha0 ha1).mp hW0
      rcases Nat.even_or_odd k with hk | hk
      · have hz0 := two_adic_Z0 G hG k e he hk hg2.1 hg2.2 hb0 hb1
        have hz1 : (2 : ℤ) ^ (e + 1) ∣ Zs G k 1 := by simpa using dvd_sub h7 hz0
        have hge : (2 : ℤ) ^ (e + 1) ∣ g := (hg _).mpr ⟨hz0, hz1⟩
        have h3k : 3 ∣ k := L2.mp (dvd_trans (dvd_pow_self 2 (by omega)) hge)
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
        have h3k : 3 ∣ k := L2.mp (dvd_trans (dvd_pow_self 2 (by omega)) hR')
        have hk6 : k % 6 = 3 := by omega
        obtain ⟨hn4, h4⟩ := L4 hk6
        have he1 : e = 1 := by
          by_contra hne
          exact hn4 (dvd_trans (by
            rw [show (4 : ℤ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)) hz.1)
        subst he1
        exact ⟨(two_adic_W0 G hG k 1 le_rfl hz.1 hz.2 ha0 ha1).mpr (by simpa using h4),
          fun n => D_dvd_of_Z G k _ n (dvd_Zs_all G hG k _ hz.1 hz.2 n)⟩
  by_cases hp11 : p = 11
  · subst hp11
    push_cast
    have hR : (11 : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) ∣
        g * 5 ^ (if c then 1 else 0) ↔ (11 : ℤ) ^ e * 11 ^ (if 10 ∣ k then 1 else 0) ∣ g := by
      rw [show (11 : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) =
          (11 : ℤ) ^ (e + (if 10 ∣ k then 1 else 0)) * 2 ^ (if 6 ∣ k then 1 else 0) by ring,
        dvd_mul_cop ((cop2_11 _ _).symm) (dvd_mul_of_dvd_left h2j _), pow_add]
      exact dvd_mul_cop_right (by rw [← pow_add]; exact cop11_5 _ _)
    rw [hR, hW]
    constructor
    · rintro ⟨hW0, hD⟩
      have hge := hbig 11 e (by norm_num) (by norm_num) (by norm_num) he (by exact_mod_cast hD)
      have h10 : 10 ∣ k := L11.mp (dvd_trans (dvd_pow_self 11 (by omega)) hge)
      have hz := (hg _).mp hge
      have hk : Even k := by obtain ⟨r, hr⟩ := h10; exact ⟨5 * r, by omega⟩
      obtain ⟨a0, a1⟩ := eleven_adic G hG k e he hk hz.1 hz.2 hdet hW0
      simpa [h10, pow_succ] using (hg _).mpr ⟨a0, a1⟩
    · intro hR'
      by_cases h10 : 10 ∣ k
      · simp only [h10, if_true, pow_one] at hR'
        rw [← pow_succ] at hR'
        have hz := (hg _).mp hR'
        have he' : (11 : ℤ) ^ e ∣ (11 : ℤ) ^ (e + 1) := pow_dvd_pow 11 (by omega)
        have hz0 := dvd_trans he' hz.1
        have hz1 := dvd_trans he' hz.2
        refine ⟨?_, fun n => D_dvd_of_Z G k _ n (dvd_Zs_all G hG k _ hz0 hz1 n)⟩
        have h22 := dvd_22win_of G hG k _ hz.1 hz.2
        rw [pow_succ, show (22 : ℤ) * win G k 0 = 2 * win G k 0 * 11 by ring] at h22
        have h2w := (mul_dvd_mul_iff_right (by norm_num : (11 : ℤ) ≠ 0)).mp h22
        exact (coprime_pow_of_not_dvd prime_eleven (by norm_num) e).dvd_of_dvd_mul_left h2w
      · simp only [h10, if_false, pow_zero, mul_one] at hR'
        exact absurd (L11.mp (dvd_trans (dvd_pow_self 11 (by omega)) hR')) h10
  by_cases hp5 : p = 5
  · subst hp5
    push_cast
    have hR : (5 : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) ∣
        g * 5 ^ (if c then 1 else 0) ↔ (5 : ℤ) ^ e ∣ g * 5 ^ (if c then 1 else 0) := by
      exact dvd_mul_cop (IsCoprime.mul_right (cop2_5 _ _).symm (cop11_5 _ _).symm)
        (dvd_mul_of_dvd_left hM _)
    rw [hR]
    constructor
    · intro hall
      have hD := ((hW _).mp hall).2
      obtain ⟨h5g, h5e⟩ := h5 e he hD
      have hc := L5.mp h5g
      simp only [hc, if_true, pow_one]
      rw [show e = (e - 1) + 1 by omega, pow_succ]
      exact mul_dvd_mul h5e dvd_rfl
    · intro hR'
      by_cases hc : c
      · simp only [hc, if_true, pow_one] at hR'
        have h5g := L5.mpr hc
        rw [show e = (e - 1) + 1 by omega, pow_succ] at hR'
        have h5e : (5 : ℤ) ^ (e - 1) ∣ g := (mul_dvd_mul_iff_right (by norm_num)).mp hR'
        have hz5 := (hg _).mp h5g
        have hz := (hg _).mp h5e
        have hall := windows_five G hG k (e - 1) hz5.1 hz5.2 hz.1 hz.2
        rwa [show e - 1 + 1 = e by omega] at hall
      · simp only [hc, if_false, pow_zero, mul_one] at hR'
        exact absurd (L5.mp (dvd_trans (dvd_pow_self 5 (by omega)) hR')) hc
  -- every other prime: no loss, no gain
  have hR : (p : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) ∣
      g * 5 ^ (if c then 1 else 0) ↔ (p : ℤ) ^ e ∣ g := by
    have cp2 : IsCoprime ((p : ℤ) ^ e) ((2 : ℤ) ^ (if 6 ∣ k then 1 else 0)) := by
      exact_mod_cast isCoprime_prime_of_ne hp Nat.prime_two hp2 _ _
    have cp11 : IsCoprime ((p : ℤ) ^ e) ((11 : ℤ) ^ (if 10 ∣ k then 1 else 0)) := by
      exact_mod_cast isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 11) hp11 _ _
    have cp5 : IsCoprime ((p : ℤ) ^ e) ((5 : ℤ) ^ (if c then 1 else 0)) := by
      exact_mod_cast isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 5) hp5 _ _
    rw [dvd_mul_cop (cp2.mul_right cp11) (dvd_mul_of_dvd_left hM _)]
    exact dvd_mul_cop_right cp5
  rw [hR]
  constructor
  · intro hall
    exact hbig p e hp hp2 hp5 he ((hW _).mp hall).2
  · intro hpg
    have hz := (hg _).mp hpg
    have cop : IsCoprime ((p : ℤ) ^ e) 22 := by
      have := IsCoprime.mul_right
        (isCoprime_prime_of_ne hp Nat.prime_two hp2 e 1)
        (isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 11) hp11 e 1)
      norm_num at this; exact this
    exact windows_of_dvd_Z G hG k _ cop hz.1 hz.2

/-- From the prime-power statement to every divisor `d` (natural-number form). -/
theorem nat_main (S : ℕ → ℕ) (b M N : ℕ) (hMpos : 0 < M)
    (hS : ∀ p e : ℕ, p.Prime → ((∀ n, p ^ e ∣ S n) ↔ p ^ e * M ∣ b * N))
    (hdiv : M ∣ b * N) (d : ℕ) :
    (∀ n, d ∣ S n) ↔ d ∣ b * N / M := by
  have hN : ∀ p e : ℕ, p ^ e ∣ b * N / M ↔ p ^ e * M ∣ b * N := by
    intro p e
    conv_rhs => rw [← Nat.div_mul_cancel hdiv]
    exact (Nat.mul_dvd_mul_iff_right hMpos).symm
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

lemma not_dvd_two {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e) :
    ¬ (p : ℤ) ^ e ∣ 2 := by
  intro h
  have h' : (p : ℤ) ∣ ((2 : ℕ) : ℤ) :=
    dvd_trans (dvd_pow_self (p : ℤ) (show e ≠ 0 by omega)) (by simpa using h)
  exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h'))

lemma coprime_150 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (e : ℕ) :
    IsCoprime ((p : ℤ) ^ e) 150 := by
  have a := isCoprime_prime_of_ne hp Nat.prime_two h2 e 1
  have b := isCoprime_prime_of_ne hp Nat.prime_three h3 e 1
  have c := isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 5) h5 e 2
  have := (a.mul_right b).mul_right c
  norm_num at this; exact this

lemma coprime_five' {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (e : ℕ) : IsCoprime ((p : ℤ) ^ e) 5 := by
  have := isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 5) h5 e 1
  simpa using this

/-! ## Part 4: Fibonacci numbers -/

def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)

lemma F_rec (n : ℕ) : F (n + 2) = F n + F (n + 1) := by simp [F, Nat.fib_add_two]

/-- Guyer–Mbirika's `F(k) = gcd(F_{k+1} − 1, F_{k+2} − 1)`. -/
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

lemma F_L2 (k : ℕ) : (2 : ℤ) ∣ (baseF k : ℤ) ↔ 3 ∣ k := by
  have p0 : (2 : ℤ) ∣ F (0 + 3) - F 0 := by norm_num [F]
  have p1 : (2 : ℤ) ∣ F (1 + 3) - F 1 := by norm_num [F]
  rw [F_hg, res_iff F F_rec 3 2 p0 p1 k 0, res_iff F F_rec 3 2 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 3 > 0 by norm_num)
  generalize k % 3 = r at hr ⊢
  interval_cases r <;> norm_num [F]

lemma F_L5 (k : ℕ) : (5 : ℤ) ∣ (baseF k : ℤ) ↔ 20 ∣ k := by
  have p0 : (5 : ℤ) ∣ F (0 + 20) - F 0 := by norm_num [F, Nat.fib_add_two]
  have p1 : (5 : ℤ) ∣ F (1 + 20) - F 1 := by norm_num [F, Nat.fib_add_two]
  rw [F_hg, res_iff F F_rec 20 5 p0 p1 k 0, res_iff F F_rec 20 5 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 20 > 0 by norm_num)
  generalize k % 20 = r at hr ⊢
  interval_cases r <;> norm_num [F, Nat.fib_add_two]

lemma F_L11 (k : ℕ) : (11 : ℤ) ∣ (baseF k : ℤ) ↔ 10 ∣ k := by
  have p0 : (11 : ℤ) ∣ F (0 + 10) - F 0 := by norm_num [F, Nat.fib_add_two]
  have p1 : (11 : ℤ) ∣ F (1 + 10) - F 1 := by norm_num [F, Nat.fib_add_two]
  rw [F_hg, res_iff F F_rec 10 11 p0 p1 k 0, res_iff F F_rec 10 11 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 10 > 0 by norm_num)
  generalize k % 10 = r at hr ⊢
  interval_cases r <;> norm_num [F, Nat.fib_add_two]

lemma F_L4 (k : ℕ) (hk : k % 6 = 3) : ¬ (4 : ℤ) ∣ Zs F k 0 ∧ (4 : ℤ) ∣ Zs F k 0 + Zs F k 1 := by
  have p0 : (4 : ℤ) ∣ F (0 + 6) - F 0 := by norm_num [F]
  have p1 : (4 : ℤ) ∣ F (1 + 6) - F 1 := by norm_num [F]
  rw [← Zs_two F F_rec k, res_iff F F_rec 6 4 p0 p1 k 0, res_iff F F_rec 6 4 p0 p1 k 2, hk]
  norm_num [F]

/-- The coefficient argument for Fibonacci (primes `p ≥ 7`). -/
lemma F_big (k : ℕ) (q : ℤ) (hq : IsCoprime q 150) (hq2 : ¬ q ∣ 2)
    (hD : ∀ n, q ∣ F (n + k) ^ 5 - F n ^ 5) : q ∣ Zs F k 0 ∧ q ∣ Zs F k 1 := by
  have v0 : F 0 = 0 := by simp [F]
  have v1 : F 1 = 1 := by simp [F]
  have hc := coef F F_rec k q hq hD
  rw [v0, v1] at hc
  have d1 := hD 1
  rw [Nat.add_comm 1 k, v1] at d1
  have hx : q ∣ F k := by
    have : F k = F (k + 1) * (F k * F (k + 1) ^ 4 - 0 * 1 ^ 4) - F k * (F (k + 1) ^ 5 - 1 ^ 5) := by
      ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right d1 _)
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
    have : F (k + 1) - 1 =
        (F (k + 1) ^ 5 - 1 ^ 5) - F (k + 1) * (F (k + 1) ^ 2 + 1) * (F (k + 1) ^ 2 - 1) := by ring
    rw [this]; exact dvd_sub d1 (dvd_mul_of_dvd_right h1 _)
  · exfalso
    rw [ho.neg_one_pow] at hinv
    have h1 : q ∣ F (k + 1) ^ 2 + 1 := by
      have : F (k + 1) ^ 2 + 1 = F k * F (k + 1) + F k ^ 2 := by linarith
      rw [this]; exact hsq
    have h2 : q ∣ F (k + 1) - 1 := by
      have : F (k + 1) - 1 =
          (F (k + 1) ^ 5 - 1 ^ 5) - F (k + 1) * (F (k + 1) ^ 2 - 1) * (F (k + 1) ^ 2 + 1) := by ring
      rw [this]; exact dvd_sub d1 (dvd_mul_of_dvd_right h1 _)
    apply hq2
    have : (2 : ℤ) = (F (k + 1) ^ 2 + 1) - (F (k + 1) - 1) * (F (k + 1) + 1) := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

lemma F_hbig (k p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (he : 1 ≤ e)
    (hD : ∀ n, (p : ℤ) ^ e ∣ F (n + k) ^ 5 - F n ^ 5) : (p : ℤ) ^ e ∣ (baseF k : ℤ) := by
  by_cases h3 : p = 3
  · subst h3
    push_cast at hD ⊢
    have a1 := V3 (F 1) (Zs F k 1) (by norm_num [F]) e (by have := hD 1; rwa [D_eq] at this)
    have a2 := V3 (F 2) (Zs F k 2) (by norm_num [F]) e (by have := hD 2; rwa [D_eq] at this)
    exact (F_hg' k _).mpr ⟨a1, a2⟩
  · exact (F_hg k _).mpr (F_big k _ (coprime_150 hp h2 h3 h5 e) (not_dvd_two hp h2 he) hD)

lemma F_h5 (k e : ℕ) (he : 1 ≤ e) (hD : ∀ n, (5 : ℤ) ^ e ∣ F (n + k) ^ 5 - F n ^ 5) :
    (5 : ℤ) ∣ (baseF k : ℤ) ∧ (5 : ℤ) ^ (e - 1) ∣ (baseF k : ℤ) := by
  have a1 := V5 (F 1) (Zs F k 1) (by norm_num [F]) e he (by have := hD 1; rwa [D_eq] at this)
  have a2 := V5 (F 2) (Zs F k 2) (by norm_num [F]) e he (by have := hD 2; rwa [D_eq] at this)
  exact ⟨(F_hg' k 5).mpr ⟨a1.1, a2.1⟩, (F_hg' k _).mpr ⟨a1.2, a2.2⟩⟩

lemma F_h2 (k e : ℕ) (hD : ∀ n, (2 : ℤ) ^ e ∣ F (n + k) ^ 5 - F n ^ 5) :
    (2 : ℤ) ^ e ∣ (baseF k : ℤ) := by
  have a1 := V2 (F 1) (Zs F k 1) (by norm_num [F]) e (by have := hD 1; rwa [D_eq] at this)
  have a2 := V2 (F 2) (Zs F k 2) (by norm_num [F]) e (by have := hD 2; rwa [D_eq] at this)
  exact (F_hg' k _).mpr ⟨a1, a2⟩

theorem fib_pp (k p e : ℕ) (hp : p.Prime) :
    (∀ n, (p : ℤ) ^ e ∣ win F k n) ↔
      (p : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) ∣
        (baseF k : ℤ) * 5 ^ (if 20 ∣ k then 1 else 0) :=
  pp_main F F_rec k _ (20 ∣ k) (F_hg k) (F_hbig k) (F_h5 k) (F_h2 k) (F_L2 k) (F_L5 k) (F_L11 k)
    (F_L4 k) (by norm_num [gx, F]) (by norm_num [gy, F]) (by norm_num [F]) (by norm_num [F])
    (by norm_num [gx, gy, F]) p e hp

lemma two_eleven_dvd (b : ℕ) (k : ℕ) (h2 : 6 ∣ k → 2 ∣ b) (h11 : 10 ∣ k → 11 ∣ b) :
    2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) ∣ b := by
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · exact Nat.Coprime.pow _ _ (by norm_num)
  · split_ifs with h <;> simp [h2, h]
  · split_ifs with h <;> simp [h11, h]

/-- **Main theorem (Fibonacci).** For every `k`, a natural number `d` divides every sum of `k`
consecutive fifth powers of Fibonacci numbers iff `d` divides
`F(k) · 5^[20 ∣ k] / (2^[6 ∣ k] · 11^[10 ∣ k])`. -/
theorem fib_fifth_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 5) ↔
      d ∣ baseF k * 5 ^ (if 20 ∣ k then 1 else 0) /
        (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) := by
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 5 : ℕ) : ℤ) = win F k n := by
    intro n; simp [win, F]
  apply nat_main _ (baseF k) _ _ (by positivity) _ _ d
  · intro p e hp
    have h := fib_pp k p e hp
    constructor
    · intro hn
      have h' : ∀ n, (p : ℤ) ^ e ∣ win F k n := fun n => by rw [← hc]; exact_mod_cast hn n
      exact_mod_cast h.mp h'
    · intro hb n
      have := h.mpr (by exact_mod_cast hb) n
      rw [← hc] at this; exact_mod_cast this
  · exact dvd_mul_of_dvd_left (two_eleven_dvd _ _
      (fun h => by exact_mod_cast (F_L2 k).mpr (dvd_trans (by norm_num) h))
      (fun h => by exact_mod_cast (F_L11 k).mpr h)) _

/-- The division in `fib_fifth_gcd` is exact. -/
theorem fib_fifth_exact (k : ℕ) :
    2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) ∣ baseF k :=
  two_eleven_dvd _ _ (fun h => by exact_mod_cast (F_L2 k).mpr (dvd_trans (by norm_num) h))
    (fun h => by exact_mod_cast (F_L11 k).mpr h)

/-! ## Part 5: Lucas numbers -/

/-- Lucas numbers `L₀ = 2, L₁ = 1, L_{n+2} = L_n + L_{n+1}`; `luc_succ_eq` checks
`L_{n+1} = F_n + F_{n+2}`. -/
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

def L (n : ℕ) : ℤ := (luc n : ℤ)

lemma L_rec (n : ℕ) : L (n + 2) = L n + L (n + 1) := by simp [L, luc]

lemma luc_bounds (n : ℕ) : 1 ≤ luc (n + 1) ∧ 3 ≤ luc (n + 2) := by
  induction n with
  | zero => exact ⟨by decide, by decide⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have : luc (n + 1 + 2) = luc (n + 1) + luc (n + 2) := rfl
    exact ⟨show 1 ≤ luc (n + 2) by omega, by rw [this]; omega⟩

/-- Guyer–Mbirika's `L(k) = gcd(L_{k+1} − 1, L_{k+2} − 3)`. -/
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

lemma L_L2 (k : ℕ) : (2 : ℤ) ∣ (baseL k : ℤ) ↔ 3 ∣ k := by
  have p0 : (2 : ℤ) ∣ L (0 + 3) - L 0 := by norm_num [L, luc]
  have p1 : (2 : ℤ) ∣ L (1 + 3) - L 1 := by norm_num [L, luc]
  rw [L_hg, res_iff L L_rec 3 2 p0 p1 k 0, res_iff L L_rec 3 2 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 3 > 0 by norm_num)
  generalize k % 3 = r at hr ⊢
  interval_cases r <;> norm_num [L, luc]

lemma L_L5 (k : ℕ) : (5 : ℤ) ∣ (baseL k : ℤ) ↔ 4 ∣ k := by
  have p0 : (5 : ℤ) ∣ L (0 + 4) - L 0 := by norm_num [L, luc]
  have p1 : (5 : ℤ) ∣ L (1 + 4) - L 1 := by norm_num [L, luc]
  rw [L_hg, res_iff L L_rec 4 5 p0 p1 k 0, res_iff L L_rec 4 5 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 4 > 0 by norm_num)
  generalize k % 4 = r at hr ⊢
  interval_cases r <;> norm_num [L, luc]

lemma L_L11 (k : ℕ) : (11 : ℤ) ∣ (baseL k : ℤ) ↔ 10 ∣ k := by
  have p0 : (11 : ℤ) ∣ L (0 + 10) - L 0 := by norm_num [L, luc]
  have p1 : (11 : ℤ) ∣ L (1 + 10) - L 1 := by norm_num [L, luc]
  rw [L_hg, res_iff L L_rec 10 11 p0 p1 k 0, res_iff L L_rec 10 11 p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  have hr := Nat.mod_lt k (show 10 > 0 by norm_num)
  generalize k % 10 = r at hr ⊢
  interval_cases r <;> norm_num [L, luc]

lemma L_L4 (k : ℕ) (hk : k % 6 = 3) : ¬ (4 : ℤ) ∣ Zs L k 0 ∧ (4 : ℤ) ∣ Zs L k 0 + Zs L k 1 := by
  have p0 : (4 : ℤ) ∣ L (0 + 6) - L 0 := by norm_num [L, luc]
  have p1 : (4 : ℤ) ∣ L (1 + 6) - L 1 := by norm_num [L, luc]
  rw [← Zs_two L L_rec k, res_iff L L_rec 6 4 p0 p1 k 0, res_iff L L_rec 6 4 p0 p1 k 2, hk]
  norm_num [L, luc]

/-- The coefficient argument for Lucas (primes `p ≥ 7`). -/
lemma L_big (k : ℕ) (q : ℤ) (hq : IsCoprime q 150) (hq2 : ¬ q ∣ 2)
    (hD : ∀ n, q ∣ L (n + k) ^ 5 - L n ^ 5) : q ∣ Zs L k 0 ∧ q ∣ Zs L k 1 := by
  have v0 : L 0 = 2 := rfl
  have v1 : L 1 = 1 := rfl
  have hq5 : IsCoprime q 5 := hq.of_isCoprime_of_dvd_right (by norm_num)
  have hc := coef L L_rec k q hq hD
  rw [v0, v1] at hc
  have d1 := hD 1
  rw [Nat.add_comm 1 k, v1] at d1
  have ht : q ∣ L k - 2 * L (k + 1) := by
    have : L k - 2 * L (k + 1) =
        L (k + 1) * (L k * L (k + 1) ^ 4 - 2 * 1 ^ 4) - L k * (L (k + 1) ^ 5 - 1 ^ 5) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right d1 _)
  have hinv := inv_k L L_rec k
  rw [v0, v1] at hinv
  unfold cInv at hinv
  have hR : q ∣ -(5 * L (k + 1) * (L k - 2 * L (k + 1)) + (L k - 2 * L (k + 1)) ^ 2) :=
    dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right ht _) (by rw [sq]; exact dvd_mul_of_dvd_left ht _))
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow] at hinv
    have h5 : 5 * (L (k + 1) ^ 2 - 1) =
        -(5 * L (k + 1) * (L k - 2 * L (k + 1)) + (L k - 2 * L (k + 1)) ^ 2) := by
      linear_combination (-1 : ℤ) * hinv
    have h1 : q ∣ L (k + 1) ^ 2 - 1 := hq5.dvd_of_dvd_mul_left (by rw [h5]; exact hR)
    have hx1 : q ∣ L (k + 1) - 1 := by
      have : L (k + 1) - 1 =
          (L (k + 1) ^ 5 - 1 ^ 5) - L (k + 1) * (L (k + 1) ^ 2 + 1) * (L (k + 1) ^ 2 - 1) := by ring
      rw [this]; exact dvd_sub d1 (dvd_mul_of_dvd_right h1 _)
    refine ⟨?_, by rw [Zs_one, v1]; exact hx1⟩
    rw [Zs_zero, v0]
    have : L k - 2 = (L k - 2 * L (k + 1)) + 2 * (L (k + 1) - 1) := by ring
    rw [this]; exact dvd_add ht (dvd_mul_of_dvd_right hx1 _)
  · exfalso
    rw [ho.neg_one_pow] at hinv
    have h5 : 5 * (L (k + 1) ^ 2 + 1) =
        -(5 * L (k + 1) * (L k - 2 * L (k + 1)) + (L k - 2 * L (k + 1)) ^ 2) := by
      linear_combination (-1 : ℤ) * hinv
    have h1 : q ∣ L (k + 1) ^ 2 + 1 := hq5.dvd_of_dvd_mul_left (by rw [h5]; exact hR)
    have h2 : q ∣ L (k + 1) - 1 := by
      have : L (k + 1) - 1 =
          (L (k + 1) ^ 5 - 1 ^ 5) - L (k + 1) * (L (k + 1) ^ 2 - 1) * (L (k + 1) ^ 2 + 1) := by ring
      rw [this]; exact dvd_sub d1 (dvd_mul_of_dvd_right h1 _)
    apply hq2
    have : (2 : ℤ) = (L (k + 1) ^ 2 + 1) - (L (k + 1) - 1) * (L (k + 1) + 1) := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

lemma L_hbig (k p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (he : 1 ≤ e)
    (hD : ∀ n, (p : ℤ) ^ e ∣ L (n + k) ^ 5 - L n ^ 5) : (p : ℤ) ^ e ∣ (baseL k : ℤ) := by
  by_cases h3 : p = 3
  · subst h3
    push_cast at hD ⊢
    have a0 := V3 (L 0) (Zs L k 0) (by norm_num [L, luc]) e (by have := hD 0; rwa [D_eq] at this)
    have a1 := V3 (L 1) (Zs L k 1) (by norm_num [L, luc]) e (by have := hD 1; rwa [D_eq] at this)
    exact (L_hg k _).mpr ⟨a0, a1⟩
  · exact (L_hg k _).mpr (L_big k _ (coprime_150 hp h2 h3 h5 e) (not_dvd_two hp h2 he) hD)

lemma L_h5 (k e : ℕ) (he : 1 ≤ e) (hD : ∀ n, (5 : ℤ) ^ e ∣ L (n + k) ^ 5 - L n ^ 5) :
    (5 : ℤ) ∣ (baseL k : ℤ) ∧ (5 : ℤ) ^ (e - 1) ∣ (baseL k : ℤ) := by
  have a0 := V5 (L 0) (Zs L k 0) (by norm_num [L, luc]) e he (by have := hD 0; rwa [D_eq] at this)
  have a1 := V5 (L 1) (Zs L k 1) (by norm_num [L, luc]) e he (by have := hD 1; rwa [D_eq] at this)
  exact ⟨(L_hg k 5).mpr ⟨a0.1, a1.1⟩, (L_hg k _).mpr ⟨a0.2, a1.2⟩⟩

lemma L_h2 (k e : ℕ) (hD : ∀ n, (2 : ℤ) ^ e ∣ L (n + k) ^ 5 - L n ^ 5) :
    (2 : ℤ) ^ e ∣ (baseL k : ℤ) := by
  have a1 := V2 (L 1) (Zs L k 1) (by norm_num [L, luc]) e (by have := hD 1; rwa [D_eq] at this)
  have a2 := V2 (L 2) (Zs L k 2) (by norm_num [L, luc]) e (by have := hD 2; rwa [D_eq] at this)
  exact (L_hg' k _).mpr ⟨a1, a2⟩

theorem luc_pp (k p e : ℕ) (hp : p.Prime) :
    (∀ n, (p : ℤ) ^ e ∣ win L k n) ↔
      (p : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) ∣
        (baseL k : ℤ) * 5 ^ (if 4 ∣ k then 1 else 0) :=
  pp_main L L_rec k _ (4 ∣ k) (L_hg k) (L_hbig k) (L_h5 k) (L_h2 k) (L_L2 k) (L_L5 k) (L_L11 k)
    (L_L4 k) (by norm_num [gx, L, luc]) (by norm_num [gy, L, luc]) (by norm_num [L, luc])
    (by norm_num [L, luc]) (by norm_num [gx, gy, L, luc]) p e hp

/-- **Main theorem (Lucas).** For every `k`, a natural number `d` divides every sum of `k`
consecutive fifth powers of Lucas numbers iff `d` divides
`L(k) · 5^[4 ∣ k] / (2^[6 ∣ k] · 11^[10 ∣ k])`. -/
theorem luc_fifth_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), luc i ^ 5) ↔
      d ∣ baseL k * 5 ^ (if 4 ∣ k then 1 else 0) /
        (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0)) := by
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + k), luc i ^ 5 : ℕ) : ℤ) = win L k n := by
    intro n; simp [win, L]
  apply nat_main _ (baseL k) _ _ (by positivity) _ _ d
  · intro p e hp
    have h := luc_pp k p e hp
    constructor
    · intro hn
      have h' : ∀ n, (p : ℤ) ^ e ∣ win L k n := fun n => by rw [← hc]; exact_mod_cast hn n
      exact_mod_cast h.mp h'
    · intro hb n
      have := h.mpr (by exact_mod_cast hb) n
      rw [← hc] at this; exact_mod_cast this
  · exact dvd_mul_of_dvd_left (two_eleven_dvd _ _
      (fun h => by exact_mod_cast (L_L2 k).mpr (dvd_trans (by norm_num) h))
      (fun h => by exact_mod_cast (L_L11 k).mpr h)) _

theorem luc_fifth_exact (k : ℕ) :
    2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) ∣ baseL k :=
  two_eleven_dvd _ _ (fun h => by exact_mod_cast (L_L2 k).mpr (dvd_trans (by norm_num) h))
    (fun h => by exact_mod_cast (L_L11 k).mpr h)

/-! ## Sanity checks by evaluation (not part of the proof) -/

example : baseF 20 * 5 ^ (if 20 ∣ 20 then 1 else 0) /
    (2 ^ (if 6 ∣ 20 then 1 else 0) * 11 ^ (if 10 ∣ 20 then 1 else 0)) = 25 := by decide

end FibFifth

#print axioms FibFifth.fib_fifth_gcd
#print axioms FibFifth.luc_fifth_gcd
#print axioms FibFifth.fib_fifth_exact
#print axioms FibFifth.luc_fifth_exact

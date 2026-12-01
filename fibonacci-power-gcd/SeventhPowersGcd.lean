import Mathlib

/-!
# The gcd of all sums of `k` consecutive seventh powers of Fibonacci (and Lucas) numbers

Main results (paper proof: `PROOF7.md`):

* `FibSeventh.fib_seventh_gcd (k d : ℕ)`:
  `(∀ n, d ∣ ∑ i ∈ Ico n (n + k), fib i ^ 7) ↔
     d ∣ baseF k * 7 ^ [16 ∣ k] / (2 ^ [6 ∣ k] * 11 ^ [10 ∣ k] * 29 ^ [14 ∣ k])`,
  where `baseF k = gcd (fib (k+1) - 1) (fib (k+2) - 1)` is Guyer–Mbirika's `F(k)`.
* `FibSeventh.luc_seventh_gcd`: the same for Lucas numbers, with `baseL k`.
* `fib_seventh_exact`, `luc_seventh_exact`: the division is exact.

Here `[P]` is `if P then 1 else 0`. The statements hold for every `k`. No `sorry`, no
`native_decide`, no extra axioms (see `#print axioms` at the end). Checked with Lean 4.33.1 and
Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Polynomial certificates: `checks/certs7.py`.

Author: Raidh Shaaz Waleed (GitHub: raidwaleed). Written with AI assistance (Claude).
-/

open Finset

namespace FibSeventh

/-! ## Part 1: generic facts about sequences with `G (n+2) = G n + G (n+1)` over `ℤ` -/

/-- `Ψ(x,y)`, with `Ψ(y, x+y) − Ψ(x, y) = 638 x⁷`. -/
def Psi (x y : ℤ) : ℤ := (-777) * x ^ 7 + (-210) * x ^ 6 * y ^ 1 + (714) * x ^ 5 * y ^ 2 + (1155) * x ^ 4 * y ^ 3 + (-700) * x ^ 3 * y ^ 4 + (-945) * x ^ 2 * y ^ 5 + (763) * x ^ 1 * y ^ 6 + (-139) * y ^ 7

/-- `(y+z)⁷ − y⁷ = z · Q(y,z)`. -/
def Q (y z : ℤ) : ℤ :=
  7 * y ^ 6 + 21 * y ^ 5 * z + 35 * y ^ 4 * z ^ 2 + 35 * y ^ 3 * z ^ 3 + 21 * y ^ 2 * z ^ 4
    + 7 * y * z ^ 5 + z ^ 6

def cInv (x y : ℤ) : ℤ := y ^ 2 - x * y - x ^ 2

def gx (y yp : ℤ) : ℤ := -5439*y^6 - 1260*y^5*yp + 3570*y^4*yp^2 + 4620*y^3*yp^3 - 2100*y^2*yp^4 - 1890*y*yp^5 + 763*yp^6
def gy (y yp : ℤ) : ℤ := -210*y^6 + 1428*y^5*yp + 3465*y^4*yp^2 - 2800*y^3*yp^3 - 4725*y^2*yp^4 + 4578*y*yp^5 - 973*yp^6
def r00 (y yp z0 z1 : ℤ) : ℤ := -16317*y^5 - 3150*y^4*yp - 27195*y^4*z0 - 3150*y^4*z1 + 7140*y^3*yp^2 - 4200*y^3*yp*z0 + 14280*y^3*yp*z1 - 27195*y^3*z0^2 - 4200*y^3*z0*z1 + 7140*y^3*z1^2 + 6930*y^2*yp^3 + 7140*y^2*yp^2*z0 + 20790*y^2*yp^2*z1 - 3150*y^2*yp*z0^2 + 14280*y^2*yp*z0*z1 + 20790*y^2*yp*z1^2 - 16317*y^2*z0^3 - 3150*y^2*z0^2*z1 + 7140*y^2*z0*z1^2 + 6930*y^2*z1^3 - 2100*y*yp^4 + 4620*y*yp^3*z0 - 8400*y*yp^3*z1 + 3570*y*yp^2*z0^2 + 13860*y*yp^2*z0*z1 - 12600*y*yp^2*z1^2 - 1260*y*yp*z0^3 + 7140*y*yp*z0^2*z1 + 13860*y*yp*z0*z1^2 - 8400*y*yp*z1^3 - 5439*y*z0^4 - 1260*y*z0^3*z1 + 3570*y*z0^2*z1^2 + 4620*y*z0*z1^3 - 2100*y*z1^4 - 945*yp^5 - 700*yp^4*z0 - 4725*yp^4*z1 + 1155*yp^3*z0^2 - 2800*yp^3*z0*z1 - 9450*yp^3*z1^2 + 714*yp^2*z0^3 + 3465*yp^2*z0^2*z1 - 4200*yp^2*z0*z1^2 - 9450*yp^2*z1^3 - 210*yp*z0^4 + 1428*yp*z0^3*z1 + 3465*yp*z0^2*z1^2 - 2800*yp*z0*z1^3 - 4725*yp*z1^4 - 777*z0^5 - 210*z0^4*z1 + 714*z0^3*z1^2 + 1155*z0^2*z1^3 - 700*z0*z1^4 - 945*z1^5
def r01 (y yp z1 : ℤ) : ℤ := -1260*y^5 + 7140*y^4*yp + 3570*y^4*z1 + 13860*y^3*yp^2 + 13860*y^3*yp*z1 + 4620*y^3*z1^2 - 8400*y^2*yp^3 - 12600*y^2*yp^2*z1 - 8400*y^2*yp*z1^2 - 2100*y^2*z1^3 - 9450*y*yp^4 - 18900*y*yp^3*z1 - 18900*y*yp^2*z1^2 - 9450*y*yp*z1^3 - 1890*y*z1^4 + 4578*yp^5 + 11445*yp^4*z1 + 15260*yp^3*z1^2 + 11445*yp^2*z1^3 + 4578*yp*z1^4 + 763*z1^5
def r11 (y yp z1 : ℤ) : ℤ := 714*y^5 + 3465*y^4*yp + 1155*y^4*z1 - 4200*y^3*yp^2 - 2800*y^3*yp*z1 - 700*y^3*z1^2 - 9450*y^2*yp^3 - 9450*y^2*yp^2*z1 - 4725*y^2*yp*z1^2 - 945*y^2*z1^3 + 11445*y*yp^4 + 15260*y*yp^3*z1 + 11445*y*yp^2*z1^2 + 4578*y*yp*z1^3 + 763*y*z1^4 - 2919*yp^5 - 4865*yp^4*z1 - 4865*yp^3*z1^2 - 2919*yp^2*z1^3 - 973*yp*z1^4 - 139*z1^5

def win (G : ℕ → ℤ) (k n : ℕ) : ℤ := ∑ i ∈ Ico n (n + k), G i ^ 7

def Zs (G : ℕ → ℤ) (k n : ℕ) : ℤ := G (n + k) - G n

lemma dvd_congr_sub {m a b : ℤ} (h : m ∣ a - b) : m ∣ a ↔ m ∣ b :=
  ⟨fun h' => by simpa using dvd_sub h' h, fun h' => by simpa using dvd_add h h'⟩

lemma win_eq (G : ℕ → ℤ) (k n : ℕ) : win G k n = ∑ i ∈ range k, G (n + i) ^ 7 := by
  unfold win; rw [sum_Ico_eq_sum_range]; simp

lemma win_succ (G : ℕ → ℤ) (k n : ℕ) :
    win G k (n + 1) - win G k n = G (n + k) ^ 7 - G n ^ 7 := by
  rw [win_eq, win_eq, ← sum_sub_distrib]
  have h := sum_range_sub (fun i => G (n + i) ^ 7) k
  simp only [add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro i _
  rw [show n + 1 + i = n + (i + 1) by ring]

lemma dvd_all_win_iff (G : ℕ → ℤ) (k : ℕ) (m : ℤ) :
    (∀ n, m ∣ win G k n) ↔ m ∣ win G k 0 ∧ ∀ n, m ∣ G (n + k) ^ 7 - G n ^ 7 := by
  constructor
  · intro h
    exact ⟨h 0, fun n => by rw [← win_succ]; exact dvd_sub (h _) (h _)⟩
  · rintro ⟨h0, hD⟩ n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have e : win G k (n + 1) = win G k n + (G (n + k) ^ 7 - G n ^ 7) := by
        have := win_succ G k n; linarith
      rw [e]; exact dvd_add ih (hD n)

lemma sept_diff (y z : ℤ) : (y + z) ^ 7 - y ^ 7 = z * Q y z := by unfold Q; ring

lemma D_eq (G : ℕ → ℤ) (k n : ℕ) : G (n + k) ^ 7 - G n ^ 7 = Zs G k n * Q (G n) (Zs G k n) := by
  rw [← sept_diff]; unfold Zs; ring_nf

lemma D_dvd_of_Z (G : ℕ → ℤ) (k : ℕ) (m : ℤ) (n : ℕ) (h : m ∣ Zs G k n) :
    m ∣ G (n + k) ^ 7 - G n ^ 7 := by
  rw [D_eq]; exact dvd_mul_of_dvd_left h _

lemma Zs_zero (G : ℕ → ℤ) (k : ℕ) : Zs G k 0 = G k - G 0 := by simp [Zs]
lemma Zs_one (G : ℕ → ℤ) (k : ℕ) : Zs G k 1 = G (k + 1) - G 1 := by simp [Zs, Nat.add_comm 1 k]

section Rec

variable (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1))
include hG

lemma sum_seventh (k : ℕ) :
    638 * ∑ i ∈ range k, G i ^ 7 = Psi (G k) (G (k + 1)) - Psi (G 0) (G 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih, show k + 1 + 1 = k + 2 by ring, hG k]
    unfold Psi; ring

lemma win_zero (k : ℕ) : 638 * win G k 0 = Psi (G k) (G (k + 1)) - Psi (G 0) (G 1) := by
  rw [win_eq]; simpa using sum_seventh G hG k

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

lemma lin6 (m : ℕ) : G (m + 6) = 5 * G m + 8 * G (m + 1) := by
  have h4 := lin4 G hG m
  have h5 := lin5 G hG m
  have h2 := hG (m + 4)
  rw [show m + 4 + 2 = m + 6 by ring, show m + 4 + 1 = m + 5 by ring] at h2
  linarith

lemma lin7 (m : ℕ) : G (m + 7) = 8 * G m + 13 * G (m + 1) := by
  have h5 := lin5 G hG m
  have h6 := lin6 G hG m
  have h2 := hG (m + 5)
  rw [show m + 5 + 2 = m + 7 by ring, show m + 5 + 1 = m + 6 by ring] at h2
  linarith

lemma Zs_two (k : ℕ) : Zs G k 2 = Zs G k 0 + Zs G k 1 := by
  have := Z_rec G hG k 0; simp only [Zs] at *; simpa using this

lemma dvd_Zs_all (k : ℕ) (m : ℤ) (h0 : m ∣ Zs G k 0) (h1 : m ∣ Zs G k 1) : ∀ n, m ∣ Zs G k n :=
  dvd_Z_of_dvd G hG k m h0 h1

/-- The exact first-window expansion around `(G 0, G 1)`. -/
lemma expand (k : ℕ) : 638 * win G k 0 =
    gx (G 0) (G 1) * Zs G k 0 + gy (G 0) (G 1) * Zs G k 1
      + Zs G k 0 * Zs G k 0 * r00 (G 0) (G 1) (Zs G k 0) (Zs G k 1)
      + Zs G k 0 * Zs G k 1 * r01 (G 0) (G 1) (Zs G k 1)
      + Zs G k 1 * Zs G k 1 * r11 (G 0) (G 1) (Zs G k 1) := by
  have hx : G k = G 0 + Zs G k 0 := by rw [Zs_zero]; ring
  have hx' : G (k + 1) = G 1 + Zs G k 1 := by rw [Zs_one]; ring
  rw [win_zero G hG, hx, hx']
  unfold Psi gx gy r00 r01 r11; ring

/-- The coefficient argument (generic part): determinant `10920 = 2³·3·5·7·13`. -/
lemma coef (k : ℕ) (q : ℤ) (hq : IsCoprime q 10920) (hD : ∀ n, q ∣ G (n + k) ^ 7 - G n ^ 7) :
    q ∣ G k * G (k + 1) ^ 6 - G 0 * G 1 ^ 6 := by
  have v2 : G 2 = G 0 + G 1 := by simpa using hG 0
  have v3 : G 3 = G 0 + 2 * G 1 := by simpa using lin3 G hG 0
  have v4 : G 4 = 2 * G 0 + 3 * G 1 := by simpa using lin4 G hG 0
  have v5 : G 5 = 3 * G 0 + 5 * G 1 := by simpa using lin5 G hG 0
  have v6 : G 6 = 5 * G 0 + 8 * G 1 := by simpa using lin6 G hG 0
  have v7 : G 7 = 8 * G 0 + 13 * G 1 := by simpa using lin7 G hG 0
  obtain ⟨c0, h0⟩ := hD 0
  obtain ⟨c1, h1⟩ := hD 1
  obtain ⟨c2, h2⟩ := hD 2
  obtain ⟨c3, h3⟩ := hD 3
  obtain ⟨c4, h4⟩ := hD 4
  obtain ⟨c5, h5⟩ := hD 5
  obtain ⟨c6, h6⟩ := hD 6
  obtain ⟨c7, h7⟩ := hD 7
  rw [zero_add] at h0
  rw [Nat.add_comm 1 k] at h1
  rw [Nat.add_comm 2 k, hG k, v2] at h2
  rw [Nat.add_comm 3 k, lin3 G hG k, v3] at h3
  rw [Nat.add_comm 4 k, lin4 G hG k, v4] at h4
  rw [Nat.add_comm 5 k, lin5 G hG k, v5] at h5
  rw [Nat.add_comm 6 k, lin6 G hG k, v6] at h6
  rw [Nat.add_comm 7 k, lin7 G hG k, v7] at h7
  have key : 10920 * (G k * G (k + 1) ^ 6 - G 0 * G 1 ^ 6) =
      q * ((120) * c0 + (-14651) * c1 + (-12480) * c2 + (31200) * c3 + (15600) * c4
        + (-4160) * c5 + (-312) * c6 + (15) * c7) := by
    linear_combination (120) * h0 + (-14651) * h1 + (-12480) * h2 + (31200) * h3 + (15600) * h4
      + (-4160) * h5 + (-312) * h6 + (15) * h7
  exact hq.dvd_of_dvd_mul_left ⟨_, key⟩

end Rec

/-! ## Local lemmas -/

lemma int_dvd_iff_zmod (p : ℕ) [NeZero p] (a : ℤ) : (p : ℤ) ∣ a ↔ (a : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a p).symm

lemma coprime_pow_of_not_dvd {p : ℤ} (hp : Prime p) {a : ℤ} (h : ¬ p ∣ a) (e : ℕ) :
    IsCoprime (p ^ e) a :=
  ((Irreducible.coprime_iff_not_dvd hp.irreducible).mpr h).pow_left

lemma int_prime (p : ℕ) (hp : p.Prime) : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp

/-- `Q(y, ·)` has no root mod `r` when `r ∤ y`, for `r = 2, 3, 5, 13` (as `gcd(7, r−1) = 1`). -/
lemma Q_unit (r : ℕ) [NeZero r]
    (key : ∀ a b : ZMod r, a ≠ 0 →
      7 * a ^ 6 + 21 * a ^ 5 * b + 35 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3 + 21 * a ^ 2 * b ^ 4
        + 7 * a * b ^ 5 + b ^ 6 ≠ 0)
    (y z : ℤ) (hy : ¬ (r : ℤ) ∣ y) : ¬ (r : ℤ) ∣ Q y z := by
  have hy' : ((y : ℤ) : ZMod r) ≠ 0 := fun h => hy ((int_dvd_iff_zmod r y).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod r _).mp h
  unfold Q at h'; push_cast at h'
  exact key _ _ hy' h'

lemma key2 : ∀ a b : ZMod 2, a ≠ 0 →
    7 * a ^ 6 + 21 * a ^ 5 * b + 35 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3 + 21 * a ^ 2 * b ^ 4
      + 7 * a * b ^ 5 + b ^ 6 ≠ 0 := by decide
lemma key3 : ∀ a b : ZMod 3, a ≠ 0 →
    7 * a ^ 6 + 21 * a ^ 5 * b + 35 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3 + 21 * a ^ 2 * b ^ 4
      + 7 * a * b ^ 5 + b ^ 6 ≠ 0 := by decide
lemma key5 : ∀ a b : ZMod 5, a ≠ 0 →
    7 * a ^ 6 + 21 * a ^ 5 * b + 35 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3 + 21 * a ^ 2 * b ^ 4
      + 7 * a * b ^ 5 + b ^ 6 ≠ 0 := by decide
lemma key13 : ∀ a b : ZMod 13, a ≠ 0 →
    7 * a ^ 6 + 21 * a ^ 5 * b + 35 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3 + 21 * a ^ 2 * b ^ 4
      + 7 * a * b ^ 5 + b ^ 6 ≠ 0 := by decide

/-- (V_r) for `r ∈ {2, 3, 5, 13}`: `r ∤ y` and `r^e ∣ z·Q(y,z)` give `r^e ∣ z`. -/
lemma V_unit (r : ℕ) [NeZero r] (hr : r.Prime)
    (key : ∀ a b : ZMod r, a ≠ 0 →
      7 * a ^ 6 + 21 * a ^ 5 * b + 35 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3 + 21 * a ^ 2 * b ^ 4
        + 7 * a * b ^ 5 + b ^ 6 ≠ 0)
    (y z : ℤ) (hy : ¬ (r : ℤ) ∣ y) (e : ℕ) (h : (r : ℤ) ^ e ∣ z * Q y z) : (r : ℤ) ^ e ∣ z :=
  (coprime_pow_of_not_dvd (int_prime r hr) (Q_unit r key y z hy) e).dvd_of_dvd_mul_right h

lemma zQ_not_seven (y z : ℤ) (hz : ¬ (7 : ℤ) ∣ z) : ¬ (7 : ℤ) ∣ z * Q y z := by
  have key : ∀ a b : ZMod 7, b ≠ 0 →
      b * (7 * a ^ 6 + 21 * a ^ 5 * b + 35 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3
        + 21 * a ^ 2 * b ^ 4 + 7 * a * b ^ 5 + b ^ 6) ≠ 0 := by decide
  have hz' : ((z : ℤ) : ZMod 7) ≠ 0 := fun h => hz (by exact_mod_cast (int_dvd_iff_zmod 7 z).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 7 _).mp (by exact_mod_cast h)
  unfold Q at h'; push_cast at h'
  exact key _ _ hz' h'

/-- `Q(y, 7t) = 7 · R(y, t)`. -/
def R7 (y t : ℤ) : ℤ :=
  y ^ 6 + 21 * y ^ 5 * t + 245 * y ^ 4 * t ^ 2 + 1715 * y ^ 3 * t ^ 3 + 7203 * y ^ 2 * t ^ 4
    + 16807 * y * t ^ 5 + 16807 * t ^ 6

lemma R7_not_seven (y t : ℤ) (hy : ¬ (7 : ℤ) ∣ y) : ¬ (7 : ℤ) ∣ R7 y t := by
  have key : ∀ a b : ZMod 7, a ≠ 0 →
      a ^ 6 + 21 * a ^ 5 * b + 245 * a ^ 4 * b ^ 2 + 1715 * a ^ 3 * b ^ 3 + 7203 * a ^ 2 * b ^ 4
        + 16807 * a * b ^ 5 + 16807 * b ^ 6 ≠ 0 := by decide
  have hy' : ((y : ℤ) : ZMod 7) ≠ 0 := fun h => hy (by exact_mod_cast (int_dvd_iff_zmod 7 y).mpr h)
  intro h
  have h' := (int_dvd_iff_zmod 7 _).mp (by exact_mod_cast h)
  unfold R7 at h'; push_cast at h'
  exact key _ _ hy' h'

lemma prime_seven : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
lemma prime_eleven' : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
lemma prime_twentynine : Prime (29 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

/-- (V7): the gain at `7`. -/
lemma V7 (y z : ℤ) (hy : ¬ (7 : ℤ) ∣ y) (e : ℕ) (he : 1 ≤ e) (h : (7 : ℤ) ^ e ∣ z * Q y z) :
    (7 : ℤ) ∣ z ∧ (7 : ℤ) ^ (e - 1) ∣ z := by
  have h7 : (7 : ℤ) ∣ z * Q y z := dvd_trans (dvd_pow_self 7 (by omega)) h
  have hz : (7 : ℤ) ∣ z := by
    by_contra hz; exact zQ_not_seven y z hz h7
  refine ⟨hz, ?_⟩
  obtain ⟨t, rfl⟩ := hz
  have e49 : 7 * t * Q y (7 * t) = 7 * (7 * t) * R7 y t := by unfold Q R7; ring
  rw [e49] at h
  have h2 := (coprime_pow_of_not_dvd prime_seven (R7_not_seven y t hy) e).dvd_of_dvd_mul_right h
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ, mul_comm _ (7 : ℤ)] at h2
  simpa using (mul_dvd_mul_iff_left (by norm_num : (7 : ℤ) ≠ 0)).mp h2

lemma seven_dvd_Q (y z : ℤ) (hz : (7 : ℤ) ∣ z) : (7 : ℤ) ∣ Q y z := by
  obtain ⟨t, rfl⟩ := hz
  exact ⟨R7 y t, by unfold Q R7; ring⟩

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

lemma dvd_638win_of (m : ℤ) (h0 : m ∣ Zs G k 0) (h1 : m ∣ Zs G k 1) : m ∣ 638 * win G k 0 := by
  rw [expand G hG]
  exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right h0 _) (dvd_mul_of_dvd_right h1 _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0 _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0 _) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _)

lemma windows_of_dvd_Z (q : ℤ) (hq : IsCoprime q 638) (h0 : q ∣ Zs G k 0) (h1 : q ∣ Zs G k 1) :
    ∀ n, q ∣ win G k n :=
  (dvd_all_win_iff G k q).mpr ⟨hq.dvd_of_dvd_mul_left (dvd_638win_of G hG k q h0 h1),
    fun n => D_dvd_of_Z G k q n (dvd_Zs_all G hG k q h0 h1 n)⟩

/-- The gain at `7`. -/
lemma windows_seven (f : ℕ) (h70 : (7 : ℤ) ∣ Zs G k 0) (h71 : (7 : ℤ) ∣ Zs G k 1)
    (hf0 : (7 : ℤ) ^ f ∣ Zs G k 0) (hf1 : (7 : ℤ) ^ f ∣ Zs G k 1) :
    ∀ n, (7 : ℤ) ^ (f + 1) ∣ win G k n := by
  have g7x : (7 : ℤ) ∣ gx (G 0) (G 1) := ⟨-777 * G 0 ^ 6 - 180 * G 0 ^ 5 * G 1 + 510 * G 0 ^ 4 * G 1 ^ 2 + 660 * G 0 ^ 3 * G 1 ^ 3 - 300 * G 0 ^ 2 * G 1 ^ 4 - 270 * G 0 * G 1 ^ 5 + 109 * G 1 ^ 6, by unfold gx; ring⟩
  have g7y : (7 : ℤ) ∣ gy (G 0) (G 1) := ⟨-30 * G 0 ^ 6 + 204 * G 0 ^ 5 * G 1 + 495 * G 0 ^ 4 * G 1 ^ 2 - 400 * G 0 ^ 3 * G 1 ^ 3 - 675 * G 0 ^ 2 * G 1 ^ 4 + 654 * G 0 * G 1 ^ 5 - 139 * G 1 ^ 6, by unfold gy; ring⟩
  have s00 : (7 : ℤ) ^ (f + 1) ∣ Zs G k 0 * Zs G k 0 := by rw [pow_succ]; exact mul_dvd_mul hf0 h70
  have s01 : (7 : ℤ) ^ (f + 1) ∣ Zs G k 0 * Zs G k 1 := by rw [pow_succ]; exact mul_dvd_mul hf0 h71
  have s11 : (7 : ℤ) ^ (f + 1) ∣ Zs G k 1 * Zs G k 1 := by rw [pow_succ]; exact mul_dvd_mul hf1 h71
  refine (dvd_all_win_iff G k _).mpr ⟨?_, fun n => ?_⟩
  · have cop : IsCoprime ((7 : ℤ) ^ (f + 1)) 638 :=
      (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)).pow_left
    apply cop.dvd_of_dvd_mul_left
    rw [expand G hG]
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) (dvd_mul_of_dvd_left s00 _))
      (dvd_mul_of_dvd_left s01 _)) (dvd_mul_of_dvd_left s11 _)
    · rw [pow_succ, mul_comm (7 ^ f) 7]; exact mul_dvd_mul g7x hf0
    · rw [pow_succ, mul_comm (7 ^ f) 7]; exact mul_dvd_mul g7y hf1
  · rw [D_eq, pow_succ]
    exact mul_dvd_mul (dvd_Zs_all G hG k _ hf0 hf1 n)
      (seven_dvd_Q _ _ (dvd_Zs_all G hG k 7 h70 h71 n))

/-- Lemma 7 (the `2`-adic first window). -/
lemma two_adic_W0 (e : ℕ) (he : 1 ≤ e) (h0 : (2 : ℤ) ^ e ∣ Zs G k 0) (h1 : (2 : ℤ) ^ e ∣ Zs G k 1)
    (ha0 : (2 : ℤ) ∣ gx (G 0) (G 1) - 1) (ha1 : (2 : ℤ) ∣ gy (G 0) (G 1) - 1) :
    (2 : ℤ) ^ e ∣ win G k 0 ↔ (2 : ℤ) ^ (e + 1) ∣ Zs G k 0 + Zs G k 1 := by
  have step : (2 : ℤ) ^ e ∣ win G k 0 ↔ (2 : ℤ) ^ (e + 1) ∣ 638 * win G k 0 := by
    have c : IsCoprime ((2 : ℤ) ^ e) 319 := (Int.isCoprime_iff_gcd_eq_one.mpr (by norm_num)).pow_left
    rw [show (638 : ℤ) * win G k 0 = 2 * (win G k 0 * 319) by ring, pow_succ, mul_comm _ (2 : ℤ),
      mul_dvd_mul_iff_left (by norm_num), dvd_mul_cop_right c]
  rw [step]
  apply dvd_congr_sub
  rw [expand G hG]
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

/-- The loss lemma at an odd prime `r` with `r · s = 638`, `r ∤ s`. -/
lemma loss_adic (r s : ℤ) (hr : Prime r) (hrs : r * s = 638)
    (e : ℕ) (he : 1 ≤ e) (hk : Even k) (h0 : r ^ e ∣ Zs G k 0) (h1 : r ^ e ∣ Zs G k 1)
    (hdet : ¬ r ∣ gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0))
    (hW : r ^ e ∣ win G k 0) :
    r ^ (e + 1) ∣ Zs G k 0 ∧ r ^ (e + 1) ∣ Zs G k 1 := by
  set u := gx (G 0) (G 1) * Zs G k 0 + gy (G 0) (G 1) * Zs G k 1 with hu
  set w := (-G 1 - 2 * G 0) * Zs G k 0 + (2 * G 1 - G 0) * Zs G k 1 with hw
  have h638 : r ^ (e + 1) ∣ 638 * win G k 0 := by
    rw [pow_succ, ← hrs, show r * s * win G k 0 = win G k 0 * s * r by ring]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hW _) dvd_rfl
  have hu' : r ^ (e + 1) ∣ u := by
    have hq : r ^ (e + 1) ∣ Zs G k 0 * Zs G k 0 * r00 (G 0) (G 1) (Zs G k 0) (Zs G k 1)
        + Zs G k 0 * Zs G k 1 * r01 (G 0) (G 1) (Zs G k 1)
        + Zs G k 1 * Zs G k 1 * r11 (G 0) (G 1) (Zs G k 1) :=
      dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_sq_dvd r e he h0 h0) _)
        (dvd_mul_of_dvd_left (pow_sq_dvd r e he h0 h1) _))
        (dvd_mul_of_dvd_left (pow_sq_dvd r e he h1 h1) _)
    have e638 : 638 * win G k 0 - (Zs G k 0 * Zs G k 0 * r00 (G 0) (G 1) (Zs G k 0) (Zs G k 1)
        + Zs G k 0 * Zs G k 1 * r01 (G 0) (G 1) (Zs G k 1)
        + Zs G k 1 * Zs G k 1 * r11 (G 0) (G 1) (Zs G k 1)) = u := by
      rw [expand G hG, hu]; ring
    rw [← e638]; exact dvd_sub h638 hq
  have hw' : r ^ (e + 1) ∣ w := by
    rw [hw, inv_lin G hG k hk]
    exact dvd_neg.mpr (dvd_sub (dvd_sub (pow_sq_dvd r e he h1 h1) (pow_sq_dvd r e he h0 h1))
      (pow_sq_dvd r e he h0 h0))
  have cop := coprime_pow_of_not_dvd hr hdet (e + 1)
  constructor
  · apply cop.dvd_of_dvd_mul_left
    have : (gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0)) * Zs G k 0 =
        (2 * G 1 - G 0) * u - gy (G 0) (G 1) * w := by rw [hu, hw]; ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hu' _) (dvd_mul_of_dvd_right hw' _)
  · apply cop.dvd_of_dvd_mul_left
    have : (gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0)) * Zs G k 1 =
        gx (G 0) (G 1) * w - (-G 1 - 2 * G 0) * u := by rw [hu, hw]; ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hw' _) (dvd_mul_of_dvd_right hu' _)

/-- The converse direction at a loss prime: `r^(e+1) ∣ Z₀, Z₁` gives `r^e ∣ W₀`. -/
lemma loss_back (r s : ℤ) (hr : Prime r) (hrs : r * s = 638) (hs : ¬ r ∣ s) (e : ℕ)
    (h0 : r ^ (e + 1) ∣ Zs G k 0) (h1 : r ^ (e + 1) ∣ Zs G k 1) : r ^ e ∣ win G k 0 := by
  have h := dvd_638win_of G hG k _ h0 h1
  rw [pow_succ, ← hrs, show r * s * win G k 0 = s * win G k 0 * r by ring] at h
  have h2 := (mul_dvd_mul_iff_right hr.ne_zero).mp h
  exact (coprime_pow_of_not_dvd hr hs e).dvd_of_dvd_mul_left h2

end Seeds

/-- The case of a loss prime `r ∈ {11, 29}` in the prime-power theorem. -/
lemma loss_case (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ) (g : ℤ)
    (hg : ∀ m, m ∣ g ↔ m ∣ Zs G k 0 ∧ m ∣ Zs G k 1)
    (r s : ℤ) (hr : Prime r) (hrs : r * s = 638) (hs : ¬ r ∣ s) (c : Prop) [Decidable c]
    (Lr : r ∣ g ↔ c) (hck : c → Even k)
    (hbig : ∀ e : ℕ, 1 ≤ e → (∀ n, r ^ e ∣ G (n + k) ^ 7 - G n ^ 7) → r ^ e ∣ g)
    (hdet : ¬ r ∣ gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0))
    (e : ℕ) (he : 1 ≤ e) :
    (∀ n, r ^ e ∣ win G k n) ↔ r ^ e * r ^ (if c then 1 else 0) ∣ g := by
  rw [dvd_all_win_iff]
  constructor
  · rintro ⟨hW0, hD⟩
    have hge := hbig e he hD
    have hc : c := Lr.mp (dvd_trans (dvd_pow_self r (by omega)) hge)
    have hz := (hg _).mp hge
    obtain ⟨a0, a1⟩ := loss_adic G hG k r s hr hrs e he (hck hc) hz.1 hz.2 hdet hW0
    simpa [hc, pow_succ] using (hg _).mpr ⟨a0, a1⟩
  · intro hR'
    by_cases hc : c
    · simp only [hc, if_true, pow_one] at hR'
      rw [← pow_succ] at hR'
      have hz := (hg _).mp hR'
      have he' : r ^ e ∣ r ^ (e + 1) := pow_dvd_pow r (by omega)
      exact ⟨loss_back G hG k r s hr hrs hs e hz.1 hz.2,
        fun n => D_dvd_of_Z G k _ n (dvd_Zs_all G hG k _ (dvd_trans he' hz.1) (dvd_trans he' hz.2) n)⟩
    · simp only [hc, if_false, pow_zero, mul_one] at hR'
      exact absurd (Lr.mp (dvd_trans (dvd_pow_self r (by omega)) hR')) hc

/-- The generic prime-power theorem. `j = [6 ∣ k]`, `l = [10 ∣ k]`, `m = [14 ∣ k]`, and
`i = [c]` where `7 ∣ g ↔ c`. -/
theorem pp_main (G : ℕ → ℤ) (hG : ∀ n, G (n + 2) = G n + G (n + 1)) (k : ℕ) (g : ℤ) (c : Prop)
    [Decidable c]
    (hg : ∀ m, m ∣ g ↔ m ∣ Zs G k 0 ∧ m ∣ Zs G k 1)
    (hbig : ∀ p e : ℕ, p.Prime → p ≠ 2 → p ≠ 7 → 1 ≤ e →
      (∀ n, (p : ℤ) ^ e ∣ G (n + k) ^ 7 - G n ^ 7) → (p : ℤ) ^ e ∣ g)
    (h7 : ∀ e : ℕ, 1 ≤ e → (∀ n, (7 : ℤ) ^ e ∣ G (n + k) ^ 7 - G n ^ 7) →
      (7 : ℤ) ∣ g ∧ (7 : ℤ) ^ (e - 1) ∣ g)
    (h2 : ∀ e : ℕ, (∀ n, (2 : ℤ) ^ e ∣ G (n + k) ^ 7 - G n ^ 7) → (2 : ℤ) ^ e ∣ g)
    (L2 : (2 : ℤ) ∣ g ↔ 3 ∣ k) (L7 : (7 : ℤ) ∣ g ↔ c) (L11 : (11 : ℤ) ∣ g ↔ 10 ∣ k)
    (L29 : (29 : ℤ) ∣ g ↔ 14 ∣ k)
    (L4 : k % 6 = 3 → ¬ (4 : ℤ) ∣ Zs G k 0 ∧ (4 : ℤ) ∣ Zs G k 0 + Zs G k 1)
    (ha0 : (2 : ℤ) ∣ gx (G 0) (G 1) - 1) (ha1 : (2 : ℤ) ∣ gy (G 0) (G 1) - 1)
    (hb0 : ¬ (2 : ℤ) ∣ -G 1 - 2 * G 0) (hb1 : (2 : ℤ) ∣ 2 * G 1 - G 0)
    (hdet11 : ¬ (11 : ℤ) ∣ gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0))
    (hdet29 : ¬ (29 : ℤ) ∣ gx (G 0) (G 1) * (2 * G 1 - G 0) - gy (G 0) (G 1) * (-G 1 - 2 * G 0))
    (p e : ℕ) (hp : p.Prime) :
    (∀ n, (p : ℤ) ^ e ∣ win G k n) ↔
      (p : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) *
        29 ^ (if 14 ∣ k then 1 else 0)) ∣ g * 7 ^ (if c then 1 else 0) := by
  have h2j : (2 : ℤ) ^ (if 6 ∣ k then 1 else 0) ∣ g := by
    split_ifs with h6
    · simpa using L2.mpr (dvd_trans (by norm_num) h6)
    · simp
  have h11l : (11 : ℤ) ^ (if 10 ∣ k then 1 else 0) ∣ g := by
    split_ifs with h10
    · simpa using L11.mpr h10
    · simp
  have h29m : (29 : ℤ) ^ (if 14 ∣ k then 1 else 0) ∣ g := by
    split_ifs with h14
    · simpa using L29.mpr h14
    · simp
  have cp : ∀ (a b : ℕ), a.Prime → b.Prime → a ≠ b → ∀ x y : ℕ,
      IsCoprime ((a : ℤ) ^ x) ((b : ℤ) ^ y) := fun a b ha hb hab x y =>
    isCoprime_prime_of_ne ha hb hab x y
  have P2 : Nat.Prime 2 := Nat.prime_two
  have P7 : Nat.Prime 7 := by norm_num
  have P11 : Nat.Prime 11 := by norm_num
  have P29 : Nat.Prime 29 := by norm_num
  have c2_11 : ∀ x y : ℕ, IsCoprime ((2 : ℤ) ^ x) ((11 : ℤ) ^ y) := fun x y => by
    exact_mod_cast cp 2 11 P2 P11 (by norm_num) x y
  have c2_29 : ∀ x y : ℕ, IsCoprime ((2 : ℤ) ^ x) ((29 : ℤ) ^ y) := fun x y => by
    exact_mod_cast cp 2 29 P2 P29 (by norm_num) x y
  have c11_29 : ∀ x y : ℕ, IsCoprime ((11 : ℤ) ^ x) ((29 : ℤ) ^ y) := fun x y => by
    exact_mod_cast cp 11 29 P11 P29 (by norm_num) x y
  have c2_7 : ∀ x y : ℕ, IsCoprime ((2 : ℤ) ^ x) ((7 : ℤ) ^ y) := fun x y => by
    exact_mod_cast cp 2 7 P2 P7 (by norm_num) x y
  have c11_7 : ∀ x y : ℕ, IsCoprime ((11 : ℤ) ^ x) ((7 : ℤ) ^ y) := fun x y => by
    exact_mod_cast cp 11 7 P11 P7 (by norm_num) x y
  have c29_7 : ∀ x y : ℕ, IsCoprime ((29 : ℤ) ^ x) ((7 : ℤ) ^ y) := fun x y => by
    exact_mod_cast cp 29 7 P29 P7 (by norm_num) x y
  set j := (if 6 ∣ k then 1 else 0) with hj
  set l := (if 10 ∣ k then 1 else 0) with hl
  set m := (if 14 ∣ k then 1 else 0) with hm
  set i := (if c then 1 else 0) with hi
  have h11_29 : (11 : ℤ) ^ l * 29 ^ m ∣ g := (c11_29 _ _).mul_dvd h11l h29m
  have h2_29 : (2 : ℤ) ^ j * 29 ^ m ∣ g := (c2_29 _ _).mul_dvd h2j h29m
  have h2_11 : (2 : ℤ) ^ j * 11 ^ l ∣ g := (c2_11 _ _).mul_dvd h2j h11l
  have hM : (2 : ℤ) ^ j * 11 ^ l * 29 ^ m ∣ g :=
    ((c2_29 _ _).mul_left (c11_29 _ _)).mul_dvd h2_11 h29m
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero, one_mul, isUnit_one, IsUnit.dvd, implies_true, true_iff]
    exact dvd_mul_of_dvd_left hM _
  have hW := dvd_all_win_iff G k
  by_cases hp2 : p = 2
  · subst hp2
    push_cast
    have hR : (2 : ℤ) ^ e * (2 ^ j * 11 ^ l * 29 ^ m) ∣ g * 7 ^ i ↔ (2 : ℤ) ^ e * 2 ^ j ∣ g := by
      rw [show (2 : ℤ) ^ e * (2 ^ j * 11 ^ l * 29 ^ m) = 2 ^ (e + j) * (11 ^ l * 29 ^ m) by ring,
        dvd_mul_cop ((c2_11 _ _).mul_right (c2_29 _ _)) (dvd_mul_of_dvd_left h11_29 _),
        dvd_mul_cop_right (c2_7 _ _), pow_add]
    rw [hR, hW]
    constructor
    · rintro ⟨hW0, hD⟩
      have hg2 := (hg _).mp (h2 e hD)
      have h7' := (two_adic_W0 G hG k e he hg2.1 hg2.2 ha0 ha1).mp hW0
      rcases Nat.even_or_odd k with hk | hk
      · have hz0 := two_adic_Z0 G hG k e he hk hg2.1 hg2.2 hb0 hb1
        have hz1 : (2 : ℤ) ^ (e + 1) ∣ Zs G k 1 := by simpa using dvd_sub h7' hz0
        have hge : (2 : ℤ) ^ (e + 1) ∣ g := (hg _).mpr ⟨hz0, hz1⟩
        have h3k : 3 ∣ k := L2.mp (dvd_trans (dvd_pow_self 2 (by omega)) hge)
        have h6 : 6 ∣ k := by
          obtain ⟨r, hr⟩ := hk; omega
        simpa [hj, h6, pow_succ] using hge
      · have h6 : ¬ 6 ∣ k := by
          intro h; obtain ⟨r, hr⟩ := hk; omega
        simpa [hj, h6] using (hg _).mpr hg2
    · intro hR'
      by_cases h6 : 6 ∣ k
      · simp only [hj, h6, if_true, pow_one] at hR'
        rw [← pow_succ] at hR'
        have hz := (hg _).mp hR'
        have he' : (2 : ℤ) ^ e ∣ (2 : ℤ) ^ (e + 1) := pow_dvd_pow 2 (by omega)
        have hz0 := dvd_trans he' hz.1
        have hz1 := dvd_trans he' hz.2
        exact ⟨(two_adic_W0 G hG k e he hz0 hz1 ha0 ha1).mpr (dvd_add hz.1 hz.2),
          fun n => D_dvd_of_Z G k _ n (dvd_Zs_all G hG k _ hz0 hz1 n)⟩
      · simp only [hj, h6, if_false, pow_zero, mul_one] at hR'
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
    have hR : (11 : ℤ) ^ e * (2 ^ j * 11 ^ l * 29 ^ m) ∣ g * 7 ^ i ↔
        (11 : ℤ) ^ e * 11 ^ l ∣ g := by
      rw [show (11 : ℤ) ^ e * (2 ^ j * 11 ^ l * 29 ^ m) = 11 ^ (e + l) * (2 ^ j * 29 ^ m) by ring,
        dvd_mul_cop (((c2_11 _ _).symm).mul_right (c11_29 _ _)) (dvd_mul_of_dvd_left h2_29 _),
        dvd_mul_cop_right (c11_7 _ _), pow_add]
    rw [hR, hl]
    exact_mod_cast loss_case G hG k g hg 11 58 prime_eleven' (by norm_num) (by norm_num) (10 ∣ k)
      L11 (fun h => by obtain ⟨r, hr⟩ := h; exact ⟨5 * r, by omega⟩)
      (fun e' he' hD' => hbig 11 e' P11 (by norm_num) (by norm_num) he' hD') hdet11 e he
  by_cases hp29 : p = 29
  · subst hp29
    push_cast
    have hR : (29 : ℤ) ^ e * (2 ^ j * 11 ^ l * 29 ^ m) ∣ g * 7 ^ i ↔
        (29 : ℤ) ^ e * 29 ^ m ∣ g := by
      rw [show (29 : ℤ) ^ e * (2 ^ j * 11 ^ l * 29 ^ m) = 29 ^ (e + m) * (2 ^ j * 11 ^ l) by ring,
        dvd_mul_cop (((c2_29 _ _).symm).mul_right ((c11_29 _ _).symm)) (dvd_mul_of_dvd_left h2_11 _),
        dvd_mul_cop_right (c29_7 _ _), pow_add]
    rw [hR, hm]
    exact_mod_cast loss_case G hG k g hg 29 22 prime_twentynine (by norm_num) (by norm_num) (14 ∣ k)
      L29 (fun h => by obtain ⟨r, hr⟩ := h; exact ⟨7 * r, by omega⟩)
      (fun e' he' hD' => hbig 29 e' P29 (by norm_num) (by norm_num) he' hD') hdet29 e he
  by_cases hp7 : p = 7
  · subst hp7
    push_cast
    have hR : (7 : ℤ) ^ e * (2 ^ j * 11 ^ l * 29 ^ m) ∣ g * 7 ^ i ↔ (7 : ℤ) ^ e ∣ g * 7 ^ i :=
      dvd_mul_cop ((((c2_7 _ _).symm).mul_right ((c11_7 _ _).symm)).mul_right ((c29_7 _ _).symm))
        (dvd_mul_of_dvd_left hM _)
    rw [hR]
    constructor
    · intro hall
      have hD := ((hW _).mp hall).2
      obtain ⟨h7g, h7e⟩ := h7 e he hD
      have hc := L7.mp h7g
      simp only [hi, hc, if_true, pow_one]
      rw [show e = (e - 1) + 1 by omega, pow_succ]
      exact mul_dvd_mul h7e dvd_rfl
    · intro hR'
      by_cases hc : c
      · simp only [hi, hc, if_true, pow_one] at hR'
        have h7g := L7.mpr hc
        rw [show e = (e - 1) + 1 by omega, pow_succ] at hR'
        have h7e : (7 : ℤ) ^ (e - 1) ∣ g := (mul_dvd_mul_iff_right (by norm_num)).mp hR'
        have hz7 := (hg _).mp h7g
        have hz := (hg _).mp h7e
        have hall := windows_seven G hG k (e - 1) hz7.1 hz7.2 hz.1 hz.2
        rwa [show e - 1 + 1 = e by omega] at hall
      · simp only [hi, hc, if_false, pow_zero, mul_one] at hR'
        exact absurd (L7.mp (dvd_trans (dvd_pow_self 7 (by omega)) hR')) hc
  -- every other prime: no loss, no gain
  have cpj : IsCoprime ((p : ℤ) ^ e) ((2 : ℤ) ^ j) := by exact_mod_cast cp p 2 hp P2 hp2 _ _
  have cpl : IsCoprime ((p : ℤ) ^ e) ((11 : ℤ) ^ l) := by exact_mod_cast cp p 11 hp P11 hp11 _ _
  have cpm : IsCoprime ((p : ℤ) ^ e) ((29 : ℤ) ^ m) := by exact_mod_cast cp p 29 hp P29 hp29 _ _
  have cpi : IsCoprime ((p : ℤ) ^ e) ((7 : ℤ) ^ i) := by exact_mod_cast cp p 7 hp P7 hp7 _ _
  rw [dvd_mul_cop ((cpj.mul_right cpl).mul_right cpm) (dvd_mul_of_dvd_left hM _),
    dvd_mul_cop_right cpi]
  constructor
  · intro hall
    exact hbig p e hp hp2 hp7 he ((hW _).mp hall).2
  · intro hpg
    have hz := (hg _).mp hpg
    have cop : IsCoprime ((p : ℤ) ^ e) 638 := by
      have := ((cp p 2 hp P2 hp2 e 1).mul_right (cp p 11 hp P11 hp11 e 1)).mul_right
        (cp p 29 hp P29 hp29 e 1)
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

lemma coprime_10920 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (h13 : p ≠ 13) (e : ℕ) : IsCoprime ((p : ℤ) ^ e) 10920 := by
  have a := isCoprime_prime_of_ne hp Nat.prime_two h2 e 3
  have b := isCoprime_prime_of_ne hp Nat.prime_three h3 e 1
  have c := isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 5) h5 e 1
  have d := isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 7) h7 e 1
  have f := isCoprime_prime_of_ne hp (by norm_num : Nat.Prime 13) h13 e 1
  have := (((a.mul_right b).mul_right c).mul_right d).mul_right f
  norm_num at this; exact this

lemma two_eleven_29_dvd (b k : ℕ) (h2 : 6 ∣ k → 2 ∣ b) (h11 : 10 ∣ k → 11 ∣ b)
    (h29 : 14 ∣ k → 29 ∣ b) :
    2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) *
      29 ^ (if 14 ∣ k then 1 else 0) ∣ b := by
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
  · apply Nat.Coprime.mul_left
    · exact Nat.Coprime.pow _ _ (by norm_num)
    · exact Nat.Coprime.pow _ _ (by norm_num)
  · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.pow _ _ (by norm_num)
    · split_ifs with h <;> simp [h2, h]
    · split_ifs with h <;> simp [h11, h]
  · split_ifs with h <;> simp [h29, h]

/-! ## Part 4: Fibonacci numbers -/

def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)

lemma F_rec (n : ℕ) : F (n + 2) = F n + F (n + 1) := by simp [F, Nat.fib_add_two]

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

/-- `m ∣ baseF k ↔ P ∣ k`, decided over one period `P` of `F mod m`. -/
lemma F_res (m : ℤ) (P : ℕ) (k : ℕ) (p0 : m ∣ F (0 + P) - F 0) (p1 : m ∣ F (1 + P) - F 1)
    (hdec : ∀ r < P, (m ∣ F (r + 0) - F 0 ∧ m ∣ F (r + 1) - F 1) ↔ r = 0) (hP : 0 < P) :
    m ∣ (baseF k : ℤ) ↔ P ∣ k := by
  rw [F_hg, res_iff F F_rec P m p0 p1 k 0, res_iff F F_rec P m p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  exact hdec _ (Nat.mod_lt k hP)

lemma F_L2 (k : ℕ) : (2 : ℤ) ∣ (baseF k : ℤ) ↔ 3 ∣ k :=
  F_res 2 3 k (by norm_num [F]) (by norm_num [F])
    (by intro r hr; interval_cases r <;> norm_num [F]) (by norm_num)

lemma F_L7 (k : ℕ) : (7 : ℤ) ∣ (baseF k : ℤ) ↔ 16 ∣ k :=
  F_res 7 16 k (by norm_num [F, Nat.fib_add_two]) (by norm_num [F, Nat.fib_add_two])
    (by intro r hr; interval_cases r <;> norm_num [F, Nat.fib_add_two]) (by norm_num)

lemma F_L11 (k : ℕ) : (11 : ℤ) ∣ (baseF k : ℤ) ↔ 10 ∣ k :=
  F_res 11 10 k (by norm_num [F, Nat.fib_add_two]) (by norm_num [F, Nat.fib_add_two])
    (by intro r hr; interval_cases r <;> norm_num [F, Nat.fib_add_two]) (by norm_num)

lemma F_L29 (k : ℕ) : (29 : ℤ) ∣ (baseF k : ℤ) ↔ 14 ∣ k :=
  F_res 29 14 k (by norm_num [F, Nat.fib_add_two]) (by norm_num [F, Nat.fib_add_two])
    (by intro r hr; interval_cases r <;> norm_num [F, Nat.fib_add_two]) (by norm_num)

lemma F_L4 (k : ℕ) (hk : k % 6 = 3) : ¬ (4 : ℤ) ∣ Zs F k 0 ∧ (4 : ℤ) ∣ Zs F k 0 + Zs F k 1 := by
  have p0 : (4 : ℤ) ∣ F (0 + 6) - F 0 := by norm_num [F]
  have p1 : (4 : ℤ) ∣ F (1 + 6) - F 1 := by norm_num [F]
  rw [← Zs_two F F_rec k, res_iff F F_rec 6 4 p0 p1 k 0, res_iff F F_rec 6 4 p0 p1 k 2, hk]
  norm_num [F]

/-- The coefficient argument for Fibonacci (primes `p ∉ {2, 3, 5, 7, 13}`). -/
lemma F_big (k : ℕ) (q : ℤ) (hq : IsCoprime q 10920) (hq2 : ¬ q ∣ 2)
    (hD : ∀ n, q ∣ F (n + k) ^ 7 - F n ^ 7) : q ∣ Zs F k 0 ∧ q ∣ Zs F k 1 := by
  have v0 : F 0 = 0 := by simp [F]
  have v1 : F 1 = 1 := by simp [F]
  have hc := coef F F_rec k q hq hD
  rw [v0, v1] at hc
  have d1 := hD 1
  rw [Nat.add_comm 1 k, v1] at d1
  have hx : q ∣ F k := by
    have : F k = F (k + 1) * (F k * F (k + 1) ^ 6 - 0 * 1 ^ 6) - F k * (F (k + 1) ^ 7 - 1 ^ 7) := by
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
    have : F (k + 1) - 1 = (F (k + 1) ^ 7 - 1 ^ 7)
        - F (k + 1) * (F (k + 1) ^ 4 + F (k + 1) ^ 2 + 1) * (F (k + 1) ^ 2 - 1) := by ring
    rw [this]; exact dvd_sub d1 (dvd_mul_of_dvd_right h1 _)
  · exfalso
    rw [ho.neg_one_pow] at hinv
    have h1 : q ∣ F (k + 1) ^ 2 + 1 := by
      have : F (k + 1) ^ 2 + 1 = F k * F (k + 1) + F k ^ 2 := by linarith
      rw [this]; exact hsq
    -- x'^7 + x' = x' (x'^2 + 1)(x'^4 - x'^2 + 1)... so q ∣ x' + 1
    have h2 : q ∣ F (k + 1) + 1 := by
      have : F (k + 1) + 1 = F (k + 1) * (F (k + 1) ^ 4 - F (k + 1) ^ 2 + 1) * (F (k + 1) ^ 2 + 1)
          - (F (k + 1) ^ 7 - 1 ^ 7) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) d1
    apply hq2
    have : (2 : ℤ) = (F (k + 1) ^ 2 + 1) - (F (k + 1) + 1) * (F (k + 1) - 1) := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

lemma F_hbig (k p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h7 : p ≠ 7) (he : 1 ≤ e)
    (hD : ∀ n, (p : ℤ) ^ e ∣ F (n + k) ^ 7 - F n ^ 7) : (p : ℤ) ^ e ∣ (baseF k : ℤ) := by
  have unit : ∀ (r : ℕ) [NeZero r], r.Prime → p = r →
      (∀ a b : ZMod r, a ≠ 0 →
        7 * a ^ 6 + 21 * a ^ 5 * b + 35 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3 + 21 * a ^ 2 * b ^ 4
          + 7 * a * b ^ 5 + b ^ 6 ≠ 0) → (p : ℤ) ^ e ∣ (baseF k : ℤ) := by
    intro r _ hr hpr key
    subst hpr
    have n1 : ¬ (p : ℤ) ∣ 1 := (int_prime p hr).not_dvd_one
    have a1 := V_unit p hr key (F 1) (Zs F k 1) (by rw [show F 1 = 1 by simp [F]]; exact n1)
      e (by have := hD 1; rwa [D_eq] at this)
    have a2 := V_unit p hr key (F 2) (Zs F k 2) (by rw [show F 2 = 1 by simp [F]]; exact n1)
      e (by have := hD 2; rwa [D_eq] at this)
    exact (F_hg' k _).mpr ⟨a1, a2⟩
  by_cases h3 : p = 3
  · exact unit 3 (by norm_num) h3 key3
  by_cases h5 : p = 5
  · exact unit 5 (by norm_num) h5 key5
  by_cases h13 : p = 13
  · exact unit 13 (by norm_num) h13 key13
  exact (F_hg k _).mpr (F_big k _ (coprime_10920 hp h2 h3 h5 h7 h13 e) (not_dvd_two hp h2 he) hD)

lemma F_h7 (k e : ℕ) (he : 1 ≤ e) (hD : ∀ n, (7 : ℤ) ^ e ∣ F (n + k) ^ 7 - F n ^ 7) :
    (7 : ℤ) ∣ (baseF k : ℤ) ∧ (7 : ℤ) ^ (e - 1) ∣ (baseF k : ℤ) := by
  have a1 := V7 (F 1) (Zs F k 1) (by norm_num [F]) e he (by have := hD 1; rwa [D_eq] at this)
  have a2 := V7 (F 2) (Zs F k 2) (by norm_num [F]) e he (by have := hD 2; rwa [D_eq] at this)
  exact ⟨(F_hg' k 7).mpr ⟨a1.1, a2.1⟩, (F_hg' k _).mpr ⟨a1.2, a2.2⟩⟩

lemma F_h2 (k e : ℕ) (hD : ∀ n, (2 : ℤ) ^ e ∣ F (n + k) ^ 7 - F n ^ 7) :
    (2 : ℤ) ^ e ∣ (baseF k : ℤ) := by
  have a1 := V_unit 2 Nat.prime_two key2 (F 1) (Zs F k 1) (by norm_num [F]) e
    (by have := hD 1; rwa [D_eq] at this)
  have a2 := V_unit 2 Nat.prime_two key2 (F 2) (Zs F k 2) (by norm_num [F]) e
    (by have := hD 2; rwa [D_eq] at this)
  exact (F_hg' k _).mpr ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩

theorem fib_pp (k p e : ℕ) (hp : p.Prime) :
    (∀ n, (p : ℤ) ^ e ∣ win F k n) ↔
      (p : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) *
        29 ^ (if 14 ∣ k then 1 else 0)) ∣ (baseF k : ℤ) * 7 ^ (if 16 ∣ k then 1 else 0) :=
  pp_main F F_rec k _ (16 ∣ k) (F_hg k) (F_hbig k) (F_h7 k) (F_h2 k) (F_L2 k) (F_L7 k) (F_L11 k)
    (F_L29 k) (F_L4 k) (by norm_num [gx, F]) (by norm_num [gy, F]) (by norm_num [F])
    (by norm_num [F]) (by norm_num [gx, gy, F]) (by norm_num [gx, gy, F]) p e hp

/-- The division in `fib_seventh_gcd` is exact. -/
theorem fib_seventh_exact (k : ℕ) : 2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) *
    29 ^ (if 14 ∣ k then 1 else 0) ∣ baseF k :=
  two_eleven_29_dvd _ _ (fun h => by exact_mod_cast (F_L2 k).mpr (dvd_trans (by norm_num) h))
    (fun h => by exact_mod_cast (F_L11 k).mpr h) (fun h => by exact_mod_cast (F_L29 k).mpr h)

/-- **Main theorem (Fibonacci).** For every `k`, `d` divides every sum of `k` consecutive seventh
powers of Fibonacci numbers iff `d` divides
`F(k) · 7^[16 ∣ k] / (2^[6 ∣ k] · 11^[10 ∣ k] · 29^[14 ∣ k])`. -/
theorem fib_seventh_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 7) ↔
      d ∣ baseF k * 7 ^ (if 16 ∣ k then 1 else 0) /
        (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) *
          29 ^ (if 14 ∣ k then 1 else 0)) := by
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + k), Nat.fib i ^ 7 : ℕ) : ℤ) = win F k n := by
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
  · exact dvd_mul_of_dvd_left (fib_seventh_exact k) _

/-! ## Part 5: Lucas numbers -/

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

lemma L_res (m : ℤ) (P : ℕ) (k : ℕ) (p0 : m ∣ L (0 + P) - L 0) (p1 : m ∣ L (1 + P) - L 1)
    (hdec : ∀ r < P, (m ∣ L (r + 0) - L 0 ∧ m ∣ L (r + 1) - L 1) ↔ r = 0) (hP : 0 < P) :
    m ∣ (baseL k : ℤ) ↔ P ∣ k := by
  rw [L_hg, res_iff L L_rec P m p0 p1 k 0, res_iff L L_rec P m p0 p1 k 1, Nat.dvd_iff_mod_eq_zero]
  exact hdec _ (Nat.mod_lt k hP)

lemma L_L2 (k : ℕ) : (2 : ℤ) ∣ (baseL k : ℤ) ↔ 3 ∣ k :=
  L_res 2 3 k (by norm_num [L, luc]) (by norm_num [L, luc])
    (by intro r hr; interval_cases r <;> norm_num [L, luc]) (by norm_num)

lemma L_L7 (k : ℕ) : (7 : ℤ) ∣ (baseL k : ℤ) ↔ 16 ∣ k :=
  L_res 7 16 k (by norm_num [L, luc]) (by norm_num [L, luc])
    (by intro r hr; interval_cases r <;> norm_num [L, luc]) (by norm_num)

lemma L_L11 (k : ℕ) : (11 : ℤ) ∣ (baseL k : ℤ) ↔ 10 ∣ k :=
  L_res 11 10 k (by norm_num [L, luc]) (by norm_num [L, luc])
    (by intro r hr; interval_cases r <;> norm_num [L, luc]) (by norm_num)

lemma L_L29 (k : ℕ) : (29 : ℤ) ∣ (baseL k : ℤ) ↔ 14 ∣ k :=
  L_res 29 14 k (by norm_num [L, luc]) (by norm_num [L, luc])
    (by intro r hr; interval_cases r <;> norm_num [L, luc]) (by norm_num)

lemma L_L4 (k : ℕ) (hk : k % 6 = 3) : ¬ (4 : ℤ) ∣ Zs L k 0 ∧ (4 : ℤ) ∣ Zs L k 0 + Zs L k 1 := by
  have p0 : (4 : ℤ) ∣ L (0 + 6) - L 0 := by norm_num [L, luc]
  have p1 : (4 : ℤ) ∣ L (1 + 6) - L 1 := by norm_num [L, luc]
  rw [← Zs_two L L_rec k, res_iff L L_rec 6 4 p0 p1 k 0, res_iff L L_rec 6 4 p0 p1 k 2, hk]
  norm_num [L, luc]

lemma L_big (k : ℕ) (q : ℤ) (hq : IsCoprime q 10920) (hq2 : ¬ q ∣ 2)
    (hD : ∀ n, q ∣ L (n + k) ^ 7 - L n ^ 7) : q ∣ Zs L k 0 ∧ q ∣ Zs L k 1 := by
  have v0 : L 0 = 2 := rfl
  have v1 : L 1 = 1 := rfl
  have hq5 : IsCoprime q 5 := hq.of_isCoprime_of_dvd_right (by norm_num)
  have hc := coef L L_rec k q hq hD
  rw [v0, v1] at hc
  have d1 := hD 1
  rw [Nat.add_comm 1 k, v1] at d1
  have ht : q ∣ L k - 2 * L (k + 1) := by
    have : L k - 2 * L (k + 1) =
        L (k + 1) * (L k * L (k + 1) ^ 6 - 2 * 1 ^ 6) - L k * (L (k + 1) ^ 7 - 1 ^ 7) := by ring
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
      have : L (k + 1) - 1 = (L (k + 1) ^ 7 - 1 ^ 7)
          - L (k + 1) * (L (k + 1) ^ 4 + L (k + 1) ^ 2 + 1) * (L (k + 1) ^ 2 - 1) := by ring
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
    have h2 : q ∣ L (k + 1) + 1 := by
      have : L (k + 1) + 1 = L (k + 1) * (L (k + 1) ^ 4 - L (k + 1) ^ 2 + 1) * (L (k + 1) ^ 2 + 1)
          - (L (k + 1) ^ 7 - 1 ^ 7) := by ring
      rw [this]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) d1
    apply hq2
    have : (2 : ℤ) = (L (k + 1) ^ 2 + 1) - (L (k + 1) + 1) * (L (k + 1) - 1) := by ring
    rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)

lemma L_hbig (k p e : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h7 : p ≠ 7) (he : 1 ≤ e)
    (hD : ∀ n, (p : ℤ) ^ e ∣ L (n + k) ^ 7 - L n ^ 7) : (p : ℤ) ^ e ∣ (baseL k : ℤ) := by
  have unit : ∀ (r : ℕ) [NeZero r], r.Prime → p = r → ¬ (r : ℤ) ∣ 2 →
      (∀ a b : ZMod r, a ≠ 0 →
        7 * a ^ 6 + 21 * a ^ 5 * b + 35 * a ^ 4 * b ^ 2 + 35 * a ^ 3 * b ^ 3 + 21 * a ^ 2 * b ^ 4
          + 7 * a * b ^ 5 + b ^ 6 ≠ 0) → (p : ℤ) ^ e ∣ (baseL k : ℤ) := by
    intro r _ hr hpr hr2 key
    subst hpr
    have n1 : ¬ (p : ℤ) ∣ 1 := (int_prime p hr).not_dvd_one
    have a0 := V_unit p hr key (L 0) (Zs L k 0) (by rw [show L 0 = 2 from rfl]; exact hr2)
      e (by have := hD 0; rwa [D_eq] at this)
    have a1 := V_unit p hr key (L 1) (Zs L k 1) (by rw [show L 1 = 1 from rfl]; exact n1)
      e (by have := hD 1; rwa [D_eq] at this)
    exact (L_hg k _).mpr ⟨a0, a1⟩
  by_cases h3 : p = 3
  · exact unit 3 (by norm_num) h3 (by norm_num) key3
  by_cases h5 : p = 5
  · exact unit 5 (by norm_num) h5 (by norm_num) key5
  by_cases h13 : p = 13
  · exact unit 13 (by norm_num) h13 (by norm_num) key13
  exact (L_hg k _).mpr (L_big k _ (coprime_10920 hp h2 h3 h5 h7 h13 e) (not_dvd_two hp h2 he) hD)

lemma L_h7 (k e : ℕ) (he : 1 ≤ e) (hD : ∀ n, (7 : ℤ) ^ e ∣ L (n + k) ^ 7 - L n ^ 7) :
    (7 : ℤ) ∣ (baseL k : ℤ) ∧ (7 : ℤ) ^ (e - 1) ∣ (baseL k : ℤ) := by
  have a0 := V7 (L 0) (Zs L k 0) (by norm_num [L, luc]) e he (by have := hD 0; rwa [D_eq] at this)
  have a1 := V7 (L 1) (Zs L k 1) (by norm_num [L, luc]) e he (by have := hD 1; rwa [D_eq] at this)
  exact ⟨(L_hg k 7).mpr ⟨a0.1, a1.1⟩, (L_hg k _).mpr ⟨a0.2, a1.2⟩⟩

lemma L_h2 (k e : ℕ) (hD : ∀ n, (2 : ℤ) ^ e ∣ L (n + k) ^ 7 - L n ^ 7) :
    (2 : ℤ) ^ e ∣ (baseL k : ℤ) := by
  have a1 := V_unit 2 Nat.prime_two key2 (L 1) (Zs L k 1) (by norm_num [L, luc]) e
    (by have := hD 1; rwa [D_eq] at this)
  have a2 := V_unit 2 Nat.prime_two key2 (L 2) (Zs L k 2) (by norm_num [L, luc]) e
    (by have := hD 2; rwa [D_eq] at this)
  exact (L_hg' k _).mpr ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩

theorem luc_pp (k p e : ℕ) (hp : p.Prime) :
    (∀ n, (p : ℤ) ^ e ∣ win L k n) ↔
      (p : ℤ) ^ e * (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) *
        29 ^ (if 14 ∣ k then 1 else 0)) ∣ (baseL k : ℤ) * 7 ^ (if 16 ∣ k then 1 else 0) :=
  pp_main L L_rec k _ (16 ∣ k) (L_hg k) (L_hbig k) (L_h7 k) (L_h2 k) (L_L2 k) (L_L7 k) (L_L11 k)
    (L_L29 k) (L_L4 k) (by norm_num [gx, L, luc]) (by norm_num [gy, L, luc]) (by norm_num [L, luc])
    (by norm_num [L, luc]) (by norm_num [gx, gy, L, luc]) (by norm_num [gx, gy, L, luc]) p e hp

theorem luc_seventh_exact (k : ℕ) : 2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) *
    29 ^ (if 14 ∣ k then 1 else 0) ∣ baseL k :=
  two_eleven_29_dvd _ _ (fun h => by exact_mod_cast (L_L2 k).mpr (dvd_trans (by norm_num) h))
    (fun h => by exact_mod_cast (L_L11 k).mpr h) (fun h => by exact_mod_cast (L_L29 k).mpr h)

/-- **Main theorem (Lucas).** For every `k`, `d` divides every sum of `k` consecutive seventh
powers of Lucas numbers iff `d` divides
`L(k) · 7^[16 ∣ k] / (2^[6 ∣ k] · 11^[10 ∣ k] · 29^[14 ∣ k])`. -/
theorem luc_seventh_gcd (k d : ℕ) :
    (∀ n, d ∣ ∑ i ∈ Finset.Ico n (n + k), luc i ^ 7) ↔
      d ∣ baseL k * 7 ^ (if 16 ∣ k then 1 else 0) /
        (2 ^ (if 6 ∣ k then 1 else 0) * 11 ^ (if 10 ∣ k then 1 else 0) *
          29 ^ (if 14 ∣ k then 1 else 0)) := by
  have hc : ∀ n, ((∑ i ∈ Finset.Ico n (n + k), luc i ^ 7 : ℕ) : ℤ) = win L k n := by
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
  · exact dvd_mul_of_dvd_left (luc_seventh_exact k) _

end FibSeventh

#print axioms FibSeventh.fib_seventh_gcd
#print axioms FibSeventh.luc_seventh_gcd
#print axioms FibSeventh.fib_seventh_exact
#print axioms FibSeventh.luc_seventh_exact

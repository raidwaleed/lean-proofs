import Lift
import Mathlib.Data.ZMod.Basic

open Finset
namespace OddWindow

theorem odd_pow_mod_eight (x : ZMod 8) (r : ℕ) (hr : Odd r) (hr3 : 3 ≤ r) :
    x ^ r = x ^ 3 := by
  obtain ⟨t, ht⟩ := hr
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := by
    exact ⟨t - 1, by omega⟩
  have he : r = 2 * u + 3 := by omega
  rw [he, pow_add, pow_mul]
  have hx : x ^ 3 = 0 ∨ x ^ 2 = 1 := by
    fin_cases x <;> decide
  rcases hx with hx | hx
  · simp [hx]
  · simp [hx]


theorem U_step (a : ℤ) (n : ℕ) :
    U a (n+2) = a * U a (n+1) + U a n := by rfl

theorem W_four (a : ℤ) (r n : ℕ) :
    W a r 4 n = U a n ^ r + U a (n+1) ^ r +
      (a * U a (n+1) + U a n)^r +
      (a * (a * U a (n+1) + U a n) + U a (n+1))^r := by
  simp only [W, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.add_zero]
  rw [show n + 3 = (n+1)+2 by omega, U_step]
  simp only [Nat.add_assoc, Nat.reduceAdd, U_step]

theorem power_cast_two (x : ZMod 2) (r : ℕ) (hr : 0 < r) : x ^ r = x := by
  have hz : (0 : ZMod 2)^r = 0 := zero_pow (Nat.ne_of_gt hr)
  have ho : (1 : ZMod 2)^r = 1 := one_pow r
  fin_cases x
  · exact hz
  · exact ho

theorem four_even_all (a : ℤ) (r : ℕ) (hr : 0 < r)
    (ha : Even a) : AllD a r 4 2 := by
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [W_four]
  push_cast
  have hzero : (a : ZMod 2) = 0 := ha.intCast_zmod_two
  simp only [hzero, zero_mul, zero_add, power_cast_two _ r hr]
  have hz : (2 : ZMod 2) = 0 := by decide
  linear_combination ((U a n : ZMod 2) + (U a (n+1) : ZMod 2)) * hz


theorem odd_pow_mod_four (x : ZMod 4) (r : ℕ) (hr : Odd r) (hr3 : 3 ≤ r) :
    x ^ r = x ^ 3 := by
  obtain ⟨t, ht⟩ := hr
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := by
    exact ⟨t - 1, by omega⟩
  have he : r = 2 * u + 3 := by omega
  rw [he, pow_add, pow_mul]
  have hx : x ^ 3 = 0 ∨ x ^ 2 = 1 := by
    fin_cases x <;> decide
  rcases hx with hx | hx
  · simp [hx]
  · simp [hx]

theorem four_even_first (a : ℤ) (r : ℕ) (hr : Odd r) (hr3 : 3 ≤ r)
    (ha : Even a) : (W a r 4 0 : ZMod 4) = 2 := by
  rw [W_four]
  simp only [U]
  push_cast
  simp only [odd_pow_mod_four _ r hr hr3]
  obtain ⟨b, hb⟩ := ha
  rw [hb]
  push_cast
  generalize (b : ZMod 4) = z
  fin_cases z <;> decide

theorem four_even_exact (a : ℤ) (r : ℕ) (hr : Odd r) (hr3 : 3 ≤ r)
    (ha : Even a) : Exact a r 4 2 1 := by
  constructor
  · simpa [pow_one] using four_even_all a r (by omega) ha
  · intro h
    have hd : (4 : ℤ) ∣ W a r 4 0 := by simpa using h 0
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
    rw [four_even_first a r hr hr3 ha] at hc
    exact (by decide : (2 : ZMod 4) ≠ 0) hc


theorem W_six (a : ℤ) (r n : ℕ) :
    W a r 6 n =
      let x := U a n
      let y := U a (n+1)
      let z := a*y+x
      let t := a*z+y
      let u := a*t+z
      let v := a*u+t
      x^r+y^r+z^r+t^r+u^r+v^r := by
  have h2 := U_step a n
  have h3 := U_step a (n+1)
  have h4 := U_step a (n+2)
  have h5 := U_step a (n+3)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h3 h4 h5
  simp only [W, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.add_zero]
  rw [h5, h4, h3, h2]

theorem six_odd_all (a : ℤ) (r : ℕ) (hr : 0 < r)
    (ha : Odd a) : AllD a r 6 2 := by
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  rw [W_six]
  dsimp
  push_cast
  have hone : (a : ZMod 2) = 1 := ha.intCast_zmod_two
  simp only [hone, one_mul, power_cast_two _ r hr]
  generalize (U a n : ZMod 2) = x
  generalize (U a (n+1) : ZMod 2) = y
  fin_cases x <;> fin_cases y <;> decide

theorem six_odd_first (a : ℤ) (r : ℕ) (hr : Odd r) (hr3 : 3 ≤ r)
    (ha : Odd a) : (W a r 6 0 : ZMod 4) = 2 := by
  rw [W_six]
  dsimp
  simp only [U]
  push_cast
  simp only [odd_pow_mod_four _ r hr hr3]
  obtain ⟨b, hb⟩ := ha
  rw [hb]
  push_cast
  generalize (b : ZMod 4) = z
  fin_cases z <;> decide

theorem six_odd_exact (a : ℤ) (r : ℕ) (hr : Odd r) (hr3 : 3 ≤ r)
    (ha : Odd a) : Exact a r 6 2 1 := by
  constructor
  · simpa [pow_one] using six_odd_all a r (by omega) ha
  · intro h
    have hd : (4 : ℤ) ∣ W a r 6 0 := by simpa using h 0
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd
    rw [six_odd_first a r hr hr3 ha] at hc
    exact (by decide : (2 : ZMod 4) ≠ 0) hc

theorem four_linear (a : ℤ) (n : ℕ) :
    W a 1 4 n = (a+2)*U a n + (a*a+a+2)*U a (n+1) := by
  rw [W_four]
  ring

theorem six_linear (a : ℤ) (n : ℕ) :
    W a 1 6 n = (a*a+3)*((a+1)*U a n + (a*a+a+1)*U a (n+1)) := by
  rw [W_six]
  dsimp
  ring

theorem six_odd_linear_exact (a : ℤ) (ha : Odd a) :
    Exact a 1 6 2 2 := by
  have h4 : (4 : ℤ) ∣ a*a+3 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    obtain ⟨b, hb⟩ := ha
    rw [hb]
    push_cast
    generalize (b : ZMod 4) = z
    fin_cases z <;> decide
  constructor
  · intro n
    rw [six_linear]
    simpa using dvd_mul_of_dvd_left h4
      ((a+1)*U a n + (a*a+a+1)*U a (n+1))
  · intro h
    have h8 : (8 : ℤ) ∣ W a 1 6 0 := by simpa using h 0
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr h8
    rw [six_linear] at hc
    simp only [U, mul_zero, mul_one, zero_add] at hc
    obtain ⟨b, hb⟩ := ha
    rw [hb] at hc
    push_cast at hc
    generalize (b : ZMod 8) = z at hc
    fin_cases z <;> contradiction

theorem four_even_linear_exact (a : ℤ) (ha : Even a) :
    Exact a 1 4 2 (if a % 4 = 2 then 2 else 1) := by
  split_ifs with hmod
  · obtain ⟨b, hb⟩ : ∃ b : ℤ, a = 4*b+2 := ⟨a/4, by omega⟩
    have hc : (4 : ℤ) ∣ a+2 := by
      refine ⟨b+1, ?_⟩
      rw [hb]
      ring
    have hd : (4 : ℤ) ∣ a*a+a+2 := by
      refine ⟨4*b*b+5*b+2, ?_⟩
      rw [hb]
      ring
    constructor
    · intro n
      rw [four_linear]
      simpa using dvd_add (dvd_mul_of_dvd_left hc (U a n))
        (dvd_mul_of_dvd_left hd (U a (n+1)))
    · intro h
      have hd8 : (8 : ℤ) ∣ a*a+a+2 := by
        simpa [four_linear, U] using h 0
      have ht8 : (8 : ℤ) ∣ (a+2)+(a*a+a+2)*a := by
        simpa [four_linear, U] using h 1
      obtain ⟨d, hd⟩ := hd8
      obtain ⟨t, ht⟩ := ht8
      have hc8 : a+2 = 8*(t-d*a) := by
        linear_combination ht - a*hd
      have hf : (8 : ℤ) ∣ 4 := by
        refine ⟨(t-d*a)+d-a*(t-d*a), ?_⟩
        linear_combination hc8 + hd - a*hc8
      norm_num at hf
  · have ha0 : a % 4 = 0 := by
      obtain ⟨b, hb⟩ := ha
      omega
    obtain ⟨b, hb⟩ : ∃ b : ℤ, a = 4*b := ⟨a/4, by omega⟩
    constructor
    · simpa using four_even_all a 1 (by omega) ha
    · intro h
      have hd4 : (4 : ℤ) ∣ a*a+a+2 := by
        simpa [four_linear, U] using h 0
      have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr hd4
      rw [hb] at hc
      push_cast at hc
      have hz : (4 : ZMod 4) = 0 := by decide
      simp only [hz, zero_mul, mul_zero, add_zero, zero_add] at hc
      exact (by decide : (2 : ZMod 4) ≠ 0) hc

theorem W_add_length (a : ℤ) (r k l n : ℕ) :
    W a r (k+l) n = W a r k n + W a r l (n+k) := by
  simp [W, Finset.sum_range_add, Nat.add_assoc]

theorem allD_multiple {a : ℤ} {r L : ℕ} {d : ℤ}
    (h : AllD a r L d) (m : ℕ) : AllD a r (L*m) d := by
  intro n
  rw [block]
  exact dvd_sum fun i _ => h _

theorem allD_mod_length {a : ℤ} {r k L : ℕ} {d : ℤ}
    (hL : AllD a r L d) (hk : AllD a r k d) : AllD a r (k%L) d := by
  intro n
  have hx := hk n
  rw [show k = k%L + L*(k/L) from (Nat.mod_add_div k L).symm, W_add_length] at hx
  have hd := dvd_sub hx (allD_multiple hL (k/L) (n+k%L))
  simpa only [add_sub_cancel_right] using hd

theorem three_odd_all (a : ℤ) (r : ℕ) (hr : 0 < r) (ha : Odd a) :
    AllD a r 3 2 := by
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  simp only [W, sum_range_succ, sum_range_zero, zero_add, Nat.add_zero, U_step]
  push_cast
  rw [ha.intCast_zmod_two]
  simp only [one_mul, power_cast_two _ r hr]
  generalize (U a n : ZMod 2) = x
  generalize (U a (n+1) : ZMod 2) = y
  fin_cases x <;> fin_cases y <;> decide

theorem not_allD_small (a : ℤ) (r j : ℕ) (hr : 0 < r) (hj : 0 < j)
    (hj3 : j ≤ 3) (ha : j=3 → Even a) : ¬ AllD a r j 2 := by
  intro h
  have hz : (W a r j (if j=1 then 1 else 0) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (h _)
  interval_cases j
  · have hc : (1 : ZMod 2) = 0 := by
      simp [W, U] at hz
    exact (by decide : (1 : ZMod 2) ≠ 0) hc
  · have hc : (1 : ZMod 2) = 0 := by
      simp [W, sum_range_succ, U, zero_pow (Nat.ne_of_gt hr)] at hz
    exact (by decide : (1 : ZMod 2) ≠ 0) hc
  · have hzero : (a : ZMod 2) = 0 := (ha rfl).intCast_zmod_two
    simp only [W, sum_range_succ, sum_range_zero, zero_add, U,
      if_neg (by decide : ¬(3:ℕ)=1)] at hz
    push_cast at hz
    simp only [hzero, zero_mul, zero_add, power_cast_two _ r hr] at hz
    exact (by decide : (1 : ZMod 2) ≠ 0) hz

theorem two_exact_zero {a : ℤ} {r k : ℕ} (h : ¬AllD a r k 2) :
    Exact a r k 2 0 := by
  constructor
  · intro n
    simp
  · simpa using h

theorem even_nonfour_exact (a : ℤ) (r k : ℕ) (hr : 0 < r) (ha : Even a)
    (hk : ¬4 ∣ k) : Exact a r k 2 0 := by
  apply two_exact_zero
  intro h
  have hm := allD_mod_length (four_even_all a r hr ha) h
  exact not_allD_small a r (k%4) hr (by omega) (by omega) (fun _ => ha) hm

theorem odd_nonthree_exact (a : ℤ) (r k : ℕ) (hr : 0 < r) (ha : Odd a)
    (hk : ¬3 ∣ k) : Exact a r k 2 0 := by
  apply two_exact_zero
  intro h
  have hm := allD_mod_length (three_odd_all a r hr ha) h
  exact not_allD_small a r (k%3) hr (by omega) (by omega) (by omega) hm

theorem U_shift_linear (a : ℤ) (n i : ℕ) :
    U a (n+i) = U a n * (U a (i+1)-a*U a i) + U a (n+1)*U a i := by
  have hf : Rec a (fun j => U a (n+j)) := by
    intro j
    simpa [Nat.add_assoc] using U_step a (n+j)
  simpa using lin (fun j => U a (n+j)) hf i

def F (a : ℤ) (r B s : ℕ) (x y : ℤ) : ℤ :=
  ∑ i ∈ range B, (x*(U a (s+i+1)-a*U a (s+i))+y*U a (s+i))^r

theorem W_as_F (a : ℤ) (r B n s : ℕ) :
    W a r B (n+s) = F a r B s (U a n) (U a (n+1)) := by
  unfold W F
  apply sum_congr rfl
  intro i hi
  congr 1
  simpa [Nat.add_assoc] using U_shift_linear a n (s+i)

theorem six_odd_period_four (a : ℤ) (ha : Odd a) (n : ℕ) :
    (4 : ℤ) ∣ delta 6 (U a) n := by
  apply rec_dvd (drec (urec a) 6)
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    simp only [delta, U]
    push_cast
    obtain ⟨b, hb⟩ := ha
    rw [hb]
    push_cast
    generalize (b : ZMod 4) = z
    fin_cases z <;> decide
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    simp only [delta, U]
    push_cast
    obtain ⟨b, hb⟩ := ha
    rw [hb]
    push_cast
    generalize (b : ZMod 4) = z
    fin_cases z <;> decide

theorem four_even_period_four (a : ℤ) (ha : Even a) (n : ℕ) :
    (4 : ℤ) ∣ delta 4 (U a) n := by
  apply rec_dvd (drec (urec a) 4)
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    simp only [delta, U]
    push_cast
    obtain ⟨b, hb⟩ := ha
    rw [hb]
    push_cast
    generalize (b : ZMod 4) = z
    fin_cases z <;> decide
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
    simp only [delta, U]
    push_cast
    obtain ⟨b, hb⟩ := ha
    rw [hb]
    push_cast
    generalize (b : ZMod 4) = z
    fin_cases z <;> decide


set_option maxRecDepth 8000 in
theorem four_even_power_block_shift (a : ℤ) (r : ℕ) (hr : Odd r)
    (hr3 : 3 ≤ r) (ha : Even a) (n : ℕ) :
    (8 : ℤ) ∣ delta 4 (W a r 4) n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
  unfold delta
  rw [W_as_F a r 4 n 4, show W a r 4 n = F a r 4 0 (U a n) (U a (n+1)) by
    simpa using W_as_F a r 4 n 0]
  simp only [F, sum_range_succ, sum_range_zero, zero_add, U]
  push_cast
  simp only [odd_pow_mod_eight _ r hr hr3]
  generalize (U a n : ZMod 8) = x
  generalize (U a (n+1) : ZMod 8) = y
  obtain ⟨b, hb⟩ := ha
  rw [hb]
  push_cast
  generalize (b : ZMod 8) = z
  fin_cases z <;> fin_cases x <;> fin_cases y <;> decide

set_option maxRecDepth 8000 in
theorem six_odd_power_block_shift (a : ℤ) (r : ℕ) (hr : Odd r)
    (hr3 : 3 ≤ r) (ha : Odd a) (n : ℕ) :
    (8 : ℤ) ∣ delta 6 (W a r 6) n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
  unfold delta
  rw [W_as_F a r 6 n 6, show W a r 6 n = F a r 6 0 (U a n) (U a (n+1)) by
    simpa using W_as_F a r 6 n 0]
  simp only [F, sum_range_succ, sum_range_zero, zero_add, U]
  push_cast
  simp only [odd_pow_mod_eight _ r hr hr3]
  generalize (U a n : ZMod 8) = x
  generalize (U a (n+1) : ZMod 8) = y
  obtain ⟨b, hb⟩ := ha
  rw [hb]
  push_cast
  generalize (b : ZMod 8) = z
  fin_cases z <;> fin_cases x <;> fin_cases y <;> decide


theorem twelve_odd_all (a : ℤ) (r : ℕ) (hr : 0 < r) (ha : Odd a) :
    AllD a r 12 4 := by
  intro n
  have hdiff : (4 : ℤ) ∣ W a r 6 (n+6) - W a r 6 n := by
    apply Int.modEq_iff_dvd.mp
    apply me_sum
    intro i
    have hh := (Int.modEq_iff_dvd.mpr (six_odd_period_four a ha (n+i))).pow r
    simpa [delta, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  have he := six_odd_all a r hr ha n
  have htw : (4 : ℤ) ∣ 2 * W a r 6 n := by
    simpa using mul_dvd_mul_left 2 he
  rw [show 12=6+6 by omega, W_add_length]
  convert dvd_add htw hdiff using 1 <;> first | rfl | ring

theorem odd_pow_mod_four_uniform (x : ZMod 4) (r : ℕ) (hr : Odd r) :
    x^r = if r=1 then x else x^3 := by
  split_ifs with h
  · simp [h]
  · exact odd_pow_mod_four x r hr (by obtain ⟨m, hm⟩ := hr; omega)

set_option maxRecDepth 16000 in
theorem not_allD_three_nine (a : ℤ) (r j : ℕ) (hr : Odd r)
    (ha : Odd a) (hj : j=3 ∨ j=9) : ¬ AllD a r j 4 := by
  intro h
  have hc0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (h 0)
  have hc1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (h 1)
  have hc2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (h 2)
  have hc5 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr (h 5)
  obtain ⟨b, hb⟩ := ha
  rcases hj with rfl | rfl <;>
    simp only [W, sum_range_succ, sum_range_zero, zero_add, U] at hc0 hc1 hc2 hc5 <;>
    push_cast at hc0 hc1 hc2 hc5 <;>
    simp only [odd_pow_mod_four_uniform _ r hr] at hc0 hc1 hc2 hc5 <;>
    rw [hb] at hc0 hc1 hc2 hc5 <;>
    push_cast at hc0 hc1 hc2 hc5 <;>
    generalize (b : ZMod 4) = z at hc0 hc1 hc2 hc5 <;>
    split_ifs at hc0 hc1 hc2 hc5 <;>
    fin_cases z <;> contradiction

theorem odd_three_not_six_exact (a : ℤ) (r k : ℕ) (hr : Odd r)
    (ha : Odd a) (hk3 : 3 ∣ k) (hk6 : ¬6 ∣ k) :
    Exact a r k 2 1 := by
  have hrpos : 0 < r := by obtain ⟨m, hm⟩ := hr; omega
  constructor
  · have hk : 3*(k/3)=k := Nat.mul_div_cancel' hk3
    simpa [hk] using allD_multiple (three_odd_all a r hrpos ha) (k/3)
  · intro h
    have hh : AllD a r k 4 := by simpa using h
    have hm := allD_mod_length (twelve_odd_all a r hrpos ha) hh
    exact not_allD_three_nine a r (k%12) hr ha (by omega) hm


end OddWindow

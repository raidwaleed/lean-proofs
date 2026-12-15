import ForcePrime
import Mathlib.NumberTheory.Bertrand
namespace OddWindow
open Finset
variable {q h d r i j : ℕ}

lemma small_gap (hd : Odd d) (hodd : Odd i) (hle : i<3*d) (hdiv : d∣i) : i=d := by
  obtain ⟨m,rfl⟩ := hdiv
  have hm := (Nat.mul_lt_mul_left hd.pos).mp (by rwa [mul_comm 3] at hle : d*m<d*3)
  have ho := Nat.odd_iff.mp (hodd.of_dvd_nat (dvd_mul_left m d))
  rw [show m=1 by omega, mul_one]

lemma near_mode (hr : Odd r) (hd : Odd d) (hl : r<3*d)
    (hi : i≤r) (he : Even (r-i)) (h : d∣i+(d-1)*(r-i)) :
    i=r-i+d ∨ r-i=i+d := by
  let j := r-i
  have hij : i+j=r := by unfold j;omega
  have hd' : d-1+1=d := by have := hd.pos;omega
  have he' := Nat.even_iff.mp he
  have hr' := Nat.odd_iff.mp hr
  have hj : j%2=0 := he'
  have hx : d∣ j+(d-1)*j := by
    rw [show j+(d-1)*j=d*j by nlinarith]; exact dvd_mul_right _ _
  have hy : d∣i+(d-1)*j := h
  rcases le_total i j with hh|hh
  · have hh' := Nat.dvd_sub hx hy
    rw [Nat.add_sub_add_right] at hh'
    have := small_gap hd (Nat.odd_iff.mpr (by omega : (j-i)%2=1)) (by omega) hh'
    right; change j=i+d;omega
  · have hh' := Nat.dvd_sub hy hx
    rw [Nat.add_sub_add_right] at hh'
    have := small_gap hd (Nat.odd_iff.mpr (by omega : (i-j)%2=1)) (by omega) hh'
    left; change i=j+d;omega

lemma count_factorial (hr : Odd r) (hd : Odd d) (hle : d≤r) (hl : r<3*d) :
    count r d ∣ r.factorial := by
  let P := fun i => Even (r-i) ∧ d∣i+(d-1)*(r-i)
  have hex : ∃ i ∈ range (r+1), P i := by
    by_contra! hh
    have hz := (count_bounds hr hd hle).1
    have he : count r d=0 := sum_eq_zero (fun i hi => if_neg (hh i hi))
    omega
  obtain ⟨i,hi,he,h⟩ := hex
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [count,sum_eq_single_of_mem i hi, if_pos (And.intro he h)]
  · rw [←Nat.choose_mul_factorial_mul_factorial hi']
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  · intro j hj hne
    apply if_neg
    rintro ⟨he',h'⟩
    have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have ho := Nat.odd_iff.mp hd
    have h1 := Nat.even_iff.mp he
    have h2 := Nat.even_iff.mp he'
    have h3 := near_mode hr hd hl hi' he h
    have h4 := near_mode hr hd hl hj' he' h'
    omega

lemma no_factorial (hp : q.Prime) (hr : r<q) : ¬q∣r.factorial := by
  induction r with
  | zero => simpa using hp.not_dvd_one
  | succ r ih =>
    rw [Nat.factorial_succ,hp.dvd_mul]
    exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by omega) hr,ih (by omega)⟩

lemma no_factorial_sq (hp : q.Prime) (hr : r<2*q) : ¬q^2∣r.factorial := by
  induction r with
  | zero => simpa using (show ¬q^2∣1 by
      exact Nat.not_dvd_of_pos_of_lt (by decide) (one_lt_pow₀ hp.one_lt (by decide)))
  | succ r ih =>
    rw [Nat.factorial_succ]
    by_cases h : q∣r+1
    · obtain ⟨m,hm⟩ := h
      have : m=1 := by
        have ht : m<2 := (Nat.mul_lt_mul_left hp.pos).mp (by nlinarith)
        have hn : m≠0 := by intro e; rw [e,mul_zero] at hm;omega
        omega
      rw [this,mul_one] at hm
      rw [hm,pow_two]
      exact fun hv => no_factorial hp (by omega : r<q) (Nat.dvd_of_mul_dvd_mul_left hp.pos hv)
    · exact fun hv => ih (by omega) (hp.prime.pow_dvd_of_dvd_mul_left _ h hv)

lemma count_avoid (hr : Odd r) (hd : Odd d) (hle : d≤r) (hl : r<3*d)
    (hp : q.Prime) (hh : 0<h) (hdiv : 2*d∣q-1)
    (he : r<2*d ∨ ¬q^h∣2*d+1) : ¬q^h∣count r d := by
  have hq := hp.one_lt
  have hd' := hd.pos
  have hge := Nat.le_of_dvd (by omega : 0<q-1) hdiv
  intro hw
  have hv := hw.trans (count_factorial hr hd hle hl)
  by_cases hrq : r<q
  · exact no_factorial hp hrq ((dvd_pow_self q hh.ne').trans hv)
  have h2 : q=2*d+1 := by
    obtain ⟨m,hm⟩ := hdiv
    have hm' : m<2 := by
      by_contra! he'
      have := Nat.mul_le_mul_left (2*d) he'
      omega
    have hm1 : m≠0 := by intro h0;rw [h0,mul_zero] at hm;omega
    rw [show m=1 by omega,mul_one] at hm
    omega
  have hh2 : 2≤h := by
    by_contra! h1
    rw [show h=1 by omega,pow_one] at he
    exact (he.resolve_left (by omega)) (dvd_of_eq h2)
  exact no_factorial_sq hp (by omega : r<2*q) ((pow_dvd_pow q hh2).trans hv)

lemma divides_q (hp : q.Prime) (hq : 3≤q) (hd : Odd d)
    (α : ZMod q) (hord : orderOf α=d) (hx : α^d=1) :
    2*d∣q-1 := by
  have : Fact q.Prime := ⟨hp⟩
  have hn : α≠0 := by intro hz;rw [hz,zero_pow hd.pos.ne'] at hx;exact zero_ne_one hx
  apply hd.coprime_two_left.mul_dvd_of_dvd_of_dvd (hp.even_sub_one (by omega)).two_dvd
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

lemma prime_interval (hd : 0<d) (hr : 3*d≤r) :
    ∃ t:ℕ, t.Prime ∧ Odd t ∧ d*t≤r ∧ r<2*(d*t) := by
  by_cases h : r<4*d
  · exact ⟨3,by decide,by decide,by omega,by omega⟩
  let m := r/(2*d)
  have hm : 2≤m := (Nat.le_div_iff_mul_le (by omega : 0<2*d)).mpr (by omega)
  obtain ⟨t,ht,ht1,ht2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  refine ⟨t,ht,ht.odd_of_ne_two (by omega),?_,?_⟩
  · have he := Nat.mul_le_mul_right d ht2
    have hw : m*(2*d)≤r := Nat.div_mul_le_self _ _
    nlinarith
  · rw [←mul_assoc, mul_comm (2*d)]
    exact (Nat.div_lt_iff_lt_mul (by omega : 0<2*d)).mp ht1
end OddWindow

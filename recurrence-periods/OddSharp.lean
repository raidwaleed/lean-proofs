import Period
import Witness
open Finset
open scoped Classical
namespace OddWindow
variable {K : Type*} [Field K] {a : ℤ} {r d p k : ℕ}

lemma one_mode (α β : K) (hd : Odd d) (hr : Odd r) (hle : d ≤ r)
    (hap : α*β = -1) (ha : α^d = 1) (hb : β^d = -1) :
    ∃ i ∈ range (r+1), α^i * β^(r-i) = 1 := by
  have h1 := Nat.odd_iff.mp hd
  have h2 := Nat.odd_iff.mp hr
  let m := (r-d)/2
  have hm : r=m+m+d := by unfold m; omega
  rcases Nat.even_or_odd m with he|ho
  · refine ⟨m+d,mem_range.mpr (by omega),?_⟩
    rw [show r-(m+d)=m by omega,pow_add,ha,mul_one,←mul_pow,hap,he.neg_one_pow]
  · refine ⟨m,mem_range.mpr (by omega),?_⟩
    rw [show r-m=m+d by omega,pow_add,← mul_assoc,← mul_pow,hap,ho.neg_one_pow,hb, neg_mul_neg,one_mul]

lemma mode_sum (α β : K) (ha : α^d=1) (hb : β^d = -1) (r i : ℕ) :
    (∑ n ∈ range (2*d), (α^n)^i * (-β^n)^(r-i) * (r.choose i:K)) =
    ((2*d : ℕ):K) * ((if α^i * β^(r-i)=1 then r.choose i else 0 : ℕ) : K) := by
  let z := α^i * β^(r-i)
  have eq (n : ℕ) : (α^n)^i * (-β^n)^(r-i) * (r.choose i:K) =
      z^n * ((-1:K)^(r-i) * (r.choose i:K)) := by
    unfold z
    rw [neg_pow, mul_pow, ← pow_mul, ← pow_mul, pow_mul α i n |>.symm]
    simp only [← pow_mul, mul_comm n]
    ring
  simp_rw [eq]
  rw [← sum_mul]
  have hz : z^d = (-1:K)^(r-i) := by
    unfold z
    rw [mul_pow,←pow_mul, mul_comm i d,pow_mul,ha,one_pow,one_mul,
      ← pow_mul, mul_comm (r-i) d,pow_mul,hb]
  split_ifs with h
  · change z=1 at h
    rw [←hz,h]
    simp
  · have hh : z^(2*d) = 1 := by
      rw [mul_comm 2, pow_mul,hz,←pow_mul,mul_comm (r-i),pow_mul]
      norm_num
    rw [geom_sum_eq (show z≠1 from h),hh]
    simp

lemma geo_nonzero [CharP K p] (α β : K) (hd : Odd d) (hr : Odd r) (hle : d ≤ r)
    (hap : α*β=-1) (ha : α^d=1) (hb : β^d = -1)
    (hp : 2^r < p) (hp' : 2*d<p) :
    (∑ n ∈ range (2*d), (α^n - β^n)^r) ≠ 0 := by
  let f := fun i : ℕ => if α^i * β^(r-i)=1 then r.choose i else 0
  have hf : 0 < ∑ i ∈ range (r+1), f i := by
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    obtain ⟨i,hi,h⟩ := one_mode α β hd hr hle hap ha hb
    refine ⟨i,hi,?_⟩
    simpa [f,h] using Nat.choose_pos (show i ≤ r by simpa using mem_range.mp hi)
  have hl : (∑ i ∈ range (r+1), f i) ≤ 2^r := by
    rw [← Nat.sum_range_choose]
    apply sum_le_sum
    intro i _
    unfold f
    split <;> omega
  simp_rw [sub_eq_add_neg (α^_) (β^_), add_pow]
  rw [sum_comm]
  simp_rw [mode_sum α β ha hb]
  rw [← mul_sum,←Nat.cast_sum]
  exact mul_ne_zero (fun h => Nat.not_dvd_of_pos_of_lt (by have := hd.pos; omega) hp'
    ((CharP.cast_eq_zero_iff K p _).mp h)) (fun h => Nat.not_dvd_of_pos_of_lt hf
      (lt_of_le_of_lt hl hp) ((CharP.cast_eq_zero_iff K p _).mp h))

lemma geo_window (hp : p.Prime) (α β : ZMod p) (hd : Odd d) (hr : Odd r) (hle : d ≤ r)
    (hap : α*β= -1) (ha : α^d=1) (hb : β^d = -1)
    (hp' : 2^r < p) (hp'' : 2*d<p) (hsum : α+β=(a:ZMod p)) :
    ¬(p:ℤ) ∣ W a r (2*d) 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let V := fun n => (U a n : ZMod p)
  have hs (n : ℕ) : V (n+2) = (a:ZMod p)*V (n+1)+V n := by
    unfold V
    rw [urec a n,Int.cast_add,Int.cast_mul]
  have ht (n : ℕ) : α^n-β^n=(α-β)*V n := by
    have he := OddPowerPeriods.root_power_formula (a:ZMod p) α V (by simp [V,U])
      (by simp [V,U]) hs (by rw [← hsum];linear_combination -hap) n
    have hf := OddPowerPeriods.root_power_formula (a:ZMod p) β V (by simp [V,U])
      (by simp [V,U]) hs (by rw [← hsum];linear_combination -hap) n
    rw [he,hf]
    ring
  intro h
  apply geo_nonzero α β hd hr hle hap ha hb hp' hp''
  simp_rw [ht,mul_pow]
  rw [← mul_sum]
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  simpa [W,V] using congrArg (fun z => (α-β)^r*z) hz

lemma cast_lift (p : ℕ) [NeZero p] (a : ℤ) (b : ZMod p)
    (he : a ≡ (b.val:ℤ) [ZMOD (p:ℤ)]) : (a:ZMod p) = b := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr he.dvd
  rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at h
  exact h.symm

lemma odd_force (r d B : ℕ) (hr : Odd r) (hd : Odd d) (hd1 : 1<d) (hle : d≤r) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ b : ℤ, ∀ a : ℤ, 0<a → a ≡ b [ZMOD (p:ℤ)] →
        ∀ L, IsPeriod a r L → d ∣ L := by
  obtain ⟨q,hq,hb,α,β,hpr,hne,hord,hbeta,hperiod⟩ := odd_witness d (B+2^r+2*d) hd hd1
  have : Fact q.Prime := ⟨hq⟩
  have hx : 2*d<q := lt_of_le_of_lt (Nat.le_add_left _ _) hb
  have hy : B+2^r<q := lt_of_le_of_lt (Nat.le_add_right _ _) hb
  have hz : B<q := lt_of_le_of_lt (Nat.le_add_right _ _) hy
  refine ⟨q,hq,hz,((α+β).val:ℤ),?_⟩
  intro a ha hmod L hP
  have hs := (cast_lift q a (α+β) hmod).symm
  have hnt := geo_window hq α β hd hr hle hpr (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hord))
    hbeta (lt_of_le_of_lt (Nat.le_add_left _ _) hy) hx hs
  have he (n : ℕ) : Return a q n ↔ 2*d ∣ n := by
    let V := fun n => (U a n : ZMod q)
    have hv (i : ℕ) : V (i+2) = (a:ZMod q)*V (i+1)+V i := by
      unfold V
      rw [urec a i,Int.cast_add,Int.cast_mul]
    have hst := OddPowerPeriods.state_iff_root_powers (a:ZMod q) α β V (by simp [V,U])
      (by simp [V,U]) hv (by rw [← hs];linear_combination -hpr) (by rw [← hs];linear_combination -hpr) hne n
    rw [← hperiod,← hst,Return,← ZMod.intCast_zmod_eq_zero_iff_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub,Int.cast_one,sub_eq_zero]
  have hna : ¬ (q:ℤ) ∣ a := by
    intro hqa
    have ht := (he 2).mp (by simp [Return,U,hqa,hqa.mul_right a])
    have := Nat.le_of_dvd (by decide : 0<2) ht
    omega
  have ht : 0<2*d := by omega
  apply dvd_trans (dvd_mul_left d 2)
  apply force_period ha hr hq ht he _ hP
  obtain ⟨s,hs',hdr⟩ := depth_exists ha hq ht ((he _).mpr (dvd_refl _))
  rw [(base_exact hdr hq hna).val_eq ha ht hq]
  intro heq
  have hv := (val_iff ha ht hq r 1).mp (by omega)
  rw [pow_one] at hv
  exact hnt (hv 0)

#print axioms odd_force
end OddWindow

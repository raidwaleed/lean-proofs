import OddSharp
open Finset
namespace OddWindow

variable {q h r d b ℓ : ℕ} {a : ℤ}

def count (r d : ℕ) := ∑ i ∈ range (r+1),
    if Even (r-i) ∧ d ∣ i+(d-1)*(r-i) then r.choose i else 0

lemma count_bounds (hr : Odd r) (hd : Odd d) (hle : d ≤ r) :
    0 < count r d ∧ count r d ≤ 2^r := by
  have h1 := Nat.odd_iff.mp hd
  have h2 := Nat.odd_iff.mp hr
  let m := (r-d)/2
  have hm : r=m+m+d := by unfold m; omega
  have hdf : d-1+1=d := by omega
  constructor
  · apply sum_pos' (fun _ _ => Nat.zero_le _)
    rcases Nat.even_or_odd m with he|ho
    · refine ⟨m+d,mem_range.mpr (by omega),?_⟩
      rw [show r-(m+d)=m by omega, if_pos (And.intro he (show d ∣ m+d+(d-1)*m by
        use m+1; nlinarith))]
      exact Nat.choose_pos (by omega)
    · have he : Even (m+d) := Odd.add_odd ho hd
      refine ⟨m,mem_range.mpr (by omega),?_⟩
      rw [show r-m=m+d by omega, if_pos (And.intro he (show d ∣ m+(d-1)*(m+d) by
        use m+(d-1); nlinarith))]
      exact Nat.choose_pos (by omega)
  · rw [count,← Nat.sum_range_choose]
    apply sum_le_sum
    intro i _
    split <;> omega

lemma unit_reduce (hp : q.Prime) (hpos : 0<h) (z : ZMod (q^h))
    (hz : ZMod.castHom (show q∣q^h from dvd_pow_self q hpos.ne') (ZMod q) z ≠ 0) :
    IsUnit z := by
  have : NeZero (q^h) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have he : ¬q ∣ z.val := by
    intro hv
    apply hz
    conv_lhs => rw [← ZMod.natCast_zmod_val z]
    rw [map_natCast,ZMod.natCast_eq_zero_iff]
    exact hv
  simpa using (ZMod.isUnit_iff_coprime z.val (q^h)).mpr ((hp.coprime_iff_not_dvd.mpr he).symm.pow_right _)

lemma mode_factor {A : Type*} [CommRing A] {α β : A}
    (hd : 0<d) (ha : α^d=1) (hb : α*β= -1) (i j : ℕ) :
    α^i*β^j = (-1:A)^j * α^(i+(d-1)*j) := by
  have ht : β = -1 * α^(d-1) := by
    calc
      β = β * α^d := by rw [ha,mul_one]
      _ = _ := by rw [show α^d=α^(d-1)*α by rw [← pow_succ,Nat.sub_add_cancel hd], ← hb]
                  ring
  rw [ht,mul_pow, pow_add, pow_mul]; ring

lemma mode_iff {K : Type*} [Field K] {α β : K} (h2 : (-1:K)≠1)
    (hd : 0<d) (ha : orderOf α = d) (hb : β^d= -1) (hab : α*β= -1) (i j : ℕ) :
    α^i*β^j=1 ↔ Even j ∧ d∣i+(d-1)*j := by
  have hα : α^d=1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
  rw [mode_factor hd hα hab]
  rcases Nat.even_or_odd j with he|ho
  · rw [he.neg_one_pow,one_mul, ←orderOf_dvd_iff_pow_eq_one,ha]
    exact (and_iff_right he).symm
  · rw [←mode_factor hd hα hab]
    constructor
    · intro h
      have hh := congrArg (fun z => z^d) h
      rw [mul_pow,← pow_mul,mul_comm i d,pow_mul,hα,one_pow,one_mul,←pow_mul,
        mul_comm j d,pow_mul,hb,ho.neg_one_pow,one_pow] at hh
      contradiction
    · intro h
      exact absurd h.1 (Nat.not_even_iff_odd.mpr ho)

lemma power_moment (hp : q.Prime) (hq : 3 ≤ q) (hh : 0<h) (hd : 0<d)
    (α β : ZMod (q^h)) (ha : α^d=1) (hb : β^d= -1) (hab : α*β= -1)
    (hord : orderOf (ZMod.castHom (show q∣q^h from dvd_pow_self q hh.ne') (ZMod q) α)=d)
    (r : ℕ) :
    (∑ n ∈ range (2*d), (α^n-β^n)^r) = ((2*d:ℕ) : ZMod (q^h)) * (count r d : ZMod (q^h)) := by
  have : Fact q.Prime := ⟨hp⟩
  let φ := ZMod.castHom (show q∣q^h from dvd_pow_self q hh.ne') (ZMod q)
  have h2 : (-1:ZMod q) ≠ 1 := by
    intro he
    have h2' : ((2:ℕ):ZMod q) = 0 := by push_cast; linear_combination -he
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq ((ZMod.natCast_eq_zero_iff _ _).mp h2')
  have hw (i j : ℕ) : φ (α^i*β^j)=1 ↔ Even j ∧ d∣i+(d-1)*j := by
    rw [map_mul,map_pow,map_pow]
    apply mode_iff h2 hd hord
    · rw [← map_pow,hb,map_neg,map_one]
    · rw [←map_mul,hab,map_neg,map_one]
  simp_rw [sub_eq_add_neg (α^_) (β^_), add_pow]
  rw [sum_comm,count,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  let z := α^i*β^(r-i)
  have eq (n : ℕ) : (α^n)^i * (-β^n)^(r-i) * (r.choose i : ZMod (q^h)) =
      z^n * ((-1:ZMod (q^h))^(r-i) * (r.choose i:ZMod (q^h))) := by
    unfold z
    rw [neg_pow,mul_pow]
    simp only [←pow_mul,mul_comm n]
    ring
  simp_rw [eq]
  rw [← sum_mul]
  split_ifs with hm
  · have hz : z=1 := by
      rw [show z= _ from mode_factor hd ha hab i (r-i), hm.1.neg_one_pow,one_mul]
      obtain ⟨u,hu⟩ := hm.2
      rw [hu,pow_mul,ha,one_pow]
    simp [hz,hm.1.neg_one_pow]
  · have hz : φ z ≠ 1 := mt (hw i (r-i)).mp hm
    have hu : IsUnit (z-1) := unit_reduce hp hh _ (by change φ _ ≠ 0;rw [map_sub,map_one]; exact sub_ne_zero.mpr hz)
    have hzd : z^d = (-1:ZMod (q^h))^(r-i) := by
      unfold z
      rw [mul_pow,←pow_mul, mul_comm i d,pow_mul,ha,one_pow,one_mul,
        ← pow_mul, mul_comm (r-i) d,pow_mul,hb]
    have he : z^(2*d)=1 := by
      rw [mul_comm 2, pow_mul,hzd,←pow_mul,mul_comm (r-i),pow_mul]
      norm_num
    have ht := (hu.mul_left_eq_zero).mp (show (∑ j ∈ range (2*d), z^j)*(z-1)=0 by rw [geom_sum_mul,he,sub_self])
    rw [ht, zero_mul,Nat.cast_zero,mul_zero]

end OddWindow

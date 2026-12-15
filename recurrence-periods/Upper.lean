import Local
import Spectrum
import Moments
open Finset
namespace OddWindow
variable {a : ℤ} {k r L p T : ℕ}

def Universal (r : ℕ) : ℕ :=
  Nat.lcm 4 (Nat.lcm
    (((range (r+1)).filter (fun d => d % 2 = 1)).lcm id)
    (((range (r+1)).filter (fun q => q.Prime ∧ q ∣ r)).lcm
        (fun q => Nat.lcm (q-1) (2*(q+1)))))

lemma universal_iff (hr : 0 < r) : Universal r ∣ L ↔ Bound r L := by
  unfold Universal Bound
  rw [Nat.lcm_dvd_iff, Nat.lcm_dvd_iff, Finset.lcm_dvd_iff, Finset.lcm_dvd_iff]
  simp only [mem_filter, mem_range, id_eq, Nat.lt_succ_iff,Nat.lcm_dvd_iff, Nat.odd_iff]
  constructor
  · exact fun h => ⟨h.1,fun d ho hd => h.2.1 d ⟨hd,ho⟩,fun q hq hd =>
      h.2.2 q ⟨Nat.le_of_dvd hr hd,hq,hd⟩⟩
  · exact fun h => ⟨h.1,fun d hd => h.2.1 d hd.2 hd.1,fun q hq =>
      h.2.2 q hq.2.1 hq.2.2⟩

lemma universal_pos (r : ℕ) : 0 < Universal r := by
  apply Nat.lcm_pos (by decide)
  apply Nat.lcm_pos
  · apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    intro d hd
    exact (Nat.odd_iff.mpr (mem_filter.mp hd).2).pos.ne'
  · apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    intro q hq
    have h := (mem_filter.mp hq).2.1.one_lt
    exact (Nat.lcm_pos (by omega : 0<q-1) (by omega : 0<2*(q+1))).ne'

lemma period_exists (hk : 0 < k) (ht : Return a p k) :
    ∃ T, 0<T ∧ ∀ n, Return a p n ↔ T ∣ n := by
  let V := fun n => (U a n : ZMod p)
  have he (n : ℕ) : (V n = 0 ∧ V (n+1) = 1) ↔ Return a p n := by
    unfold V Return
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,sub_eq_zero]
  have hs (n : ℕ) : V (n+2) = (a:ZMod p)*V (n+1)+V n := by
    unfold V
    rw [urec a n,Int.cast_add,Int.cast_mul]
  obtain ⟨b,hb,h⟩ := OddPowerPeriods.exists_state_period (a:ZMod p) V (by simp [V,U])
    (by simp [V,U]) hs k hk ((he k).mpr ht)
  exact ⟨b,hb,fun n => (he n).symm.trans (h n)⟩

lemma local_at_return (ha : 0<a) (hp : p.Prime) (hp3 : 3≤p) (hr : Odd r)
    (hk : 0<k) (ht : 0<T) (htp : ∀ n, Return a p n ↔ T ∣ n) (hd : T ∣ k)
    (hna : ¬(p:ℤ) ∣ a) :
    val a r k p + val a 1 T p = val a 1 k p + val a r T p := by
  obtain ⟨m,rfl⟩ := hd
  have hm := Nat.pos_of_mul_pos_left hk
  have h := (htp T).mpr (dvd_refl T)
  rw [multiple_val ha hp hp3 hr ht h (.inl hna) hm,
      multiple_val ha hp hp3 odd_one ht h (.inl hna) hm]
  omega

lemma odd_offset (ha : 0<a) (hp : p.Prime) (hp3 : 3≤p) (hr : Odd r)
    (hk : 0<k) (hb : Bound r L) :
    val a r k p + val a 1 (k.gcd L) p = val a r (k.gcd L) p + val a 1 k p := by
  have hg := Nat.gcd_pos_of_pos_left L hk
  by_cases hpa : (p:ℤ) ∣ a
  · rw [val_div_a ha hp hp3 hr hk hpa, val_div_a ha hp hp3 hr hg hpa, add_comm]
  by_cases ht : Return a p k
  · obtain ⟨t,ht',he⟩ := period_exists hk ht
    have hd := (he _).mp ht
    by_cases htl : t ∣ L
    · have h1 := local_at_return ha hp hp3 hr hk ht' he hd hpa
      have h2 := local_at_return ha hp hp3 hr hg ht' he (Nat.dvd_gcd hd htl) hpa
      omega
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨hpr,α,β,hs,hp',hn⟩ := algebraicClosure_spectrum_exclusion p (by omega) a r L t hr hr.pos hb htl he
      have hnt : ¬Return a p (k.gcd L) := fun h => htl (((he _).mp h).trans (Nat.gcd_dvd_right _ _))
      rw [val_nonresonant α β hs hp' hn hp hp3 ha hk ht hpa hpr,
        no_return ha hp hr hg hnt, no_return ha hp odd_one hg hnt, add_zero,zero_add]
  · have hnt : ¬Return a p (k.gcd L) := by
      intro h
      obtain ⟨t,_,he⟩ := period_exists hg h
      exact ht ((he _).mpr (((he _).mp h).trans (Nat.gcd_dvd_left _ _)))
    rw [no_return ha hp hr hk ht, no_return ha hp hr hg hnt,
        no_return ha hp odd_one hk ht, no_return ha hp odd_one hg hnt]

def TwoCase (a : ℤ) (r : ℕ) : Prop :=
  ∀ k : ℕ, 0<k → ∃ e : ℕ, Exact a r k 2 e ∧ Exact a 1 k 2
    (e + (if (Odd a ∧ 6 ∣ k) ∨ (a % 4 = 2 ∧ 4 ∣ k) then 1 else 0))

lemma two_offset (ha : 0<a) (hr3 : 3 ≤ r) (hk : 0<k) (hb : Bound r L) (ht : TwoCase a r) :
    val a r k 2 + val a 1 (k.gcd L) 2 = val a r (k.gcd L) 2 + val a 1 k 2 := by
  have hg := Nat.gcd_pos_of_pos_left L hk
  obtain ⟨e,h1,h2⟩ := ht k hk
  obtain ⟨d,h3,h4⟩ := ht (k.gcd L) hg
  have h6 : 6 ∣ L := hb.twice_odd_dvd (show Odd 3 by decide) hr3
  rw [h1.val_eq ha hk Nat.prime_two,h2.val_eq ha hk Nat.prime_two,
      h3.val_eq ha hg Nat.prime_two,h4.val_eq ha hg Nat.prime_two]
  simp only [Nat.dvd_gcd_iff,h6,hb.1,and_true]
  omega

lemma reduce_with_two (ha : 0<a) (hr : Odd r) (hr3 : 3 ≤ r) (hk : 0<k)
    (hb : Bound r L) (ht : TwoCase a r) :
    G a r k * G a 1 (k.gcd L) = G a r (k.gcd L) * G a 1 k := by
  have hg := Nat.gcd_pos_of_pos_left L hk
  apply Nat.eq_of_factorization_eq (Nat.mul_pos (Gpos ha r hk) (Gpos ha 1 hg)).ne'
    (Nat.mul_pos (Gpos ha r hg) (Gpos ha 1 hk)).ne'
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (Gpos ha r hk).ne' (Gpos ha 1 hg).ne',
        Nat.factorization_mul (Gpos ha r hg).ne' (Gpos ha 1 hk).ne',Finsupp.add_apply,Finsupp.add_apply]
    by_cases h : p = 2
    · subst p; exact two_offset ha hr3 hk hb ht
    · exact odd_offset ha hp (by have := hp.two_le; omega) hr hk hb
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

noncomputable def R (a : ℤ) (r k : ℕ) : ℚ := (G a r k : ℚ) / G a 1 k
def IsPeriod (a : ℤ) (r L : ℕ) := ∀ k : ℕ, 0<k → R a r (k+L) = R a r k

lemma ratio_eq_iff (ha : 0<a) {m : ℕ} (hk : 0<k) (hm : 0<m) :
    R a r k = R a r m ↔ G a r k * G a 1 m = G a r m * G a 1 k := by
  unfold R
  rw [div_eq_div_iff (by exact_mod_cast (Gpos ha 1 hk).ne') (by exact_mod_cast (Gpos ha 1 hm).ne')]
  norm_cast

lemma val_period (ha : 0<a) (hP : IsPeriod a r L) (hk : 0<k) (p : ℕ) :
    val a r (k+L) p + val a 1 k p = val a r k p + val a 1 (k+L) p := by
  have hm : 0<k+L := by omega
  have h := congrArg (fun t : ℕ => t.factorization p) ((ratio_eq_iff ha hm hk).mp (hP k hk))
  rw [Nat.factorization_mul (Gpos ha _ hm).ne' (Gpos ha _ hk).ne',
      Nat.factorization_mul (Gpos ha _ hk).ne' (Gpos ha _ hm).ne',Finsupp.add_apply,Finsupp.add_apply] at h
  exact h

lemma force_period (ha : 0<a) (hr : Odd r) (hp : p.Prime)
    (ht : 0<T) (he : ∀ n, Return a p n ↔ T ∣ n)
    (hc : val a r T p ≠ val a 1 T p) (hP : IsPeriod a r L) : T ∣ L := by
  by_contra hn
  have hv := val_period ha hP ht p
  have hnt : ¬ Return a p (T+L) := fun h => hn ((Nat.dvd_add_right (dvd_refl _)).mp ((he _).mp h))
  rw [no_return ha hp hr (by omega) hnt,no_return ha hp odd_one (by omega) hnt] at hv
  omega

#print axioms odd_offset
end OddWindow

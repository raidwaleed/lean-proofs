import Gcd
namespace OddWindow
variable {a : ℤ} {k p r : ℕ}

lemma no_return (ha : 0 < a) (hp : p.Prime) (hr : Odd r) (hk : 0 < k)
    (hnt : ¬ Return a p k) : val a r k p = 0 := by
  by_contra! h
  have he := (val_iff ha hk hp r 1).mp (by omega)
  rw [pow_one] at he
  exact hnt (all_return hp hr he)

lemma odd_k_no_return (_hp : p.Prime) (hp3 : 3 ≤ p) (hk : Odd k) :
    ¬ Return a p k := by
  intro h
  have hu : 1 ≡ U a (k+1) [ZMOD (p:ℤ)] := Int.modEq_iff_dvd.mpr h.2
  have hz : 0 ≡ U a k [ZMOD (p:ℤ)] := Int.modEq_iff_dvd.mpr (by simpa using h.1)
  have hev := (((hu.pow 2).sub ((hz.mul_left a).mul hu)).sub (hz.pow 2))
  rw [cass,hk.neg_one_pow] at hev
  have ht : (p:ℤ) ∣ 2 := by
    have hn := hev.symm.dvd
    norm_num at hn
    exact hn
  exact Nat.not_dvd_of_pos_of_lt (by decide) hp3 (by exact_mod_cast ht)

lemma val_div_a (ha : 0<a) (hp : p.Prime) (hp3 : 3≤p) (hr : Odd r)
    (hk : 0<k) (hd : (p:ℤ) ∣ a) : val a r k p = val a 1 k p := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨m,hm⟩ := he
    rw [← two_mul] at hm
    have ht : Return a p 2 := by simp [Return,U,hd,hd.mul_right a]
    have h : 0 < m := by omega
    rw [hm, multiple_val ha hp hp3 hr (by decide) ht (.inr rfl) h,
      multiple_val ha hp hp3 odd_one (by decide) ht (.inr rfl) h,
      (one_mod_a a hp hr).val_eq ha (by decide) hp,
      (one_mod_a a hp odd_one).val_eq ha (by decide) hp]
  · rw [no_return ha hp hr hk (odd_k_no_return hp hp3 ho),
      no_return ha hp odd_one hk (odd_k_no_return hp hp3 ho)]

end OddWindow

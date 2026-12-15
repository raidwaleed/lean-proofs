import Upper
import Double
import Two

namespace OddWindow
variable {a : ℤ} {r k L : ℕ}

theorem two_exact (a : ℤ) (hr : Odd r) (hr3 : 3 ≤ r) : TwoCase a r := by
  intro k hk
  rcases Int.even_or_odd a with he | ho
  · have hn : ¬Odd a := Int.not_odd_iff_even.mpr he
    by_cases h4 : 4 ∣ k
    · obtain ⟨m,rfl⟩ := h4
      have hm : 0<m := by omega
      have hc : Close a 4 2 := four_even_period_four a he
      have hp := block_lift hc (four_even_exact a r hr hr3 he)
        (.inr ⟨rfl, four_even_power_block_shift a r hr hr3 he⟩) m hm
      have hl := block_lift hc (four_even_linear_exact a he) (.inl rfl) m hm
      refine ⟨_,hp,?_⟩
      convert hl using 1
      simp only [hn, false_and, false_or,dvd_mul_right,and_true]
      split <;> omega
    · refine ⟨0, even_nonfour_exact a r k hr.pos he h4, ?_⟩
      simpa [hn,h4] using even_nonfour_exact a 1 k (by decide) he h4
  · have hn : a%4≠2 := by obtain ⟨z,hz⟩ := ho; omega
    by_cases h6 : 6 ∣ k
    · obtain ⟨m,rfl⟩ := h6
      have hm : 0<m := by omega
      have hc : Close a 6 2 := six_odd_period_four a ho
      have hp := block_lift hc (six_odd_exact a r hr hr3 ho)
        (.inr ⟨rfl, six_odd_power_block_shift a r hr hr3 ho⟩) m hm
      have hl := block_lift hc (six_odd_linear_exact a ho) (.inl rfl) m hm
      refine ⟨_,hp,?_⟩
      convert hl using 1
      simp only [ho,dvd_mul_right,true_and,true_or,if_true]
      omega
    · by_cases h3 : 3 ∣ k
      · refine ⟨1, odd_three_not_six_exact a r k hr ho h3 h6, ?_⟩
        simpa [hn,h6] using odd_three_not_six_exact a 1 k odd_one ho h3 h6
      · refine ⟨0, odd_nonthree_exact a r k hr.pos ho h3, ?_⟩
        simpa [hn,h6] using odd_nonthree_exact a 1 k (by decide) ho h3

theorem gcd_reduction (ha : 0<a) (hr : Odd r) (hr3 : 3 ≤ r) (hk : 0<k) (hb : Bound r L) :
    R a r k = R a r (k.gcd L) :=
  (ratio_eq_iff ha hk (Nat.gcd_pos_of_pos_left _ hk)).mpr
    (reduce_with_two ha hr hr3 hk hb (two_exact a hr hr3))

theorem universal_reduction (ha : 0<a) (hr : Odd r) (hr3 : 3 ≤ r) (hk : 0<k) :
    R a r k = R a r (k.gcd (Universal r)) :=
  gcd_reduction ha hr hr3 hk ((universal_iff hr.pos).mp (dvd_refl _))

theorem universal_period (ha : 0<a) (hr : Odd r) (hr3 : 3 ≤ r) : IsPeriod a r (Universal r) := by
  intro k hk
  rw [universal_reduction ha hr hr3 (by omega : 0<k+Universal r), Nat.gcd_add_self_left]
  exact (universal_reduction ha hr hr3 hk).symm

#print axioms universal_reduction
#print axioms universal_period
end OddWindow

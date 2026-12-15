import Local
import CubeLocal
import Period
namespace OddWindow
open scoped Classical

lemma cube_nonresonant_local (a : ℤ) (k p : ℕ) (ha : 0<a) (hk : 0<k)
 (hp : p.Prime) (hp5 : 5≤p) (hna : ¬(p:ℤ)∣a) (hnA : ¬(p:ℤ)∣a^2+3) :
 val a 3 k p=val a 1 k p := by
 by_cases hret : Return a p k
 · obtain ⟨s,hs,hd⟩ := depth_exists ha hp hk hret
   have hb : val a 1 k p=s := (base_exact hd hp hna).val_eq ha hk hp
   have ip := Nat.prime_iff_prime_int.mp hp
   have hn : ¬(p:ℤ)∣a^2*(a^2+3) := by
     intro h
     rcases ip.dvd_or_dvd h with h | h
     · exact hna (ip.dvd_of_dvd_pow h)
     · exact hnA h
   have hc : IsCoprime ((p:ℤ)^s) (a^2*(a^2+3)) :=
     (ip.coprime_iff_not_dvd.mpr hn).pow_left
   have hr : ¬p^(0+1)∣3 := by
     norm_num
     intro h
     have := Nat.le_of_dvd (by decide : 0<3) h
     omega
   have hex : Exact a 3 k p s := by
     constructor
     · have hh : ∀ n, (p:ℤ)^s ∣ W a 3 k (n+1)-W a 3 k n := by
         intro n
         rw [difference]
         simpa only [Nat.add_zero] using
           (D_dvd hd hs hp (by omega) (by simp : p^0∣3) n)
       intro n
       exact hc.dvd_of_dvd_mul_left (cube_nonresonance_integral a k ((p:ℤ)^s) hh n)
     · intro h
       apply D_sharp hd hs hp (by omega) (by simp : p^0∣3) hr hna
       intro n
       rw [← difference]
       exact dvd_sub (h (n+1)) (h n)
   rw [hex.val_eq ha hk hp,hb]
 · rw [cube_no_return_val ha hk hp (by decide : Odd 3) hret,
     cube_no_return_val ha hk hp (by decide : Odd 1) hret]

lemma cube_A_two (a : ℤ) :
 (a^2+3).natAbs.factorization 2 = if Odd a then 2 else 0 := by
 have hpos : (a^2+3).natAbs ≠ 0 := by
   apply Int.natAbs_ne_zero.mpr
   nlinarith [sq_nonneg a]
 have hp : Nat.Prime 2 := by decide
 have hn8 : ¬(8:ℤ)∣a^2+3 := by
   intro hd
   have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+3) 8).mpr hd
   have ht : ∀ x : ZMod 8, x^2+3≠0 := by decide
   apply ht (a:ZMod 8)
   simpa using hh
 by_cases ho : Odd a
 · have ho' := ho
   obtain ⟨z,hz⟩ := ho
   have h4 : (4:ℤ)∣a^2+3 := by
     refine ⟨z^2+z+1,?_⟩
     rw [hz]; ring
   have hl : 2 ≤ (a^2+3).natAbs.factorization 2 := by
     apply (hp.pow_dvd_iff_le_factorization hpos).mp
     have hh := Int.dvd_natAbs.mpr h4
     exact_mod_cast hh
   have hu : ¬3 ≤ (a^2+3).natAbs.factorization 2 := by
     intro hh
     have hn := (hp.pow_dvd_iff_le_factorization hpos).mpr hh
     apply hn8
     have ht : (8:ℤ)∣((a^2+3).natAbs:ℤ) := by exact_mod_cast hn
     exact Int.dvd_natAbs.mp ht
   simp [ho']
   omega
 · have he : Even a := by
     rcases Int.even_or_odd a with he | he
     · exact he
     · exact (ho he).elim
   have hn : ¬(2:ℤ)∣a^2+3 := by
     intro hd
     obtain ⟨z,hz⟩ := he
     have ht : (2:ℤ)∣a^2 := (show (2:ℤ)∣a from ⟨z,by omega⟩).pow (by decide)
     have hx : (2:ℤ)∣3 := by
       convert dvd_sub hd ht using 1 <;> first | rfl | ring
     norm_num at hx
   have hn' : ¬2∣(a^2+3).natAbs := by
     intro hh
     exact hn (Int.dvd_natAbs.mp (by exact_mod_cast hh))
   simp [ho,Nat.factorization_eq_zero_of_not_dvd hn']

lemma cube_A_three (a : ℤ) :
 (a^2+3).natAbs.factorization 3 = if (3:ℤ)∣a then 1 else 0 := by
 have hpos : (a^2+3).natAbs ≠ 0 := by
   apply Int.natAbs_ne_zero.mpr
   nlinarith [sq_nonneg a]
 have hp : Nat.Prime 3 := by decide
 have ip := Nat.prime_iff_prime_int.mp hp
 have hn9 : ¬(9:ℤ)∣a^2+3 := by
   intro hd
   have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+3) 9).mpr hd
   have ht : ∀ x : ZMod 9, x^2+3≠0 := by decide
   apply ht (a:ZMod 9)
   simpa using hh
 by_cases hd : (3:ℤ)∣a
 · have hdA : (3:ℤ)∣a^2+3 := dvd_add (hd.pow (by decide)) (dvd_refl _)
   have hl : 1 ≤ (a^2+3).natAbs.factorization 3 := by
     apply (hp.pow_dvd_iff_le_factorization hpos).mp
     have hh := Int.dvd_natAbs.mpr hdA
     norm_num
     exact_mod_cast hh
   have hu : ¬2 ≤ (a^2+3).natAbs.factorization 3 := by
     intro hh
     have hn := (hp.pow_dvd_iff_le_factorization hpos).mpr hh
     apply hn9
     have ht : (9:ℤ)∣((a^2+3).natAbs:ℤ) := by exact_mod_cast hn
     exact Int.dvd_natAbs.mp ht
   simp [hd]
   omega
 · have hdA : ¬(3:ℤ)∣a^2+3 := by
     intro hh
     have hx : (3:ℤ)∣a^2 := by
       convert dvd_sub hh (dvd_refl (3:ℤ)) using 1 <;> first | rfl | ring
     exact hd (ip.dvd_of_dvd_pow hx)
   have hn' : ¬3∣(a^2+3).natAbs := by
     intro hh
     exact hdA (Int.dvd_natAbs.mp (by exact_mod_cast hh))
   simp [hd,Nat.factorization_eq_zero_of_not_dvd hn']

/-- Cross-multiplied cube formula, with the two-adic input isolated explicitly. -/
theorem cube_formula_balance (a : ℤ) (ha : 0<a)
 (htwo : ∀ k : ℕ, 0<k → ∃ e : ℕ,
   Exact a 3 k 2 e ∧ Exact a 1 k 2
     (e + (if (Odd a ∧ 6∣k) ∨ (a%4=2 ∧ 4∣k) then 1 else 0)))
 (k : ℕ) (hk : 0<k) :
 G a 3 k * 2^(if a%4=2 ∧ 4∣k then 1 else 0) *
   (a^2+3).natAbs^(if 6∣k then 1 else 0) =
 G a 1 k * 3^(if ¬(3:ℤ)∣a ∧ 8∣k then 1 else 0) *
   ((a^2+3).natAbs.gcd 6)^(if 6∣k then 1 else 0) := by
 have hG3 : 0<G a 3 k := Gpos ha 3 hk
 have hG1 : 0<G a 1 k := Gpos ha 1 hk
 have hA : 0<(a^2+3).natAbs := by
   apply Int.natAbs_pos.mpr
   nlinarith [sq_nonneg a]
 have hC : 0<(a^2+3).natAbs.gcd 6 := Nat.gcd_pos_of_pos_left 6 hA
 apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
 intro p
 rw [Nat.factorization_mul (by positivity) (by positivity),
   Nat.factorization_mul (by positivity) (by positivity),
   Nat.factorization_mul (by positivity) (by positivity),
   Nat.factorization_mul (by positivity) (by positivity)]
 simp only [Nat.factorization_pow, Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
   Nat.factorization_gcd hA.ne' (by decide : (6:ℕ)≠0),Finsupp.inf_apply]
 change val a 3 k p + (if a%4=2 ∧ 4∣k then 1 else 0)*(2:ℕ).factorization p +
   (if 6∣k then 1 else 0)*(a^2+3).natAbs.factorization p =
   val a 1 k p + (if ¬(3:ℤ)∣a ∧ 8∣k then 1 else 0)*(3:ℕ).factorization p +
   (if 6∣k then 1 else 0)*min ((a^2+3).natAbs.factorization p) ((6:ℕ).factorization p)
 by_cases hp : p.Prime
 · by_cases hp2 : p=2
   · subst p
     obtain ⟨e,he3,he1⟩ := htwo k hk
     have hv3 := he3.val_eq ha hk (by decide)
     have hv1 := he1.val_eq ha hk (by decide)
     have hoddnot : Odd a → a%4≠2 := by
       intro ho hh
       have := Int.odd_iff.mp ho
       omega
     norm_num [Nat.Prime.factorization (by decide : Nat.Prime 2),
       Nat.Prime.factorization (by decide : Nat.Prime 3),show 6=2*3 by decide,
       Nat.factorization_mul (by decide : 2≠0) (by decide : 3≠0),
       cube_A_two]
     by_cases ho : Odd a <;> by_cases h6 : 6∣k <;>
       by_cases h4 : a%4=2 ∧ 4∣k
     all_goals
       try have hcontra := hoddnot ho h4.1
     all_goals
       simp [ho,h6,h4] at hv1 ⊢
       first
       | exact hcontra.elim
       | simpa only [hv3] using hv1.symm
   · by_cases hp3 : p=3
     · subst p
       have hthree : (6:ℕ).factorization 3=1 := by
         rw [show 6=2*3 by decide,Nat.factorization_mul (by decide : 2≠0) (by decide : 3≠0)]
         simp [(by decide : Nat.Prime 2).factorization,(by decide : Nat.Prime 3).factorization]
       norm_num [Nat.Prime.factorization (by decide : Nat.Prime 2),
         Nat.Prime.factorization (by decide : Nat.Prime 3),hthree,cube_A_three]
       by_cases hd : (3:ℤ)∣a
       · have hv := val_div_a ha (by decide : Nat.Prime 3) (by decide)
           (by decide : Odd 3) hk hd
         simp [hd,hv]
       · have hv := cube_three_local a k ha hk hd
         simp [hd,hv]
     · have hp5 : 5≤p := by
         have := hp.two_le
         have h4 : p≠4 := by intro h; subst p; norm_num at hp
         omega
       have htwo0 : (2:ℕ).factorization p=0 := by
         rw [(by decide : Nat.Prime 2).factorization]
         simp [hp2]
       have hthree0 : (3:ℕ).factorization p=0 := by
         rw [(by decide : Nat.Prime 3).factorization]
         simp [hp3]
       have hsix0 : (6:ℕ).factorization p=0 := by
         rw [show 6=2*3 by decide,
           Nat.factorization_mul (by decide : 2≠0) (by decide : 3≠0),
           Finsupp.add_apply,htwo0,hthree0]
       simp only [htwo0,hthree0,hsix0,mul_zero,add_zero,min_zero]
       by_cases hdA : (p:ℤ)∣a^2+3
       · have hv := cube_resonant_local a k p ha hk hp hp5 hdA
         by_cases h6 : 6∣k <;> simpa [h6] using hv
       · have hfac : (a^2+3).natAbs.factorization p=0 := by
           apply Nat.factorization_eq_zero_of_not_dvd
           intro h
           exact hdA (Int.dvd_natAbs.mp (by exact_mod_cast h))
         simp only [hfac,mul_zero,add_zero]
         by_cases hda : (p:ℤ)∣a
         · exact val_div_a ha hp (by omega) (by decide : Odd 3) hk hda
         · exact cube_nonresonant_local a k p ha hk hp hp5 hda hdA
 · simp only [val,Nat.factorization_eq_zero_of_not_prime _ hp,mul_zero,add_zero,min_self]
/-- The exact cube formula for every positive coefficient and every positive length. -/
theorem cube_formula (a : ℤ) (ha : 0<a) (k : ℕ) (hk : 0<k) :
 G a 3 k * 2^(if a%4=2 ∧ 4∣k then 1 else 0) *
   (a^2+3).natAbs^(if 6∣k then 1 else 0) =
 G a 1 k * 3^(if ¬(3:ℤ)∣a ∧ 8∣k then 1 else 0) *
   ((a^2+3).natAbs.gcd 6)^(if 6∣k then 1 else 0) :=
 cube_formula_balance a ha (two_exact a (by decide : Odd 3) (by decide)) k hk

/-- The six-term obstruction, with its exact multiplicity. -/
theorem cube_gcd_six (a : ℤ) (ha : 0<a) :
 G a 3 6 = (a^2+3).natAbs.gcd 6 := by
 have hA : 0<(a^2+3).natAbs := by
   apply Int.natAbs_pos.mpr
   nlinarith [sq_nonneg a]
 have hh := cube_formula a ha 6 (by decide)
 norm_num only [show ¬4∣6 by decide, show ¬8∣6 by decide,
   show 6∣6 by decide, and_false,if_false,if_true,pow_zero,pow_one,mul_one] at hh
 rw [G_one_six_exact a ha] at hh
 apply Nat.eq_of_mul_eq_mul_right hA
 simpa only [mul_comm (a^2+3).natAbs] using hh

theorem pell_cube_six : G 2 3 6=1 := by
 rw [cube_gcd_six 2 (by norm_num)]
 norm_num

theorem coefficient_twelve_cube_six : G 12 3 6=3 := by
 rw [cube_gcd_six 12 (by norm_num)]
 norm_num

#print axioms cube_formula
#print axioms cube_gcd_six
end OddWindow

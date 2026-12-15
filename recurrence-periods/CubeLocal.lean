import Gcd
import Cubes
open Finset
namespace OddWindow

lemma cube_no_return_val (ha : 0 < a) (hk : 0 < k) (hp : p.Prime)
 (hr : Odd r) (hret : ¬Return a p k) : val a r k p=0 := by
 by_contra hh
 have h1 : 1 ≤ val a r k p := by omega
 have hw := (val_iff ha hk hp r 1).mp h1
 simp only [pow_one] at hw
 exact hret (all_return hp hr hw)

theorem G_one_six_exact (a : ℤ) (ha : 0 < a) :
 G a 1 6=(a^2+3).natAbs := by
 apply Nat.dvd_antisymm
 · have hw := (G_spec ha 1 (by decide) (G a 1 6)).mp (dvd_refl _)
   have hd := (allD_one_six a _).mp hw
   exact Int.natCast_dvd.mp hd
 · apply (G_spec ha 1 (by decide) _).mpr
   apply (allD_one_six a _).mpr
   exact Int.natAbs_dvd.mpr (dvd_refl _)

lemma cube_six_remainder (a : ℤ) : a^2+3 ∣ W a 3 6 0+6 := by
 refine ⟨a^10+6*a^8+a^7+12*a^6+3*a^5+10*a^4+3*a^3+3*a^2+3, ?_⟩
 norm_num [W,Finset.sum_range_succ,U]
 ring

lemma cube_resonant_six_val_zero (a : ℤ) (ha : 0 < a) (p : ℕ)
 (hp : p.Prime) (hp5 : 5 ≤ p) (hd : (p:ℤ) ∣ a^2+3) :
 val a 3 6 p=0 := by
 by_contra hh
 have h1 : 1 ≤ val a 3 6 p := by omega
 have hw := (val_iff ha (by decide) hp 3 1).mp h1
 have hz := hw 0
 simp only [pow_one] at hz
 have hx : (p:ℤ) ∣ 6 := by
   have ht := hd.trans (cube_six_remainder a)
   convert dvd_sub ht hz using 1 <;> first | rfl | ring
 have hx' : p ∣ 6 := by exact_mod_cast hx
 have hc := hp.dvd_mul.mp (show p ∣ 2*3 by simpa using hx')
 rcases hc with hc | hc
 · have := Nat.le_of_dvd (by decide : 0<2) hc; omega
 · have := Nat.le_of_dvd (by decide : 0<3) hc; omega

theorem cube_resonant_local (a : ℤ) (k p : ℕ) (ha : 0<a) (hk : 0<k)
 (hp : p.Prime) (hp5 : 5 ≤ p) (hd : (p:ℤ) ∣ a^2+3) :
 val a 3 k p + (if 6∣k then (a^2+3).natAbs.factorization p else 0) =
 val a 1 k p := by
 have hna : ¬(p:ℤ) ∣ a := by
   intro h
   have hx : (p:ℤ) ∣ 3 := by
     convert dvd_sub hd (h.pow (by decide : 2≠0)) using 1 <;> first | rfl | ring
   have : (p:ℤ) ≤ 3 := Int.le_of_dvd (by norm_num) hx
   omega
 by_cases h6 : 6∣k
 · obtain ⟨m,rfl⟩ := h6
   have hm : 0<m := by omega
   have ht : Return a p 6 :=
     (cube_resonant_state_six a p 6 hp hp5 hd).mpr (dvd_refl _)
   rw [multiple_val ha hp (by omega) (by decide : Odd 3) (by decide) ht (.inl hna) hm,
     multiple_val ha hp (by omega) (by decide : Odd 1) (by decide) ht (.inl hna) hm,
     cube_resonant_six_val_zero a ha p hp hp5 hd]
   simp only [dvd_mul_right,if_true,zero_add,val,G_one_six_exact a ha]
   omega
 · have ht : ¬ Return a p k := by
     intro ht
     exact h6 ((cube_resonant_state_six a p k hp hp5 hd).mp ht)
   rw [cube_no_return_val ha hk hp (by decide : Odd 3) ht,
     cube_no_return_val ha hk hp (by decide : Odd 1) ht]
   simp [h6]

theorem cube_three_local (a : ℤ) (k : ℕ) (ha : 0<a) (hk : 0<k)
 (hna : ¬(3:ℤ) ∣ a) :
 val a 3 k 3 = val a 1 k 3 + (if 8∣k then 1 else 0) := by
 have hp : Nat.Prime 3 := by decide
 have ip : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp hp
 by_cases hret : Return a 3 k
 · have h8 : 8∣k := (cube_state_mod_three a k hna).mp hret
   obtain ⟨s,hs,hd⟩ := depth_exists ha hp hk hret
   have hb : val a 1 k 3=s := (base_exact hd hp hna).val_eq ha hk hp
   have hn : ¬(3:ℤ) ∣ a^2*(a^2+3) := by
     intro h
     rcases ip.dvd_or_dvd h with h | h
     · exact hna (ip.dvd_of_dvd_pow h)
     · have ht : (3:ℤ) ∣ a^2 := by
         convert dvd_sub h (dvd_refl (3:ℤ)) using 1 <;> first | rfl | ring
       exact hna (ip.dvd_of_dvd_pow ht)
   have hc : IsCoprime ((3:ℤ)^(s+1)) (a^2*(a^2+3)) :=
     (ip.coprime_iff_not_dvd.mpr hn).pow_left
   have hex : Exact a 3 k 3 (s+1) := by
     constructor
     · have hh : ∀ n, (3:ℤ)^(s+1) ∣ W a 3 k (n+1)-W a 3 k n := by
         intro n
         rw [difference]
         exact D_dvd hd hs hp (by decide) (by norm_num : 3^1∣3) n
       intro n
       exact hc.dvd_of_dvd_mul_left (cube_nonresonance_integral a k ((3:ℤ)^(s+1)) hh n)
     · intro h
       apply D_sharp hd hs hp (by decide) (by norm_num : 3^1∣3)
         (by norm_num : ¬3^(1+1)∣3) hna
       intro n
       rw [← difference]
       exact dvd_sub (h (n+1)) (h n)
   rw [hex.val_eq ha hk hp,hb]
   simp [h8]
 · have h8 : ¬8∣k := by
     intro hh
     exact hret ((cube_state_mod_three a k hna).mpr hh)
   rw [cube_no_return_val ha hk hp (by decide : Odd 3) hret,
     cube_no_return_val ha hk hp (by decide : Odd 1) hret]
   simp [h8]

#print axioms cube_resonant_local
#print axioms cube_three_local
end OddWindow

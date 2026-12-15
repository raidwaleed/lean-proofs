import Base
open Finset
namespace OddWindow

theorem window_rec_one (a : ℤ) (k n : ℕ) :
 W a 1 k (n+2) = a * W a 1 k (n+1) + W a 1 k n := by
 unfold W
 simp only [pow_one, mul_sum, ← sum_add_distrib]
 apply sum_congr rfl
 intro i hi
 rw [show n+2+i = (n+i)+2 by omega, U]
 congr 1
 rw [show n+i+1 = n+1+i by omega]

theorem allD_one_iff (a : ℤ) (k : ℕ) (d : ℤ) :
 AllD a 1 k d ↔ d ∣ W a 1 k 0 ∧ d ∣ W a 1 k 1 := by
 constructor
 · intro h; exact ⟨h 0, h 1⟩
 · rintro ⟨h0,h1⟩ n
   induction n using Nat.twoStepInduction with
   | zero => exact h0
   | one => exact h1
   | more n hn hn1 =>
     rw [window_rec_one]
     exact dvd_add (dvd_mul_of_dvd_right hn1 a) hn

theorem six_one_zero (a : ℤ) :
 W a 1 6 0 = (a^2+3)*(a^2+a+1) := by norm_num [W, Finset.sum_range_succ, U]; ring

theorem six_one_one (a : ℤ) :
 W a 1 6 1 = (a^2+3)*(a^3+a^2+2*a+1) := by norm_num [W, Finset.sum_range_succ, U]; ring

/-- Exact divisibility characterization of H_a(6)=a²+3. -/
theorem allD_one_six (a d : ℤ) : AllD a 1 6 d ↔ d ∣ a^2+3 := by
 rw [allD_one_iff, six_one_zero, six_one_one]
 constructor
 · rintro ⟨h0,h1⟩
   have h := dvd_sub h1 (dvd_mul_of_dvd_left h0 a)
   have he : (a^2+3)*(a^3+a^2+2*a+1) -
       (a^2+3)*(a^2+a+1)*a = (a^2+3)*(a+1) := by ring
   rw [he] at h
   have h' := dvd_sub h0 (dvd_mul_of_dvd_left h a)
   have he' : (a^2+3)*(a^2+a+1) - (a^2+3)*(a+1)*a = a^2+3 := by ring
   rwa [he'] at h'
 · intro h
   exact ⟨dvd_mul_of_dvd_left h _, dvd_mul_of_dvd_left h _⟩

/-- The quartic characteristic polynomial of the cube sequence, evaluated at 1. -/
theorem cube_quartic_at_one (a : ℤ) :
 (1-(a^3+3*a)-1)*(1+a-1) = -a^2*(a^2+3) := by ring

/-- Cubes satisfy the degree-four symmetric-power recurrence, including repeated roots. -/
theorem cube_rec (a : ℤ) (n : ℕ) :
 U a (n+4)^3 = (a^3+2*a)*U a (n+3)^3 +
   (a^4+3*a^2+2)*U a (n+2)^3 -
   (a^3+2*a)*U a (n+1)^3 - U a n^3 := by
 rw [show n+4=(n+2)+2 by omega, U,
     show n+3=(n+1)+2 by omega, U, U]
 ring

/-- Every cubic window obeys the same quartic recurrence. -/
theorem cube_window_rec (a : ℤ) (k n : ℕ) :
 W a 3 k (n+4) = (a^3+2*a)*W a 3 k (n+3) +
   (a^4+3*a^2+2)*W a 3 k (n+2) -
   (a^3+2*a)*W a 3 k (n+1) - W a 3 k n := by
 unfold W
 simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
 apply sum_congr rfl
 intro i hi
 simpa only [show n+4+i=(n+i)+4 by omega,
   show n+3+i=(n+i)+3 by omega, show n+2+i=(n+i)+2 by omega,
   show n+1+i=(n+i)+1 by omega] using cube_rec a (n+i)

/-- Four windows suffice to certify any divisor, with no search cutoff assumption. -/
theorem allD_cube_iff (a : ℤ) (k : ℕ) (d : ℤ) :
 AllD a 3 k d ↔ ∀ n < 4, d ∣ W a 3 k n := by
 constructor
 · intro h n hn; exact h n
 · intro h n
   induction n using Nat.strong_induction_on with
   | h n ih =>
     by_cases hn : n < 4
     · exact h n hn
     · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4, by omega⟩
       rw [cube_window_rec]
       exact dvd_sub (dvd_sub (dvd_add
         (dvd_mul_of_dvd_right (ih (m+3) (by omega)) _)
         (dvd_mul_of_dvd_right (ih (m+2) (by omega)) _))
         (dvd_mul_of_dvd_right (ih (m+1) (by omega)) _)) (ih m (by omega))

/-- Divisibility of all window differences forces divisibility of F₃(1) times every window. -/
theorem cube_nonresonance_integral (a : ℤ) (k : ℕ) (d : ℤ)
 (hd : ∀ n, d ∣ W a 3 k (n+1) - W a 3 k n) :
 ∀ n, d ∣ (a^2*(a^2+3)) * W a 3 k n := by
 intro n
 have h1 := hd n
 have h2 := dvd_add (hd (n+1)) h1
 have h3 := dvd_add (hd (n+2)) h2
 have h4 := dvd_add (hd (n+3)) h3
 have h2' : d ∣ W a 3 k (n+2)-W a 3 k n := by
   simpa only [Nat.add_assoc, Nat.reduceAdd, sub_add_sub_cancel] using h2
 have h3' : d ∣ W a 3 k (n+3)-W a 3 k n := by
   simpa only [Nat.add_assoc, Nat.reduceAdd, sub_add_sub_cancel] using h3
 have h4' : d ∣ W a 3 k (n+4)-W a 3 k n := by
   simpa only [Nat.add_assoc, Nat.reduceAdd, sub_add_sub_cancel] using h4
 have hh := dvd_sub (dvd_sub (dvd_sub h4'
   (dvd_mul_of_dvd_right h3' (a^3+2*a)))
   (dvd_mul_of_dvd_right h2' (a^4+3*a^2+2)))
   (dvd_neg.mpr (dvd_mul_of_dvd_right h1 (a^3+2*a)))
 have he : (W a 3 k (n+4)-W a 3 k n) -
     (a^3+2*a)*(W a 3 k (n+3)-W a 3 k n) -
     (a^4+3*a^2+2)*(W a 3 k (n+2)-W a 3 k n) -
     (-(a^3+2*a)*(W a 3 k (n+1)-W a 3 k n)) =
       (a^2*(a^2+3))*W a 3 k n := by
   rw [cube_window_rec]; ring
 rw [← neg_mul] at hh
 rwa [he] at hh

/-- Prime-level nonresonance: the quartic argument supplies the missing window constant. -/
theorem cube_nonresonance_prime (a : ℤ) (k p : ℕ) (hp : p.Prime)
 (ha : ¬ (p : ℤ) ∣ a*(a^2+3))
 (hd : ∀ n, (p : ℤ) ∣ W a 3 k (n+1)-W a 3 k n) :
 AllD a 3 k (p : ℤ) := by
 have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
 have hn : ¬ (p : ℤ) ∣ a^2*(a^2+3) := by
   intro h
   rcases hprime.dvd_or_dvd h with h | h
   · exact ha (dvd_mul_of_dvd_left (hprime.dvd_of_dvd_pow h) _)
   · exact ha (dvd_mul_of_dvd_right h _)
 have hc := hprime.coprime_iff_not_dvd.mpr hn
 intro n
 exact hc.dvd_of_dvd_mul_left (cube_nonresonance_integral a k p hd n)

/-- The same nonresonance statement directly in the residue field. -/
theorem cube_nonresonance_zmod (a : ℤ) (k p : ℕ) (hp : p.Prime)
 (ha : ((a : ZMod p)*((a : ZMod p)^2+3)) ≠ 0)
 (hd : ∀ n, ((W a 3 k (n+1)-W a 3 k n : ℤ) : ZMod p)=0) :
 ∀ n, ((W a 3 k n : ℤ) : ZMod p)=0 := by
 have ha' : ¬ (p : ℤ) ∣ a*(a^2+3) := by
   intro h
   apply ha
   have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a*(a^2+3)) p).mpr h
   simpa only [Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_ofNat] using hh
 have hd' : ∀ n, (p : ℤ) ∣ W a 3 k (n+1)-W a 3 k n :=
   fun n => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (hd n)
 intro n
 exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
   (cube_nonresonance_prime a k p hp ha' hd' n)

/-- A returned initial state forces a genuine period over any residue ring. -/
theorem cube_U_period_cast (a : ℤ) (m L : ℕ)
 (h0 : ((U a L : ℤ) : ZMod m)=0)
 (h1 : ((U a (L+1) : ℤ) : ZMod m)=1) :
 Function.Periodic (fun n => ((U a n : ℤ) : ZMod m)) L := by
 intro n
 induction n using Nat.twoStepInduction with
 | zero => simpa [U] using h0
 | one => simpa [U, Nat.add_comm] using h1
 | more n hn hn1 =>
   have heq : U a (n+2+L) = a*U a (n+1+L)+U a (n+L) := by
     rw [show n+2+L=(n+L)+2 by omega, U]
     rw [show n+L+1=n+1+L by omega]
   change ((U a (n+2+L):ℤ):ZMod m) = ((U a (n+2):ℤ):ZMod m)
   rw [heq]
   change ((a*U a (n+1+L)+U a (n+L):ℤ):ZMod m) =
     ((a*U a (n+1)+U a n:ℤ):ZMod m)
   push_cast
   change ((U a (n+L):ℤ):ZMod m)=((U a n:ℤ):ZMod m) at hn
   change ((U a (n+1+L):ℤ):ZMod m)=((U a (n+1):ℤ):ZMod m) at hn1
   rw [hn1,hn]

theorem cube_resonant_state_six (a : ℤ) (p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
 (ha : (p : ℤ) ∣ a^2+3) :
 ((p : ℤ) ∣ U a k ∧ (p : ℤ) ∣ U a (k+1)-1) ↔ 6 ∣ k := by
 let : Fact p.Prime := ⟨hp⟩
 have he : (a : ZMod p)^2+3=0 := by
   have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a^2+3) p).mpr ha
   simpa using hh
 have h6 : ((U a 6 : ℤ) : ZMod p)=0 := by
   norm_num [U]
   linear_combination ((a:ZMod p)^3+(a:ZMod p))*he
 have h7 : ((U a 7 : ℤ) : ZMod p)=1 := by
   norm_num [U]
   linear_combination ((a:ZMod p)^4+2*(a:ZMod p)^2)*he
 have hper := cube_U_period_cast a p 6 h6 h7
 have hmod (n : ℕ) := hper.map_mod_nat n
 have ha0 : (a : ZMod p) ≠ 0 := by
   intro hh
   rw [hh] at he
   norm_num at he
   have hh' : (p:ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by exact_mod_cast he)
   have : (p:ℤ) ≤ 3 := Int.le_of_dvd (by norm_num) hh'
   omega
 have htwo : (2 : ZMod p) ≠ 0 := by
   intro h
   have hh : (p:ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by exact_mod_cast h)
   have : (p:ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hh
   omega
 constructor
 · rintro ⟨h,h'⟩
   have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (U a k) p).mpr h
   rw [← hmod k] at hz
   have hk : k%6<6 := Nat.mod_lt _ (by decide)
   interval_cases hv : k%6
   · exact Nat.dvd_of_mod_eq_zero hv
   · norm_num [U] at hz
   · exact (ha0 (by simpa [U] using hz)).elim
   · have hh : (2:ZMod p)=0 := by
       norm_num [U] at hz
       linear_combination he-hz
     exact (htwo hh).elim
   · have hh : (a:ZMod p)=0 := by
       norm_num [U] at hz
       linear_combination (a:ZMod p)*he-hz
     exact (ha0 hh).elim
   · have hh : (1:ZMod p)=0 := by
       norm_num [U] at hz
       linear_combination hz-(a:ZMod p)^2*he
     exact (one_ne_zero hh).elim
 · intro hk
   have hv : k%6=0 := Nat.mod_eq_zero_of_dvd hk
   have hv' : (k+1)%6=1 := by omega
   constructor
   · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
     rw [← hmod k,hv]; norm_num [U]
   · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
     push_cast
     rw [← hmod (k+1),hv']; norm_num [U]

theorem cube_state_mod_three (a : ℤ) (k : ℕ) (ha : ¬ (3:ℤ) ∣ a) :
 ((3:ℤ) ∣ U a k ∧ (3:ℤ) ∣ U a (k+1)-1) ↔ 8 ∣ k := by
 have ha0 : (a : ZMod 3) ≠ 0 := by
   intro hh
   exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp hh)
 have hcases : (a : ZMod 3)=1 ∨ (a : ZMod 3)=2 := by
   have ht : ∀ x : ZMod 3, x ≠ 0 → x=1 ∨ x=2 := by decide
   exact ht _ ha0
 have h8 : ((U a 8 : ℤ) : ZMod 3)=0 := by
   norm_num [U]
   rcases hcases with h | h <;> rw [h] <;> decide
 have h9 : ((U a 9 : ℤ) : ZMod 3)=1 := by
   norm_num [U]
   rcases hcases with h | h <;> rw [h] <;> decide
 have hper := cube_U_period_cast a 3 8 h8 h9
 have hmod (n : ℕ) := hper.map_mod_nat n
 constructor
 · rintro ⟨h,h'⟩
   have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (U a k) 3).mpr h
   have hs0 : ((U a (k+1) : ℤ) : ZMod 3)=1 := by
     have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (U a (k+1)-1) 3).mpr h'
     push_cast at hh
     exact sub_eq_zero.mp hh
   rw [← hmod k] at hz
   rw [← hmod (k+1)] at hs0
   have hs : ((U a ((k%8+1)%8) : ℤ) : ZMod 3)=1 := by
     have hn : (k+1)%8=(k%8+1)%8 := by omega
     rwa [hn] at hs0
   have hk : k%8<8 := Nat.mod_lt _ (by decide)
   interval_cases hv : k%8
   · exact Nat.dvd_of_mod_eq_zero hv
   all_goals
     simp only [U,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_zero] at hz hs
     rcases hcases with hh | hh <;> simp only [hh] at hz hs
   all_goals
     exfalso
     revert hz hs
     decide
 · intro hk
   have hv : k%8=0 := Nat.mod_eq_zero_of_dvd hk
   have hv' : (k+1)%8=1 := by omega
   constructor
   · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
     rw [← hmod k,hv]; norm_num [U]
   · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
     push_cast
     rw [← hmod (k+1),hv']; norm_num [U]
end OddWindow

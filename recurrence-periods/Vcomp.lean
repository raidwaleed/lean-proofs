import CompanionBase
import Spectrum

namespace OddWindow

theorem V_eq_U (a : ℤ) (n : ℕ) :
 V a n=2*U a (n+1)-a*U a n := by
 induction n using Nat.twoStepInduction with
 | zero => norm_num [V,U]
 | one => norm_num [V,U]; ring
 | more n hn hn1 =>
   rw [V_step,hn,hn1,show n+1+1=n+2 by omega,
     show n+2+1=(n+1)+2 by omega,urec a (n+1),urec a n]
   ring

private lemma vcomp_root_sum {K : Type*} [Field K] (a : ℤ) (α β : K)
 (hsum : α+β=(a:K)) (hprod : α*β=-1) (n : ℕ) :
 (V a n : K)=α^n+β^n := by
 induction n using Nat.twoStepInduction with
 | zero => norm_num [V]
 | one => simpa [V] using hsum.symm
 | more n hn hn1 =>
   rw [V_step]
   push_cast
   rw [hn,hn1,←hsum]
   rw [show n+2=n+1+1 by omega,pow_succ,pow_succ,pow_succ,pow_succ]
   linear_combination (α^n+β^n)*hprod

theorem V_comp (a : ℤ) (d ℓ : ℕ) (hd : Odd d) :
 V a (d*ℓ)=V (V a d) ℓ := by
 let K := AlgebraicClosure ℚ
 obtain ⟨α,β,hsum,hprod⟩ := exists_quadratic_roots (a:K) (by norm_num)
 have hsumd : α^d+β^d=((V a d:ℤ):K) := (vcomp_root_sum a α β hsum hprod d).symm
 have hprodd : α^d*β^d=(-1:K) := by
   rw [←mul_pow,hprod,hd.neg_one_pow]
 have hleft := vcomp_root_sum a α β hsum hprod (d*ℓ)
 have hright := vcomp_root_sum (V a d) (α^d) (β^d) hsumd hprodd ℓ
 apply Int.cast_injective (α:=K)
 rw [hleft,hright,pow_mul,pow_mul]

#print axioms V_comp
#print axioms V_eq_U
end OddWindow

import SeedDen
import OrderWindow
namespace OddWindow
open Finset Matrix

def basisRow (a:ℤ) (t n:ℕ) (j:Fin (t+1)) :=
  U a n ^ j.val * (U a (n+1)-a*U a n)^j.rev.val

def windowMatrix (a:ℤ) (t:ℕ) : Matrix (Fin (t+1)) (Fin (t+1)) ℤ :=
  Matrix.of fun i j => basisRow a t i.val j

def diffMatrix (a:ℤ) (t:ℕ) : Matrix (Fin (t+1)) (Fin (t+1)) ℤ :=
  Matrix.of fun i j => basisRow a t (i.val+1) j - basisRow a t i.val j

def mono (t:ℕ) (x y:ℤ) (j:Fin (t+1)) := y^j.val*x^j.rev.val*(t.choose j.val:ℤ)
variable {f:ℕ→ℤ} {a:ℤ} {t k p h:ℕ}

lemma row_expand (x y a:ℤ) (t n:ℕ) :
    (x*(U a (n+1)-a*U a n)+y*U a n)^t =
      ∑ j:Fin (t+1), basisRow a t n j * mono t x y j := by
  rw [add_comm,add_pow,Finset.sum_range]
  apply sum_congr rfl
  intro j _
  rw [basisRow,mono,show j.rev.val=t-j.val by simp [Fin.val_rev],mul_pow,mul_pow]
  ring

lemma expand_power (hf:Rec a f) (t n k:ℕ) :
    f (n+k)^t = ∑ j:Fin (t+1), basisRow a t n j * mono t (f k) (f (k+1)) j := by
  rw [←row_expand]
  have hu:Rec a (fun i => f (i+k)) := by
    intro i
    simp only [show i+2+k=i+k+2 by omega,show i+1+k=i+k+1 by omega,hf (i+k)]
  congr 1
  simpa only [zero_add,add_comm 1 k] using lin _ hu n

lemma strip_matrix {A:Matrix (Fin (t+1)) (Fin (t+1)) ℤ} (hp:p.Prime)
    (hn:¬(p:ℤ)∣A.det) {v:Fin (t+1)→ℤ} (hv:∀ i,(p:ℤ)^h∣(A *ᵥ v) i) (j:Fin (t+1)) :
    (p:ℤ)^h∣v j := by
  have hh : (p:ℤ)^h∣(A.adjugate *ᵥ A *ᵥ v) j := by
    rw [mulVec_apply,dotProduct]
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (hv i) _
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at hh
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hn hh

lemma mixed_power (hf:Rec a f) (hp:p.Prime) (ht:0<t) (hnt:¬p∣t)
    (hn:¬(p:ℤ)∣(windowMatrix a t).det)
    (hd:∀ n,(p:ℤ)^h∣f (n+k)^t-f n^t) :
    (p:ℤ)^h∣f k^(t-1)*f (k+1)-f 0^(t-1)*f 1 := by
  let v := mono t (f k) (f (k+1)) - mono t (f 0) (f 1)
  have hv (i:Fin (t+1)) : (p:ℤ)^h∣(windowMatrix a t *ᵥ v) i := by
    have hr:=hd i.val
    rw [expand_power hf t _ k,show f i.val ^ t = _ from
      (show f i.val ^t=∑ j:Fin (t+1),basisRow a t i.val j*mono t (f 0) (f 1) j by
        simpa only [add_zero] using expand_power hf t i.val 0)] at hr
    rw [show v= _ from rfl,mulVec_sub,Pi.sub_apply]
    exact hr
  let j : Fin (t+1) := ⟨1, by omega⟩
  have h1:=strip_matrix hp hn hv j
  simp only [v,Pi.sub_apply,mono,show j.val=1 from rfl,
    show j.rev.val=t-1 by simp [Fin.val_rev,j],pow_one,Nat.choose_one_right] at h1
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left h (by exact_mod_cast hnt : ¬(p:ℤ)∣(t:ℤ))
  convert h1 using 1 <;> first | rfl | ring

lemma windows_from_differences (hf:Rec a f) (hp:p.Prime) (hn:¬(p:ℤ)∣(diffMatrix a t).det) :
    (∀ n,(p:ℤ)^h∣ CW f t k n) ↔ ∀ n,(p:ℤ)^h∣f (n+k)^t-f n^t := by
  constructor
  · intro hw n
    rw [←order_CW_difference]
    exact dvd_sub (hw _) (hw _)
  intro hd
  let v (j:Fin (t+1)) := ∑ i ∈ range k, mono t (f i) (f (i+1)) j
  have he (n:ℕ) : CW f t k n= ∑ j:Fin (t+1), basisRow a t n j*v j := by
    unfold CW
    simp_rw [expand_power hf t n]
    rw [sum_comm]
    simp only [v,mul_sum]
  have hv (i:Fin (t+1)) : (p:ℤ)^h∣(diffMatrix a t *ᵥ v) i := by
    have hr:=hd i.val
    rw [←order_CW_difference,he,he,←sum_sub_distrib] at hr
    simp_rw [←sub_mul] at hr
    exact hr
  intro n
  rw [he]
  exact dvd_sum fun i _ => dvd_mul_of_dvd_right (strip_matrix hp hn hv i) _
end OddWindow


import SeedModel
open Finset Matrix
namespace OddWindow

def sample (f:ℕ→ℤ) (r:ℕ) := projVandermonde (fun i:Fin (r+1)=> f i) (fun i=> f (i.val+1))
def denom (f:ℕ→ℤ) (r:ℕ) := (sample f r).det.natAbs
def coeff (a:ℤ) (r k:ℕ) (j:Fin (r+1)) :=
  ∑ i ∈ range k, (U a (i+1)-a*U a i)^j.val*U a i^(r-j.val)*(r.choose j.val:ℤ)

lemma expand_f (a:ℤ) (r k:ℕ) (x y:ℤ) :
    F a r k 0 x y = ∑ j:Fin (r+1), x^j.val*y^j.rev.val*coeff a r k j := by
  simp only [F,zero_add,add_pow]
  rw [sum_comm,Finset.sum_range]
  apply sum_congr rfl
  intro j _
  rw [coeff,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show j.rev.val=r-j.val by simp [Fin.val_rev],mul_pow,mul_pow]
  ring

variable {a:ℤ} {f:ℕ→ℤ} {r k d D:ℕ}
lemma coeff_dvd (hf:Rec a f) (hD:denom f r ∣ D)
    (hd:∀ n,(d:ℤ)∣CW f r k n) (j:Fin (r+1)) : (d:ℤ)∣(D:ℤ)*coeff a r k j := by
  let A := sample f r
  have hv (i : Fin (r+1)) : (d:ℤ)∣(A *ᵥ coeff a r k) i := by
    have he := hd i
    rw [form_eval hf,expand_f] at he
    exact he
  have hu : (d:ℤ)∣(A.adjugate *ᵥ A *ᵥ coeff a r k) j := by
    rw [mulVec_apply,dotProduct]
    exact dvd_sum fun i _ => dvd_mul_of_dvd_right (hv i) _
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at hu
  apply hu.trans
  apply mul_dvd_mul_right
  exact Int.dvd_natCast.mpr hD

lemma sample_den (hf:Rec a f) (hD:denom f r ∣ D) : Den f a r D := by
  intro k d hd x y
  rw [expand_f,mul_sum]
  apply dvd_sum
  intro i _
  rw [mul_left_comm]
  exact dvd_mul_of_dvd_right (coeff_dvd hf hD hd i) _

lemma seed_minor (hf:Rec a f) (i m:ℕ) :
    f (i+m)*f (i+1)-f i*f (i+m+1) =
      (-1:ℤ)^i*(U a m*(f 1^2-a*f 1*f 0-f 0^2)) := by
  induction i with
  | zero =>
    simp only [zero_add,pow_zero,one_mul]
    rw [lin f hf m, lin f hf (m+1),U]
    ring
  | succ i ih =>
    rw [Nat.succ_add,hf (i+m),hf i,pow_succ]
    linear_combination -ih

lemma denom_pos (ha:0<a) (hf:Rec a f) (hn:f 1^2-a*f 1*f 0-f 0^2≠0) (r:ℕ) :
    0<denom f r := by
  apply Int.natAbs_pos.mpr
  rw [sample,det_projVandermonde]
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j hj
  have h : i.val < j.val := (show i < j from mem_Ioi.mp hj)
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_lt h
  rw [hm]
  simpa [← Nat.add_assoc] using
    (seed_minor hf i.val (m+1)).trans_ne (mul_ne_zero (by simp) (mul_ne_zero (posU ha m).ne' hn))

lemma near_rec (hf:Rec a f) {M:ℕ} (h:Near a k M) (n:ℕ) :
    f n ≡ f (n+k) [ZMOD (M:ℤ)] := by
  have h0 := Int.modEq_iff_dvd.mpr (h n)
  have h1 := Int.modEq_iff_dvd.mpr (h (n+1))
  rw [show n+1+k=n+k+1 by omega] at h1
  rw [lin f hf n,lin f hf (n+k)]
  exact ((h1.sub (h0.mul_left _)).mul_left _).add (h0.mul_left _)

lemma two_extra {p:ℕ} (hp:p.Prime) (hD:0<D) {z:ℤ}
    (h:((p^(D.factorization p+2):ℕ):ℤ) ∣ (D:ℤ)*z) : (p:ℤ)^2 ∣ z := by
  by_cases hz : z=0
  · simp [hz]
  have hz' := (Int.natAbs_pos.mpr hz).ne'
  have hh := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul,Int.natAbs_natCast,hp.pow_dvd_iff_le_factorization (mul_ne_zero hD.ne' hz'),
    Nat.factorization_mul hD.ne' hz',Finsupp.add_apply] at hh
  rw [← Nat.cast_pow, Int.natCast_dvd, hp.pow_dvd_iff_le_factorization hz']
  omega

theorem sample_shift {g:ℕ→ℕ} (hf:Rec a f) (hg:HasG f r g) (hD:denom f r ∣ D)
    (hpos:0<D) {p:ℕ} (hp:p.Prime) (hk:0<k) (h:Near a k (p^(D.factorization p+2))) :
    Shifted f r g p k := by
  intro n
  let M := p^(D.factorization p+2)
  have hw := ((hg k hk).2 (g k)).mp (dvd_refl _)
  have H : (g k:ℤ)*(M:ℤ) ∣ (D:ℤ)*(CW f r k (n+k)-CW f r k n) := by
    rw [form_eval hf,form_eval hf,expand_f,expand_f,←sum_sub_distrib,mul_sum]
    apply dvd_sum
    intro i _
    rw [←sub_mul,mul_left_comm,mul_comm _ ((D:ℤ)*_)]
    apply mul_dvd_mul (coeff_dvd hf hD hw i)
    rw [show n+k+1=n+1+k by omega]
    exact Int.modEq_iff_dvd.mp (((near_rec hf h n).pow _).mul ((near_rec hf h (n+1)).pow _))
  obtain ⟨z,hz⟩ := dvd_sub (hw (n+k)) (hw n)
  rw [hz,mul_left_comm] at H
  rw [hz]
  have hgn : (g k:ℤ) ≠ 0 := by exact_mod_cast (hg k hk).1.ne'
  exact mul_dvd_mul_left _ (two_extra hp hpos ((mul_dvd_mul_iff_left hgn).mp H))
end OddWindow


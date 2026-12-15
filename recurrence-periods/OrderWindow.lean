import SeedModel
open Finset
namespace OddWindow

lemma order_CW_difference (f : ℕ→ℤ) (r k n : ℕ) :
    CW f r k (n+1)-CW f r k n=f (n+k)^r-f n^r := by
  unfold CW
  simp_rw [show ∀i, n+1+i=n+(i+1) by intro i;omega]
  rw [←sum_sub_distrib]
  simpa using sum_range_sub (fun i=>f (n+i)^r) k

lemma order_CW_one_rec {a:ℤ} {f:ℕ→ℤ} (hf:Rec a f) (k n:ℕ) :
    CW f 1 k (n+2)=a*CW f 1 k (n+1)+CW f 1 k n := by
  unfold CW
  simp only [pow_one,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hf (n+i)

lemma order_cube_rec {a:ℤ} {f:ℕ→ℤ} (hf:Rec a f) (n:ℕ) :
    f (n+4)^3=(a^3+2*a)*f (n+3)^3+(a^4+3*a^2+2)*f (n+2)^3-
      (a^3+2*a)*f (n+1)^3-f n^3 := by
  rw [show n+4=(n+2)+2 by omega,hf,show n+3=(n+1)+2 by omega,hf,hf]
  ring

lemma order_CW_cube_rec {a:ℤ} {f:ℕ→ℤ} (hf:Rec a f) (k n:ℕ) :
    CW f 3 k (n+4)=(a^3+2*a)*CW f 3 k (n+3)+
      (a^4+3*a^2+2)*CW f 3 k (n+2)-(a^3+2*a)*CW f 3 k (n+1)-CW f 3 k n := by
  unfold CW
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using order_cube_rec hf (n+i)

lemma order_telescope {F:ℕ→ℤ} {d:ℤ}
    (h:∀n,d∣F (n+1)-F n) (n j:ℕ) : d∣F (n+j)-F n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh:=dvd_add (h (n+j)) ih
    simpa [Nat.add_assoc] using hh

theorem order_window {a:ℤ} {f:ℕ→ℤ} {p h k t:ℕ}
    (hf:Rec a f) (hp:p.Prime) (ha:¬(p:ℤ)∣a) (hc:¬(p:ℤ)∣a^2+3)
    (ht:t=1 ∨ t=3) :
    (∀n,(p:ℤ)^h∣CW f t k n) ↔
      (∀n,(p:ℤ)^h∣f (n+k)^t-f n^t) := by
  constructor
  · intro hw n
    rw [←order_CW_difference]
    exact dvd_sub (hw _) (hw _)
  · intro hd
    have hdw(n:ℕ) : (p:ℤ)^h∣CW f t k (n+1)-CW f t k n := by
      rw [order_CW_difference]
      exact hd n
    have hip:Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases ht with rfl|rfl
    · intro n
      have hh:(p:ℤ)^h∣a*CW f 1 k n := by
        convert dvd_add ((hdw n).mul_left (1-a)) (hdw (n+1)) using 1 <;>
          first | rfl | rw [show n+1+1=n+2 by omega,order_CW_one_rec hf];ring
      exact hip.pow_dvd_of_dvd_mul_left h ha hh
    · intro n
      have h1:=order_telescope hdw n 1
      have h2:=order_telescope hdw n 2
      have h3:=order_telescope hdw n 3
      have h4:=order_telescope hdw n 4
      have hh:(p:ℤ)^h∣(a^2*(a^2+3))*CW f 3 k n := by
        convert dvd_add
          (dvd_sub (dvd_sub h4 (h3.mul_left (a^3+2*a)))
            (h2.mul_left (a^4+3*a^2+2)))
          (h1.mul_left (a^3+2*a)) using 1 <;>
            first | rfl | rw [order_CW_cube_rec hf];ring
      have hcoeff:¬(p:ℤ)∣a^2*(a^2+3) := by
        intro hh
        rcases hip.dvd_mul.mp hh with hleft|hright
        · exact ha (hip.dvd_of_dvd_pow hleft)
        · exact hc hright
      exact hip.pow_dvd_of_dvd_mul_left h hcoeff hh

lemma order_scaled_geometric {a:ℤ} {f:ℕ→ℤ} {d:ℤ}
    (hf:Rec a f) (hn:d∣f 1^2-a*f 1*f 0-f 0^2) (n:ℕ) :
    d∣f n*f 0^n-f 0*f 1^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [mul_comm]
  | more n h0 h1 =>
    have hh:=dvd_sub
      (dvd_add (h1.mul_left (a*f 0)) (h0.mul_left (f 0^2)))
      (hn.mul_left (f 0*f 1^n))
    convert hh using 1 <;> first | rfl | rw [hf];simp only [pow_add,pow_one,pow_two];ring

theorem order_small {a:ℤ} {f:ℕ→ℤ} {p h k t:ℕ}
    (hf:Rec a f) (hp:p.Prime) (hx:¬(p:ℤ)∣f 0)
    (hn:(p:ℤ)^h∣f 1^2-a*f 1*f 0-f 0^2) (_ht:0<t) :
    (∀n,(p:ℤ)^h∣f (n+k)^t-f n^t) ↔
      (p:ℤ)^h∣f 1^(k*t)-f 0^(k*t) := by
  have hip:Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have cancel (j:ℕ) (z:ℤ) (hh:(p:ℤ)^h∣f 0^j*z) : (p:ℤ)^h∣z :=
    hip.pow_dvd_of_dvd_mul_left h (fun hbad=>hx (hip.dvd_of_dvd_pow hbad)) hh
  have hgeo(n:ℕ) : (p:ℤ)^h∣f n^t*f 0^(n*t)-f 0^t*f 1^(n*t) := by
    have he:=(Int.modEq_iff_dvd.mpr (order_scaled_geometric hf hn n)).pow t
    simpa only [mul_pow,←pow_mul] using he.dvd
  constructor
  · intro hs
    have hk:(p:ℤ)^h∣f k^t-f 0^t := by simpa using hs 0
    apply cancel t _
    convert dvd_sub (hk.mul_right (f 0^(k*t))) (hgeo k) using 1 <;> first | rfl | ring
  · intro hs n
    apply cancel ((n+k)*t) _
    convert dvd_add
      (dvd_sub (hgeo (n+k)) ((hgeo n).mul_left (f 0^(k*t))))
      (hs.mul_left (f 0^t*f 1^(n*t))) using 1 <;>
        first | rfl | simp only [Nat.add_mul,pow_add];ring

#print axioms order_window
#print axioms order_small
end OddWindow


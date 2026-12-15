import OrderLocal
import PrimeGeom

open Finset
namespace OddWindow

private lemma prime_norm_shift (a : ℤ) (f : ℕ → ℤ) (hf : Rec a f) (k : ℕ) :
    f (k+1)^2-a*f (k+1)*f k-f k^2=(-1:ℤ)^k*qnorm a f := by
  induction k with
  | zero => simp [qnorm]
  | succ k ih =>
    rw [show k+1+1=k+2 by omega,hf k,pow_succ]
    linear_combination -ih

theorem power_deep {a : ℤ} {f : ℕ → ℤ} {p t h k : ℕ}
    (hf : Rec a f) (hp : p.Prime) (ht : Odd t) (hnt : ¬p∣t)
    (hx : ¬(p:ℤ)∣f 0) (hn : ¬(p:ℤ)^h∣qnorm a f)
    (hA : (p:ℤ)^h∣f k^t-f 0^t)
    (hB : (p:ℤ)^h∣f k^(t-1)*f (k+1)-f 0^(t-1)*f 1) :
    ∀ n, (p:ℤ)^h∣f (n+k)-f n := by
  letI : Fact p.Prime := ⟨hp⟩
  have ip := Nat.prime_iff_prime_int.mp hp
  have hpos : 0<h := by
    by_contra hh
    have hz : h=0 := by omega
    simp [hz] at hn
  have hdown : (p:ℤ)∣(p:ℤ)^h := by simpa using pow_dvd_pow (p:ℤ) (show 1≤h by omega)
  let x := f 0
  let y := f 1
  let u := f k
  let v := f (k+1)
  let N := qnorm a f
  let sig := (-1:ℤ)^k
  have hx' : ¬(p:ℤ)∣x := hx
  have hpw (z : ℤ) : z^t=z^(t-1)*z := by rw [←pow_succ,Nat.sub_add_cancel ht.pos]
  have hz : (p:ℤ)^h∣x*v-u*y := by
    have hh := dvd_sub (hB.mul_left u) (hA.mul_left v)
    have hh' : (p:ℤ)^h∣x^(t-1)*(x*v-u*y) := by
      change (p:ℤ)^h∣x^(t-1)*(x*v-u*y)
      change (p:ℤ)^h∣u*(u^(t-1)*v-x^(t-1)*y)-v*(u^t-x^t) at hh
      rw [hpw u,hpw x] at hh
      convert hh using 1 <;> first | rfl | ring
    exact ip.pow_dvd_of_dvd_mul_left h (fun hh => hx' (ip.dvd_of_dvd_pow hh)) hh'
  have hnorm : v^2-a*v*u-u^2=sig*N := by
    simpa [u,v,N,sig] using prime_norm_shift a f hf k
  have hprod : (p:ℤ)^h∣N*(u^2-sig*x^2) := by
    have hh := dvd_neg.mpr (hz.mul_right (x*v+u*y-a*x*u))
    dsimp [N,qnorm,x,y] at hnorm
    convert hh using 1 <;> first | rfl | dsimp [N,qnorm,x,y]; linear_combination x^2*hnorm
  have hp2 : (p:ℤ)∣u^2-sig*x^2 := by
    by_contra hh
    exact hn (ip.pow_dvd_of_dvd_mul_right h hh hprod)
  have hs2 : sig^2=1 := by
    dsimp [sig]
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul]
    norm_num
  have hp4 : (p:ℤ)∣u^4-x^4 := by
    have hh := (Int.modEq_iff_dvd.mpr hp2).pow 2
    rw [Int.modEq_iff_dvd] at hh
    convert hh using 1 <;> first | rfl | rw [mul_pow,hs2]; ring
  have hx0 : (x:ZMod p)≠0 := fun hh => hx' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hh)
  have hteq : (u:ZMod p)^t=(x:ZMod p)^t := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hdown.trans hA)
    change ((u^t-x^t:ℤ):ZMod p)=0 at hh
    push_cast at hh
    exact sub_eq_zero.mp hh
  have h4eq : (u:ZMod p)^4=(x:ZMod p)^4 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp4
    push_cast at hh
    exact sub_eq_zero.mp hh
  let w : ZMod p := (u:ZMod p)/(x:ZMod p)
  have hwt : w^t=1 := by dsimp [w]; rw [div_pow,hteq,div_self (pow_ne_zero _ hx0)]
  have hw4 : w^4=1 := by dsimp [w]; rw [div_pow,h4eq,div_self (pow_ne_zero _ hx0)]
  have hc : Nat.Coprime t 4 := by simpa using (Nat.coprime_two_right.mpr ht).pow_right 2
  have how : orderOf w∣1 := by
    rw [←hc.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hwt) (orderOf_dvd_of_pow_eq_one hw4)
  have hw : w=1 := by simpa using orderOf_dvd_iff_pow_eq_one.mp how
  have huxe : (u:ZMod p)=(x:ZMod p) := (div_eq_one_iff_eq hx0).mp hw
  have hux : (p:ℤ)∣u-x := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,huxe,sub_self]
  let S : ℤ := ∑ i∈range t, u^i*x^(t-1-i)
  have hS : ¬(p:ℤ)∣S := by
    intro hh
    have hh' : (p:ℤ)^1∣∑ i∈range t, (u^1)^i*(x^1)^(t-1-i) := by simpa [S] using hh
    have hg := (prime_geometric hp hnt hx' (by decide : 0<1) (k:=1) (j:=1)).mp hh'
    exact (by simpa using hg.2 : ¬(p:ℤ)∣u-x) hux
  have hux' : (p:ℤ)^h∣u-x := by
    apply ip.pow_dvd_of_dvd_mul_left h hS
    have heq : S*(u-x)=u^t-x^t := by dsimp [S]; exact geom_sum₂_mul u x t
    rw [heq]
    exact hA
  have hvy : (p:ℤ)^h∣v-y := by
    apply ip.pow_dvd_of_dvd_mul_left h hx'
    convert dvd_add hz (hux'.mul_right y) using 1 <;> first | rfl | ring
  apply rec_dvd (drec hf k)
  · simpa [delta,u,x] using hux'
  · simpa [delta,v,y,show 1+k=k+1 by omega] using hvy

#print axioms power_deep
end OddWindow

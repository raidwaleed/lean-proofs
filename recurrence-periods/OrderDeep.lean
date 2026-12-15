import SeedModel

namespace OddWindow

private lemma rec_norm (a : ℤ) (f : ℕ → ℤ) (hf : Rec a f) (k : ℕ) :
    f (k+1)^2-a*f (k+1)*f k-f k^2 =
      (-1:ℤ)^k*(f 1^2-a*f 1*f 0-f 0^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k+1+1=k+2 by omega,hf k,pow_succ]
    linear_combination -ih

private lemma cube_mixed {a : ℤ} {f : ℕ → ℤ} {p h k : ℕ}
    (hf : Rec a f) (hp : p.Prime) (h3 : ¬p∣3)
    (ha : ¬(p:ℤ)∣a) (hb : ¬(p:ℤ)∣a^2+1)
    (hd : ∀ n, (p:ℤ)^h∣f (n+k)^3-f n^3) :
    (p:ℤ)^h∣f k^2*f (k+1)-f 0^2*f 1 := by
  have hA : (p:ℤ)^h∣f k^3-f 0^3 := by simpa using hd 0
  have hD : (p:ℤ)^h∣f (k+1)^3-f 1^3 := by simpa [Nat.add_comm] using hd 1
  have hE := hd 2
  have hF := hd 3
  rw [show 2+k=k+2 by omega,hf k,hf 0] at hE
  rw [show 3+k=k+1+2 by omega,hf (k+1),hf k,
    show 3=1+2 by decide,hf 1,hf 0] at hF
  have ip := Nat.prime_iff_prime_int.mp hp
  have h3' : ¬(p:ℤ)∣3 := by exact_mod_cast h3
  have hu : ¬(p:ℤ)∣3*a := fun hh => (ip.dvd_mul.mp hh).elim h3' ha
  have hu' : ¬(p:ℤ)∣3*a*(a^2+1) := fun hh => (ip.dvd_mul.mp hh).elim hu hb
  let B := f k^2*f (k+1)-f 0^2*f 1
  let C := f k*f (k+1)^2-f 0*f 1^2
  have hBC : (p:ℤ)^h∣B+a*C := by
    apply ip.pow_dvd_of_dvd_mul_left h hu
    convert dvd_sub (dvd_sub hE hA) (hD.mul_left (a^3)) using 1 ; first | rfl | dsimp [B,C]; ring
  have hBC' : (p:ℤ)^h∣a*B+(a^2+1)*C := by
    apply ip.pow_dvd_of_dvd_mul_left h hu'
    convert dvd_sub (dvd_sub hF (hA.mul_left (a^3))) (hD.mul_left ((a^2+1)^3)) using 1 ;
      first | rfl | dsimp [B,C]; ring
  have hC : (p:ℤ)^h∣C := by
    convert dvd_sub hBC' (hBC.mul_left a) using 1 <;> first | rfl | ring
  have hB : (p:ℤ)^h∣B := by
    convert dvd_sub hBC (hC.mul_left a) using 1 <;> first | rfl | ring
  exact hB

theorem deep_cube {a : ℤ} {f : ℕ → ℤ} {p h k : ℕ}
    (hf : Rec a f) (hp : p.Prime) (h3 : ¬p∣3)
    (ha : ¬(p:ℤ)∣a) (hb : ¬(p:ℤ)∣a^2+1) (hx : ¬(p:ℤ)∣f 0)
    (hn : ¬(p:ℤ)^h∣f 1^2-a*f 1*f 0-f 0^2)
    (hd : ∀ n, (p:ℤ)^h∣f (n+k)^3-f n^3) :
    ∀ n, (p:ℤ)^h∣f (n+k)-f n := by
  have ip := Nat.prime_iff_prime_int.mp hp
  have hhpos : 0<h := by
    by_contra hh
    have hz : h=0 := by omega
    simp [hz] at hn
  have hdown : (p:ℤ)∣(p:ℤ)^h := by
    simpa using pow_dvd_pow (p:ℤ) (show 1≤h by omega)
  let x := f 0
  let y := f 1
  let u := f k
  let v := f (k+1)
  let N := y^2-a*y*x-x^2
  let sig := (-1:ℤ)^k
  have hx' : ¬(p:ℤ)∣x := hx
  have hA : (p:ℤ)^h∣u^3-x^3 := by simpa [u,x] using hd 0
  have hB : (p:ℤ)^h∣u^2*v-x^2*y := cube_mixed hf hp h3 ha hb hd
  have hz : (p:ℤ)^h∣x*v-u*y := by
    have hh := dvd_sub (hB.mul_left u) (hA.mul_left v)
    have hh' : (p:ℤ)^h∣x^2*(x*v-u*y) := by
      convert hh using 1 <;> first | rfl | ring
    exact ip.pow_dvd_of_dvd_mul_left h (fun hpw => hx' (ip.dvd_of_dvd_pow hpw)) hh'
  have hnorm : v^2-a*v*u-u^2=sig*N := by
    simpa [u,v,N,sig,x,y,mul_comm,mul_left_comm,mul_assoc] using rec_norm a f hf k
  have hnormprod : (p:ℤ)^h∣N*(u^2-sig*x^2) := by
    have hh := dvd_neg.mpr (hz.mul_right (x*v+u*y-a*x*u))
    convert hh using 1 <;> first | rfl | dsimp [N]; linear_combination x^2*hnorm
  have hp2 : (p:ℤ)∣u^2-sig*x^2 := by
    by_contra hh
    exact hn (ip.pow_dvd_of_dvd_mul_right h hh hnormprod)
  have hs2 : sig^2=1 := by
    dsimp [sig]
    rw [←pow_mul,Nat.mul_comm k 2,pow_mul]
    norm_num
  have hp4 : (p:ℤ)∣u^4-x^4 := by
    have hh := (Int.modEq_iff_dvd.mpr hp2).pow 2
    rw [Int.modEq_iff_dvd] at hh
    convert hh using 1 ; first | rfl | rw [mul_pow,hs2]; ring
  have hpA := hdown.trans hA
  have hux : (p:ℤ)∣u-x := by
    have hh : (p:ℤ)∣x^3*(u-x) := by
      convert dvd_sub hp4 (hpA.mul_left u) using 1 <;> first | rfl | ring
    exact (ip.dvd_mul.mp hh).resolve_left (fun hpw => hx' (ip.dvd_of_dvd_pow hpw))
  have hfac : ¬(p:ℤ)∣u^2+u*x+x^2 := by
    intro hh
    have hh' : (p:ℤ)∣3*x^2 := by
      convert dvd_sub hh (hux.mul_right (u+2*x)) using 1 <;> first | rfl | ring
    rcases ip.dvd_mul.mp hh' with hh3 | hhx
    · exact h3 (by exact_mod_cast hh3)
    · exact hx' (ip.dvd_of_dvd_pow hhx)
  have hux' : (p:ℤ)^h∣u-x := by
    apply ip.pow_dvd_of_dvd_mul_right h hfac
    convert hA using 1 <;> first | rfl | ring
  have hvy : (p:ℤ)^h∣v-y := by
    apply ip.pow_dvd_of_dvd_mul_left h hx'
    convert dvd_add hz (hux'.mul_right y) using 1 ; first | rfl | ring
  apply rec_dvd (drec hf k)
  · simpa [delta,u,x] using hux'
  · simpa [delta,v,y,show 1+k=k+1 by omega] using hvy

#print axioms cube_mixed
#print axioms deep_cube
end OddWindow

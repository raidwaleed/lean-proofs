import PowerMoment
import EvenSharp
namespace OddWindow
variable {q h r d b ℓ : ℕ} {a : ℤ}

lemma ring_root {A : Type*} [CommRing A] (α : A) (hquad : α^2=(a:A)*α+1) (n : ℕ) :
    α^n=(U a (n+1):A)+(α-(a:A))*(U a n:A) := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [pow_succ,ih,urec a n,Int.cast_add,Int.cast_mul]
    linear_combination (U a n:A)*hquad

lemma ring_binet {A : Type*} [CommRing A] (α β : A) (hs : α+β=(a:A))
    (hm : α*β= -1) (n : ℕ) : α^n-β^n=(α-β)*(U a n:A) := by
  rw [ring_root (a:=a) α (by rw [←hs];linear_combination -hm),
      ring_root (a:=a) β (by rw [←hs];linear_combination -hm)]
  ring

lemma neg_one_q (hq : 3≤q) : (-1:ZMod q) ≠ 1 := by
  intro he
  have h2 : ((2:ℕ):ZMod q) = 0 := by push_cast; linear_combination -he
  exact Nat.not_dvd_of_pos_of_lt (by decide) hq ((ZMod.natCast_eq_zero_iff _ _).mp h2)

lemma split_ring (hp : q.Prime) (hq : 3≤q) (hh : 0<h) (hd : Odd d)
    (hv : ((q^h:ℕ):ℤ) ∣ 2*U a (d+1)-a*U a d) :
    ∃ α β : ZMod (q^h), α+β=(a:ZMod (q^h)) ∧ α*β= -1 ∧ α^d=1 ∧ β^d= -1 := by
  have : Fact q.Prime := ⟨hp⟩
  let φ := ZMod.castHom (show q∣q^h from dvd_pow_self q hh.ne') (ZMod q)
  let u := (U a d:ZMod (q^h))
  let v := (U a (d+1):ZMod (q^h))
  have hv' : 2*v=(a:ZMod (q^h))*u := by
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q^h)).mpr hv
    push_cast at he
    exact sub_eq_zero.mp he
  have hc : v^2-(a:ZMod (q^h))*u*v-u^2= -1 := by
    have he := cass a d
    rw [hd.neg_one_pow] at he
    unfold u v
    have e := congrArg (fun x : ℤ => (x:ZMod (q^h))) he
    push_cast at e
    exact e
  have hsum : u^2+v^2=1 := by
    rw [←hv'] at hc
    linear_combination -hc
  have hu : IsUnit u := by
    apply unit_reduce hp hh
    change φ u ≠ 0
    intro h0
    have h2 : (2:ZMod q) ≠ 0 := by
      intro e
      apply neg_one_q hq
      linear_combination -e
    have hv0 := congrArg φ hv'
    rw [map_mul,map_mul,map_ofNat,h0,mul_zero] at hv0
    have hv1 := (mul_eq_zero.mp hv0).resolve_left h2
    have hh0 := congrArg φ hsum
    rw [map_add,map_pow,map_pow,h0,hv1,map_one] at hh0
    norm_num at hh0
  let α := u⁻¹*(v+1)
  let β := u⁻¹*(v-1)
  have hx : u*α=v+1 := by unfold α; rw [←mul_assoc,ZMod.mul_inv_of_unit u hu,one_mul]
  have hy : u*β=v-1 := by unfold β; rw [←mul_assoc,ZMod.mul_inv_of_unit u hu,one_mul]
  have hs : α+β=(a:ZMod (q^h)) := by
    apply hu.mul_left_cancel
    rw [mul_add,hx,hy,mul_comm u,←hv']
    ring
  have hm : α*β= -1 := by
    apply (hu.pow 2).mul_left_cancel
    rw [show u^2*(α*β)=u*α*(u*β) by ring,hx,hy]
    linear_combination hsum
  refine ⟨α,β,hs,hm,?_,?_⟩
  · rw [ring_root (a:=a) α (by rw [←hs];linear_combination -hm)]
    change v+(α-(a:ZMod (q^h)))*u=1
    rw [sub_mul,←hv',mul_comm α,hx]
    ring
  · rw [ring_root (a:=a) β (by rw [←hs];linear_combination -hm)]
    change v+(β-(a:ZMod (q^h)))*u= -1
    rw [sub_mul,←hv',mul_comm β,hy]
    ring
end OddWindow

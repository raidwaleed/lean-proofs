import RingSplit
import Vcomp
import Companion
import Half
open Finset
namespace OddWindow
variable {q h r d b ℓ L : ℕ} {a : ℤ}

lemma exact_order (hℓ : ℓ.Prime) (ho : Odd ℓ) (hne : ¬ (q:ℤ) ∣ V a (ℓ^b))
    (α β : ZMod q) (hs : α+β=(a:ZMod q)) (hm : α*β= -1) (hx : α^(ℓ^(b+1))=1) :
    orderOf α=ℓ^(b+1) := by
  obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow hℓ).mp (orderOf_dvd_of_pow_eq_one hx)
  by_cases h : j=b+1
  · rw [he,h]
  have ht : α^(ℓ^b)=1 := orderOf_dvd_iff_pow_eq_one.mp (he ▸ pow_dvd_pow ℓ (by omega : j≤b))
  have hu := congrArg (fun z => z^(ℓ^b)) hm
  rw [mul_pow,ht,one_mul,(ho.pow (n:=b)).neg_one_pow] at hu
  exfalso
  apply hne
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,V_of_roots a α β hs hm,ht,hu,add_neg_cancel]

lemma exact_return (hp : q.Prime) (hq : 3 ≤ q) (hd : Odd d)
    (α β : ZMod q) (hs : α+β=(a:ZMod q)) (hm : α*β= -1) (hx : α^d=1) (hy : β^d= -1)
    (hord : orderOf α=d) (n : ℕ) :
    Return a q n ↔ 2*d ∣ n := by
  have : Fact q.Prime := ⟨hp⟩
  have hne : α≠β := by
    intro h
    rw [h,hy] at hx
    exact neg_one_q hq hx
  rw [Return,integer_return_iff_root_powers q a α β hs hm hne]
  constructor
  · rintro ⟨h1,h2⟩
    have hsign : (-1:ZMod q)^n=1 := by rw [←hm,mul_pow,h1,h2,one_mul]
    have hen := (neg_one_pow_eq_one_iff_even (neg_one_q hq)).mp hsign
    exact hd.coprime_two_left.mul_dvd_of_dvd_of_dvd hen.two_dvd (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  · rintro ⟨m,rfl⟩
    simp only [mul_comm 2 d,pow_mul,hx,hy]
    norm_num

lemma base_bound (ha : 0<a) (hp : q.Prime) (hd : Odd d) (hd1 : 1<d)
    (hv : ((q^h:ℕ):ℤ) ∣ V a d) (he : ∀ n, Return a q n ↔ 2*d ∣ n) :
    h ≤ val a 1 (2*d) q := by
  have hna : ¬ (q:ℤ) ∣ a := by
    intro hqa
    have ht := (he 2).mp (by simp [Return,U,hqa,hqa.mul_right a])
    have := Nat.le_of_dvd (by decide : 0<2) ht
    omega
  have ht : 0<2*d := by omega
  obtain ⟨s,_,hs⟩ := depth_exists ha hp ht ((he _).mpr (dvd_refl _))
  rw [(base_exact hs hp hna).val_eq ha ht hp]
  by_contra! hlt
  apply hs.2
  rw [V_eq_U,Nat.cast_pow] at hv
  have hv' := dvd_trans (pow_dvd_pow (q:ℤ) (show s+1≤h by omega)) hv
  obtain ⟨f,g⟩ := doubling a d
  apply rec_dvd (drec (urec a) (2*d))
  · simp only [delta,U,zero_add,sub_zero,f]
    exact hv'.mul_left _
  · simp only [delta,U,add_comm 1 (2*d),g]
    have hc := cass a d
    rw [hd.neg_one_pow] at hc
    rw [show U a d ^ 2 + U a (d+1) ^ 2 - 1 = (2*U a (d+1)-a*U a d)*U a (d+1) by linear_combination -hc]
    exact hv'.mul_right _

lemma moment_obstruction (hp : q.Prime) (hq : 3≤q) (hh : 0<h) (hd : 0<d)
    (hqd : ¬q∣d) (hn : ¬q^h ∣ count r d)
    (α β : ZMod (q^h)) (hs : α+β=(a:ZMod (q^h))) (hm : α*β= -1)
    (hx : α^d=1) (hy : β^d= -1)
    (hord : orderOf (ZMod.castHom (show q∣q^h from dvd_pow_self q hh.ne') (ZMod q) α)=d) :
    ¬(q:ℤ)^h ∣ W a r (2*d) 0 := by
  intro hw
  have he := power_moment hp hq hh hd α β hx hy hm hord r
  simp_rw [ring_binet α β hs hm,mul_pow] at he
  rw [←mul_sum,←Nat.cast_mul] at he
  rw [←Nat.cast_pow,←ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
  simp only [W,zero_add,Int.cast_sum,Int.cast_pow] at hw
  rw [hw,mul_zero,eq_comm,ZMod.natCast_eq_zero_iff] at he
  exact hn (hp.prime.pow_dvd_of_dvd_mul_left _ (fun hq2 => (hp.dvd_mul.mp hq2).elim
    (Nat.not_dvd_of_pos_of_lt (by decide) hq) hqd) he)

theorem force_prime_power (ha : 0<a) (hr : Odd r) (hℓ : ℓ.Prime) (ho : Odd ℓ)
    (hp : q.Prime) (hq : 3≤q) (hne : q≠ℓ) (hh : 0<h)
    (hv : ((q^h:ℕ):ℤ) ∣ V a (ℓ^(b+1))) (hv0 : ¬(q:ℤ)∣V a (ℓ^b))
    (hn : ¬q^h∣count r (ℓ^(b+1))) (hP : IsPeriod a r L) :
    2*ℓ^(b+1) ∣ L := by
  let d := ℓ^(b+1)
  have hd : Odd d := ho.pow
  have hd1 : 1<d := one_lt_pow₀ hℓ.one_lt (by omega)
  have ht : 0<2*d := by omega
  have hqd : ¬q ∣ d := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp (hp.dvd_of_dvd_pow h))
  obtain ⟨α,β,hs,hm,hx,hy⟩ := split_ring hp hq hh hd ((V_eq_U a d) ▸ hv : ((q^h:ℕ):ℤ) ∣ 2*U a (d+1)-a*U a d)
  let φ := ZMod.castHom (show q∣q^h from dvd_pow_self q hh.ne') (ZMod q)
  have hs' : φ α+φ β=(a:ZMod q) := by rw [←map_add,hs,map_intCast]
  have hm' : φ α*φ β= -1 := by rw [←map_mul,hm,map_neg,map_one]
  have hx' : (φ α)^d=1 := by rw [←map_pow,hx,map_one]
  have hy' : (φ β)^d= -1 := by rw [←map_pow,hy,map_neg,map_one]
  have hord := exact_order hℓ ho hv0 (φ α) (φ β) hs' hm' hx'
  have he := exact_return hp hq hd (φ α) (φ β) hs' hm' hx' hy' hord
  apply force_period ha hr hp ht he _ hP
  intro eq
  have hl := base_bound ha hp hd hd1 hv he
  rw [←eq] at hl
  exact moment_obstruction hp hq hh hd.pos hqd hn α β hs hm hx hy hord
    ((val_iff ha ht hp r h).mp hl 0)

#print axioms force_prime_power
end OddWindow

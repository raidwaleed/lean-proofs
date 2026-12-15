import SeedModel
namespace OddWindow
open Finset

private lemma order_lift_power (p j : ℕ) (hj : 0<j) (X Y : ℤ)
 (h : (p:ℤ)^j∣Y-X) :
 (p:ℤ)^(j+1)∣Y^p-X^p := by
 have hpdiv : (p:ℤ)∣Y-X :=
   (dvd_pow_self (p:ℤ) hj.ne').trans h
 have he : (Y:ZMod p)=(X:ZMod p) := by
   have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (Y-X) p).mpr hpdiv
   push_cast at hh
   exact sub_eq_zero.mp hh
 have hsum : (p:ℤ)∣∑ i∈range p, Y^i*X^(p-1-i) := by
   apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
   push_cast
   rw [he,geom_sum₂_self]
   simp
 have hh := mul_dvd_mul h hsum
 rw [←pow_succ] at hh
 have heq : (Y-X)*(∑ i∈range p,Y^i*X^(p-1-i))=Y^p-X^p := by
   rw [mul_comm,geom_sum₂_mul]
 rwa [heq] at hh

private lemma unit_at_power {p : ℕ} (hp : p.Prime) (z : ℤ)
 (hz : ¬(p:ℤ)∣z) (j : ℕ) : IsUnit (z:ZMod (p^j)) := by
 have ip := Nat.prime_iff_prime_int.mp hp
 have hc : IsCoprime z ((p:ℤ)^j) :=
   (ip.coprime_iff_not_dvd.mpr hz).symm.pow_right
 have hm := hc.map (Int.castRingHom (ZMod (p^j)))
 have hzero : (((p:ℤ)^j:ℤ):ZMod (p^j))=0 := by
   apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
   exact_mod_cast dvd_refl (p^j)
 apply isCoprime_zero_right.mp
 change IsCoprime (z:ZMod (p^j)) (((p:ℤ)^j:ℤ):ZMod (p^j)) at hm
 rwa [hzero] at hm

theorem order_tower {p : ℕ} (hp : p.Prime) (x y : ℤ)
 (hx : ¬(p:ℤ)∣x) (hy : ¬(p:ℤ)∣y) :
 ∃ d : ℕ→ℕ, d 0=1 ∧ (∀ j,0<d j) ∧
   (∀ j k : ℕ, (p:ℤ)^j∣y^k-x^k ↔ d j∣k) ∧
   (∀ j : ℕ,0<j → d (j+1)=d j ∨ d (j+1)=p*d j) := by
 classical
 let ux (j : ℕ) : (ZMod (p^j))ˣ := (unit_at_power hp x hx j).unit
 let uy (j : ℕ) : (ZMod (p^j))ˣ := (unit_at_power hp y hy j).unit
 let d (j : ℕ) := orderOf (uy j*(ux j)⁻¹)
 have hux (j : ℕ) : (ux j:ZMod (p^j))=(x:ZMod (p^j)) := IsUnit.unit_spec _
 have huy (j : ℕ) : (uy j:ZMod (p^j))=(y:ZMod (p^j)) := IsUnit.unit_spec _
 have hdpos (j : ℕ) : 0<d j := by
   let _ : NeZero (p^j) := ⟨pow_ne_zero _ hp.ne_zero⟩
   exact orderOf_pos _
 have hiff (j k : ℕ) : (p:ℤ)^j∣y^k-x^k ↔ d j∣k := by
   rw [show (p:ℤ)^j=((p^j:ℕ):ℤ) by norm_cast,
     ←ZMod.intCast_zmod_eq_zero_iff_dvd]
   push_cast
   rw [sub_eq_zero]
   change ((y:ZMod (p^j))^k=(x:ZMod (p^j))^k) ↔
     orderOf (uy j*(ux j)⁻¹)∣k
   rw [orderOf_dvd_iff_pow_eq_one,mul_pow,inv_pow,mul_inv_eq_one]
   rw [Units.ext_iff]
   simp only [Units.val_pow_eq_pow_val,hux,huy]
 refine ⟨d,?_,hdpos,hiff,?_⟩
 · change orderOf (uy 0*(ux 0)⁻¹)=1
   apply orderOf_eq_one_iff.mpr
   let _ : Subsingleton (ZMod (p^0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
   apply Units.ext
   exact Subsingleton.elim _ _
 · intro j hj
   have hdown : d j∣d (j+1) := by
     apply (hiff j _).mp
     exact (pow_dvd_pow (p:ℤ) (Nat.le_succ j)).trans
       ((hiff (j+1) _).mpr (dvd_refl _))
   have hup : d (j+1)∣p*d j := by
     apply (hiff (j+1) _).mp
     have hh := order_lift_power p j hj (x^(d j)) (y^(d j))
       ((hiff j _).mpr (dvd_refl _))
     simpa only [←pow_mul,Nat.mul_comm] using hh
   obtain ⟨u,hu⟩ := hdown
   have hud : u∣p := by
     rw [hu,mul_comm p (d j)] at hup
     exact (Nat.mul_dvd_mul_iff_left (hdpos j)).mp hup
   rcases (Nat.dvd_prime hp).mp hud with h | h
   · left
     simp [hu,h]
   · right
     simp [hu,h,mul_comm]

#print axioms order_tower
end OddWindow


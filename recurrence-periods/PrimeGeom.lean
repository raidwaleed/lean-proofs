import OrderLocal
namespace OddWindow
theorem prime_geometric {x y:ℤ} {p k j t:ℕ} (hp:p.Prime) (hnt:¬p∣t)
    (hx:¬(p:ℤ)∣x) (hj:0<j) :
    (p:ℤ)^j ∣ (∑ i ∈ Finset.range t, (y^k)^i * (x^k)^(t-1-i)) ↔
      (p:ℤ)^j∣y^(k*t)-x^(k*t) ∧ ¬(p:ℤ)∣y^k-x^k := by
  let S : ℤ := ∑ i ∈ Finset.range t, (y^k)^i * (x^k)^(t-1-i)
  have heq : S * (y^k-x^k) = y^(k*t)-x^(k*t) := by
    dsimp [S]
    rw [geom_sum₂_mul,←pow_mul,←pow_mul]
  have hn : (p:ℤ)∣S → ¬(p:ℤ)∣y^k-x^k := by
    intro hs hd
    let : Fact p.Prime := ⟨hp⟩
    have hx0 : (x:ZMod p) ≠ 0 :=
      fun h => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have ht0 : (t:ZMod p) ≠ 0 := by
      intro h
      have h' : ((t:ℤ):ZMod p)=0 := by simpa using h
      exact hnt (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'))
    have hxy : (y:ZMod p)^k=(x:ZMod p)^k := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      push_cast at h
      exact sub_eq_zero.mp h
    have hS := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs
    dsimp [S] at hS
    push_cast at hS
    rw [hxy,geom_sum₂_self] at hS
    exact (mul_ne_zero ht0 (pow_ne_zero _ (pow_ne_zero _ hx0))) hS
  constructor
  · intro h
    exact ⟨heq ▸ h.mul_right _,hn ((dvd_pow_self (p:ℤ) hj.ne').trans h)⟩
  · rintro ⟨h,hd⟩
    rw [←heq] at h
    exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right j hd h
#print axioms prime_geometric
end OddWindow


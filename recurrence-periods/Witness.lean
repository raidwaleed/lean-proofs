import Base
import Mathlib.NumberTheory.PrimesCongruentOne

namespace OddWindow

theorem odd_witness (d B : ℕ) (hd : Odd d) (hd1 : 1 < d) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧
      ∃ α β : ZMod p, α * β = -1 ∧ α ≠ β ∧
      orderOf α = d ∧ β^d = -1 ∧
      (∀ n, (α^n = 1 ∧ β^n = 1 ↔ 2*d ∣ n)) := by
  obtain ⟨p, hp, hB, hpmod⟩ := Nat.exists_prime_gt_modEq_one
    (max B 2) (show d ≠ 0 by omega)
  have hp2 : 2 < p := lt_of_le_of_lt (le_max_right B 2) hB
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨hp2⟩
  have hdp : d ∣ p-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp hpmod.symm
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hgo : orderOf g = p-1 := by
    calc
      orderOf g = Nat.card (ZMod p)ˣ := hg
      _ = Fintype.card (ZMod p)ˣ := Nat.card_eq_fintype_card
      _ = p-1 := ZMod.card_units p
  let u := g^(orderOf g/d)
  let α : ZMod p := u
  let β : ZMod p := -α⁻¹
  have hα0 : α ≠ 0 := Units.ne_zero u
  have horder : orderOf α = d := by
    rw [show orderOf α = orderOf u from orderOf_units]
    exact orderOf_pow_orderOf_div (by omega) (hgo ▸ hdp)
  have hpow : α^d = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one α
  have hβpow : β^d = -1 := by
    dsimp [β]
    rw [neg_pow, inv_pow, hpow, inv_one, mul_one, hd.neg_one_pow]
  have hproduct : α*β = -1 := by
    dsimp [β]
    rw [mul_neg, mul_inv_cancel₀ hα0]
  have hne : α ≠ β := by
    intro heq
    have hh := congrArg (fun z : ZMod p => z^d) heq
    rw [hpow, hβpow] at hh
    exact ZMod.neg_one_ne_one hh.symm
  refine ⟨p, hp, lt_of_le_of_lt (le_max_left B 2) hB, α, β,
    hproduct, hne, horder, hβpow, ?_⟩
  intro n
  constructor
  · rintro ⟨hnα, hnβ⟩
    have hdn : d ∣ n := horder ▸ orderOf_dvd_of_pow_eq_one hnα
    have hsign : (-1 : ZMod p)^n = 1 := by
      have hh : β^n = (-1 : ZMod p)^n := by
        dsimp [β]
        rw [neg_pow, inv_pow, hnα, inv_one, mul_one]
      rw [← hh]
      exact hnβ
    have hen : Even n := (neg_one_pow_eq_one_iff_even ZMod.neg_one_ne_one).mp hsign
    exact hd.coprime_two_left.mul_dvd_of_dvd_of_dvd hen.two_dvd hdn
  · intro hn
    obtain ⟨m, hm⟩ := hn
    have hdn : d ∣ n := by
      refine ⟨2*m, ?_⟩
      rw [hm]
      ring
    have hen : Even n := by
      refine ⟨d*m, ?_⟩
      rw [hm]
      ring
    have hnα : α^n = 1 := orderOf_dvd_iff_pow_eq_one.mp (horder ▸ hdn)
    refine ⟨hnα, ?_⟩
    dsimp [β]
    rw [neg_pow, inv_pow, hnα, inv_one, mul_one, hen.neg_one_pow]

#print axioms odd_witness
end OddWindow

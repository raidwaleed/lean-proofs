import Spectrum
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace OddWindow

theorem integer_return_iff_root_powers {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (a : ℤ) (α β : K) (hsum : α + β = (a : K)) (hprod : α * β = -1)
    (hne : α ≠ β) (n : ℕ) :
    ((p : ℤ) ∣ U a n ∧ (p : ℤ) ∣ U a (n + 1) - 1) ↔
      (α ^ n = 1 ∧ β ^ n = 1) := by
  let V : ℕ → K := fun n => (U a n : K)
  have h0 : V 0 = 0 := by simp [V, U]
  have h1 : V 1 = 1 := by simp [V, U]
  have hrec : ∀ n, V (n + 2) = (a : K) * V (n + 1) + V n := by
    intro n
    have hh := congrArg (Int.castRingHom K)
      (show U a (n + 2) = a * U a (n + 1) + U a n from rfl)
    simpa only [map_add, map_mul, Int.coe_castRingHom] using hh
  have hqa : α ^ 2 = (a : K) * α + 1 := by
    rw [← hsum]; linear_combination -hprod
  have hqb : β ^ 2 = (a : K) * β + 1 := by
    rw [← hsum]; linear_combination -hprod
  have hz : V n = 0 ↔ (p : ℤ) ∣ U a n := CharP.intCast_eq_zero_iff K p _
  have ho : V (n + 1) = 1 ↔ (p : ℤ) ∣ U a (n + 1) - 1 := by
    calc
      V (n + 1) = 1 ↔ ((U a (n + 1) - 1 : ℤ) : K) = 0 := by
        dsimp [V]; push_cast; exact sub_eq_zero.symm
      _ ↔ _ := CharP.intCast_eq_zero_iff K p _
  exact (and_congr hz ho).symm.trans
    (OddPowerPeriods.state_iff_root_powers (a : K) α β V h0 h1 hrec hqa hqb hne n)

theorem exists_split_roots_maximal (p : ℕ) [Fact p.Prime]
    (h4 : 4 ∣ p - 1) (hlarge : 4 < p - 1) :
    ∃ a α β : ZMod p, a ≠ 0 ∧ α ≠ β ∧ α + β = a ∧ α * β = -1 ∧
      ∀ n, (α ^ n = 1 ∧ β ^ n = 1 ↔ p - 1 ∣ n) := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have ho : orderOf (u : ZMod p) = p - 1 := by
    rw [orderOf_units, hu, Nat.card_eq_fintype_card, ZMod.card_units]
  let α : ZMod p := u
  let β : ZMod p := -α⁻¹
  have ha : α ≠ 0 := Units.ne_zero u
  have hprod : α * β = -1 := by simp [β, ha]
  have hαorder : orderOf α = p - 1 := ho
  have hne : α ≠ β := by
    intro he
    have hpow : α ^ 4 = 1 := by
      have hs : α ^ 2 = -1 := by simpa [← he, pow_two] using hprod
      rw [show 4 = 2 * 2 by omega, pow_mul, hs]
      norm_num
    have hd : p - 1 ∣ 4 := by rw [← hαorder]; exact orderOf_dvd_of_pow_eq_one hpow
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega
  have hsum : α + β ≠ 0 := by
    intro hs
    have hb : β = -α := by linear_combination hs
    have hpow : α ^ 2 = 1 := by rw [hb] at hprod; linear_combination -hprod
    have hd : p - 1 ∣ 2 := by rw [← hαorder]; exact orderOf_dvd_of_pow_eq_one hpow
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  refine ⟨α + β, α, β, hsum, hne, rfl, hprod, ?_⟩
  intro n
  constructor
  · intro hh
    rw [← hαorder]
    exact orderOf_dvd_of_pow_eq_one hh.1
  · intro hd
    have hap : α ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (by simpa [hαorder] using hd)
    have he : Even n := even_iff_two_dvd.mpr
      (dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hd)
    refine ⟨hap, ?_⟩
    simp [β, neg_pow, inv_pow, hap, he.neg_one_pow]

theorem exists_split_coefficient_maximal (p : ℕ) [Fact p.Prime]
    (h4 : 4 ∣ p - 1) (hlarge : 4 < p - 1) :
    ∃ a0 : ZMod p, ∀ a : ℤ, (a : ZMod p) = a0 →
      ¬ (p : ℤ) ∣ a ∧ 0 < p - 1 ∧
      ∀ n, ((p : ℤ) ∣ U a n ∧ (p : ℤ) ∣ U a (n + 1) - 1 ↔ p - 1 ∣ n) := by
  obtain ⟨a0, α, β, ha0, hne, hsum, hprod, hperiod⟩ :=
    exists_split_roots_maximal p h4 hlarge
  refine ⟨a0, ?_⟩
  intro a hac
  have hsum' : α + β = (a : ZMod p) := hsum.trans hac.symm
  refine ⟨?_, by omega, ?_⟩
  · intro hd
    have hz : (a : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr hd
    exact ha0 (hac.symm.trans hz)
  · intro n
    exact (integer_return_iff_root_powers p a α β hsum' hprod hne n).trans (hperiod n)

theorem four_dvd_period_no_odd_mode {K : Type*} [Field K] (α β : K)
    (hprod : α * β = -1) (T : ℕ) (h4 : 4 ∣ T)
    (hperiod : ∀ q, (α ^ q = 1 ∧ β ^ q = 1 ↔ T ∣ q))
    (i j : ℕ) (hr : Odd (i + j)) : α ^ i * β ^ j ≠ 1 := by
  intro hm
  by_cases hji : j ≤ i
  · have hd := (hperiod _).mp (mode_forces_root_powers α β hprod i j hji hm)
    have hh := dvd_trans h4 hd
    rw [Nat.odd_iff] at hr
    obtain ⟨q, hq⟩ := hh
    omega
  · have hij : i ≤ j := by omega
    have hp : β * α = -1 := by rw [mul_comm]; exact hprod
    have hm' : β ^ j * α ^ i = 1 := by rw [mul_comm]; exact hm
    have hh' := mode_forces_root_powers β α hp j i hij hm'
    have hd := (hperiod _).mp hh'.symm
    have hh := dvd_trans h4 hd
    rw [Nat.odd_iff] at hr
    obtain ⟨q, hq⟩ := hh
    omega

theorem exists_nonsplit_coefficient_maximal (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ a0 : ZMod p, ∀ a : ℤ, (a : ZMod p) = a0 →
      ¬ (p : ℤ) ∣ a ∧ 0 < 2 * (p + 1) ∧ 4 ∣ 2 * (p + 1) ∧
      ∀ n, ((p : ℤ) ∣ U a n ∧ (p : ℤ) ∣ U a (n + 1) - 1 ↔ 2 * (p + 1) ∣ n) := by
  let K := AlgebraicClosure (ZMod p)
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hpcast : (p : K) = 0 := CharP.cast_eq_zero K p
  have htwo : (2 : K) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp hz
    have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
    exact hp2 (by have := hp.two_le; omega)
  have hN : ((2 * (p + 1) : ℕ) : K) ≠ 0 := by
    convert htwo using 1
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hpcast]
    ring
  let : NeZero ((2 * (p + 1) : ℕ) : K) := ⟨hN⟩
  obtain ⟨α, hα⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (2 * (p + 1))
  have ho : orderOf α = 2 * (p + 1) := hα.eq_orderOf.symm
  have hlarge : 4 < 2 * (p + 1) := by have := hp.two_le; omega
  have h4 : 4 ∣ 2 * (p + 1) := by
    obtain ⟨s, hs⟩ := hodd
    refine ⟨s + 1, ?_⟩
    omega
  have hhalf : α ^ (p + 1) = -1 := by
    have hs : (α ^ (p + 1)) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm (p + 1) 2]
      exact hα.pow_eq_one
    rcases sq_eq_one_iff.mp hs with he | he
    · have hd : 2 * (p + 1) ∣ p + 1 := by
        rw [← ho]; exact orderOf_dvd_of_pow_eq_one he
      have := Nat.le_of_dvd (by omega : 0 < p + 1) hd
      omega
    · exact he
  have ha : α ≠ 0 := by intro hz; simp [hz] at hhalf
  have hap : α ^ p = -α⁻¹ := by
    apply mul_right_cancel₀ ha
    rw [← pow_succ, hhalf]
    rw [neg_mul, inv_mul_cancel₀ ha]
  let β : K := -α⁻¹
  have hprod : α * β = -1 := by
    dsimp [β]
    rw [mul_neg, mul_inv_cancel₀ ha]
  have hne : α ≠ β := by
    intro he
    have hs : α ^ 2 = -1 := by simpa [← he, pow_two] using hprod
    have hs4 : α ^ 4 = 1 := by rw [show 4 = 2 * 2 by omega, pow_mul, hs]; norm_num
    have hd : 2 * (p + 1) ∣ 4 := by rw [← ho]; exact orderOf_dvd_of_pow_eq_one hs4
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega
  have htrace : (α + β) ^ p = α + β := by
    have hb : β ≠ 0 := by intro hz; simp [hz] at hprod
    have hbp : β ^ p = α := by
      have hh := congrArg (fun x : K => x ^ p) hprod
      rw [mul_pow, hodd.neg_one_pow] at hh
      rw [show α ^ p = β from hap] at hh
      apply mul_left_cancel₀ hb
      calc
        β * β ^ p = -1 := hh
        _ = β * α := by rw [mul_comm]; exact hprod.symm
    rw [add_pow_char, show α ^ p = β from hap, hbp, add_comm]
  have hm : α + β ∈ (⊥ : Subfield K) :=
    (Subfield.mem_bot_iff_pow_eq_self K p).mpr htrace
  obtain ⟨a, hac⟩ := (mem_bot_iff_intCast p K).mp hm
  have htrace_ne : α + β ≠ 0 := by
    intro hs
    have hb : β = -α := by linear_combination hs
    have hpow : α ^ 2 = 1 := by rw [hb] at hprod; linear_combination -hprod
    have hd : 2 * (p + 1) ∣ 2 := by rw [← ho]; exact orderOf_dvd_of_pow_eq_one hpow
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hperiod : ∀ n, (α ^ n = 1 ∧ β ^ n = 1 ↔ 2 * (p + 1) ∣ n) := by
    intro n
    constructor
    · intro hh
      rw [← ho]
      exact orderOf_dvd_of_pow_eq_one hh.1
    · intro hd
      have han : α ^ n = 1 := orderOf_dvd_iff_pow_eq_one.mp (by simpa [ho] using hd)
      have he : Even n := even_iff_two_dvd.mpr
        (dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4) hd)
      refine ⟨han, ?_⟩
      simp [β, neg_pow, inv_pow, han, he.neg_one_pow]
  refine ⟨(a : ZMod p), ?_⟩
  intro b hbc
  have hba : (b : K) = (a : K) := by
    have hh := congrArg (ZMod.castHom (m := p) dvd_rfl K) hbc
    simpa only [map_intCast] using hh
  have hsum : α + β = (b : K) := hac.symm.trans hba.symm
  refine ⟨?_, by omega, h4, ?_⟩
  · intro hd
    have hz : (b : K) = 0 := (CharP.intCast_eq_zero_iff K p b).mpr hd
    exact htrace_ne (hsum.trans hz)
  · intro n
    exact (integer_return_iff_root_powers p b α β hsum hprod hne n).trans (hperiod n)

end OddWindow

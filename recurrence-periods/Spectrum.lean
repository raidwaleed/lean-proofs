import Base
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace OddPowerPeriods

theorem root_power_formula {K : Type*} [Field K] (a α : K) (U : ℕ → K)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n, U (n + 2) = a * U (n + 1) + U n)
    (hquad : α ^ 2 = a * α + 1) (n : ℕ) :
    α ^ n = U (n + 1) + (α - a) * U n := by
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
      rw [pow_succ, ih]
      rw [show n + 1 + 1 = n + 2 by omega, hrec]
      linear_combination U n * hquad

theorem state_iff_root_powers {K : Type*} [Field K] (a α β : K) (U : ℕ → K)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n, U (n + 2) = a * U (n + 1) + U n)
    (hα : α ^ 2 = a * α + 1) (hβ : β ^ 2 = a * β + 1)
    (hne : α ≠ β) (n : ℕ) :
    (U n = 0 ∧ U (n + 1) = 1) ↔ (α ^ n = 1 ∧ β ^ n = 1) := by
  have hfa := root_power_formula a α U h0 h1 hrec hα n
  have hfb := root_power_formula a β U h0 h1 hrec hβ n
  constructor
  · rintro ⟨hz, ho⟩
    simpa [hz, ho] using And.intro hfa hfb
  · rintro ⟨ha, hb⟩
    rw [ha] at hfa
    rw [hb] at hfb
    have hz : (α - β) * U n = 0 := by linear_combination hfb - hfa
    have hun : U n = 0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
    refine ⟨hun, ?_⟩
    simpa [hun] using hfa.symm

theorem repeated_root_formula {K : Type*} [Field K] (α : K) (U : ℕ → K)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n, U (n + 2) = (2 * α) * U (n + 1) + U n)
    (hquad : α ^ 2 = -1) (n : ℕ) : U n * α = (n : K) * α ^ n := by
  have hq : α ^ 2 = (2 * α) * α + 1 := by linear_combination -hquad
  induction n with
  | zero => simp [h0]
  | succ n ih =>
      have hf := root_power_formula (2 * α) α U h0 h1 hrec hq n
      push_cast
      rw [pow_succ]
      linear_combination -α * hf + α * ih

theorem repeated_root_return {K : Type*} [Field K] (p : ℕ) [CharP K p]
    (α : K) (U : ℕ → K) (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n, U (n + 2) = (2 * α) * U (n + 1) + U n)
    (hquad : α ^ 2 = -1) : U (4 * p) = 0 ∧ U (4 * p + 1) = 1 := by
  have ha : α ≠ 0 := by intro hz; simp [hz] at hquad
  have hp : (p : K) = 0 := CharP.cast_eq_zero K p
  have ha4 : α ^ 4 = 1 := by rw [show 4 = 2 * 2 by omega, pow_mul, hquad]; norm_num
  have hpow : α ^ (4 * p + 1) = α := by rw [pow_add, pow_mul, ha4]; simp
  constructor
  · have hf := repeated_root_formula α U h0 h1 hrec hquad (4 * p)
    simp only [Nat.cast_mul, hp, mul_zero, zero_mul] at hf
    exact (mul_eq_zero.mp hf).resolve_right ha
  · have hf := repeated_root_formula α U h0 h1 hrec hquad (4 * p + 1)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, hp, mul_zero, zero_add,
      hpow, one_mul] at hf
    exact mul_right_cancel₀ ha (by simpa using hf)

def step {K : Type*} [Semiring K] (a : K) (x : K × K) : K × K :=
  (x.2, a * x.2 + x.1)

theorem iterate_step {K : Type*} [Semiring K] (a : K) (U : ℕ → K)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n, U (n + 2) = a * U (n + 1) + U n) (n : ℕ) :
    (step a)^[n] (0, 1) = (U n, U (n + 1)) := by
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [step, hrec]

theorem exists_state_period {K : Type*} [Semiring K] (a : K) (U : ℕ → K)
    (h0 : U 0 = 0) (h1 : U 1 = 1)
    (hrec : ∀ n, U (n + 2) = a * U (n + 1) + U n)
    (k : ℕ) (hk : 0 < k) (hreturn : U k = 0 ∧ U (k + 1) = 1) :
    ∃ T : ℕ, 0 < T ∧ ∀ n, (U n = 0 ∧ U (n + 1) = 1 ↔ T ∣ n) := by
  let f := step a
  have hp : Function.IsPeriodicPt f k (0, 1) := by
    change f^[k] (0, 1) = (0, 1)
    rw [iterate_step a U h0 h1 hrec k, hreturn.1, hreturn.2]
  refine ⟨Function.minimalPeriod f (0, 1), hp.minimalPeriod_pos hk, ?_⟩
  intro n
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  change (U n = 0 ∧ U (n + 1) = 1) ↔ f^[n] (0, 1) = (0, 1)
  rw [iterate_step a U h0 h1 hrec n, Prod.mk.injEq]

end OddPowerPeriods

namespace OddWindow

theorem exists_quadratic_roots {K : Type*} [Field K] [IsAlgClosed K]
    (a : K) (htwo : (2 : K) ≠ 0) :
    ∃ α β : K, α + β = a ∧ α * β = -1 := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 + 4) (by decide : 0 < 2)
  refine ⟨(a + δ) / 2, (a - δ) / 2, ?_, ?_⟩
  · field_simp; ring
  · field_simp
    linear_combination -hδ

theorem mode_forces_root_powers {K : Type*} [Field K] (α β : K)
    (hprod : α * β = -1) (m n : ℕ) (hnm : n ≤ m)
    (hmode : α ^ m * β ^ n = 1) :
    α ^ (2 * (m - n)) = 1 ∧ β ^ (2 * (m - n)) = 1 := by
  have h : α ^ (m - n) * (-1) ^ n = 1 := by
    calc
      α ^ (m - n) * (-1) ^ n = α ^ (m - n) * (α * β) ^ n := by rw [hprod]
      _ = α ^ (m - n + n) * β ^ n := by rw [pow_add, mul_pow]; ring
      _ = 1 := by rw [Nat.sub_add_cancel hnm]; exact hmode
  have hneg : ((-1 : K) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    simp
  have ha : α ^ (2 * (m - n)) = 1 := by
    calc
      α ^ (2 * (m - n)) = (α ^ (m - n)) ^ 2 := by rw [Nat.mul_comm 2, pow_mul]
      _ = (α ^ (m - n)) ^ 2 * ((-1 : K) ^ n) ^ 2 := by rw [hneg, mul_one]
      _ = (α ^ (m - n) * (-1) ^ n) ^ 2 := by rw [mul_pow]
      _ = 1 := by rw [h]; simp
  have hp := congrArg (fun x : K => x ^ (2 * (m - n))) hprod
  have he : Even (2 * (m - n)) := ⟨m - n, by omega⟩
  rw [mul_pow, ha, one_mul, he.neg_one_pow] at hp
  exact ⟨ha, hp⟩

theorem map_root_choice {K : Type*} [Field K] (a α β : K)
    (hsum : α + β = a) (hprod : α * β = -1)
    (σ : K →+* K) (hfix : σ a = a) : σ α = α ∨ σ α = β := by
  have hquad : α ^ 2 = a * α + 1 := by
    rw [← hsum]
    linear_combination -hprod
  have hq := congrArg σ hquad
  simp only [map_pow, map_add, map_mul, map_one, hfix] at hq
  have hz : (σ α - α) * (σ α - β) = 0 := by
    calc
      (σ α - α) * (σ α - β) = (σ α) ^ 2 - (α + β) * σ α + α * β := by ring
      _ = 0 := by rw [hsum, hprod, hq]; ring
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

theorem roots_period_bound {K : Type*} [Field K] (a α β : K)
    (hsum : α + β = a) (hprod : α * β = -1) (p T : ℕ) (hp : 1 ≤ p)
    (hchoice : α ^ p = α ∨ α ^ p = β) (hsumpow : α ^ p + β ^ p = a)
    (hperiod : ∀ q, (α ^ q = 1 ∧ β ^ q = 1 ↔ T ∣ q)) :
    T ∣ p - 1 ∨ T ∣ 2 * (p + 1) := by
  have ha : α ≠ 0 := by intro hz; simp [hz] at hprod
  have hb : β ≠ 0 := by intro hz; simp [hz] at hprod
  rcases hchoice with hap | hap
  · have hbp : β ^ p = β := by linear_combination hsumpow - hsum - hap
    left
    apply (hperiod _).mp
    constructor
    · apply mul_right_cancel₀ ha
      simpa [← pow_succ, Nat.sub_add_cancel hp] using hap
    · apply mul_right_cancel₀ hb
      simpa [← pow_succ, Nat.sub_add_cancel hp] using hbp
  · have hbp : β ^ p = α := by linear_combination hsumpow - hsum - hap
    have hap1 : α ^ (p + 1) = -1 := by rw [pow_succ, hap, mul_comm]; exact hprod
    have hbp1 : β ^ (p + 1) = -1 := by rw [pow_succ, hbp]; exact hprod
    right
    apply (hperiod _).mp
    constructor
    · rw [Nat.mul_comm 2, pow_mul, hap1]; norm_num
    · rw [Nat.mul_comm 2, pow_mul, hbp1]; norm_num

theorem charP_roots_period_bound {K : Type*} [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] (a : ℤ) (α β : K)
    (hsum : α + β = (a : K)) (hprod : α * β = -1) (T : ℕ)
    (hperiod : ∀ q, (α ^ q = 1 ∧ β ^ q = 1 ↔ T ∣ q)) :
    T ∣ p - 1 ∨ T ∣ 2 * (p + 1) := by
  have hf : frobenius K p (a : K) = (a : K) := by simp
  have hc := map_root_choice (a : K) α β hsum hprod (frobenius K p) hf
  change α ^ p = α ∨ α ^ p = β at hc
  have hs : α ^ p + β ^ p = (a : K) := by
    rw [← add_pow_char, hsum]
    exact hf
  exact roots_period_bound (a : K) α β hsum hprod p T
    (Nat.Prime.one_lt (Fact.out : p.Prime)).le hc hs hperiod

theorem repeated_root_no_odd_mode {K : Type*} [Field K] (α : K)
    (htwo : (2 : K) ≠ 0) (hquad : α ^ 2 = -1) (r : ℕ) (hr : Odd r) :
    α ^ r ≠ 1 := by
  intro h
  have hp := congrArg (fun x : K => x ^ 2) h
  rw [← pow_mul, Nat.mul_comm r 2, pow_mul, hquad, hr.neg_one_pow] at hp
  apply htwo
  linear_combination -hp

theorem Bound.twice_odd_dvd {r L d : ℕ} (h : Bound r L)
    (hd : Odd d) (hdr : d ≤ r) : 2 * d ∣ L := by
  have h2 : 2 ∣ L := dvd_trans (by decide : 2 ∣ 4) h.1
  exact (Nat.coprime_two_left.mpr hd).mul_dvd_of_dvd_of_dvd h2 (h.2.1 d hd hdr)

theorem Bound.no_resonant_period {r L T : ℕ} (h : Bound r L) (hT : ¬ T ∣ L) :
    ∀ d : ℕ, Odd d → d ≤ r → ¬ T ∣ 2 * d := by
  intro d hd hdr hTd
  exact hT (dvd_trans hTd (h.twice_odd_dvd hd hdr))

theorem Bound.mode_forces_period_dvd {K : Type*} [Field K]
    {r L T : ℕ} (hbound : Bound r L) (α β : K) (hprod : α * β = -1)
    (hperiod : ∀ q, (α ^ q = 1 ∧ β ^ q = 1 ↔ T ∣ q))
    (m n : ℕ) (hsum : m + n = r) (hr : Odd r)
    (hmode : α ^ m * β ^ n = 1) : T ∣ L := by
  by_cases hnm : n ≤ m
  · have hd : Odd (m - n) := by rw [Nat.odd_iff] at hr ⊢; omega
    have hdr : m - n ≤ r := by omega
    exact dvd_trans ((hperiod _).mp (mode_forces_root_powers α β hprod m n hnm hmode))
      (hbound.twice_odd_dvd hd hdr)
  · have hmn : m ≤ n := by omega
    have hd : Odd (n - m) := by rw [Nat.odd_iff] at hr ⊢; omega
    have hdr : n - m ≤ r := by omega
    have hprod' : β * α = -1 := by rw [mul_comm]; exact hprod
    have hmode' : β ^ n * α ^ m = 1 := by rw [mul_comm]; exact hmode
    have hp := mode_forces_root_powers β α hprod' n m hmn hmode'
    exact dvd_trans ((hperiod _).mp hp.symm) (hbound.twice_odd_dvd hd hdr)

theorem Bound.no_prime_exponent_of_split_period {r L T p : ℕ} (h : Bound r L)
    (hp : p.Prime) (hT : ¬ T ∣ L)
    (hbound : T ∣ p - 1 ∨ T ∣ 2 * (p + 1)) : ¬ p ∣ r := by
  intro hpr
  obtain ⟨hminus, hplus⟩ := h.2.2 p hp hpr
  rcases hbound with hm | hp
  · exact hT (dvd_trans hm hminus)
  · exact hT (dvd_trans hp hplus)

theorem Bound.no_prime_exponent_of_repeated_period {r L T p : ℕ}
    (h : Bound r L) (hr : 0 < r) (hp : p.Prime) (hp2 : p ≠ 2)
    (hT : ¬ T ∣ L) (hbound : T ∣ 4 * p) : ¬ p ∣ r := by
  intro hpr
  have hop : Odd p := hp.odd_of_ne_two hp2
  have hpL : p ∣ L := h.2.1 p hop (Nat.le_of_dvd hr hpr)
  have hc : Nat.Coprime 4 p := by
    simpa using (Nat.coprime_two_left.mpr hop).pow_left 2
  exact hT (dvd_trans hbound (hc.mul_dvd_of_dvd_of_dvd h.1 hpL))

theorem spectrum_exclusion {K : Type*} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (hp2 : p ≠ 2)
    (a : ℤ) (V : ℕ → K) (h0 : V 0 = 0) (h1 : V 1 = 1)
    (hrec : ∀ n, V (n + 2) = (a : K) * V (n + 1) + V n)
    (r L T : ℕ) (hr : Odd r) (hrpos : 0 < r) (hbound : Bound r L)
    (hT : ¬ T ∣ L)
    (hreturn : ∀ q, (V q = 0 ∧ V (q + 1) = 1 ↔ T ∣ q)) :
    ¬ p ∣ r ∧ ∃ α β : K, α + β = (a : K) ∧ α * β = -1 ∧
      ∀ i j : ℕ, i + j = r → α ^ i * β ^ j ≠ 1 := by
  have hp : p.Prime := Fact.out
  have htwo : (2 : K) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp hz
    have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
    exact hp2 (by have := hp.two_le; omega)
  obtain ⟨α, β, hsum, hprod⟩ := exists_quadratic_roots (a : K) htwo
  by_cases hne : α ≠ β
  · have hqa : α ^ 2 = (a : K) * α + 1 := by
      rw [← hsum]; linear_combination -hprod
    have hqb : β ^ 2 = (a : K) * β + 1 := by
      rw [← hsum]; linear_combination -hprod
    have hperiod : ∀ q, (α ^ q = 1 ∧ β ^ q = 1 ↔ T ∣ q) := by
      intro q
      exact (OddPowerPeriods.state_iff_root_powers (a : K) α β V h0 h1 hrec
        hqa hqb hne q).symm.trans (hreturn q)
    refine ⟨hbound.no_prime_exponent_of_split_period hp hT
      (charP_roots_period_bound p a α β hsum hprod T hperiod), α, β, hsum, hprod, ?_⟩
    intro i j hij hmode
    exact hT (hbound.mode_forces_period_dvd α β hprod hperiod i j hij hr hmode)
  · have heq : α = β := not_ne_iff.mp hne
    subst β
    have hquad : α ^ 2 = -1 := by simpa [pow_two] using hprod
    have hac : (a : K) = 2 * α := by linear_combination -hsum
    have hrec' : ∀ n, V (n + 2) = (2 * α) * V (n + 1) + V n := by
      simpa [hac] using hrec
    have hret := OddPowerPeriods.repeated_root_return p α V h0 h1 hrec' hquad
    have h4p : T ∣ 4 * p := (hreturn _).mp hret
    refine ⟨hbound.no_prime_exponent_of_repeated_period hrpos hp hp2 hT h4p,
      α, α, hsum, hprod, ?_⟩
    intro i j hij hmode
    have hm : α ^ r = 1 := by rw [← hij, pow_add]; exact hmode
    exact repeated_root_no_odd_mode α htwo hquad r hr hm

theorem algebraicClosure_spectrum_exclusion (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (a : ℤ) (r L T : ℕ) (hr : Odd r) (hrpos : 0 < r)
    (hbound : Bound r L) (hT : ¬ T ∣ L)
    (hreturn : ∀ q, ((p : ℤ) ∣ U a q ∧ (p : ℤ) ∣ U a (q + 1) - 1 ↔ T ∣ q)) :
    ¬ p ∣ r ∧ ∃ α β : AlgebraicClosure (ZMod p),
      α + β = (a : AlgebraicClosure (ZMod p)) ∧ α * β = -1 ∧
      ∀ i j : ℕ, i + j = r → α ^ i * β ^ j ≠ 1 := by
  let K := AlgebraicClosure (ZMod p)
  let V : ℕ → K := fun n => (U a n : K)
  have h0 : V 0 = 0 := by simp [V, U]
  have h1 : V 1 = 1 := by simp [V, U]
  have hrec : ∀ n, V (n + 2) = (a : K) * V (n + 1) + V n := by
    intro n
    dsimp [V]
    have hh := congrArg (Int.castRingHom K)
      (show U a (n + 2) = a * U a (n + 1) + U a n from rfl)
    simpa only [map_add, map_mul, Int.coe_castRingHom] using hh
  have hreturn' : ∀ q, (V q = 0 ∧ V (q + 1) = 1 ↔ T ∣ q) := by
    intro q
    have hz : V q = 0 ↔ (p : ℤ) ∣ U a q := CharP.intCast_eq_zero_iff K p _
    have ho : V (q + 1) = 1 ↔ (p : ℤ) ∣ U a (q + 1) - 1 := by
      calc
        V (q + 1) = 1 ↔ ((U a (q + 1) - 1 : ℤ) : K) = 0 := by
          dsimp [V]
          push_cast
          exact sub_eq_zero.symm
        _ ↔ _ := CharP.intCast_eq_zero_iff K p _
    exact (and_congr hz ho).trans (hreturn q)
  exact spectrum_exclusion p hp2 a V h0 h1 hrec r L T hr hrpos hbound hT hreturn'

end OddWindow

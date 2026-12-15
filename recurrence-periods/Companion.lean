import CompanionBase
namespace OddWindow

def CQ (z : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => z^2+3
  | n+2 => (z^2+2)*CQ z (n+1)-CQ z n

theorem V_step_four (z : ℤ) (n : ℕ) :
    V z (n+4) = (z^2+2)*V z (n+2)-V z n := by
  rw [show n+4=(n+2)+2 by omega, V_step, show n+2+1=(n+1)+2 by omega,
    V_step, V_step]
  ring

theorem V_odd_CQ (z : ℤ) (t : ℕ) : V z (2*t+1)=z*CQ z t := by
  induction t using Nat.twoStepInduction with
  | zero => simp [V,CQ]
  | one => simp [V,CQ]; ring
  | more t h0 h1 =>
    rw [show 2*(t+2)+1=(2*t+1)+4 by omega, V_step_four]
    rw [show 2*t+1+2=2*(t+1)+1 by omega,h1,h0,CQ]
    ring

theorem CQ_congruence (z : ℤ) (t : ℕ) : z^2 ∣ CQ z t-(2*t+1:ℕ) := by
  induction t using Nat.twoStepInduction with
  | zero => simp [CQ]
  | one => simp [CQ]
  | more t h0 h1 =>
    obtain ⟨u,hu⟩ := h0
    obtain ⟨v,hv⟩ := h1
    refine ⟨CQ z (t+1)+2*v-u, ?_⟩
    simp only [CQ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    push_cast at hu hv
    linear_combination 2*hv-hu

theorem CQ_growth (z : ℤ) (t : ℕ) :
    1 ≤ CQ z t ∧ CQ z t + z^2+2 ≤ CQ z (t+1) := by
  induction t with
  | zero =>
    constructor
    · norm_num [CQ]
    · dsimp [CQ]; omega
  | succ t ih =>
    have hs : 0≤z^2 := sq_nonneg z
    have hq : 1≤CQ z (t+1) := by linarith [ih.1,ih.2]
    constructor
    · exact hq
    · rw [show t+1+1=t+2 by omega,CQ]
      nlinarith [mul_nonneg hs (show 0≤CQ z (t+1)-1 by omega)]

theorem CQ_lower (z : ℤ) (t : ℕ) (ht : 0<t) : z^2 ≤ CQ z t := by
  have hm : Monotone (CQ z) := monotone_nat_of_le_succ
    (fun n => by have hh:=CQ_growth z n; nlinarith [sq_nonneg z])
  have hh:=hm (show 1≤t by omega)
  change z^2+3≤CQ z t at hh
  linarith

theorem V_positive (a : ℤ) (ha : 0<a) (n : ℕ) : 0<V a n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [V]
  | one => simpa [V] using ha
  | more n h0 h1 =>
    rw [V_step]
    positivity

theorem V_lower (a : ℤ) (ha : 0<a) (n : ℕ) (hn : 0<n) : a≤V a n := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => simp [V]
  | more n h0 h1 =>
    have hp:=V_positive a ha n
    have hp1:=V_positive a ha (n+1)
    rw [V_step]
    have hb : 1≤V a (n+1) := by omega
    nlinarith

theorem companion_odd_quotient (z : ℤ) (n : ℕ) (hn : Odd n) (hn3 : 3≤n) :
    ∃ C : ℤ, V z n=z*C ∧ z^2≤C ∧ z^2∣C-(n:ℤ) := by
  obtain ⟨t,ht⟩ := hn
  refine ⟨CQ z t, ?_, CQ_lower z t (by omega), ?_⟩
  · rw [ht,V_odd_CQ]
  · simpa [ht] using CQ_congruence z t


theorem CQ_mod_two (z : ℤ) (t : ℕ) :
    (CQ z t : ZMod 2) = if ((z : ZMod 2)=1 ∧ t%3=1) then 0 else 1 := by
  induction t using Nat.twoStepInduction with
  | zero => simp [CQ]
  | one =>
    simp only [CQ]
    push_cast
    generalize (z : ZMod 2)=x
    fin_cases x <;> decide
  | more t h0 h1 =>
    simp only [CQ]
    push_cast
    rw [h0,h1]
    have hm1 : (t+1)%3=(t%3+1)%3 := by omega
    have hm2 : (t+2)%3=(t%3+2)%3 := by omega
    rw [hm1,hm2]
    generalize (z : ZMod 2)=x
    generalize hq : t%3=q at *
    have hqb : q<3 := by omega
    interval_cases q <;> fin_cases x <;> decide

theorem CQ_not_eight (z : ℤ) (ℓ : ℕ) (hp : ℓ.Prime) (ho : Odd ℓ) :
    ¬ (8 : ℤ) ∣ CQ z (ℓ/2) := by
  by_cases h3 : ℓ=3
  · subst ℓ
    change ¬(8 : ℤ)∣z^2+3
    intro hh
    have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hh
    push_cast at hc
    generalize (z : ZMod 8)=x at hc
    fin_cases x <;> contradiction
  · have hl3 : ¬3∣ℓ := by
      intro h
      rcases (Nat.dvd_prime hp).mp h with hh|hh <;> omega
    have ht : ℓ/2%3≠1 := by
      obtain ⟨t,ht⟩:=ho
      omega
    have hc : (CQ z (ℓ/2) : ZMod 2)=1 := by
      rw [CQ_mod_two]
      simp [ht]
    intro hh
    have h2 : (2 : ℤ) ∣ CQ z (ℓ/2) := dvd_trans (by norm_num) hh
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2
    rw [hc] at hz
    exact (by decide : (1 : ZMod 2)≠0) hz


theorem V_of_roots {K : Type*} [CommRing K] (a : ℤ) (α β : K)
    (hs : α+β=(a:K)) (hm : α*β= -1) (n : ℕ) :
    (V a n : K) = α^n+β^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [V]
  | one => simpa [V] using hs.symm
  | more n h0 h1 =>
    rw [V_step]
    push_cast
    rw [h1,h0,←hs]
    simp only [pow_add,pow_one,pow_two]
    linear_combination (α^n+β^n)*hm

theorem V_prime_congruence (z : ℤ) (ℓ : ℕ) (hp : ℓ.Prime) (ho : Odd ℓ) :
    (ℓ : ℤ) ∣ V z ℓ-z := by
  let : Fact ℓ.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod ℓ)
  have htwo : (2 : K)≠0 := by
    intro hh
    have hd : ℓ∣2 := (CharP.cast_eq_zero_iff K ℓ 2).mp hh
    have hl := Nat.le_of_dvd (by decide : 0<2) hd
    obtain ⟨t,ht⟩:=ho
    have := hp.two_le
    omega
  obtain ⟨α,β,hs,hm⟩:=exists_quadratic_roots (z:K) htwo
  have hV : (V z ℓ : K)=(z:K) := by
    calc
      (V z ℓ : K)=α^ℓ+β^ℓ := V_of_roots z α β hs hm ℓ
      _=(α+β)^ℓ := (add_pow_char α β ℓ).symm
      _=(z:K)^ℓ := by rw [hs]
      _=(z:K) := by
        change frobenius K ℓ (z:K)=(z:K)
        exact map_intCast (frobenius K ℓ) z
  apply (CharP.intCast_eq_zero_iff K ℓ _).mp
  push_cast
  rw [hV]
  ring

theorem quotient_prime_square_exclusion (z C : ℤ) (ℓ : ℕ)
    (hp : ℓ.Prime) (ho : Odd ℓ) (hV : V z ℓ=z*C) (hmod : z^2∣C-(ℓ:ℤ)) :
    ¬ (ℓ : ℤ)^2∣C := by
  intro hC
  have hC1 : (ℓ : ℤ)∣C :=
    dvd_trans (dvd_pow_self _ (by decide : 2≠0)) hC
  have hf := V_prime_congruence z ℓ hp ho
  rw [hV] at hf
  have hz : (ℓ : ℤ)∣z := by
    convert dvd_sub (hC1.mul_left z) hf using 1 <;> first | rfl | ring
  have hsq : (ℓ : ℤ)^2∣z^2 := pow_dvd_pow_of_dvd hz 2
  have hdiff := hsq.trans hmod
  have hell : (ℓ : ℤ)^2∣(ℓ : ℤ) := by
    convert dvd_sub hC hdiff using 1 <;> first | rfl | ring
  have hn : ℓ^2∣ℓ := by exact_mod_cast hell
  have hle := Nat.le_of_dvd hp.pos hn
  have htwo := hp.two_le
  nlinarith

theorem companion_quotient (z : ℤ) (ℓ : ℕ)
    (hp : ℓ.Prime) (ho : Odd ℓ) (_hz : 0<z) :
    ∃ C : ℤ, V z ℓ=z*C ∧ z^2≤C ∧ z∣C-(ℓ:ℤ) ∧
      ¬(ℓ:ℤ)^2∣C ∧ ¬(8:ℤ)∣C := by
  have hℓ3 : 3≤ℓ := by
    have := hp.two_le
    obtain ⟨t,ht⟩:=ho
    omega
  have ht : ℓ=2*(ℓ/2)+1 := by obtain ⟨t,ht⟩:=ho; omega
  have hv : V z ℓ=z*CQ z (ℓ/2) := by
    calc
      V z ℓ=V z (2*(ℓ/2)+1) := congrArg (V z) ht
      _=z*CQ z (ℓ/2) := V_odd_CQ z (ℓ/2)
  refine ⟨CQ z (ℓ/2), hv, CQ_lower z (ℓ/2) (by omega), ?_, ?_, CQ_not_eight z ℓ hp ho⟩
  · exact (dvd_pow_self z (by decide : 2≠0)).trans (by simpa [←ht] using CQ_congruence z (ℓ/2))
  · apply quotient_prime_square_exclusion z _ ℓ hp ho
    · exact hv
    · simpa [←ht] using CQ_congruence z (ℓ/2)

#print axioms companion_quotient
end OddWindow

import Lift
open Finset
namespace OddWindow
open scoped Classical
noncomputable def G (a : ℤ) (r k : ℕ) : ℕ :=
  Nat.findGreatest (fun d : ℕ => AllD a r k d) (W a r k 1).natAbs
variable {a : ℤ} {r k p s e L : ℕ}

lemma posU (ha : 0 < a) : ∀ n, 0 < U a (n+1) := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simpa [U] using ha
  | more n h h' => rw [urec a (n+1)]; exact add_pos (mul_pos ha h') h

lemma wpos (ha : 0 < a) (r : ℕ) (hk : 0 < k) : 0 < (W a r k 1).natAbs := by
  apply Int.natAbs_pos.mpr
  apply ne_of_gt
  apply sum_pos _ (nonempty_range_iff.mpr hk.ne')
  intro i _
  rw [add_comm 1]
  exact pow_pos (posU ha _) _

lemma Gpos (ha : 0 < a) (r : ℕ) (hk : 0 < k) : 0 < G a r k :=
  Nat.le_findGreatest (P:=fun d : ℕ => AllD a r k d) (wpos ha r hk) (fun _ => by simp)
lemma G_spec (ha : 0 < a) (r : ℕ) (hk : 0 < k) (d : ℕ) :
    d ∣ G a r k ↔ AllD a r k (d:ℤ) := by
  have hg : AllD a r k (G a r k) := Nat.findGreatest_spec (P:=fun d : ℕ => AllD a r k d)
    (wpos ha r hk) (fun _ => by simp)
  constructor
  · exact fun h n => (Int.natCast_dvd_natCast.mpr h).trans (hg n)
  intro h
  have hh : AllD a r k ((d.lcm (G a r k) : ℕ) : ℤ) :=
    fun n => Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp (h n)) (Int.natCast_dvd.mp (hg n)))
  have le : d.lcm (G a r k) ≤ G a r k := Nat.le_findGreatest (P:=fun d : ℕ => AllD a r k d)
    (Nat.le_of_dvd (wpos ha r hk) (Int.natCast_dvd.mp (hh 1))) hh
  have hp : 0 < d := Nat.pos_of_dvd_of_pos (Int.natCast_dvd.mp (h 1)) (wpos ha r hk)
  exact (le_antisymm le (Nat.le_of_dvd (Nat.lcm_pos hp (Gpos ha r hk)) (Nat.dvd_lcm_right _ _))) ▸
    Nat.dvd_lcm_left d (G a r k)

noncomputable def val (a : ℤ) (r k p : ℕ) := (G a r k).factorization p

lemma val_iff (ha : 0 < a) (hk : 0 < k) (hp : p.Prime) (r e : ℕ) :
    e ≤ val a r k p ↔ AllD a r k ((p:ℤ)^e) := by
  rw [val, ← hp.pow_dvd_iff_le_factorization (Gpos ha r hk).ne', G_spec ha r hk, Nat.cast_pow]

lemma val_exact (ha : 0 < a) (hk : 0 < k) (hp : p.Prime) (r : ℕ) :
    Exact a r k p (val a r k p) := by
  unfold Exact
  rw [← val_iff ha hk hp, ← val_iff ha hk hp]
  omega

lemma Exact.val_eq (h : Exact a r k p e) (ha : 0 < a) (hk : 0 < k) (hp : p.Prime) :
    val a r k p = e := by
  unfold Exact at h
  rw [← val_iff ha hk hp, ← val_iff ha hk hp] at h
  omega

def Return (a : ℤ) (p k : ℕ) : Prop :=
  (p:ℤ) ∣ U a k ∧ (p:ℤ) ∣ U a (k+1)-1

lemma cass (a : ℤ) (k : ℕ) :
    (U a (k+1))^2 - a * U a k * U a (k+1) - (U a k)^2 = (-1:ℤ)^k := by
  induction k with
  | zero => simp [U]
  | succ k ih => rw [pow_succ (-1:ℤ), ← ih, urec a k]; ring

lemma all_return (hp : p.Prime) (hr : Odd r) (h : AllD a r k (p:ℤ)) :
    Return a p k := by
  have ip := Nat.prime_iff_prime_int.mp hp
  have hh (n : ℕ) : (p:ℤ) ∣ U a (n+k)^r - U a n^r := by
    change (p:ℤ) ∣ D a r k n
    rw [← difference]
    exact dvd_sub (h (n+1)) (h n)
  have h0 := hh 0
  have h1 := hh 1
  simp only [zero_add, U, zero_pow hr.pos.ne',sub_zero] at h0
  rw [add_comm 1, U, one_pow] at h1
  have h0' := ip.dvd_of_dvd_pow h0
  refine ⟨h0', ?_⟩
  have he : U a (k+1)^2 ≡ (-1:ℤ)^k [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd, ← cass]
    convert dvd_neg.mpr (dvd_add ((h0'.mul_left a).mul_right (U a (k+1))) (h0'.pow (by decide : 2 ≠ 0))) using 1 <;> first | rfl | ring
  have h2 := he.pow r
  rw [← pow_mul, mul_comm 2 r, pow_mul, ← pow_mul (-1:ℤ), mul_comm k r, pow_mul, hr.neg_one_pow] at h2
  have h3 := (Int.modEq_iff_dvd.mpr h1).pow 2
  rw [one_pow] at h3
  have h4 := (h3.trans h2).trans he.symm
  obtain ⟨m,hm⟩ := hr
  rw [hm, pow_succ, pow_mul] at h1
  have ht := (h4.pow m).mul_right (U a (k+1))
  rw [one_pow, one_mul] at ht
  exact (ht.trans (Int.modEq_iff_dvd.mpr h1).symm).symm.dvd

lemma depth_exists (ha : 0 < a) (hp : p.Prime) (hk : 0 < k) (ht : Return a p k) :
    ∃ s, 0 < s ∧ Depth a k p s := by
  let b := (U a k).natAbs.gcd (U a (k+1)-1).natAbs
  have hb : 0 < b := by
    apply Nat.gcd_pos_of_pos_left
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    exact Int.natAbs_pos.mpr (posU ha m).ne'
  have iff' (d : ℕ) : d ≤ b.factorization p ↔ ∀ n, (p:ℤ)^d ∣ delta k (U a) n := by
    rw [← hp.pow_dvd_iff_le_factorization hb.ne', Nat.dvd_gcd_iff,
      ← Int.natCast_dvd, ← Int.natCast_dvd, Nat.cast_pow]
    constructor
    · rintro ⟨hf,hg⟩
      apply rec_dvd (drec (urec a) k)
      · simpa [delta,U] using hf
      · simpa [delta, add_comm 1 k, U] using hg
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [delta,zero_add, U,sub_zero,add_comm 1 k] at h0 h1
      exact ⟨h0,h1⟩
  refine ⟨b.factorization p, ?_, (iff' _).mp le_rfl, fun h => ?_⟩
  · exact (hp.dvd_iff_one_le_factorization hb.ne').mp
      (Nat.dvd_gcd (Int.natCast_dvd.mp ht.1) (Int.natCast_dvd.mp ht.2))
  · exact Nat.not_succ_le_self _ ((iff' _).mpr h)

lemma base_exact (hd : Depth a k p s) (hp : p.Prime) (hna : ¬(p:ℤ) ∣ a) :
    Exact a 1 k p s := by
  have di (n : ℕ) : W a 1 k (n+1) - W a 1 k n = delta k (U a) n := by
    rw [difference]
    simp [D,delta]
  constructor
  · intro n
    apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hna
    have hw : W a 1 k (n+2) = a * W a 1 k (n+1) + W a 1 k n := by
      simp only [W,pow_one,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [show n+2+i=n+i+2 by omega,show n+1+i=n+i+1 by omega, urec a (n+i)]
    have v := dvd_add (hd.1 (n+1)) (hd.1 n)
    rw [← di, ← di,hw] at v
    have w := dvd_sub v ((hd.1 n).mul_left a)
    rw [← di] at w
    convert w using 1
    ring
  · exact fun h => hd.2 (fun n => by rw [← di]; exact dvd_sub (h _) (h _))

lemma one_mod_a (a : ℤ) (hp : p.Prime) (hr : Odd r) :
    Exact a r 2 p 0 := by
  refine ⟨fun n => by simp,fun h => ?_⟩
  have hn := h 0
  simp [W,sum_range_succ,U,zero_pow hr.pos.ne'] at hn
  exact hp.not_dvd_one (by exact_mod_cast hn)

lemma multiple_val (ha : 0 < a) (hp : p.Prime) (hp3 : 3 ≤ p) (hr : Odd r)
    (hk : 0 < k) (ht : Return a p k) (hcond : ¬ (p:ℤ) ∣ a ∨ k = 2)
    {m : ℕ} (hm : 0 < m) :
    val a r (k*m) p = val a r k p + m.factorization p := by
  obtain ⟨s,hs,hd⟩ := depth_exists ha hp hk ht
  have hz := hr.pos.ne'
  have he := (hp.pow_dvd_iff_le_factorization hz).mpr (le_refl (r.factorization p))
  have he' : ¬p^(r.factorization p+1) ∣ r := by rw [hp.pow_dvd_iff_le_factorization hz]; omega
  have hc : val a r k p < s+r.factorization p ∨ ¬(p:ℤ) ∣ a := by
    by_cases hva : (p:ℤ) ∣ a
    · have hk2 := hcond.resolve_left (not_not.mpr hva)
      subst k
      rw [(one_mod_a a hp hr).val_eq ha (by decide) hp]
      exact .inl (by omega)
    · exact .inr hva
  obtain ⟨b,u,hu,hmu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  have hb : m.factorization p = b := by
    have hu' : u ≠ 0 := by intro h; simp [h] at hu
    rw [hmu,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu', Finsupp.add_apply,
      Nat.factorization_pow_self hp,Nat.factorization_eq_zero_of_not_dvd hu, add_zero]
  rw [hb]
  apply Exact.val_eq _ ha (Nat.mul_pos hk hm) hp
  rw [hmu, mul_comm (p^b)]
  exact exact_lift hp hp3 he he' hd hs (val_exact ha hk hp r) hc b u hu

#print axioms multiple_val
end OddWindow

import PrimeLift
import PowerSample
import PowerLevels
namespace OddWindow

def regular (a:ℤ) (t p:ℕ) := ¬p∣t ∧ ¬(p:ℤ)∣(windowMatrix a t).det ∧
    ¬(p:ℤ)∣(diffMatrix a t).det ∧ ¬(p:ℤ)∣(diffMatrix a 1).det
variable {a:ℤ} {f:ℕ→ℤ} {g v:ℕ→ℕ} {p k j L t:ℕ}

lemma deep_unit_pow (hf:Rec a f) (hp:p.Prime) (ht:Odd t) (hr:regular a t p)
    (hx:¬(p:ℤ)∣f 0) (hn:¬(p:ℤ)^j∣qnorm a f)
    (hd:∀ n, (p:ℤ)^j∣f (n+k)^t-f n^t) : ∀ n, (p:ℤ)^j∣f (n+k)-f n :=
  power_deep hf hp ht hr.1 hx hn (by simpa using hd 0)
    (mixed_power hf hp ht.pos hr.1 hr.2.1 hd)

lemma deep_prim_pow (hf:Rec a f) (hp:p.Prime) (ht:Odd t) (hr:regular a t p) (hprim:primAt f p)
    (hn:¬(p:ℤ)^j∣qnorm a f)
    (hd:∀ n, (p:ℤ)^j∣f (n+k)^t-f n^t) : ∀ n, (p:ℤ)^j∣f (n+k)-f n := by
  rcases hprim with hx|hy
  · exact deep_unit_pow hf hp ht hr hx hn hd
  let u (i:ℕ):= f (i+1)
  have hu:Rec a u := by intro i; exact hf (i+1)
  have hn' : ¬(p:ℤ)^j∣qnorm a u := by
    have he : qnorm a u = -qnorm a f := by
      simp only [qnorm,u,hf 0,zero_add]
      ring
    rwa [he,dvd_neg]
  have hu' := deep_unit_pow hu hp ht hr hy hn' (k:=k)
    (fun n => by simpa [u,show n+1+k=n+k+1 by omega] using hd (n+1))
  intro n
  cases n with
  | zero =>
    have h1:=hu' 0
    have h2:=hu' 1
    simp only [u,zero_add,show 1+k+1=k+2 by omega,hf k,hf 0] at h1 h2
    simp only [zero_add]
    convert dvd_sub h2 (h1.mul_left a) using 1
    · rfl
    · ring
  | succ n => simpa only [u,show n+1+k=n+k+1 by omega,Nat.succ_eq_add_one] using hu' n

lemma power_levels (hf:Rec a f) (hg:HasG f t g) (hv:HasG f 1 v)
    (hp:p.Prime) (ht:Odd t) (hr:regular a t p) (hprim:primAt f p) (hQ:qnorm a f≠0)
    {d:ℕ→ℕ} (hh:(p:ℤ)∣qnorm a f → ∀ j k:ℕ, (p:ℤ)^j∣f 1^k-f 0^k ↔ d j∣k) :
    PowerLevels g v d p ((qnorm a f).natAbs.factorization p) t := by
  intro k hk j hj
  have hval {t:ℕ} {w:ℕ→ℕ} (hw:HasG f t w) (hd:¬(p:ℤ)∣(diffMatrix a t).det) :
      j ≤ (w k).factorization p ↔ ∀ n, (p:ℤ)^j ∣ f (n+k)^t-f n^t := by
    rw [←hp.pow_dvd_iff_le_factorization (hw k hk).1.ne',(hw k hk).2]
    simp only [Nat.cast_pow]
    exact windows_from_differences hf hp hd
  have h1 := hval hv hr.2.2.2
  have h3 := hval hg hr.2.2.1
  have htest : j ≤ (qnorm a f).natAbs.factorization p ↔ (p:ℤ)^j∣qnorm a f := by
    rw [←hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hQ),←Int.natCast_dvd,Nat.cast_pow]
  constructor
  · intro he
    have hd := htest.mp he
    have hq := (dvd_pow_self (p:ℤ) hj.ne').trans hd
    have hx:=(norm_units hp hprim hq).1
    rw [h1,h3,order_small hf hp hx hd ht.pos,
      order_small hf hp hx hd (by decide : 0<1),Nat.mul_one,hh hq,hh hq]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro he
    rw [h1,h3]
    simp only [pow_one]
    refine ⟨deep_prim_pow hf hp ht hr hprim (mt htest.mpr (not_le.mpr he)),?_⟩
    intro h n
    exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr (h n)).pow t)

theorem power_exact (hf:Rec a f) (hg:HasG f t g) (hv:HasG f 1 v)
    (hp:p.Prime) (ht:Odd t) (hr:regular a t p) (hprim:primAt f p) (hQ:qnorm a f≠0)
    (hq:(p:ℤ)∣qnorm a f) :
    ∃ d:ℕ→ℕ, (∀ j n:ℕ, (p:ℤ)^j∣f 1^n-f 0^n ↔ d j∣n) ∧
      ∀ L:ℕ, GP g v p L ↔ (¬ Nat.Coprime (d 1) t → d ((qnorm a f).natAbs.factorization p)∣L) := by
  obtain ⟨hx,hy⟩ := norm_units hp hprim hq
  obtain ⟨d,h0,hpos,hh,hs⟩ := order_tower hp _ _ hx hy
  have he : 0<(qnorm a f).natAbs.factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hQ) (k:=1)).mp
    simpa using Int.natCast_dvd.mp hq
  exact ⟨d,hh,fun _ => power_period (power_levels hf hg hv hp ht hr hprim hQ (d:=d)
    (fun _ => hh)) ⟨h0,hpos,hs⟩ hp hr.1 he⟩

def powerExtra (a:ℤ) (f:ℕ→ℤ) (k t:ℕ) :=
  (qnorm a f).natAbs.gcd (∑ i ∈ Finset.range t, (f 1^k)^i * (f 0^k)^(t-1-i)).natAbs

theorem power_extra {a:ℤ} {f:ℕ→ℤ} {g v:ℕ→ℕ} {p k:ℕ}
    (hf:Rec a f) (hg:HasG f t g) (hv:HasG f 1 v)
    (hp:p.Prime) (ht:Odd t) (hr:regular a t p) (hprim:primAt f p) (hQ:qnorm a f≠0)
    (hk:0<k) :
    (g k).factorization p=(v k).factorization p+(powerExtra a f k t).factorization p := by
  obtain ⟨d,htower,hh⟩ : ∃ d:ℕ→ℕ, Tower p d ∧ ((p:ℤ)∣qnorm a f →
      ∀ j n:ℕ, (p:ℤ)^j∣f 1^n-f 0^n ↔ d j∣n) := by
    by_cases hq:(p:ℤ)∣qnorm a f
    · obtain ⟨hx,hy⟩:=norm_units hp hprim hq
      obtain ⟨d,h0,hpos,hh,hs⟩:=order_tower hp _ _ hx hy
      exact ⟨d,⟨h0,hpos,hs⟩,fun _ => hh⟩
    exact ⟨fun _ => 1,⟨rfl,fun _ => Nat.zero_lt_one,fun _ _ => .inl rfl⟩,fun h => (hq h).elim⟩
  have hl:=power_levels hf hg hv hp ht hr hprim hQ hh
  have he:0<(powerExtra a f k t) := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hQ)
  have hiff (j:ℕ) : j ≤ Gain g v p k ↔ j ≤ (powerExtra a f k t).factorization p := by
    by_cases hj:0<j
    · rw [hl.gain_iff htower hp hr.1 hk hj,←hp.pow_dvd_iff_le_factorization he.ne',
        powerExtra,Nat.dvd_gcd_iff,←hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hQ)]
      apply and_congr_right
      intro hQj
      have hq : (p:ℤ)∣qnorm a f := Int.natCast_dvd.mpr ((dvd_pow_self p hj.ne').trans hQj)
      have hh1:=hh hq 1 k
      rw [pow_one] at hh1
      rw [←Int.natCast_dvd,Nat.cast_pow,prime_geometric hp hr.1 (norm_units hp hprim hq).1 hj,
        hh hq j,hh1]
    omega
  have heq:=le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
  have hle:=hl.le hk
  unfold Gain at heq
  omega

#print axioms power_extra
#print axioms power_exact
end OddWindow

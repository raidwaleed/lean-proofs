import OrderWindow
import OrderDeep
import OrderLevels
import OrderTower
import SeedNorm

namespace OddWindow
def active (p:ℕ) (x y:ℤ) : Prop :=
  ∃ m:ℕ, (p:ℤ) ∣ y^(m*3)-x^(m*3) ∧ ¬(p:ℤ) ∣ y^m-x^m

def qnorm (a:ℤ) (f:ℕ→ℤ) := f 1^2-a*f 1*f 0-f 0^2
def good (a:ℤ) (p:ℕ) := ¬p∣3 ∧ ¬(p:ℤ)∣a ∧ ¬(p:ℤ)∣a^2+1 ∧ ¬(p:ℤ)∣a^2+3
def primAt (f:ℕ→ℤ) (p:ℕ) := ¬(p:ℤ)∣f 0 ∨ ¬(p:ℤ)∣f 1

variable {a:ℤ} {f:ℕ→ℤ} {g v:ℕ→ℕ} {p k j L:ℕ}

lemma active_test {x y:ℤ} {d:ℕ} (hd:0<d) (hh : ∀ n:ℕ, (p:ℤ)∣y^n-x^n ↔ d∣n) :
    active p x y ↔ 3∣d := by
  constructor
  · rintro ⟨m,h,h'⟩
    by_contra hn
    exact h' ((hh m).mpr ((Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_right
      ((hh _).mp h)))
  intro h3
  refine ⟨d/3,(hh _).mpr (dvd_of_eq (Nat.div_mul_cancel h3).symm),?_⟩
  rw [hh]
  exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hd h3) (by decide))
    (Nat.div_lt_self hd (by decide))

lemma norm_units (hp:p.Prime) (hprim:primAt f p) (hn:(p:ℤ)∣qnorm a f) :
    ¬(p:ℤ)∣f 0 ∧ ¬(p:ℤ)∣f 1 := by
  have ip := Nat.prime_iff_prime_int.mp hp
  have hxy (hx:(p:ℤ)∣f 0) : (p:ℤ)∣f 1 := by
    apply ip.dvd_of_dvd_pow (n:=2)
    convert dvd_add (dvd_add hn (hx.pow (by decide : 2≠0))) (hx.mul_left (a*f 1)) using 1
    unfold qnorm
    ring
  have hyx (hy:(p:ℤ)∣f 1) : (p:ℤ)∣f 0 := by
    apply ip.dvd_of_dvd_pow (n:=2)
    convert dvd_sub (dvd_sub (hy.pow (by decide : 2≠0)) ((hy.mul_left a).mul_right (f 0))) hn using 1
    unfold qnorm
    ring
  exact ⟨fun hx => hprim.elim (fun h => h hx) (fun h => h (hxy hx)),
    fun hy => hprim.elim (fun h => h (hyx hy)) (fun h => h hy)⟩

lemma deep_prim (hf:Rec a f) (hp:p.Prime) (hgood:good a p) (hprim:primAt f p)
    (hn:¬(p:ℤ)^j∣qnorm a f)
    (hd:∀ n, (p:ℤ)^j∣f (n+k)^3-f n^3) : ∀ n, (p:ℤ)^j∣f (n+k)-f n := by
  obtain ⟨h3,ha,hb,_⟩ := hgood
  rcases hprim with hx|hy
  · exact deep_cube hf hp h3 ha hb hx hn hd
  let u (i:ℕ):= f (i+1)
  have hu:Rec a u := by intro i; exact hf (i+1)
  have hn' : ¬(p:ℤ)^j∣qnorm a u := by
    have he : qnorm a u = -qnorm a f := by
      simp only [qnorm,u,hf 0,zero_add]
      ring
    rwa [he,dvd_neg]
  have hu' := deep_cube hu hp h3 ha hb hy hn' (k:=k)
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

def Test (a:ℤ) (f:ℕ→ℤ) (p L:ℕ) :=
  (p:ℤ)∣qnorm a f → active p (f 0) (f 1) →
    (p:ℤ)^((qnorm a f).natAbs.factorization p)∣f 1^L-f 0^L

lemma order_levels (hf:Rec a f) (hg:HasG f 3 g) (hv:HasG f 1 v)
    (hp:p.Prime) (hgood:good a p) (hprim:primAt f p) (hQ:qnorm a f≠0)
    {d:ℕ→ℕ} (hh:(p:ℤ)∣qnorm a f → ∀ j k:ℕ, (p:ℤ)^j∣f 1^k-f 0^k ↔ d j∣k) :
    Levels g v d p ((qnorm a f).natAbs.factorization p) := by
  intro k hk j hj
  have hval {t:ℕ} {w:ℕ→ℕ} (hw:HasG f t w) (ht:t=1 ∨ t=3) :
      j ≤ (w k).factorization p ↔ ∀ n, (p:ℤ)^j ∣ f (n+k)^t-f n^t := by
    rw [←hp.pow_dvd_iff_le_factorization (hw k hk).1.ne',(hw k hk).2]
    simp only [Nat.cast_pow]
    exact order_window hf hp hgood.2.1 hgood.2.2.2 ht
  have h1 := hval hv (.inl rfl)
  have h3 := hval hg (.inr rfl)
  have htest : j ≤ (qnorm a f).natAbs.factorization p ↔ (p:ℤ)^j∣qnorm a f := by
    rw [←hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hQ),←Int.natCast_dvd,Nat.cast_pow]
  constructor
  · intro he
    have hd := htest.mp he
    have hq := (dvd_pow_self (p:ℤ) hj.ne').trans hd
    have hx:=(norm_units hp hprim hq).1
    rw [h1,h3,order_small hf hp hx hd (by decide : 0<3),
      order_small hf hp hx hd (by decide : 0<1),Nat.mul_one,hh hq,hh hq]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · intro he
    rw [h1,h3]
    simp only [pow_one]
    refine ⟨deep_prim hf hp hgood hprim (mt htest.mpr (not_le.mpr he)),?_⟩
    intro h n
    exact Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr (h n)).pow 3)

theorem order_exact (hf:Rec a f) (hg:HasG f 3 g) (hv:HasG f 1 v)
    (hp:p.Prime) (hgood:good a p) (hprim:primAt f p) (hQ:qnorm a f≠0) :
    (∀ k:ℕ, 0<k → (g (k+L)).factorization p + (v k).factorization p =
      (g k).factorization p + (v (k+L)).factorization p) ↔ Test a f p L := by
  by_cases hq : (p:ℤ)∣qnorm a f
  · obtain ⟨hx,hy⟩ := norm_units hp hprim hq
    obtain ⟨d,h0,hpos,hh,hs⟩ := order_tower hp _ _ hx hy
    have ht : Tower p d := ⟨h0,hpos,hs⟩
    have hl := order_levels hf hg hv hp hgood hprim hQ (d:=d) (fun _ => hh)
    have he : 0<(qnorm a f).natAbs.factorization p := by
      apply (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hQ) (k:=1)).mp
      simpa using Int.natCast_dvd.mp hq
    have ha := active_test (hpos 1) (p:=p) (x:=f 0) (y:=f 1) (by simpa using hh 1)
    unfold Test
    rw [imp_iff_right hq,ha,hh,←local_order_period (L:=L) hl ht hp hgood.1 he]
    unfold GP Gain
    apply forall_congr'
    intro k
    apply forall_congr'
    intro hk
    have h1 := hl.le hk
    have h2 := hl.le (by omega : 0<k+L)
    omega
  have hval (k:ℕ) (hk:0<k) : (g k).factorization p=(v k).factorization p := by
    have hl:=order_levels hf hg hv hp hgood hprim hQ (d:=fun _ => 1) (fun hh => (hq hh).elim)
    have he : (qnorm a f).natAbs.factorization p=0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => hq (Int.natCast_dvd.mpr h))
    rw [he] at hl
    apply le_antisymm _ (hl.le hk)
    by_cases h:0<(g k).factorization p
    · exact ((hl k hk _ h).2 h).mp le_rfl
    omega
  exact iff_of_true (fun k hk => by rw [hval k hk,hval _ (by omega),add_comm])
    (fun h => (hq h).elim)
#print axioms order_exact
end OddWindow


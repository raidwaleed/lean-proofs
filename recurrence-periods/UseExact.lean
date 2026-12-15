import CountExact
namespace OddWindow
variable {a : ℤ} {q h d r L ℓ b t n : ℕ}

lemma order_test (ho : Odd n) (hne : ¬ (q:ℤ)∣V a n)
    (α β : ZMod q) (hs : α+β=(a:ZMod q)) (hm : α*β= -1) :
    ¬orderOf α ∣ n := by
  intro h
  have ht := orderOf_dvd_iff_pow_eq_one.mp h
  have hu := congrArg (fun z => z^n) hm
  rw [mul_pow,ht,one_mul,ho.neg_one_pow] at hu
  apply hne
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,V_of_roots a α β hs hm,ht,hu,add_neg_cancel]

lemma force_small (ha : 0<a) (hr : Odd r) (hd : Odd d) (hd1 : 1<d)
    (hle : d≤r) (hl : r<3*d) (hp : q.Prime) (hq : 3≤q) (hh : 0<h)
    (hv : ((q^h:ℕ):ℤ) ∣ V a d) (hexc : r<2*d ∨ ¬q^h∣2*d+1)
    (hprim : ∀ α β : ZMod q, α+β=(a:ZMod q) → α*β= -1 → α^d=1 → orderOf α=d)
    (hP : IsPeriod a r L) : 2*d ∣ L := by
  have ht : 0<2*d := by omega
  obtain ⟨α,β,hs,hm,hx,hy⟩ := split_ring hp hq hh hd ((V_eq_U a d) ▸ hv : ((q^h:ℕ):ℤ) ∣ 2*U a (d+1)-a*U a d)
  let φ := ZMod.castHom (show q∣q^h from dvd_pow_self q hh.ne') (ZMod q)
  have hs' : φ α+φ β=(a:ZMod q) := by rw [←map_add,hs,map_intCast]
  have hm' : φ α*φ β= -1 := by rw [←map_mul,hm,map_neg,map_one]
  have hx' : (φ α)^d=1 := by rw [←map_pow,hx,map_one]
  have hy' : (φ β)^d= -1 := by rw [←map_pow,hy,map_neg,map_one]
  have hord := hprim (φ α) (φ β) hs' hm' hx'
  have hdiv := divides_q hp hq hd (φ α) hord hx'
  have hn := count_avoid hr hd hle hl hp hh hdiv hexc
  have hqd : ¬q∣d := Nat.not_dvd_of_pos_of_lt hd.pos (by have := Nat.le_of_dvd (by omega : 0<q-1) hdiv;omega)
  have he := exact_return hp hq hd (φ α) (φ β) hs' hm' hx' hy' hord
  apply force_period ha hr hp ht he _ hP
  intro eq
  have hbase := base_bound ha hp hd hd1 hv he
  rw [←eq] at hbase
  exact moment_obstruction hp hq hh hd.pos hqd hn α β hs hm hx hy hord
    ((val_iff ha ht hp r h).mp hbase 0)

lemma pair_force (ha : 0<a) (hr : Odd r) (hp : ℓ.Prime) (ho : Odd ℓ) (ht : t.Prime) (hto : Odd t)
    (hle : ℓ^(b+1)*t≤r) (hl : r<2*(ℓ^(b+1)*t)) (hq : q.Prime) (hq3 : 3≤q)
    (hv : (q:ℤ)∣V a (ℓ^(b+1)*t)) (h1 : ¬(q:ℤ)∣V a (ℓ^b*t)) (h2 : ¬(q:ℤ)∣V a (ℓ^(b+1)))
    (hP : IsPeriod a r L) : 2*ℓ^(b+1)∣L := by
  have hd1 : 1<ℓ^(b+1)*t := one_lt_mul_of_lt_of_le (one_lt_pow₀ hp.one_lt (by omega)) ht.one_lt.le
  apply dvd_trans (show 2*ℓ^(b+1)∣2*(ℓ^(b+1)*t) by rw [←mul_assoc]; exact dvd_mul_right _ _)
  refine force_small ha hr (ho.pow.mul hto) hd1 hle (by omega) hq hq3 (by decide : 0<1)
    (by simpa using hv) (.inl hl) ?_ hP
  intro α β hs hm hx
  have hn1 := order_test (ho.pow.mul hto) h1 α β hs hm
  have hn2 := order_test (ho.pow) h2 α β hs hm
  obtain ⟨u,v,hu,hv',he⟩ := Nat.dvd_mul.mp (orderOf_dvd_of_pow_eq_one hx)
  rw [←he] at hn1 hn2 ⊢
  rcases (Nat.dvd_prime ht).mp hv' with rfl|rfl
  · simp only [mul_one] at hn2; contradiction
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  by_cases h : j=b+1
  · rw [h]
  exact absurd (Nat.mul_dvd_mul (pow_dvd_pow ℓ (show j≤b by omega)) (dvd_refl _)) hn1

def Skip (a : ℤ) (r d : ℕ) : Prop :=
  (a=2 ∧ r=7 ∧ d=3) ∨ (a=1 ∧ (r=11 ∨ r=13) ∧ d=5) ∨
  (a=1 ∧ (r=19 ∨ r=21 ∨ r=23 ∨ r=25) ∧ d=9)

def Target (a : ℤ) (r L : ℕ) : Prop :=
  2∣L ∧ (a%4=2 → 4∣L) ∧
  (∀ d:ℕ, Odd d → d≤r → ¬Skip a r d → d∣L) ∧
  (∀ p T:ℕ, p.Prime → p∣r → 0<T → 4∣T → (∀ n, Return a p n ↔ T∣n) → T∣L)
end OddWindow

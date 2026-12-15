import OrderLocal
namespace OddWindow
def PowerLevels (g v : ℕ→ℕ) (d:ℕ→ℕ) (p e t:ℕ) := ∀ k:ℕ, 0<k →
  ∀ j:ℕ, 0<j →
  (j≤e → (j ≤ (g k).factorization p ↔ d j ∣ k*t) ∧ (j ≤ (v k).factorization p ↔ d j ∣ k)) ∧
  (e<j → (j ≤ (g k).factorization p ↔ j ≤ (v k).factorization p))

variable {g v d : ℕ→ℕ} {p e t k L j : ℕ}

lemma Tower.propagate_pow (ht:Tower p d) (hp:p.Prime) (hpt:¬p∣t)
    (hj:0<j) (h:d j∣k*t) (h1:d 1∣k) : d j∣k := by
  induction j, hj using Nat.le_induction with
  | base => exact h1
  | succ n hn ih =>
    have hh:=ih ((ht.chain (Nat.le_succ _)).trans h)
    rcases ht.2.2 n hn with he|he
    · rwa [he]
    rw [he] at h ⊢
    obtain ⟨m,rfl⟩:=hh
    rw [mul_comm p,mul_assoc] at h
    have hh' := Nat.dvd_of_mul_dvd_mul_left (ht.2.1 n) h
    rw [mul_comm p]
    exact mul_dvd_mul_left _ ((hp.dvd_mul.mp hh').resolve_right hpt)

lemma PowerLevels.le (hl:PowerLevels g v d p e t) (hk:0<k) :
    (v k).factorization p ≤ (g k).factorization p := by
  let b := (v k).factorization p
  by_cases hb : 0<b
  · obtain ⟨h,h'⟩ := hl k hk b hb
    by_cases he:b≤e
    · exact (h he).1.mpr (((h he).2.mp le_rfl).trans (dvd_mul_right _ _))
    exact (h' (by omega)).mpr le_rfl
  change b≤_
  omega

lemma PowerLevels.gain_iff (hl:PowerLevels g v d p e t) (ht:Tower p d) (hp:p.Prime) (hpt:¬p∣t)
    (hk:0<k) (hj:0<j) :
    j ≤ Gain g v p k ↔ j≤e ∧ d j∣k*t ∧ ¬d 1∣k := by
  let b := (v k).factorization p
  let c := (g k).factorization p
  change j ≤ c-b ↔ _
  constructor
  · intro h
    have hc : 0<c := by omega
    obtain ⟨h0,h1⟩ := hl k hk c hc
    have he : c≤e := by
      by_contra! hn
      have ht' : c≤b := (h1 hn).mp le_rfl
      omega
    have hd := (h0 he).1.mp le_rfl
    refine ⟨by omega,(ht.chain (by omega : j≤c)).trans hd,?_⟩
    intro hh
    have hv : c≤b := (h0 he).2.mpr (ht.propagate_pow hp hpt hc hd hh)
    omega
  · rintro ⟨he,h,h1⟩
    have hc : j≤c := ((hl k hk j hj).1 he).1.mpr h
    have hb : ¬1≤b := fun hb => h1 (((hl k hk 1 (by decide)).1 (by omega)).2.mp hb)
    omega


theorem power_period (hl:PowerLevels g v d p e t) (ht:Tower p d) (hp:p.Prime)
    (hpt:¬p∣t) (he:0<e) :
    GP g v p L ↔ (¬ Nat.Coprime (d 1) t → d e∣L) := by
  constructor
  · intro hP hnc
    have hec : (d 1).gcd t ≠ 1 := hnc
    obtain ⟨q,hq,hqd⟩:=Nat.exists_prime_and_dvd hec
    have hdq:=hqd.trans ((Nat.gcd_dvd_left _ _).trans (ht.chain he))
    have hqt:=hqd.trans (Nat.gcd_dvd_right _ _)
    let m := d e / q
    have hm : 0<m := Nat.div_pos (Nat.le_of_dvd (ht.2.1 e) hdq) hq.pos
    have hmt : d e ∣ m*t := (dvd_of_eq (Nat.div_mul_cancel hdq).symm).trans (mul_dvd_mul_left m hqt)
    have hn : ¬d 1∣m := fun h => Nat.not_dvd_of_pos_of_lt hm
      (Nat.div_lt_self (ht.2.1 e) hq.one_lt) (ht.propagate_pow hp hpt he hmt h)
    have hh := (hl.gain_iff ht hp hpt hm he).mpr ⟨le_rfl,hmt,hn⟩
    rw [←hP m hm] at hh
    have hdiv := ((hl.gain_iff ht hp hpt (by omega : 0<m+L) he).mp hh).2.1
    rw [Nat.add_mul] at hdiv
    have hLt := (Nat.dvd_add_right hmt).mp hdiv
    by_cases hL : d 1∣L
    · exact ht.propagate_pow hp hpt he hLt hL
    have hLpos : 0<L := Nat.pos_of_ne_zero (by intro h; rw [h] at hL; simp at hL)
    have hLgain := (hl.gain_iff ht hp hpt hLpos he).mpr ⟨le_rfl,hLt,hL⟩
    have hall (i:ℕ) : e ≤ Gain g v p (L*(i+1)) := by
      induction i with
      | zero => simpa using hLgain
      | succ i ih =>
        rw [Nat.mul_succ,hP _ (Nat.mul_pos hLpos (by omega))]
        exact ih
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show t≠0 by intro h; simp [h] at hpt)
    exact absurd ((ht.chain he).trans hLt)
      (((hl.gain_iff ht hp hpt (Nat.mul_pos hLpos (by omega : 0 < i+1)) he).mp (hall i)).2.2)
  intro h k hk
  have hiff (j:ℕ) : j≤Gain g v p (k+L) ↔ j≤Gain g v p k := by
    by_cases hj:0<j
    · rw [hl.gain_iff ht hp hpt (by omega) hj,hl.gain_iff ht hp hpt hk hj]
      by_cases hje:j≤e
      · by_cases h3:¬ Nat.Coprime (d 1) t
        · have hL:=h h3
          have hdL: d j ∣ L*t := (ht.chain hje).trans (hL.trans (dvd_mul_right _ _))
          rw [Nat.add_mul,Nat.dvd_add_left hdL,Nat.dvd_add_left ((ht.chain he).trans hL)]
        have hfalse (n:ℕ) (hd:d j∣n*t) : d 1∣n := by
          have hc := not_not.mp h3
          exact hc.dvd_of_dvd_mul_right ((ht.chain hj).trans hd)
        exact iff_of_false (fun x => x.2.2 (hfalse _ x.2.1)) (fun x => x.2.2 (hfalse _ x.2.1))
      simp [hje]
    omega
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
end OddWindow



import SeedModel
namespace OddWindow
def Tower (p : ℕ) (d : ℕ → ℕ) := d 0=1 ∧ (∀ j, 0<d j) ∧
  (∀ j:ℕ, 0<j → d (j+1)=d j ∨ d (j+1)=p*d j)

def Gain (g v : ℕ → ℕ) (p k : ℕ) := (g k).factorization p - (v k).factorization p

def GP (g v : ℕ → ℕ) (p L : ℕ) := ∀ k : ℕ, 0<k → Gain g v p (k+L)=Gain g v p k

def Levels (g v : ℕ→ℕ) (d:ℕ→ℕ) (p e:ℕ) := ∀ k:ℕ, 0<k →
  ∀ j:ℕ, 0<j →
  (j≤e → (j ≤ (g k).factorization p ↔ d j ∣ k*3) ∧ (j ≤ (v k).factorization p ↔ d j ∣ k)) ∧
  (e<j → (j ≤ (g k).factorization p ↔ j ≤ (v k).factorization p))

variable {g v d : ℕ→ℕ} {p e k L j : ℕ}

lemma Tower.chain (ht:Tower p d) (h:j≤e) : d j ∣ d e := by
  induction e, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ n h ih =>
    apply ih.trans
    by_cases hn:n=0
    · simp [hn,ht.1]
    rcases ht.2.2 n (by omega) with he|he
    · rw [he]
    rw [he]; exact dvd_mul_left _ _

lemma Tower.propagate (ht:Tower p d) (hp:p.Prime) (hp3:¬p∣3)
    (hj:0<j) (h:d j∣k*3) (h1:d 1∣k) : d j∣k := by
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
    exact mul_dvd_mul_left _ ((hp.dvd_mul.mp hh').resolve_right hp3)

lemma Levels.le (hl:Levels g v d p e) (hk:0<k) :
    (v k).factorization p ≤ (g k).factorization p := by
  let b := (v k).factorization p
  by_cases hb : 0<b
  · obtain ⟨h,h'⟩ := hl k hk b hb
    by_cases he:b≤e
    · exact (h he).1.mpr (((h he).2.mp le_rfl).trans (dvd_mul_right _ _))
    exact (h' (by omega)).mpr le_rfl
  change b≤_
  omega

lemma Levels.gain_iff (hl:Levels g v d p e) (ht:Tower p d) (hp:p.Prime) (hp3:¬p∣3)
    (hk:0<k) (hj:0<j) :
    j ≤ Gain g v p k ↔ j≤e ∧ d j∣k*3 ∧ ¬d 1∣k := by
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
    have hv : c≤b := (h0 he).2.mpr (ht.propagate hp hp3 hc hd hh)
    omega
  · rintro ⟨he,h,h1⟩
    have hc : j≤c := ((hl k hk j hj).1 he).1.mpr h
    have hb : ¬1≤b := fun hb => h1 (((hl k hk 1 (by decide)).1 (by omega)).2.mp hb)
    omega

theorem local_order_period (hl:Levels g v d p e) (ht:Tower p d) (hp:p.Prime)
    (hp3:¬p∣3) (he:0<e) :
    GP g v p L ↔ (3∣d 1 → d e∣L) := by
  constructor
  · intro hP h3
    have hd3:=h3.trans (ht.chain he)
    let m := d e / 3
    have hm : 0<m := Nat.div_pos (Nat.le_of_dvd (ht.2.1 e) hd3) (by decide)
    have hm3 : d e ∣ m*3 := dvd_of_eq (Nat.div_mul_cancel hd3).symm
    have hn : ¬d 1∣m := fun h => Nat.not_dvd_of_pos_of_lt hm
      (Nat.div_lt_self (ht.2.1 e) (by decide : 1<3)) (ht.propagate hp hp3 he hm3 h)
    have hh := (hl.gain_iff ht hp hp3 hm he).mpr ⟨le_rfl,hm3,hn⟩
    rw [←hP m hm] at hh
    have hdiv := ((hl.gain_iff ht hp hp3 (by omega : 0<m+L) he).mp hh).2.1
    rw [Nat.add_mul] at hdiv
    have hL3 := (Nat.dvd_add_right hm3).mp hdiv
    by_cases hL : d 1∣L
    · exact ht.propagate hp hp3 he hL3 hL
    have hLpos : 0<L := Nat.pos_of_ne_zero (by intro h; rw [h] at hL; simp at hL)
    have hLgain := (hl.gain_iff ht hp hp3 hLpos he).mpr ⟨le_rfl,hL3,hL⟩
    rw [←hP L hLpos,←hP (L+L) (by omega)] at hLgain
    exfalso
    apply ((hl.gain_iff ht hp hp3 (by omega : 0<L+L+L) he).mp hLgain).2.2
    rw [show L+L+L=L*3 by omega]
    exact (ht.chain he).trans hL3
  intro h k hk
  have hiff (j:ℕ) : j≤Gain g v p (k+L) ↔ j≤Gain g v p k := by
    by_cases hj:0<j
    · rw [hl.gain_iff ht hp hp3 (by omega) hj,hl.gain_iff ht hp hp3 hk hj]
      by_cases hje:j≤e
      · by_cases h3:3∣d 1
        · have hL:=h h3
          have hdL: d j ∣ L*3 := (ht.chain hje).trans (hL.trans (dvd_mul_right _ _))
          rw [Nat.add_mul,Nat.dvd_add_left hdL,Nat.dvd_add_left ((ht.chain he).trans hL)]
        have hfalse (n:ℕ) (hd:d j∣n*3) : d 1∣n := by
          have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
          exact hc.dvd_of_dvd_mul_right ((ht.chain hj).trans hd)
        exact iff_of_false (fun x => x.2.2 (hfalse _ x.2.1)) (fun x => x.2.2 (hfalse _ x.2.1))
      simp [hje]
    omega
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
end OddWindow


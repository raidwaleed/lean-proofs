import Base
open Finset
namespace OddWindow

variable {a : ℤ} {p r L s e h : ℕ}

lemma cancel_small (hp : p.Prime) (m e x z : ℕ) (hz : z ≠ 0)
    (hz' : z < p^(m+1)) (hd : p^e ∣ x*z) : p^e ∣ x*p^m := by
  obtain ⟨b,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz p hp.ne_one
  have hb : b ≤ m := by
    by_contra! hf
    have hd' : p^(m+1) ∣ z := he ▸ (pow_dvd_pow p hf).trans (dvd_mul_right _ u)
    exact (not_lt_of_ge (Nat.le_of_dvd (by omega) hd')) hz'
  rw [he, ← mul_assoc] at hd
  exact (hp.prime.pow_dvd_of_dvd_mul_right e hu hd).trans (mul_dvd_mul_left _ (pow_dvd_pow _ hb))

lemma taylor (hp : p.Prime) (hp3 : 3 ≤ p) (hs : 0 < s) (hr : p^e ∣ r)
    {x y : ℤ} (hy : (p : ℤ)^s ∣ y) :
    (p : ℤ)^(s+e+1) ∣ (x+y)^r - x^r - (r : ℤ)*x^(r-1)*y := by
  cases r with
  | zero => simp
  | succ n =>
    rw [add_comm x, add_pow, sum_range_succ', sum_range_succ']
    simp only [pow_zero, tsub_zero, Nat.choose_zero_right, Nat.cast_one,
      Nat.add_sub_cancel, one_mul, mul_one, zero_add, pow_one, Nat.choose_one_right]
    rw [add_sub_cancel_right, show (n.succ : ℤ)*x^n*y = y*x^n*(n.succ : ℤ) by ring,
      add_sub_cancel_right]
    apply dvd_sum
    intro i hi
    clear hi
    have hlt : i+2 < p^(i+1) := by
      induction i with
      | zero => simpa
      | succ i ih =>
        rw [pow_succ]
        nlinarith
    have hc := cancel_small hp i e ((n+1).choose (i+2)) (i+2) (by omega) hlt
      (by rw [← Nat.add_one_mul_choose_eq n (i+1)]; exact hr.trans (dvd_mul_right _ _))
    have hc' : (p:ℤ)^e ∣ ((n+1).choose (i+2) : ℤ)*p^i := by exact_mod_cast hc
    have hh : (p:ℤ)^(s+e+1) ∣ y^(i+2) * ((n+1).choose (i+2) : ℤ) := by
      have h1 : (p:ℤ)^(s+1+i) ∣ y^(i+2) := by
        apply dvd_trans _ (pow_dvd_pow_of_dvd hy (i+2))
        rw [← pow_mul]
        apply pow_dvd_pow
        nlinarith
      obtain ⟨v,hv⟩ := h1
      rw [hv, pow_add (p : ℤ) (s+1) i, show s+e+1 = s+1+e by omega, pow_add]
      convert mul_dvd_mul (dvd_refl ((p:ℤ)^(s+1))) (hc'.mul_right v) using 1 <;> first | rfl | ring
    convert hh.mul_right (x^(n+1-(i+2))) using 1
    ring

def delta (L : ℕ) (f : ℕ → ℤ) (n : ℕ) := f (n+L) - f n
def Rec (a : ℤ) (f : ℕ → ℤ) := ∀ n, f (n+2) = a*f (n+1) + f n
def Depth (a : ℤ) (L p s : ℕ) :=
  (∀ n, (p : ℤ)^s ∣ delta L (U a) n) ∧ ¬ ∀ n, (p : ℤ)^(s+1) ∣ delta L (U a) n

lemma urec (a : ℤ) : Rec a (U a) := by intro n; rw [U]
lemma drec {f : ℕ → ℤ} (hf : Rec a f) (L : ℕ) : Rec a (delta L f) := by
  intro n
  unfold delta
  rw [show n+2+L = n+L+2 by omega, show n+1+L=n+L+1 by omega, hf n, hf (n+L)]
  ring

lemma rec_dvd {f : ℕ → ℤ} (hf : Rec a f) {d : ℤ} (h0 : d ∣ f 0) (h1 : d ∣ f 1) :
    ∀ n, d ∣ f n := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n h h' => rw [hf]; exact dvd_add (h'.mul_left _) h

lemma lin (f : ℕ → ℤ) (hf : Rec a f) (n : ℕ) :
    f n = f 0 * (U a (n+1) - a*U a n) + f 1 * U a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more n h h' =>
    rw [hf n, h, h', show n+2+1=n+1+2 by omega, urec a (n+1), urec a n]
    ring

lemma next_dvd (hd : Depth a L p s) {f : ℕ → ℤ} (hf : Rec a f)
    {b : ℕ} (hb : ∀ n, (p:ℤ)^b ∣ f n) (n : ℕ) :
    (p:ℤ)^(b+s) ∣ delta L f n := by
  have h0 := mul_dvd_mul (hb 0) (dvd_sub (hd.1 (n+1)) ((hd.1 n).mul_left a))
  have h1 := mul_dvd_mul (hb 1) (hd.1 n)
  rw [pow_add]
  convert dvd_add h0 h1 using 1 <;> try rfl
  unfold delta
  rw [lin f hf (n+L),lin f hf n,show n+1+L=n+L+1 by omega]
  ring

lemma me_sum {m : ℤ} {f g : ℕ → ℤ} (N : ℕ) (h : ∀ i, f i ≡ g i [ZMOD m]) :
    (∑ i ∈ range N, f i) ≡ ∑ i ∈ range N, g i [ZMOD m] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i _ => (h i).dvd

lemma linear_shift {f : ℕ → ℤ} {d : ℤ} (hd : ∀ n, d ∣ delta L (delta L f) n) (m n : ℕ) :
    f (n+L*m) - f n ≡ (m:ℤ) * delta L f n [ZMOD d] := by
  have hc (j : ℕ) : delta L f (n+L*j) ≡ delta L f n [ZMOD d] := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← add_assoc]
      exact (Int.modEq_iff_dvd.mpr (hd (n+L*j))).symm.trans ih
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
    convert ih.add (hc j) using 1
    unfold delta
    ring

lemma step_sum {f : ℕ → ℤ} {d : ℤ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (h2 : ∀ n, d ∣ delta L (delta L f) n)
    (h1 : ∀ n, d ∣ (p:ℤ) * delta L f n) (n : ℕ) :
    (∑ j ∈ range p, f (n+L*j)) ≡ (p:ℤ) * f n [ZMOD d] := by
  have hm := me_sum (f:=fun j => f (n+L*j)-f n) (g:=fun j => (j:ℤ)*delta L f n) p
    (fun j => linear_shift h2 j n)
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul] at hm
  have hq : p ∣ ∑ i ∈ range p, i := by
    apply (hp.dvd_mul.mp (show p ∣ (∑ i ∈ range p, i) * 2 by rw [sum_range_id_mul_two]; exact dvd_mul_right _ _)).resolve_right
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp3
  have hq' : (p : ℤ) ∣ (∑ i ∈ range p, (i:ℤ)) := by rw [← Nat.cast_sum]; exact_mod_cast hq
  have hh := (h1 n).trans (mul_dvd_mul_right hq' _)
  exact Int.modEq_iff_dvd.mpr (dvd_neg.mp (by rw [neg_sub]; exact hm.dvd_iff.mpr hh))

lemma delta_mul (L m : ℕ) (f : ℕ → ℤ) (n : ℕ) :
    delta (L*m) f n = ∑ j ∈ range m, delta L f (n+L*j) := by
  induction m with
  | zero => simp [delta]
  | succ m ih =>
    rw [sum_range_succ, ← ih, Nat.mul_succ]
    unfold delta
    rw [← add_assoc]
    ring

lemma depth_mul_unit (hd : Depth a L p s) (hs : 0 < s) (hp : p.Prime)
    {m : ℕ} (hm : ¬ p ∣ m) : Depth a (L*m) p s := by
  have hd2 (n : ℕ) : (p:ℤ)^(s+1) ∣ delta L (delta L (U a)) n :=
    (pow_dvd_pow _ (by omega : s+1 ≤ s+s)).trans (next_dvd hd (drec (urec a) L) hd.1 n)
  refine ⟨fun n => ?_, fun h => hd.2 (fun n => ?_)⟩
  · rw [delta_mul]
    exact dvd_sum fun _ _ => hd.1 _
  · exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _
      (by exact_mod_cast hm : ¬(p:ℤ) ∣ (m:ℤ)) ((linear_shift hd2 m n).dvd_iff.mp (h n))

lemma depth_mul_prime (hd : Depth a L p s) (hs : 0 < s) (hp : p.Prime)
    (hp3 : 3 ≤ p) : Depth a (L*p) p (s+1) := by
  have hd2 := next_dvd hd (drec (urec a) L) hd.1
  have hd3 := next_dvd hd (drec (drec (urec a) L) L) hd2
  have hh (n : ℕ) : delta (L*p) (U a) n ≡ (p:ℤ)*delta L (U a) n [ZMOD (p:ℤ)^(s+1+1)] := by
    rw [delta_mul]
    apply step_sum hp hp3
    · intro m
      exact (pow_dvd_pow _ (by omega : s+1+1 ≤ s+s+s)).trans (hd3 m)
    · intro m
      rw [pow_succ']
      exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega : s+1 ≤ s+s)).trans (hd2 m))
  refine ⟨fun n => ?_,fun h => hd.2 (fun n => ?_)⟩
  · apply (Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_succ _)) (hh n)).dvd_iff.mpr
    rw [pow_succ']
    exact mul_dvd_mul_left _ (hd.1 n)
  · have h' := (hh n).dvd_iff.mp (h n)
    rw [pow_succ'] at h'
    exact Int.dvd_of_mul_dvd_mul_left (by omega) h'

def D (a : ℤ) (r L n : ℕ) := delta L (fun i => U a i ^ r) n

lemma D_approx (hd : Depth a L p s) (hs : 0 < s) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hr : p^e ∣ r) (n : ℕ) :
    (r:ℤ) * U a n^(r-1) * delta L (U a) n ≡ D a r L n [ZMOD (p:ℤ)^(s+e+1)] := by
  apply Int.modEq_iff_dvd.mpr
  have h := taylor hp hp3 hs hr (x := U a n) (hd.1 n)
  rw [show U a n + delta L (U a) n = U a (n+L) by unfold delta; ring] at h
  exact h

lemma D_dvd (hd : Depth a L p s) (hs : 0 < s) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hr : p^e ∣ r) (n : ℕ) : (p:ℤ)^(s+e) ∣ D a r L n := by
  apply (Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_succ _)) (D_approx hd hs hp hp3 hr n)).dvd_iff.mp
  rw [add_comm s, pow_add]
  exact mul_dvd_mul ((show (p:ℤ)^e ∣ (r:ℤ) by exact_mod_cast hr).mul_right _) (hd.1 n)

lemma D_sharp (hd : Depth a L p s) (hs : 0 < s) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hr : p^e ∣ r) (hr' : ¬p^(e+1) ∣ r) (ha : ¬(p:ℤ) ∣ a) :
    ¬∀ n, (p:ℤ)^(s+e+1) ∣ D a r L n := by
  intro h
  have ip := Nat.prime_iff_prime_int.mp hp
  have aux (n : ℕ) (hn : ¬(p:ℤ) ∣ U a n) : (p:ℤ)^(s+1) ∣ delta L (U a) n := by
    have ht := (D_approx hd hs hp hp3 hr n).dvd_iff.mpr (h n)
    obtain ⟨z,hz⟩ := show (p:ℤ)^e ∣ (r:ℤ) by exact_mod_cast hr
    have hu : ¬(p:ℤ) ∣ z := by
      intro hpu
      apply hr'
      have hx : (p:ℤ)^(e+1) ∣ (r:ℤ) := by rw [hz,pow_succ]; exact mul_dvd_mul_left _ hpu
      exact_mod_cast hx
    rw [show s+e+1=e+(s+1) by omega, pow_add, hz, mul_assoc, mul_assoc] at ht
    have hc := Int.dvd_of_mul_dvd_mul_left (show (p:ℤ)^e ≠ 0 by positivity) ht
    exact ip.pow_dvd_of_dvd_mul_left _ (fun hv => hn (ip.dvd_of_dvd_pow hv))
      (ip.pow_dvd_of_dvd_mul_left _ hu hc)
  have h1 := aux 1 (by rw [U]; exact ip.not_dvd_one)
  have h2 := aux 2 (by simpa [U] using ha)
  apply hd.2
  rw [drec (urec a) L 0] at h2
  exact rec_dvd (drec (urec a) L) ((dvd_add_right (h1.mul_left a)).mp h2) h1

lemma D_step (hd : Depth a L p s) (hs : 0 < s) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hr : p^e ∣ r) (n : ℕ) :
    (p:ℤ)^(s+e+1) ∣ D a r L (n+L) - D a r L n := by
  apply Int.modEq_iff_dvd.mp
  refine (D_approx hd hs hp hp3 hr n).symm.trans
    (Int.ModEq.trans ?_ (D_approx hd hs hp hp3 hr (n+L)))
  have h1 := (Int.modEq_iff_dvd.mpr (hd.1 n)).pow (r-1)
  have h2 := Int.modEq_iff_dvd.mpr (next_dvd hd (drec (urec a) L) hd.1 n)
  have h3 := Int.ModEq.of_dvd (pow_dvd_pow (p:ℤ) hs) h1
  have hr' : (p:ℤ)^e ∣ (r:ℤ) := by exact_mod_cast hr
  rw [mul_assoc, mul_assoc, show s+e+1=e+(1+s) by omega, pow_add]
  apply Int.ModEq.of_dvd (mul_dvd_mul_right hr' _)
  apply Int.ModEq.mul_left'
  refine Int.ModEq.trans ?_ ((Int.ModEq.of_dvd (pow_dvd_pow _ (show 1+s ≤ s+s by omega)) h2).mul_left _)
  rw [pow_add]
  exact Int.ModEq.of_dvd (mul_dvd_mul_left _ (hd.1 n)) h3.mul_right'

lemma difference (a : ℤ) (r L n : ℕ) :
    W a r L (n+1) - W a r L n = D a r L n := by
  unfold W D delta
  simp_rw [show ∀ i, n+1+i=n+(i+1) by intro i; omega]
  rw [← sum_sub_distrib]
  simpa using sum_range_sub (fun i => U a (n+i)^r) L

lemma block (a : ℤ) (r L m n : ℕ) :
    W a r (L*m) n = ∑ i ∈ range m, W a r L (n+L*i) := by
  induction m with
  | zero => simp [W]
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ,← ih]
    unfold W
    rw [sum_range_add]
    simp [add_assoc]

lemma block_mod (hd : Depth a L p s) (hs : 0 < s) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hr : p^e ∣ r) (m n : ℕ) :
    (W a r (L*m) n ≡ (m:ℤ)*W a r L n [ZMOD (p:ℤ)^(s+e)]) ∧
    (m=p → W a r (L*m) n ≡ (m:ℤ)*W a r L n [ZMOD (p:ℤ)^(s+e+1)]) := by
  let f := W a r L
  have df (j : ℕ) : delta L f j = ∑ i ∈ range L, D a r L (j+i) := by
    unfold delta f W D
    rw [← sum_sub_distrib]
    simp [delta,add_comm,add_left_comm]
  have h1 (j : ℕ) : (p:ℤ)^(s+e) ∣ delta L f j := by
    rw [df]
    exact dvd_sum fun i _ => D_dvd hd hs hp hp3 hr _
  have h2 (j : ℕ) : (p:ℤ)^(s+e+1) ∣ delta L (delta L f) j := by
    rw [delta,df,df,← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [show j+L+i=j+i+L by omega]
    exact D_step hd hs hp hp3 hr _
  rw [block]
  constructor
  · have ht (j : ℕ) : f (n+L*j) ≡ f n [ZMOD (p:ℤ)^(s+e)] := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.mul_succ,← add_assoc]
        exact (Int.modEq_iff_dvd.mpr (h1 (n+L*j))).symm.trans ih
    simpa [f] using me_sum m ht
  · rintro rfl
    apply step_sum hp hp3 h2
    intro j
    rw [pow_succ']
    exact mul_dvd_mul_left _ (h1 j)

lemma sharp_bound (hd : Depth a L p s) (hs : 0 < s) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hr : p^e ∣ r) (hr' : ¬p^(e+1) ∣ r) (ha : ¬(p:ℤ) ∣ a) :
    ¬ AllD a r L ((p:ℤ)^(s+e+1)) := by
  intro hw
  apply D_sharp hd hs hp hp3 hr hr' ha
  intro n
  rw [← difference]
  exact dvd_sub (hw _) (hw _)

lemma exact_step {m b : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hr : p^e ∣ r) (hr' : ¬p^(e+1) ∣ r)
    (hd : Depth a L p s) (hs : 0 < s) (he : Exact a r L p h)
    (hc : h < s+e ∨ ¬(p:ℤ) ∣ a)
    (hm : (b = 0 ∧ ¬ p ∣ m) ∨ (b = 1 ∧ m = p)) :
    Depth a (L*m) p (s+b) ∧ Exact a r (L*m) p (h+b) ∧
       (h+b < s+b+e ∨ ¬(p:ℤ) ∣ a) := by
  have ht : h ≤ s+e := by
    rcases hc with hlt|ha
    · omega
    by_contra! hf
    exact sharp_bound hd hs hp hp3 hr hr' ha fun n =>
      (pow_dvd_pow _ (show s+e+1 ≤ h by omega)).trans (he.1 n)
  have hdn : Depth a (L*m) p (s+b) := by
    rcases hm with ⟨rfl,hm⟩|⟨rfl,rfl⟩
    · exact depth_mul_unit hd hs hp hm
    · exact depth_mul_prime hd hs hp hp3
  have hcon (n : ℕ) : W a r (L*m) n ≡ (m:ℤ)*W a r L n [ZMOD (p:ℤ)^(s+e+b)] := by
    rcases hm with ⟨rfl,hm⟩|⟨rfl,rfl⟩
    · exact (block_mod hd hs hp hp3 hr _ _).1
    · exact (block_mod hd hs hp hp3 hr _ _).2 rfl
  refine ⟨hdn, ⟨fun n => ?_,fun hb => ?_⟩, hc.imp_left (by omega)⟩
  · apply (Int.ModEq.of_dvd (pow_dvd_pow _ (show h+b ≤ s+e+b by omega)) (hcon n)).dvd_iff.mpr
    rcases hm with ⟨rfl,hm⟩|⟨rfl,rfl⟩
    · exact (he.1 n).mul_left _
    · rw [pow_succ']
      exact mul_dvd_mul_left _ (he.1 n)
  · by_cases hh : h = s+e
    · have ha := hc.resolve_left (by omega)
      apply sharp_bound hdn (by omega) hp hp3 hr hr' ha
      rwa [show s+b+e+1=h+b+1 by omega]
    apply he.2
    intro n
    have hv := (Int.ModEq.of_dvd (pow_dvd_pow _ (show h+b+1 ≤ s+e+b by omega)) (hcon n)).dvd_iff.mp (hb n)
    rcases hm with ⟨rfl,hm⟩|⟨rfl,rfl⟩
    · exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _
        (show ¬(p:ℤ) ∣ (m:ℤ) by exact_mod_cast hm) hv
    · rw [pow_succ'] at hv
      exact Int.dvd_of_mul_dvd_mul_left (by omega) hv

theorem exact_lift (hp : p.Prime) (hp3 : 3 ≤ p) (hr : p^e ∣ r) (hr' : ¬p^(e+1) ∣ r)
    (hd : Depth a L p s) (hs : 0 < s) (he : Exact a r L p h)
    (hc : h < s+e ∨ ¬(p:ℤ) ∣ a) (b m : ℕ) (hm : ¬p ∣ m) :
    Exact a r (L*(m*p^b)) p (h+b) := by
  suffices Depth a (L*(m*p^b)) p (s+b) ∧ Exact a r (L*(m*p^b)) p (h+b) ∧
      (h+b < s+b+e ∨ ¬(p:ℤ) ∣ a) from this.2.1
  induction b with
  | zero =>
    rw [pow_zero, mul_one]
    exact exact_step hp hp3 hr hr' hd hs he hc (.inl ⟨rfl,hm⟩)
  | succ b ih =>
    rw [pow_succ, ← mul_assoc m, ← mul_assoc L (m * _), ← add_assoc, ← add_assoc]
    exact exact_step hp hp3 hr hr' ih.1 (by omega) ih.2.1 ih.2.2 (.inr ⟨rfl,rfl⟩)

#print axioms exact_lift
end OddWindow

import Gcd

open Finset
namespace OddWindow
variable {K : Type*} [Field K] {a : ℤ} {p k r s : ℕ}

def SlotRec (c : K) (F : List ℕ → K) (r : ℕ) :=
  ∀ (xs ys : List ℕ) (i : ℕ), xs.length + ys.length + 1 = r →
    F (xs ++ (i+2)::ys) = c*F (xs ++ (i+1)::ys) + F (xs ++ i::ys)

lemma slot_vanish (α β c : K) (hsum : α+β=c) (hprod : α*β = -1)
    (r : ℕ) (F : List ℕ → K) (z : K)
    (hf : SlotRec c F r)
    (hs : ∀ xs : List ℕ, xs.length=r → z * F (xs.map Nat.succ) = F xs)
    (hn : ∀ i j : ℕ, i+j=r → z * α^i * β^j ≠ 1) :
    ∀ xs : List ℕ, xs.length=r → F xs = 0 := by
  induction r generalizing F z with
  | zero =>
    intro xs hx
    have hnil := List.length_eq_zero_iff.mp hx
    subst xs
    have he : (z-1)* F [] = 0 := by rw [sub_mul,one_mul]; exact sub_eq_zero.mpr (hs [] rfl)
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (by simpa using hn 0 0 rfl))
  | succ r ih =>
    let B : List ℕ → K := fun l => F (1::l) - β*F (0::l)
    have hB : SlotRec c B r := by
      intro x y i h
      have h1 := hf (1::x) y i (by simp; omega)
      have h0 := hf (0::x) y i (by simp; omega)
      simp only [List.cons_append] at h1 h0
      unfold B
      rw [h1,h0]
      ring
    have hBs : ∀ l : List ℕ, l.length=r → z*α*B (l.map Nat.succ) = B l := by
      intro l h
      have he := hf [] (l.map Nat.succ) 0 (by simp [h])
      have h1 := hs (1::l) (by simp [h])
      have h0 := hs (0::l) (by simp [h])
      simp only [List.map_cons,List.nil_append, Nat.reduceAdd, Nat.succ_eq_add_one] at he h1 h0
      unfold B
      rw [← h1,← h0,he,← hsum]
      linear_combination -z * F (0::l.map Nat.succ) * hprod
    have hb := ih B (z*α) hB hBs (by
      intro i j h
      convert hn (i+1) j (by omega) using 2
      rw [pow_succ]
      ring)
    have hEq (l : List ℕ) (hl : l.length=r) : F (1::l) = β*F (0::l) :=
      sub_eq_zero.mp (hb l hl)
    have hA : SlotRec c (fun l => F (0::l)) r := by
      intro x y i h
      exact hf (0::x) y i (by simp; omega)
    have hAs : ∀ l : List ℕ, l.length=r → z*β*F (0::l.map Nat.succ) = F (0::l) := by
      intro l h
      have he := hs (0::l) (by simp [h])
      rw [List.map_cons,hEq _ (by simp [h]),← mul_assoc] at he
      exact he
    have hA0 := ih (fun l => F (0::l)) (z*β) hA hAs (by
      intro i j h
      convert hn i (j+1) (by omega) using 1
      rw [pow_succ]
      ring)
    rintro (_|⟨i,l⟩) hl
    · simp at hl
    have h : l.length = r := by simpa using hl
    clear hl
    induction i using Nat.twoStepInduction with
    | zero => exact hA0 l h
    | one => rw [hEq l h, hA0 l h, mul_zero]
    | more i h0 h1 =>
      have he := hf [] l i (by simp [h])
      simpa [h0,h1] using he

def prodU (a : ℤ) (n : ℕ) (xs : List ℕ) := (xs.map fun i => U a (n+i)).prod
def mom (a : ℤ) (k n : ℕ) (xs : List ℕ) := ∑ i ∈ range k, prodU a (n+i) xs

lemma mom_rec (a : ℤ) (k n : ℕ) (x y : List ℕ) (i : ℕ) :
    mom a k n (x ++ (i+2)::y) = a * mom a k n (x ++ (i+1)::y) + mom a k n (x ++ i::y) := by
  simp only [mom,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [prodU,List.map_append,List.map_cons,List.prod_append,List.prod_cons]
  rw [← add_assoc (n+j) i 2, ← add_assoc (n+j) i 1,urec a (n+j+i)]
  ring

lemma mom_shift (hd : Depth a k p s) (n : ℕ) (xs : List ℕ) :
    (p:ℤ)^s ∣ mom a k n (xs.map Nat.succ) - mom a k n xs := by
  have he (m : ℕ) : prodU a m (xs.map Nat.succ) = prodU a (m+1) xs := by
    simp only [prodU,List.map_map,Function.comp_def,Nat.succ_eq_add_one]
    simp [add_comm,add_left_comm]
  have h : prodU a n xs ≡ prodU a (n+k) xs [ZMOD (p:ℤ)^s] := by
    clear he
    induction xs with
    | nil => exact Int.ModEq.refl _
    | cons i xs ih =>
      simp only [prodU,List.map_cons,List.prod_cons] at *
      rw [show n+k+i=n+i+k by omega]
      exact (Int.modEq_iff_dvd.mpr (hd.1 (n+i))).mul ih
  unfold mom
  simp_rw [he, add_assoc n]
  rw [← sum_sub_distrib]
  simpa using (show (p:ℤ)^s ∣ ∑ i ∈ range k, (prodU a (n+(i+1)) xs - prodU a (n+i) xs) by
    rw [sum_range_sub (fun i => prodU a (n+i) xs)]
    simpa using h.dvd)

lemma moments_dvd [CharP K p] (α β : K) (hsum : α+β=(a:K)) (hprod : α*β = -1)
    (hn : ∀ i j : ℕ, i+j=r → α^i * β^j ≠ 1)
    (hd : Depth a k p s) (hp : p.Prime) (n : ℕ) :
    ∀ b ≤ s, ∀ xs : List ℕ, xs.length=r → (p:ℤ)^b ∣ mom a k n xs := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
    intro hb
    have hh := ih (by omega)
    let z := (p:ℤ)^b
    have hz : z ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℤ) ≠ 0)
    let g := fun l : List ℕ => mom a k n l / z
    have dg (l : List ℕ) (hl : l.length=r) : g l * z = mom a k n l :=
      Int.ediv_mul_cancel (hh l hl)
    have hr : SlotRec (a:K) (fun l => (g l:K)) r := by
      intro x y i h
      have hx (j : ℕ) : (x ++ j::y).length=r := by simp; omega
      have eq : g (x ++ (i+2)::y) = a * g (x ++ (i+1)::y) + g (x ++ i::y) := by
        apply mul_right_cancel₀ hz
        rw [add_mul,mul_assoc, dg _ (hx _), dg _ (hx _), dg _ (hx _),mom_rec]
      simp only [eq, Int.cast_add, Int.cast_mul]
    have ht (l : List ℕ) (hl : l.length=r) : (1:K) * (g (l.map Nat.succ):K) = (g l:K) := by
      rw [one_mul, ← sub_eq_zero, ← Int.cast_sub, CharP.intCast_eq_zero_iff K p]
      apply Int.dvd_of_mul_dvd_mul_left hz
      rw [mul_comm z, mul_comm z, sub_mul, dg _ (by simpa using hl),dg _ hl]
      apply dvd_trans _ (mom_shift hd n l)
      exact (show (p:ℤ) * z = (p:ℤ)^(b+1) from (pow_succ' _ _).symm) ▸ pow_dvd_pow _ hb
    intro l hl
    have hv := slot_vanish α β _ hsum hprod r _ 1 hr ht (by simpa using hn) l hl
    have hg := (CharP.intCast_eq_zero_iff K p _).mp hv
    rw [← dg l hl, pow_succ,mul_comm (g l)]
    exact mul_dvd_mul_left _ hg

lemma val_nonresonant [CharP K p] (α β : K) (hsum : α+β=(a:K)) (hprod : α*β = -1)
    (hn : ∀ i j : ℕ, i+j=r → α^i * β^j ≠ 1)
    (hp : p.Prime) (hp3 : 3 ≤ p) (ha : 0<a) (hk : 0<k) (ht : Return a p k)
    (hpa : ¬(p:ℤ) ∣ a) (hpr : ¬ p ∣ r) : val a r k p = val a 1 k p := by
  obtain ⟨s,hs,hd⟩ := depth_exists ha hp hk ht
  rw [(base_exact hd hp hpa).val_eq ha hk hp]
  apply Exact.val_eq _ ha hk hp
  constructor
  · intro n
    have hh := moments_dvd α β hsum hprod hn hd hp n s le_rfl (List.replicate r 0) (by simp)
    simpa [mom,prodU,W,List.map_replicate] using hh
  · simpa using sharp_bound hd hs hp hp3 (e:=0) (by simp) (by simpa using hpr) hpa

#print axioms val_nonresonant
end OddWindow

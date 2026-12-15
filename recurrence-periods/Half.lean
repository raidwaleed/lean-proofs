import Upper

open Finset
namespace OddWindow

lemma doubling (a : ℤ) (m : ℕ) :
    U a (2*m) = U a m * (2 * U a (m+1) - a * U a m) ∧
    U a (2*m+1) = (U a m)^2 + (U a (m+1))^2 := by
  have hf : Rec a (fun n => U a (n+m)) := by
    intro n
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using urec a (n+m)
  have hh (n : ℕ) := lin (fun n => U a (n+m)) hf n
  constructor
  · have h := hh m
    simp only [zero_add, show 1+m=m+1 by omega] at h
    rw [show 2*m=m+m by omega]
    linear_combination h
  · have h := hh (m+1)
    simp only [zero_add, show 1+m=m+1 by omega] at h
    rw [show m+1+1=m+2 by omega, urec a m] at h
    rw [show 2*m+1=m+1+m by omega]
    linear_combination h

lemma paired_power_dvd {p r s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hs : 0 < s) (hr : Odd r) (hpr : p ∣ r) {x y : ℤ}
    (hy : (p:ℤ)^s ∣ x+y) : (p:ℤ)^(s+1) ∣ x^r+y^r := by
  have ht := taylor hp hp3 hs (e:=0) (by simp : p^0 ∣ r) (x:=-x) hy
  have hr' : (p:ℤ) ∣ (r:ℤ) := by exact_mod_cast hpr
  have hl : (p:ℤ)^(s+1) ∣ (r:ℤ)*(-x)^(r-1)*(x+y) := by
    have hh := (mul_dvd_mul hr' hy).mul_left ((-x)^(r-1))
    rw [pow_succ]
    convert hh using 1 <;> first | rfl | ring
  simp only [Nat.add_zero] at ht
  rw [show -x+(x+y)=y by ring, hr.neg_pow] at ht
  convert dvd_add ht hl using 1 <;> first | rfl | ring

lemma half_antiperiod {a : ℤ} {p m s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hs : 0 < s) (hm : 0 < m) (hme : Even m)
    (he : ∀ n, Return a p n ↔ 2*m ∣ n) (hd : Depth a (2*m) p s) :
    ∀ n, (p:ℤ)^s ∣ U a (n+m) + U a n := by
  let b := U a m
  let c := U a (m+1)
  have hca : c^2-a*b*c-b^2=1 := by simpa [b,c,hme.neg_one_pow] using cass a m
  obtain ⟨hdb, hdc⟩ := doubling a m
  have ht0 : (p:ℤ)^s ∣ U a (2*m) := by simpa [delta,U] using hd.1 0
  have ht1 : (p:ℤ)^s ∣ U a (2*m+1)-1 := by
    simpa [delta,U,show 1+2*m=2*m+1 by omega] using hd.1 1
  have hid : c * U a (2*m) - b * (U a (2*m+1)-1) = 2*b := by
    rw [hdb,hdc]
    change c*(b*(2*c-a*b))-b*(b^2+c^2-1)=2*b
    linear_combination b*hca
  have h2b : (p:ℤ)^s ∣ 2*b := hid ▸ dvd_sub (ht0.mul_left c) (ht1.mul_left b)
  have hpnot2 : ¬(p:ℤ) ∣ 2 := by
    intro hh
    have hh' : p ∣ 2 := by exact_mod_cast hh
    have := Nat.le_of_dvd (by decide : 0<2) hh'
    omega
  have hb : (p:ℤ)^s ∣ b :=
    (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left s hpnot2 h2b
  have hcs : (p:ℤ)^s ∣ c^2-1 := by
    have hh := dvd_sub ht1 (hb.mul_right b)
    rw [hdc] at hh
    convert hh using 1 <;> first | rfl | dsimp [b,c]; ring
  have hbn : (p:ℤ) ∣ b := by
    have hh : (p:ℤ) ∣ (p:ℤ)^s := by
      simpa using pow_dvd_pow (p:ℤ) (show 1 ≤ s by omega)
    exact hh.trans hb
  have hcm : ¬(p:ℤ) ∣ c-1 := by
    intro hh
    have ht : Return a p m := ⟨hbn,hh⟩
    have ht' := (he m).mp ht
    have := Nat.le_of_dvd hm ht'
    omega
  have hcp : (p:ℤ)^s ∣ c+1 := by
    apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left s hcm
    convert hcs using 1 <;> first | rfl | ring
  refine rec_dvd (a:=a) (f:=fun n => U a (n+m)+U a n) ?_ ?_ ?_
  · intro n
    dsimp
    rw [show n+2+m=n+m+2 by omega,urec a (n+m),urec a n]
    rw [show n+1+m=n+m+1 by omega]
    ring
  · simpa [b,U] using hb
  · simpa [c,U,show 1+m=m+1 by omega] using hcp

lemma paired_windows_dvd {a : ℤ} {p r m s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hs : 0 < s) (hr : Odd r) (hpr : p ∣ r)
    (hanti : ∀ n, (p:ℤ)^s ∣ U a (n+m)+U a n) :
    AllD a r (2*m) ((p:ℤ)^(s+1)) := by
  intro n
  unfold W
  rw [show 2*m=m+m by omega, sum_range_add, ← sum_add_distrib]
  apply dvd_sum
  intro i hi
  apply paired_power_dvd hp hp3 hs hr hpr
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,add_comm] using hanti (n+i)

theorem half_gain {a : ℤ} {p r T : ℕ} (ha : 0<a) (hp : p.Prime) (hp3 : 3≤p)
    (hr : Odd r) (hpr : p ∣ r) (ht : 0<T) (h4 : 4 ∣ T)
    (hna : ¬(p:ℤ) ∣ a) (he : ∀ n, Return a p n ↔ T ∣ n) :
    val a r T p ≠ val a 1 T p := by
  obtain ⟨s,hs,hd⟩ := depth_exists ha hp ht ((he T).mpr (dvd_refl T))
  have hv := (base_exact hd hp hna).val_eq ha ht hp
  obtain ⟨d,hdt⟩ := h4
  have hT : T=2*(2*d) := by omega
  have hm : 0<2*d := by omega
  have hme : Even (2*d) := ⟨d,by omega⟩
  have he' : ∀ n, Return a p n ↔ 2*(2*d) ∣ n := by simpa [hT] using he
  have hd' : Depth a (2*(2*d)) p s := by simpa [hT] using hd
  have hanti := half_antiperiod hp hp3 hs hm hme he' hd'
  have hall := paired_windows_dvd hp hp3 hs hr hpr hanti
  have hall' : AllD a r T ((p:ℤ)^(s+1)) := by simpa [hT] using hall
  have hval := (val_iff ha ht hp r (s+1)).mpr hall'
  omega

end OddWindow

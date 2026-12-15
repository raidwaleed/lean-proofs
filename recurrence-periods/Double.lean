import Gcd
open Finset
namespace OddWindow
variable {a : ℤ} {k r b j h : ℕ}
def Close (a : ℤ) (k b : ℕ) := ∀ n, (2:ℤ)^b ∣ delta k (U a) n

lemma close_lin (hf : Close a k b) {f : ℕ → ℤ} (hr : Rec a f) {e : ℕ}
    (he : ∀ n, (2:ℤ)^e ∣ f n) (n : ℕ) :
    (2:ℤ)^(e+b) ∣ delta k f n := by
  have h0 := mul_dvd_mul (he 0) (dvd_sub (hf (n+1)) ((hf n).mul_left a))
  have h1 := mul_dvd_mul (he 1) (hf n)
  rw [pow_add]
  convert dvd_add h0 h1 using 1 <;> try rfl
  unfold delta
  rw [lin f hr (n+k),lin f hr n,show n+1+k=n+k+1 by omega]
  ring

lemma Close.double (hc : Close a k b) (hb : 1 ≤ b) : Close a (k*2) (b+1) := by
  intro n
  have hv := close_lin hc (drec (urec a) k) hc n
  have hl := (pow_dvd_pow _ (show b+1 ≤ b+b by omega)).trans hv
  have hh : (2:ℤ)^(b+1) ∣ 2 * delta k (U a) n := by
    rw [pow_succ']; exact mul_dvd_mul_left _ (hc n)
  convert dvd_add hl hh using 1 <;> try rfl
  simp only [delta,mul_two,← add_assoc]
  ring

lemma close_pow (hc : Close a k b) (r n : ℕ) :
    (2:ℤ)^(b+b) ∣ delta k (delta k (fun i => U a i^r)) n := by
  let x := U a n
  let y := U a (n+k)
  let z := U a (n+k+k)
  have hf := close_lin hc (drec (urec a) k) hc n
  have hx : (2:ℤ)^(b+b) ∣ (x-y)^2 := by
    rw [pow_add, pow_two]
    exact mul_dvd_mul (dvd_sub_comm.mp (hc n)) (dvd_sub_comm.mp (hc n))
  have hz : (2:ℤ)^(b+b) ∣ (z-y)^2 := by
    rw [pow_add,pow_two]
    exact mul_dvd_mul (hc (n+k)) (hc (n+k))
  have ux := hx.trans (sq_dvd_add_pow_sub_sub (x-y) y r)
  have uz := hz.trans (sq_dvd_add_pow_sub_sub (z-y) y r)
  rw [add_sub_cancel] at ux uz
  change (2:ℤ)^(b+b) ∣ z-y-(y-x) at hf
  change (2:ℤ)^(b+b) ∣ z^r-y^r-(y^r-x^r)
  convert dvd_add (dvd_add ux uz) ((hf.mul_left (y^(r-1))).mul_right (r:ℤ)) using 1 <;> try rfl
  ring

lemma close_window (hc : Close a k b) (r n : ℕ) :
    (2:ℤ)^(b+b) ∣ delta k (delta k (W a r k)) n := by
  simp only [delta,W,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [show n+k+k+i=n+i+k+k by omega,show n+k+i=n+i+k by omega]
  exact close_pow hc r (n+i)

lemma shift_linear (hc : Close a k (j+2)) (he : Exact a 1 k 2 (h+j)) (n : ℕ) :
    (2:ℤ)^(h+j+2) ∣ delta k (W a 1 k) n := by
  have hrec : Rec a (W a 1 k) := by
    intro t
    simp only [W,pow_one,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show t+2+i=t+i+2 by omega,show t+1+i=t+i+1 by omega,urec a (t+i)]
  have ht : ∀ n, (2:ℤ)^(h+j) ∣ W a 1 k n := by simpa [AllD] using he.1
  exact (pow_dvd_pow _ (show h+j+2 ≤ h+j+(j+2) by omega)).trans (close_lin hc hrec ht n)

lemma double_window (a : ℤ) (k r n : ℕ) :
    W a r (k*2) n = W a r k n + W a r k (n+k) := by
  simp [block a r k 2 n, sum_range_succ]

lemma double_exact (he : Exact a r k 2 h)
    (hs : ∀ n, (2:ℤ)^(h+2) ∣ delta k (W a r k) n) :
    Exact a r (k*2) 2 (h+1) := by
  have eq (n : ℕ) : W a r (k*2) n ≡ 2*W a r k n [ZMOD (2:ℤ)^(h+2)] := by
    symm
    rw [Int.modEq_iff_dvd, double_window, show ∀ x y : ℤ, x+y-2*x=y-x by intros; ring]
    exact hs n
  norm_num [Exact,AllD] at he ⊢
  refine ⟨fun n => ?_, ?_⟩
  · apply (Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_succ _)) (eq n)).dvd_iff.mpr
    rw [pow_succ']
    exact mul_dvd_mul_left _ (he.1 n)
  · obtain ⟨n,hn⟩ := he.2
    refine ⟨n,fun hz => hn ?_⟩
    have ht := (eq n).dvd_iff.mp hz
    rw [pow_succ'] at ht
    exact Int.dvd_of_mul_dvd_mul_left (by decide) ht

lemma exact_odd_mul {m : ℕ} (hm : ¬ 2 ∣ m) (he : Exact a r k 2 h)
    (hs : ∀ n, (2:ℤ)^(h+2) ∣ delta k (W a r k) n) :
    Exact a r (k*m) 2 h := by
  have hc (n : ℕ) : W a r (k*m) n ≡ (m:ℤ)*W a r k n [ZMOD (2:ℤ)^(h+1)] := by
    have ht (i : ℕ) : W a r k (n+k*i) ≡ W a r k n [ZMOD (2:ℤ)^(h+1)] := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.mul_succ, ← add_assoc]
        exact (Int.modEq_iff_dvd.mpr ((pow_dvd_pow _ (Nat.le_succ _)).trans (hs (n+k*i)))).symm.trans ih
    rw [block]
    simpa using me_sum m ht
  refine ⟨fun n => ?_,fun hw => he.2 (fun n => ?_)⟩
  · rw [block]
    exact dvd_sum fun i _ => he.1 _
  · have hd := hw n
    norm_num only [Nat.cast_ofNat] at hd ⊢
    exact (Nat.prime_iff_prime_int.mp Nat.prime_two).pow_dvd_of_dvd_mul_left _
      (show ¬((2:ℕ):ℤ) ∣ (m:ℤ) by exact_mod_cast hm) ((hc n).dvd_iff.mp hd)

lemma block_lift (hc : Close a k 2) (he : Exact a r k 2 h)
    (hf : r = 1 ∨ (h = 1 ∧ ∀ n, (2:ℤ)^3 ∣ delta k (W a r k) n))
    (m : ℕ) (hm : 0<m) :
    Exact a r (k*m) 2 (h + m.factorization 2) := by
  have hi (j : ℕ) :
      Close a (k*2^j) (j+2) ∧ Exact a r (k*2^j) 2 (h+j) ∧
      ∀ n, (2:ℤ)^(h+j+2) ∣ delta (k*2^j) (W a r (k*2^j)) n := by
    induction j with
    | zero =>
      simp only [pow_zero,mul_one,add_zero,zero_add]
      refine ⟨hc,he,?_⟩
      rcases hf with rfl|⟨rfl,hf⟩
      · exact shift_linear (j:=0) hc he
      · exact hf
    | succ j ih =>
      rw [pow_succ,← mul_assoc]
      have hcd := ih.1.double (by omega)
      have hed := double_exact ih.2.1 ih.2.2
      refine ⟨hcd, hed, ?_⟩
      rcases hf with rfl|⟨rfl,hf⟩
      · exact shift_linear (j:=j+1) hcd hed
      intro n
      let B := k*2^j
      let f := W a r B
      have v (i : ℕ) : (2:ℤ)^(1+(j+1)+2) ∣ delta B (delta B f) i :=
        (pow_dvd_pow _ (show 1+(j+1)+2 ≤ j+2+(j+2) by omega)).trans (close_window ih.1 r i)
      have v0 : (2:ℤ)^(1+(j+1)+2) ∣ 4 * delta B f n := by
        rw [show 1+(j+1)+2=1+(1+j+2) by omega,pow_add]
        exact mul_dvd_mul (by norm_num) (ih.2.2 n)
      simp only [delta,double_window]
      convert dvd_add (dvd_add v0 ((v n).mul_left 3)) (v (n+B)) using 1 <;> try rfl
      simp only [delta,f,B,mul_two,← add_assoc]
      ring
  obtain ⟨j,u,hu,hmu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  have hu' : u ≠ 0 := by intro h; simp [h] at hu
  rw [hmu,Nat.factorization_mul (by positivity) hu', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd hu, add_zero,← mul_assoc]
  exact exact_odd_mul hu (hi j).2.1 (hi j).2.2

#print axioms block_lift
end OddWindow

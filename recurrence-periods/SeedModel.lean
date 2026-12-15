import UseExact
import Mathlib.LinearAlgebra.Vandermonde
open Finset
namespace OddWindow

def CW (f : ℕ → ℤ) (r k n : ℕ) := ∑ i ∈ range k, f (n+i)^r

def HasG (f : ℕ → ℤ) (r : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 0<k → 0<g k ∧ ∀ d : ℕ, d∣g k ↔ ∀ n, (d:ℤ)∣CW f r k n

def Near (a : ℤ) (k m : ℕ) := ∀ n, (m:ℤ) ∣ U a (n+k)-U a n

def Den (f : ℕ → ℤ) (a : ℤ) (r D : ℕ) : Prop :=
  ∀ k d : ℕ, (∀ n,(d:ℤ)∣CW f r k n) →
  ∀ x y : ℤ, (d:ℤ) ∣ (D:ℤ) * F a r k 0 x y

def Shifted (f : ℕ → ℤ) (r : ℕ) (g : ℕ → ℕ) (p k : ℕ) : Prop :=
  ∀ n, (g k : ℤ)*(p:ℤ)^2 ∣ CW f r k (n+k)-CW f r k n

lemma near_mul {a:ℤ} {k m:ℕ} (h : Near a k m) (j : ℕ) : Near a (k*j) m := by
  intro n
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,←add_assoc]
    simpa using dvd_add (h (n+k*j)) ih

lemma form_eval {a:ℤ} {f:ℕ→ℤ} (hr : Rec a f) (r k n : ℕ) :
    CW f r k n = F a r k 0 (f n) (f (n+1)) := by
  have hf : Rec a (fun j => f (n+j)) := by
    intro j
    simpa [Nat.add_assoc] using hr (n+j)
  apply sum_congr rfl
  intro i _
  simp only [zero_add]
  congr 1
  simpa using lin _ hf i
end OddWindow

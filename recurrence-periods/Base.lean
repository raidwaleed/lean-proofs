import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

open Finset
namespace OddWindow

def U (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n+2 => a * U a (n+1) + U a n

def W (a : ℤ) (r k n : ℕ) : ℤ := ∑ i ∈ range k, U a (n+i) ^ r

def AllD (a : ℤ) (r k : ℕ) (d : ℤ) : Prop := ∀ n, d ∣ W a r k n

def Exact (a : ℤ) (r k p e : ℕ) : Prop :=
  AllD a r k ((p : ℤ)^e) ∧ ¬ AllD a r k ((p : ℤ)^(e+1))

def Bound (r L : ℕ) : Prop :=
  4 ∣ L ∧ (∀ d : ℕ, Odd d → d ≤ r → d ∣ L) ∧
  (∀ p : ℕ, p.Prime → p ∣ r → p-1 ∣ L ∧ 2*(p+1) ∣ L)

end OddWindow

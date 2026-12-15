import Period
namespace OddWindow

def V (a : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n+2 => a * V a (n+1) + V a n

theorem V_step (a : ℤ) (n : ℕ) :
    V a (n+2) = a * V a (n+1) + V a n := by rfl

end OddWindow

import SeedModel
import Mathlib.Data.Rat.Lemmas

namespace OddWindow

theorem seed_norm {a : ℤ} (ha : 0<a) {x y : ℤ} (hn : x≠0 ∨ y≠0) :
    y^2-a*y*x-x^2≠0 := by
  intro hz
  have hx : x≠0 := by
    intro hh
    rw [hh] at hz
    simp only [mul_zero,zero_pow (by decide : 2≠0),sub_zero] at hz
    have hy : y=0 := sq_eq_zero_iff.mp hz
    exact hn.elim (fun h => h hh) (fun h => h hy)
  have hxq : (x:ℚ)≠0 := by exact_mod_cast hx
  have hzq : (y:ℚ)^2-(a:ℚ)*y*x-x^2=0 := by exact_mod_cast hz
  have hrat : IsSquare ((a^2+4:ℤ):ℚ) := by
    refine ⟨(2*(y:ℚ)-(a:ℚ)*x)/x,?_⟩
    push_cast
    field_simp
    linear_combination -4*hzq
  obtain ⟨b,hb⟩ := Rat.isSquare_intCast_iff.mp hrat
  have hb2 : b^2=a^2+4 := by nlinarith [hb]
  by_cases ha1 : a=1
  · rw [ha1] at hb2
    have hl : 2 < |b| := by
      have hh : (2:ℤ)^2<b^2 := by nlinarith
      simpa using sq_lt_sq.mp hh
    have hu : |b| < 3 := abs_lt_of_sq_lt_sq (by nlinarith [hb2] : b^2<(3:ℤ)^2) (by decide)
    omega
  · have ha2 : 2≤a := by omega
    have hl : a < |b| := by
      have hh : a^2<b^2 := by nlinarith
      simpa [abs_of_pos ha] using sq_lt_sq.mp hh
    have hu : |b| < a+1 := abs_lt_of_sq_lt_sq (by nlinarith [hb2] : b^2<(a+1)^2) (by omega)
    omega

#print axioms seed_norm
end OddWindow

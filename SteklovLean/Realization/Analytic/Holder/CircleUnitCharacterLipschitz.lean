module

public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

/-! # Actual unit character and chord Lipschitz bounds on the real lift -/
noncomputable section
namespace Steklov.Realization.Analytic.Holder
open Set
local instance localInstance_99d96c10_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem hasDerivAt_unit_fourier (t : ℝ) :
    HasDerivAt (fun x : ℝ => (fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ))
      (Complex.I * fourier 1 (t : AddCircle (2 * Real.pi))) t := by
  have hcoef : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℂ) / ((2 * Real.pi : ℝ) : ℂ) = Complex.I := by
    push_cast
    field_simp
  simpa only [Int.cast_one, hcoef] using! hasDerivAt_fourier (2 * Real.pi) (1 : ℤ) t

theorem norm_unit_fourier_sub_le (a b : ℝ) :
    ‖(fourier 1 (b : AddCircle (2 * Real.pi)) : ℂ) - fourier 1 (a : AddCircle (2 * Real.pi))‖ ≤ |b-a| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => (fourier 1 (x : AddCircle (2 * Real.pi)) : ℂ))
    (f' := fun x : ℝ => Complex.I * fourier 1 (x : AddCircle (2 * Real.pi)))
    (C := (1 : ℝ)) (s := (univ : Set ℝ))
    (fun x _ => (hasDerivAt_unit_fourier x).hasDerivWithinAt)
    (fun x _ => by simp [fourier_apply, Circle.norm_coe])
    convex_univ (mem_univ a) (mem_univ b)
  simpa only [one_mul, Real.norm_eq_abs] using! h

theorem abs_unit_circle_chord_sub_le (a b : ℝ) :
    |‖(fourier 1 (b : AddCircle (2 * Real.pi)) : ℂ)-1‖ -
      ‖(fourier 1 (a : AddCircle (2 * Real.pi)) : ℂ)-1‖| ≤ |b-a| := by
  have h := abs_norm_sub_norm_le ((fourier 1 (b : AddCircle (2 * Real.pi)) : ℂ)-1)
    ((fourier 1 (a : AddCircle (2 * Real.pi)) : ℂ)-1)
  have he : ((fourier 1 (b : AddCircle (2 * Real.pi)) : ℂ)-1) -
      ((fourier 1 (a : AddCircle (2 * Real.pi)) : ℂ)-1) =
      (fourier 1 (b : AddCircle (2 * Real.pi)) : ℂ)-fourier 1 (a : AddCircle (2 * Real.pi)) := by ring
  rw [he] at h
  exact h.trans (norm_unit_fourier_sub_le a b)

end Steklov.Realization.Analytic.Holder

module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonModes
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection

@[expose] public section

/-! Exact reflection parity of all actual Fourier modes. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder
local instance localInstance_237f4fd5_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem fourier_nat_at_pi (n : ℕ) :
    fourier (n : ℤ) (Real.pi : AddCircle (2*Real.pi)) = (-1 : ℂ)^n := by
  have h1 : fourier 1 (Real.pi : AddCircle (2*Real.pi)) = (-1 : ℂ) := by
    apply Complex.ext
    · change circleCosine (2*Real.pi) 1 (Real.pi : AddCircle (2*Real.pi)) = _
      rw [circleFirstCosine_real]
      norm_num
    · change circleSine (2*Real.pi) 1 (Real.pi : AddCircle (2*Real.pi)) = _
      rw [circleFirstSine_real]
      norm_num
  induction n with
  | zero => simp only [Nat.cast_zero,fourier_zero,pow_zero]
  | succ n ih => rw [Nat.cast_succ,fourier_add,ih,h1,pow_succ]

theorem circleCosine_nat_at_pi (n : ℕ) :
    circleCosine (2*Real.pi) (n : ℤ) (Real.pi : AddCircle (2*Real.pi)) = (-1 : ℝ)^n := by
  unfold circleCosine
  rw [fourier_nat_at_pi]
  have h : (-1 : ℂ)^n = (((-1 : ℝ)^n : ℝ) : ℂ) := by norm_cast
  rw [h]
  rfl

theorem circleSine_nat_at_pi (n : ℕ) :
    circleSine (2*Real.pi) (n : ℤ) (Real.pi : AddCircle (2*Real.pi)) = 0 := by
  unfold circleSine
  rw [fourier_nat_at_pi]
  have h : (-1 : ℂ)^n = (((-1 : ℝ)^n : ℝ) : ℂ) := by norm_cast
  rw [h]
  rfl

theorem circleCosine_nat_reflection (n : ℕ) (θ : AddCircle (2*Real.pi)) :
    circleCosine (2*Real.pi) (n : ℤ) ((Real.pi : AddCircle (2*Real.pi))-θ) =
      (-1 : ℝ)^n*circleCosine (2*Real.pi) (n : ℤ) θ := by
  rw [circleCosine_sub,circleCosine_nat_at_pi,circleSine_nat_at_pi,zero_mul,add_zero]

theorem circleSine_nat_reflection (n : ℕ) (θ : AddCircle (2*Real.pi)) :
    circleSine (2*Real.pi) (n : ℤ) ((Real.pi : AddCircle (2*Real.pi))-θ) =
      -((-1 : ℝ)^n*circleSine (2*Real.pi) (n : ℤ) θ) := by
  rw [circleSine_sub,circleCosine_nat_at_pi,circleSine_nat_at_pi,zero_mul,zero_sub]


end Steklov.Realization.Analytic.Neck

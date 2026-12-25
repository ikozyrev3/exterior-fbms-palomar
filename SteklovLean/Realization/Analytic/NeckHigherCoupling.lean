module

public import SteklovLean.Realization.Analytic.NeckHigherDirichlet

@[expose] public section

/-! # Uniform exponential decay of the higher-mode end coupling
The estimate is valid for every real frequency k≥2 and half-length S≥1.
The numerical constants are independent of both parameters.
-/

noncomputable section
namespace Steklov.Realization.Analytic.Neck

theorem modeDecaying_le_growing_exp {k : ℝ} (hk : 2 ≤ k) (S : ℝ) :
    modeDecaying k S ≤ 3 * Real.exp (-2 * k * S) * modeGrowing k S := by
  have hZ : zeroField S ≤ 1 := (le_abs_self _).trans (abs_zeroField_le S)
  have hf : k + zeroField S ≤ 3 * (k - zeroField S) := by linarith
  have he : Real.exp (-2 * k * S) * Real.exp (k * S) = Real.exp (-(k * S)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [modeDecaying_eq, modeGrowing]
  calc
    Real.exp (-(k * S)) * (k + zeroField S) ≤
        Real.exp (-(k * S)) * (3 * (k - zeroField S)) :=
      mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
    _ = 3 * Real.exp (-2 * k * S) * (Real.exp (k * S) * (k - zeroField S)) := by
      rw [← he]
      ring

theorem exp_neg_twice_small {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    3 * Real.exp (-2 * k * S) ≤ 1 / 3 := by
  have hkS : 2 ≤ k * S := by nlinarith
  have he : 3 ≤ Real.exp (k * S) := by linarith [Real.add_one_le_exp (k * S)]
  have hexp : Real.exp (2 * k * S) = Real.exp (k * S) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hb : 9 ≤ Real.exp (2 * k * S) := by rw [hexp]; nlinarith
  have hi : Real.exp (2 * k * S) * Real.exp (-2 * k * S) = 1 := by
    have ha : 2 * k * S + -2 * k * S = 0 := by ring
    rw [← Real.exp_add, ha, Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-2 * k * S)).le
  nlinarith

theorem modeDecaying_le_growing_third {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    modeDecaying k S ≤ modeGrowing k S / 3 := by
  have h := mul_le_mul_of_nonneg_right (exp_neg_twice_small hk hS)
    (modeGrowing_pos hk S).le
  nlinarith [modeDecaying_le_growing_exp hk S]

theorem modeBoundaryDet_lower {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    modeGrowing k S ^ 2 / 2 ≤ modeBoundaryDet k S := by
  have hg := modeGrowing_pos hk S
  have hd : 0 < modeDecaying k S := by
    rw [modeDecaying_reflection]
    exact modeGrowing_pos hk _
  have hr := modeDecaying_le_growing_third hk hS
  have hs := mul_nonneg (show 0 ≤ modeGrowing k S / 3 - modeDecaying k S by linarith)
    (show 0 ≤ modeGrowing k S / 3 + modeDecaying k S by positivity)
  dsimp [modeBoundaryDet]
  nlinarith

theorem modeGrowing_sq_lower {k : ℝ} (hk : 2 ≤ k) (S : ℝ) :
    k ^ 2 * Real.exp (2 * k * S) ≤ 4 * modeGrowing k S ^ 2 := by
  have hZ : zeroField S ≤ 1 := (le_abs_self _).trans (abs_zeroField_le S)
  have hg : k / 2 * Real.exp (k * S) ≤ modeGrowing k S := by
    dsimp [modeGrowing]
    nlinarith [mul_nonneg (show 0 ≤ k / 2 - zeroField S by linarith) (Real.exp_pos (k * S)).le]
  have he : Real.exp (2 * k * S) = Real.exp (k * S) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq := mul_nonneg (show 0 ≤ modeGrowing k S - k / 2 * Real.exp (k * S) by linarith)
    (show 0 ≤ modeGrowing k S + k / 2 * Real.exp (k * S) by
      have := modeGrowing_pos hk S
      positivity)
  rw [he]
  nlinarith

/-- The off-diagonal size claimed in the higher-mode part of lem:neckDN,
with explicit constant 16. The matrix entry itself is negative. -/
theorem modeDNCoupling_le {k S : ℝ} (hk : 2 ≤ k) (hS : 1 ≤ S) :
    modeDNCoupling k S ≤ 16 * k * Real.exp (-2 * k * S) := by
  have hdet := modeBoundaryDet_pos hk (show 0 < S by linarith)
  have hlow : k ^ 2 * Real.exp (2 * k * S) ≤ 8 * modeBoundaryDet k S := by
    nlinarith [modeGrowing_sq_lower hk S, modeBoundaryDet_lower hk hS]
  have hi : Real.exp (2 * k * S) * Real.exp (-2 * k * S) = 1 := by
    have ha : 2 * k * S + -2 * k * S = 0 := by ring
    rw [← Real.exp_add, ha, Real.exp_zero]
  have hm := mul_le_mul_of_nonneg_right hlow (Real.exp_pos (-2 * k * S)).le
  have hcancel := congrArg (fun x : ℝ => k ^ 2 * x) hi
  have hb : k ^ 2 ≤ 8 * modeBoundaryDet k S * Real.exp (-2 * k * S) := by nlinarith
  have hm' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * k by linarith)
  dsimp [modeDNCoupling]
  apply (div_le_iff₀ hdet).2
  nlinarith

/-- The exact diagonal decomposition separates the local potential term from
interaction with the opposite end. -/
theorem modeDNDiagonal_decomposition {k S : ℝ} (hk : 2 ≤ k) (hS : 0 < S) :
    modeDNDiagonal k S = k - neckPotential S / (k - zeroField S) +
      modeDNCoupling k S * (modeDecaying k S / modeGrowing k S) := by
  have hg := (modeGrowing_pos hk S).ne'
  have hd := (modeBoundaryDet_pos hk hS).ne'
  have hZ : zeroField S ≤ 1 := (le_abs_self _).trans (abs_zeroField_le S)
  have hz : k - zeroField S ≠ 0 := by linarith
  have hlog : modeGrowingDerivative k S / modeGrowing k S =
      k - neckPotential S / (k - zeroField S) := by
    dsimp [modeGrowingDerivative, modeGrowing]
    have he := (Real.exp_pos (k * S)).ne'
    field_simp
  rw [← hlog]
  have hw := mode_wronskian k S
  dsimp [modeDNDiagonal, modeDNCoupling]
  field_simp
  dsimp [modeBoundaryDet]
  nlinarith [congrArg (fun x : ℝ => x * modeDecaying k S) hw]

end Steklov.Realization.Analytic.Neck

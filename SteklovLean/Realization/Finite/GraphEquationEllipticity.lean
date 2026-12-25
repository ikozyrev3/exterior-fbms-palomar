module

public import SteklovLean.Realization.Finite.GraphHeightSecondGeometry

@[expose] public section

/-! Coercivity of the actual minimal-height equation. The upper constant
retains the actual derivative; no global gradient bound is assumed. -/
noncomputable section
namespace SteklovLean.Realization.Finite

/-- Principal coefficient matrix of the original minimal graph equation. -/
def heightGraphPrincipalMatrix (D : ℂ →L[ℝ] ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1+(D Complex.I)^2,-D 1*D Complex.I],
    ![-D 1*D Complex.I,1+(D 1)^2]]

theorem heightGraphPrincipalMatrix_eq_det_mul_inverse (D : ℂ →L[ℝ] ℝ)
    (i j : Fin 2) :
    heightGraphPrincipalMatrix D i j =
      (heightGraphMetricMatrix D).det * (heightGraphMetricMatrix D)⁻¹ i j := by
  rw [heightGraphMetricMatrix_det, heightGraphMetricMatrix_inv]
  have hn : 1+(D 1)^2+(D Complex.I)^2 ≠ 0 := by positivity
  change _ = (1+(D 1)^2+(D Complex.I)^2) *
    ((1+(D 1)^2+(D Complex.I)^2)⁻¹ * _)
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rfl

def heightGraphPrincipalQuadratic (D : ℂ →L[ℝ] ℝ) (v : ℂ) : ℝ :=
  (1+(D Complex.I)^2)*v.re^2 - 2*(D 1)*(D Complex.I)*v.re*v.im +
    (1+(D 1)^2)*v.im^2

theorem heightGraphPrincipalQuadratic_eq (D : ℂ →L[ℝ] ℝ) (v : ℂ) :
    heightGraphPrincipalQuadratic D v =
      v.re^2+v.im^2+((D Complex.I)*v.re-(D 1)*v.im)^2 := by
  unfold heightGraphPrincipalQuadratic
  ring

theorem heightGraphPrincipalQuadratic_lower (D : ℂ →L[ℝ] ℝ) (v : ℂ) :
    v.re^2+v.im^2 ≤ heightGraphPrincipalQuadratic D v := by
  rw [heightGraphPrincipalQuadratic_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem heightGraphPrincipalQuadratic_upper (D : ℂ →L[ℝ] ℝ) (v : ℂ) :
    heightGraphPrincipalQuadratic D v ≤
      (1+(D 1)^2+(D Complex.I)^2)*(v.re^2+v.im^2) := by
  rw [heightGraphPrincipalQuadratic_eq]
  nlinarith [sq_nonneg ((D 1)*v.re+(D Complex.I)*v.im)]


end SteklovLean.Realization.Finite



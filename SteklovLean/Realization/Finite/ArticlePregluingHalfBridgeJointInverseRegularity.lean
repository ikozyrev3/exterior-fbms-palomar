module

public import SteklovLean.Realization.Finite.ArticlePregluingHalfBridgeGraphImage

@[expose] public section

/-! The corrected-radius/angle and polar factors have nondegenerate actual
differentials on the waist-exterior half-bridge tail. These are the local
inverse-function hypotheses for the full two-variable horizontal chart. -/

noncomputable section
open Filter Set Topology

namespace SteklovLean.Realization.Finite

/-- The differential matrix of the exact polar map used by the half-bridge. -/
def articleHalfBridgePolarDerivative (q : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![Real.cos q.2, -(q.1) * Real.sin q.2;
       Real.sin q.2, q.1 * Real.cos q.2]).toContinuousLinearMap

/-- The displayed polar matrix differentiates the actual radial-angle polar
map, with the angle and radius both retained as variables. -/
theorem articleHalfBridgePolarMap_hasFDerivAt (q : ℝ × ℝ) :
    HasFDerivAt articleHalfBridgePolarMap
      (articleHalfBridgePolarDerivative q) q := by
  have hformula : articleHalfBridgePolarMap = fun q : ℝ × ℝ =>
      (q.1 * Real.cos q.2, q.1 * Real.sin q.2) := by
    rfl
  rw [hformula]
  unfold articleHalfBridgePolarDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! HasFDerivAt.prodMk (𝕜 := ℝ)
      (hasFDerivAt_fst.mul
        ((Real.hasDerivAt_cos q.2).comp_hasFDerivAt q hasFDerivAt_snd))
      (hasFDerivAt_fst.mul
        ((Real.hasDerivAt_sin q.2).comp_hasFDerivAt q hasFDerivAt_snd)) using 2 <;>
    simp [smul_smul, add_comm, neg_mul, smul_neg, neg_smul]; module

/-- The determinant of the actual polar differential is its radius. -/
theorem articleHalfBridgePolarDerivative_det (q : ℝ × ℝ) :
    (articleHalfBridgePolarDerivative q).det = q.1 := by
  unfold articleHalfBridgePolarDerivative
  simp only [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]
  calc
    _ = q.1 * (Real.cos q.2 ^ 2 + Real.sin q.2 ^ 2) := by ring
    _ = q.1 := by rw [Real.cos_sq_add_sin_sq]; ring

/-- Positivity of the corrected polar radius makes the actual polar
differential injective. -/
theorem articleHalfBridgePolarDerivative_injective {q : ℝ × ℝ}
    (hq : 0 < q.1) :
    Function.Injective (articleHalfBridgePolarDerivative q) := by
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearMap.equivOfIsUnitDet
      (f := (articleHalfBridgePolarDerivative q).toLinearMap)
      (by
        simpa only [LinearMap.det_toContinuousLinearMap,
          articleHalfBridgePolarDerivative_det] using
          (isUnit_iff_ne_zero.mpr (ne_of_gt hq)))).toContinuousLinearEquiv
  have he : (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) =
      articleHalfBridgePolarDerivative q := by
    apply ContinuousLinearMap.ext
    intro v
    simp [e, LinearMap.equivOfIsUnitDet_apply]
  rw [← he]
  exact e.injective


end SteklovLean.Realization.Finite



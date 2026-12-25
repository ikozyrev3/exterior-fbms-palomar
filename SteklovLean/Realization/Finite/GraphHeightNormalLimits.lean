module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import SteklovLean.Realization.Finite.PlaneGraphCoordinates
public import SteklovLean.Realization.Finite.SourceRegularGraphEnds

@[expose] public section

/-! Actual tangent and normal vectors of the original R3 graph, with
conditional limit identification. No derivative-limit existence is assumed
as a geometric conclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

def heightGraphDifferential (D : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ExteriorAmbient :=
  Complex.reCLM.smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
  Complex.imCLM.smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
  D.smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

theorem heightGraphDifferential_apply (D : ℂ →L[ℝ] ℝ) (v : ℂ) :
    heightGraphDifferential D v = WithLp.toLp 2 ![v.re, v.im, D v] := by
  ext i
  fin_cases i <;> simp [heightGraphDifferential, PiLp.single_apply]

/-- The displayed tangent map is the actual derivative of the original graph. -/
theorem horizontalEndGraphPoint_hasFDerivAt {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (horizontalEndGraphPoint f) (heightGraphDifferential (fderiv ℝ f z)) z := by
  have h := ((Complex.reCLM.hasFDerivAt.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (Complex.imCLM.hasFDerivAt.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (hf.hasFDerivAt.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  convert! h using 1
  funext w
  ext i
  fin_cases i <;> simp [horizontalEndGraphPoint, PiLp.single_apply]

def heightGraphNormal (D : ℂ →L[ℝ] ℝ) : ExteriorAmbient :=
  WithLp.toLp 2 ![-D 1, -D Complex.I, 1]

theorem heightGraphNormal_ne_zero (D : ℂ →L[ℝ] ℝ) : heightGraphNormal D ≠ 0 := by
  intro h
  have hh := congrArg (fun v : ExteriorAmbient ↦ v 2) h
  change (1 : ℝ) = 0 at hh
  norm_num at hh

/-- Orthogonality to EVERY vector of the actual graph derivative. -/
theorem heightGraphNormal_orthogonal (D : ℂ →L[ℝ] ℝ) (v : ℂ) :
    inner ℝ (heightGraphNormal D) (heightGraphDifferential D v) = 0 := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have hD : D v = v.re * D 1 + v.im * D Complex.I := by
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [heightGraphDifferential_apply]
  simp [heightGraphNormal, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, hD]
  <;> ring

def heightGraphUnitNormal (D : ℂ →L[ℝ] ℝ) : ExteriorAmbient :=
  ‖heightGraphNormal D‖⁻¹ • heightGraphNormal D

theorem heightGraphUnitNormal_unit (D : ℂ →L[ℝ] ℝ) : ‖heightGraphUnitNormal D‖ = 1 := by
  simp [heightGraphUnitNormal, norm_smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D))]

theorem continuous_heightGraphNormal : Continuous heightGraphNormal := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_eval_const (1 : ℂ)).neg
  · exact (continuous_eval_const Complex.I).neg
  · exact continuous_const

theorem continuous_heightGraphUnitNormal : Continuous heightGraphUnitNormal := by
  exact (continuous_heightGraphNormal.norm.inv₀ (fun D ↦
    norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero D))).smul continuous_heightGraphNormal

theorem heightGraphUnitNormal_zero : heightGraphUnitNormal 0 = graphVerticalAxis := by
  have he : heightGraphNormal 0 = graphVerticalAxis := by
    ext i
    fin_cases i <;> simp [heightGraphNormal, graphVerticalAxis, PiLp.single_apply]
  rw [heightGraphUnitNormal, he]
  simp [graphVerticalAxis, PiLp.norm_single]


/-- The unit vector is normal to the actual, rather than a model, derivative. -/
theorem heightGraphUnitNormal_orthogonal_actual_derivative {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    inner ℝ (heightGraphUnitNormal (fderiv ℝ f z))
      (fderiv ℝ (horizontalEndGraphPoint f) z v) = 0 := by
  rw [(horizontalEndGraphPoint_hasFDerivAt hf).fderiv]
  simp [heightGraphUnitNormal, inner_smul_left, heightGraphNormal_orthogonal]


/-- The canonical unit normal in the ORIGINAL independent physical frame. -/
def RegularGraphEndPresentation.physicalGraphUnitNormal
    {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}
    (G : RegularGraphEndPresentation X) (z : ℂ) : ExteriorAmbient :=
  G.frame.symm.linearIsometryEquiv (heightGraphUnitNormal (fderiv ℝ G.height z))

theorem RegularGraphEndPresentation.physicalGraphUnitNormal_unit
    {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}
    (G : RegularGraphEndPresentation X) (z : ℂ) :
    ‖G.physicalGraphUnitNormal z‖ = 1 := by
  rw [RegularGraphEndPresentation.physicalGraphUnitNormal,
    G.frame.symm.linearIsometryEquiv.norm_map]
  exact heightGraphUnitNormal_unit _


/-- Actual derivative of the original affine-rigid graph parametrization.
Translations disappear by differentiation, not by aligning the frame. -/
theorem rigidHeightGraph_hasFDerivAt
    (e : ExteriorAmbient ≃ᵃⁱ[ℝ] ExteriorAmbient) {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (fun w ↦ e.symm (horizontalEndGraphPoint f w))
      (e.symm.linearIsometryEquiv.toContinuousLinearMap.comp
        (heightGraphDifferential (fderiv ℝ f z))) z := by
  simpa using! (e.symm.toAffineIsometry.toContinuousAffineMap.hasFDerivAt.comp z
    (horizontalEndGraphPoint_hasFDerivAt hf))


end SteklovLean.Realization.Finite



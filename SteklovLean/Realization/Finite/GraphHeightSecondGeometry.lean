module

public import SteklovLean.Realization.Finite.SourceGraphChartSmoothness

@[expose] public section

/-! Actual first and second graph geometry, preparing the original minimal
height equation. No vanishing curvature or PDE is a defining input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff BigOperators
namespace SteklovLean.Realization.Finite

def complexCartesianVector (i : Fin 2) : ℂ := if i = 0 then 1 else Complex.I

/-- The metric is the true ambient inner product of the actual derivative. -/
theorem heightGraphDifferential_inner (D : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    inner ℝ (heightGraphDifferential D v) (heightGraphDifferential D w) =
      inner ℝ v w + D v * D w := by
  have hc : inner ℝ v w = v.re*w.re+v.im*w.im := by
    change (w * star v).re = _
    simp [Complex.mul_re]
    <;> ring
  rw [heightGraphDifferential_apply, heightGraphDifferential_apply, hc]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  <;> ring

def heightGraphMetricMatrix (D : ℂ →L[ℝ] ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ inner ℝ (heightGraphDifferential D (complexCartesianVector i))
    (heightGraphDifferential D (complexCartesianVector j))

theorem heightGraphMetricMatrix_eq (D : ℂ →L[ℝ] ℝ) :
    heightGraphMetricMatrix D = ![![1+(D 1)^2,D 1*D Complex.I],
      ![D 1*D Complex.I,1+(D Complex.I)^2]] := by
  ext i j
  simp only [heightGraphMetricMatrix, heightGraphDifferential_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [complexCartesianVector, pow_two] <;> ring

theorem heightGraphMetricMatrix_det (D : ℂ →L[ℝ] ℝ) :
    (heightGraphMetricMatrix D).det = 1+(D 1)^2+(D Complex.I)^2 := by
  rw [heightGraphMetricMatrix_eq, Matrix.det_fin_two]
  simp
  <;> ring


/-- Exact inverse of the actual Gram matrix, not a proposed metric. -/
theorem heightGraphMetricMatrix_inv (D : ℂ →L[ℝ] ℝ) :
    (heightGraphMetricMatrix D)⁻¹ =
      (fun i j ↦ (1+(D 1)^2+(D Complex.I)^2)⁻¹ *
        (![![1+(D Complex.I)^2,-D 1*D Complex.I],![-D 1*D Complex.I,1+(D 1)^2]] :
          Matrix (Fin 2) (Fin 2) ℝ) i j) := by
  apply Matrix.inv_eq_right_inv
  have hn : 1+(D 1)^2+(D Complex.I)^2 ≠ 0 := by positivity
  rw [heightGraphMetricMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp [hn] <;> ring

theorem heightGraphNormal_norm_sq (D : ℂ →L[ℝ] ℝ) :
    ‖heightGraphNormal D‖^2 = 1+(D 1)^2+(D Complex.I)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [heightGraphNormal, Fin.sum_univ_succ]
  <;> ring

/-- The ACTUAL second derivative is purely vertical, with the original
height Hessian as coefficient. Equality of first derivatives is used on
a genuine original open neighborhood before differentiating again. -/
theorem horizontalEndGraphPoint_secondDerivative {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (v w : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (horizontalEndGraphPoint f) y v) z w =
      (fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w) • EuclideanSpace.single (2 : Fin 3) 1 := by
  have hgerm : (fun y ↦ fderiv ℝ (horizontalEndGraphPoint f) y v) =ᶠ[𝓝 z]
      (fun y ↦ v.re • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        v.im • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (fderiv ℝ f y v) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    filter_upwards [hs.mem_nhds hz] with y hy
    rw [(horizontalEndGraphPoint_hasFDerivAt
      ((hf.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp))).fderiv]
    rfl
  have hD : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y v) z :=
    (((hf.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  rw [hgerm.fderiv_eq]
  have hh := hD.hasFDerivAt.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  simpa using! congrArg (fun A : ℂ →L[ℝ] ExteriorAmbient ↦ A w) hh.fderiv

/-- The normalized actual second form is the height Hessian divided by the
true normal length. No intrinsic/source transport or minimality is assumed. -/
theorem horizontalEndGraphPoint_normal_secondDerivative {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (v w : ℂ) :
    inner ℝ (heightGraphUnitNormal (fderiv ℝ f z))
      (fderiv ℝ (fun y ↦ fderiv ℝ (horizontalEndGraphPoint f) y v) z w) =
      (fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w) / ‖heightGraphNormal (fderiv ℝ f z)‖ := by
  rw [horizontalEndGraphPoint_secondDerivative hs hf hz]
  simp [heightGraphUnitNormal, inner_smul_left, inner_smul_right,
    EuclideanSpace.inner_single_right, heightGraphNormal, div_eq_mul_inv, mul_comm]


theorem heightHessian_slice_eq {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (v w : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  simp [fderiv_clm_apply hD (differentiableAt_const v)]

/-- The actual unit-normal second derivative, on the original Cartesian
basis, is the parametric scalar second fundamental form. -/
def heightGraphSecondFormMatrix (f : ℂ → ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ inner ℝ (heightGraphUnitNormal (fderiv ℝ f z))
    (fderiv ℝ (fun y ↦ fderiv ℝ (horizontalEndGraphPoint f) y (complexCartesianVector j))
      z (complexCartesianVector i))

theorem heightGraphSecondFormMatrix_eq {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) (i j : Fin 2) :
    heightGraphSecondFormMatrix f z i j =
      fderiv ℝ (fderiv ℝ f) z (complexCartesianVector i) (complexCartesianVector j) /
        ‖heightGraphNormal (fderiv ℝ f z)‖ := by
  unfold heightGraphSecondFormMatrix
  rw [horizontalEndGraphPoint_normal_secondDerivative hs hf hz, heightHessian_slice_eq hs hf hz]

/-- Sum-trace of the ACTUAL inverse metric and ACTUAL parametric second
form. Equality with the original intrinsic scalar H is a separate transport
obligation; this definition does not assume minimality or a PDE. -/
def heightGraphMeanCurvatureTrace (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (heightGraphMetricMatrix (fderiv ℝ f z))⁻¹ i j * heightGraphSecondFormMatrix f z i j

def heightGraphMinimalNumerator (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  (1+(fderiv ℝ f z Complex.I)^2) * fderiv ℝ (fderiv ℝ f) z 1 1 -
    2*(fderiv ℝ f z 1)*(fderiv ℝ f z Complex.I) * fderiv ℝ (fderiv ℝ f) z 1 Complex.I +
    (1+(fderiv ℝ f z 1)^2) * fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I

/-- The true parametric sum-trace has the classical minimal-graph numerator.
Hessian symmetry is DERIVED from actual original smoothness. -/
theorem heightGraphMeanCurvatureTrace_formula {f : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {z : ℂ} (hz : z ∈ s) :
    heightGraphMeanCurvatureTrace f z = heightGraphMinimalNumerator f z /
      ‖heightGraphNormal (fderiv ℝ f z)‖^3 := by
  have hsym := ((hf.contDiffAt (hs.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq Complex.I 1
  have hn : ‖heightGraphNormal (fderiv ℝ f z)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero _)
  unfold heightGraphMeanCurvatureTrace
  simp only [Fin.sum_univ_two, heightGraphSecondFormMatrix_eq hs hf hz,
    heightGraphMetricMatrix_inv]
  simp only [complexCartesianVector, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
  simp only [show (1 : Fin 2) ≠ 0 by decide, if_false]
  rw [hsym]
  unfold heightGraphMinimalNumerator
  rw [← heightGraphNormal_norm_sq]
  field_simp [hn]
  <;> ring


/-- The actual induced metric is unchanged in ANY original rigid frame. -/
theorem rigidHeightGraph_metric (e : ExteriorAmbient ≃ᵃⁱ[ℝ] ExteriorAmbient)
    {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v w : ℂ) :
    inner ℝ (fderiv ℝ (fun y ↦ e.symm (horizontalEndGraphPoint f y)) z v)
      (fderiv ℝ (fun y ↦ e.symm (horizontalEndGraphPoint f y)) z w) =
      inner ℝ v w + fderiv ℝ f z v * fderiv ℝ f z w := by
  rw [(rigidHeightGraph_hasFDerivAt e hf).fderiv]
  change inner ℝ (e.symm.linearIsometryEquiv (heightGraphDifferential (fderiv ℝ f z) v))
    (e.symm.linearIsometryEquiv (heightGraphDifferential (fderiv ℝ f z) w)) = _
  rw [e.symm.linearIsometryEquiv.inner_map_map]
  exact heightGraphDifferential_inner _ v w

/-- The second derivative in the ORIGINAL physical affine frame retains
its actual linear isometry; translations disappear by differentiation. -/
theorem rigidHeightGraph_secondDerivative (e : ExteriorAmbient ≃ᵃⁱ[ℝ] ExteriorAmbient)
    {f : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {z : ℂ} (hz : z ∈ s) (v w : ℂ) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun q ↦ e.symm (horizontalEndGraphPoint f q)) y v) z w =
      e.symm.linearIsometryEquiv ((fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w) •
        EuclideanSpace.single (2 : Fin 3) 1) := by
  have hgerm : (fun y ↦ fderiv ℝ (fun q ↦ e.symm (horizontalEndGraphPoint f q)) y v) =ᶠ[𝓝 z]
      (fun y ↦ e.symm.linearIsometryEquiv (fderiv ℝ (horizontalEndGraphPoint f) y v)) := by
    filter_upwards [hs.mem_nhds hz] with y hy
    have hd := (hf.contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
    rw [(rigidHeightGraph_hasFDerivAt e hd).fderiv,
      (horizontalEndGraphPoint_hasFDerivAt hd).fderiv]
    rfl
  have hD : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (horizontalEndGraphPoint f) y v) z :=
    ((((horizontalEndGraphPoint_contDiffOn hf).contDiffAt (hs.mem_nhds hz)).fderiv_right
      (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  rw [hgerm.fderiv_eq]
  have hh := e.symm.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.comp z hD.hasFDerivAt
  have he := congrArg (fun A : ℂ →L[ℝ] ExteriorAmbient ↦ A w) hh.fderiv
  have he' : fderiv ℝ (fun y ↦ e.symm.linearIsometryEquiv
      (fderiv ℝ (horizontalEndGraphPoint f) y v)) z w = e.symm.linearIsometryEquiv
      (fderiv ℝ (fun y ↦ fderiv ℝ (horizontalEndGraphPoint f) y v) z w) := by
    simpa [Function.comp_def] using! he
  rw [he', horizontalEndGraphPoint_secondDerivative hs hf hz]

/-- ACTUAL physical scalar second form in any original frame. -/
theorem rigidHeightGraph_normal_secondDerivative (e : ExteriorAmbient ≃ᵃⁱ[ℝ] ExteriorAmbient)
    {f : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {z : ℂ} (hz : z ∈ s) (v w : ℂ) :
    inner ℝ (e.symm.linearIsometryEquiv (heightGraphUnitNormal (fderiv ℝ f z)))
      (fderiv ℝ (fun y ↦ fderiv ℝ (fun q ↦ e.symm (horizontalEndGraphPoint f q)) y v) z w) =
      (fderiv ℝ (fun y ↦ fderiv ℝ f y v) z w) / ‖heightGraphNormal (fderiv ℝ f z)‖ := by
  rw [rigidHeightGraph_secondDerivative e hs hf hz, e.symm.linearIsometryEquiv.inner_map_map]
  rw [← horizontalEndGraphPoint_secondDerivative hs hf hz]
  exact horizontalEndGraphPoint_normal_secondDerivative hs hf hz v w

end SteklovLean.Realization.Finite



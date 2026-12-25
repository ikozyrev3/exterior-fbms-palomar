module

public import SteklovLean.Realization.Finite.GraphDerivativeEquation
public import SteklovLean.Realization.Finite.GraphEquationEnergy

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The genuine differentiated-flux bilinear form on horizontal vectors. -/
def heightGraphLinearizedBilinear (f : ℂ → ℝ) (z v w : ℂ) : ℝ :=
  (v.re*w.re+v.im*w.im+
    ((fderiv ℝ f z Complex.I)*v.re-(fderiv ℝ f z 1)*v.im)*
    ((fderiv ℝ f z Complex.I)*w.re-(fderiv ℝ f z 1)*w.im)) /
      heightGraphAreaDensity f z ^ 3

theorem heightGraphLinearizedBilinear_eq_matrix (f : ℂ → ℝ) (z v w : ℂ) :
    heightGraphLinearizedBilinear f z v w =
      ∑ i : Fin 2, ∑ j : Fin 2, heightGraphLinearizedMatrix f z i j *
        (if i = 0 then v.re else v.im) * (if j = 0 then w.re else w.im) := by
  simp [heightGraphLinearizedBilinear, heightGraphLinearizedMatrix,
    heightGraphPrincipalMatrix, Fin.sum_univ_two]
  <;> ring

theorem heightGraphLinearizedBilinear_symm (f : ℂ → ℝ) (z v w : ℂ) :
    heightGraphLinearizedBilinear f z v w = heightGraphLinearizedBilinear f z w v := by
  unfold heightGraphLinearizedBilinear
  ring

theorem heightGraphLinearizedBilinear_diag (f : ℂ → ℝ) (z v : ℂ) :
    heightGraphLinearizedBilinear f z v v = heightGraphLinearizedQuadratic f z v := by
  rw [heightGraphLinearizedQuadratic, heightGraphPrincipalQuadratic_eq]
  unfold heightGraphLinearizedBilinear
  ring

theorem heightGraphLinearizedBilinear_nonneg (f : ℂ → ℝ) (z v : ℂ) :
    0 ≤ heightGraphLinearizedBilinear f z v v := by
  unfold heightGraphLinearizedBilinear
  apply div_nonneg _ (le_of_lt (pow_pos (heightGraphAreaDensity_pos f z) 3))
  nlinarith [sq_nonneg v.re, sq_nonneg v.im,
    sq_nonneg ((fderiv ℝ f z Complex.I)*v.re-(fderiv ℝ f z 1)*v.im)]

/-- Exact Young bound for the same positive matrix, with no ellipticity
ratio or gradient bound inserted. -/
theorem heightGraphLinearizedBilinear_young (f : ℂ → ℝ) (z v w : ℂ) (t u : ℝ) :
    -2*t*u*heightGraphLinearizedBilinear f z v w ≤
      t^2*heightGraphLinearizedBilinear f z v v/2 +
        2*u^2*heightGraphLinearizedBilinear f z w w := by
  have h : -2*t*u*(v.re*w.re+v.im*w.im+
      ((fderiv ℝ f z Complex.I)*v.re-(fderiv ℝ f z 1)*v.im)*
      ((fderiv ℝ f z Complex.I)*w.re-(fderiv ℝ f z 1)*w.im)) ≤
      t^2*(v.re*v.re+v.im*v.im+
        ((fderiv ℝ f z Complex.I)*v.re-(fderiv ℝ f z 1)*v.im)^2)/2 +
      2*u^2*(w.re*w.re+w.im*w.im+
        ((fderiv ℝ f z Complex.I)*w.re-(fderiv ℝ f z 1)*w.im)^2) := by
    nlinarith [sq_nonneg (t*v.re+2*u*w.re), sq_nonneg (t*v.im+2*u*w.im),
      sq_nonneg (t*((fderiv ℝ f z Complex.I)*v.re-(fderiv ℝ f z 1)*v.im)+
        2*u*((fderiv ℝ f z Complex.I)*w.re-(fderiv ℝ f z 1)*w.im))]
  have hh := div_le_div_of_nonneg_right h
    (le_of_lt (pow_pos (heightGraphAreaDensity_pos f z) 3))
  convert! hh using 1 <;> simp only [heightGraphLinearizedBilinear] <;> ring

theorem heightGraphAreaDensity_ge_one (f : ℂ → ℝ) (z : ℂ) :
    1 ≤ heightGraphAreaDensity f z := by
  have hh := heightGraphAreaDensity_sq f z
  have hp := heightGraphAreaDensity_pos f z
  nlinarith [sq_nonneg (fderiv ℝ f z 1), sq_nonneg (fderiv ℝ f z Complex.I)]


/-- Actual horizontal coordinate gradient, with no boundedness premise. -/
def graphHorizontalGradient (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨fderiv ℝ u z 1, fderiv ℝ u z Complex.I⟩

theorem heightGraphLinearizedBilinear_gradient_continuousOn
    {f u w : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hu : ContDiffOn ℝ ∞ u s) (hw : ContDiffOn ℝ ∞ w s) :
    ContinuousOn (fun z ↦ heightGraphLinearizedBilinear f z
      (graphHorizontalGradient u z) (graphHorizontalGradient w z)) s := by
  have hF (a : ℂ) := ((hf.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := a))).continuousOn
  have hU (a : ℂ) := ((hu.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := a))).continuousOn
  have hW (a : ℂ) := ((hw.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := a))).continuousOn
  exact (((hU 1 |>.mul (hW 1)).add (hU Complex.I |>.mul (hW Complex.I))).add
    (((hF Complex.I |>.mul (hU 1)).sub (hF 1 |>.mul (hU Complex.I))).mul
      ((hF Complex.I |>.mul (hW 1)).sub (hF 1 |>.mul (hW Complex.I))))).div
        ((heightGraphAreaDensity_continuousOn hs hf).pow 3)
        (fun z _ ↦ pow_ne_zero 3 (ne_of_gt (heightGraphAreaDensity_pos f z)))

def graphDerivativeCutoffEnergy (f u η : ℂ → ℝ) (z : ℂ) : ℝ :=
  η z^2*heightGraphLinearizedBilinear f z (graphHorizontalGradient u z) (graphHorizontalGradient u z)

def graphDerivativeCutoffCross (f u η : ℂ → ℝ) (c : ℝ) (z : ℂ) : ℝ :=
  2*η z*(u z-c)*heightGraphLinearizedBilinear f z
    (graphHorizontalGradient u z) (graphHorizontalGradient η z)

def graphDerivativeCutoffError (f u η : ℂ → ℝ) (c : ℝ) (z : ℂ) : ℝ :=
  (u z-c)^2*heightGraphLinearizedBilinear f z
    (graphHorizontalGradient η z) (graphHorizontalGradient η z)

theorem locallyContinuous_integrable_of_support_subset {a : ℂ → ℝ} {s K : Set ℂ}
    (ha : ContinuousOn a s) (hK : IsCompact K) (hKs : K ⊆ s)
    (hsupp : Function.support a ⊆ K) : Integrable a := by
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
    ((ha.mono hKs).integrableOn_compact hK)

theorem graphDerivativeCutoffs_integrable {f u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hu : ContDiffOn ℝ ∞ u s)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s) (c : ℝ) :
    Integrable (graphDerivativeCutoffEnergy f u η) ∧
    Integrable (graphDerivativeCutoffCross f u η c) ∧
    Integrable (graphDerivativeCutoffError f u η c) := by
  have hE := (hη.continuous.continuousOn.pow 2).mul (heightGraphLinearizedBilinear_gradient_continuousOn hs hf hu hu)
  have hC := (((continuousOn_const (c := (2 : ℝ))).mul hη.continuous.continuousOn).mul
    (hu.continuousOn.sub (continuousOn_const (c := c)))).mul (heightGraphLinearizedBilinear_gradient_continuousOn hs hf hu hη.contDiffOn)
  have hH := ((hu.continuousOn.sub (continuousOn_const (c := c))).pow 2).mul
    (heightGraphLinearizedBilinear_gradient_continuousOn hs hf hη.contDiffOn hη.contDiffOn)
  have he : Function.support (graphDerivativeCutoffEnergy f u η) ⊆ tsupport η := by
    intro z hz
    by_contra hn
    have hzero : η z = 0 := by by_contra hh; exact hn (subset_tsupport η hh)
    exact hz (by simp [graphDerivativeCutoffEnergy, hzero])
  have hcross : Function.support (graphDerivativeCutoffCross f u η c) ⊆ tsupport η := by
    intro z hz
    by_contra hn
    have hzero : η z = 0 := by by_contra hh; exact hn (subset_tsupport η hh)
    exact hz (by simp [graphDerivativeCutoffCross, hzero])
  have hh : Function.support (graphDerivativeCutoffError f u η c) ⊆ tsupport η := by
    intro z hz
    by_contra hn
    have hd := fderiv_of_notMem_tsupport ℝ hn
    exact hz (by simp [graphDerivativeCutoffError, heightGraphLinearizedBilinear,
      graphHorizontalGradient, hd])
  exact ⟨locallyContinuous_integrable_of_support_subset hE hc hsupp he,
    locallyContinuous_integrable_of_support_subset hC hc hsupp hcross,
    locallyContinuous_integrable_of_support_subset hH hc hsupp hh⟩


open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite



module

public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import SteklovLean.Realization.Finite.GraphLinearizedBilinear

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

def graphPowerTest (u η : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ := η z^2*u z^n

theorem graphPowerTest_tsupport (u η : ℂ → ℝ) (n : ℕ) :
    tsupport (graphPowerTest u η n) ⊆ tsupport η := by
  apply closure_minimal _ (isClosed_tsupport η)
  intro z hz
  apply subset_tsupport η
  intro he
  exact hz (by simp [graphPowerTest, he])

theorem graphPowerTest_contDiff {u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ s) (n : ℕ) : ContDiff ℝ ∞ (graphPowerTest u η n) := by
  have hh := compactCutoff_mul_contDiff hs (hη.contDiffOn.mul (hu.pow n)) hη hsupp
  convert hh using 1
  funext z
  simp [graphPowerTest, pow_two, mul_assoc]

theorem graphPowerTest_fderiv {u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hη : ContDiff ℝ ∞ η)
    {z : ℂ} (hz : z ∈ s) (n : ℕ) (v : ℂ) :
    fderiv ℝ (graphPowerTest u η n) z v =
      (n : ℝ)*η z^2*u z^(n-1)*fderiv ℝ u z v +
        2*η z*u z^n*fderiv ℝ η z v := by
  have hh := ((hη.differentiable (by simp) z).hasFDerivAt.pow 2).mul
    (((hu.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.pow n)
  have he := congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L v) hh.fderiv
  change fderiv ℝ (graphPowerTest u η n) z v = _ at he
  rw [he]
  simp [smul_apply, nsmul_eq_mul]
  <;> ring

def graphPowerEnergy (f u η : ℂ → ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  η z^2*u z^(2*k)*heightGraphLinearizedBilinear f z
    (graphHorizontalGradient u z) (graphHorizontalGradient u z)

def graphPowerCross (f u η : ℂ → ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  2*η z*u z^(2*k+1)*heightGraphLinearizedBilinear f z
    (graphHorizontalGradient u z) (graphHorizontalGradient η z)

def graphPowerError (f u η : ℂ → ℝ) (k : ℕ) (z : ℂ) : ℝ :=
  u z^(2*k+2)*heightGraphLinearizedBilinear f z
    (graphHorizontalGradient η z) (graphHorizontalGradient η z)

theorem graphPowerCutoffs_integrable {f u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hu : ContDiffOn ℝ ∞ u s)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hsupp : tsupport η ⊆ s) (k : ℕ) :
    Integrable (graphPowerEnergy f u η k) ∧ Integrable (graphPowerCross f u η k) ∧
      Integrable (graphPowerError f u η k) := by
  have hE := ((hη.continuous.continuousOn.pow 2).mul (hu.continuousOn.pow (2*k))).mul
    (heightGraphLinearizedBilinear_gradient_continuousOn hs hf hu hu)
  have hC := (((continuousOn_const (c := (2 : ℝ))).mul hη.continuous.continuousOn).mul
    (hu.continuousOn.pow (2*k+1))).mul
      (heightGraphLinearizedBilinear_gradient_continuousOn hs hf hu hη.contDiffOn)
  have hH := (hu.continuousOn.pow (2*k+2)).mul
    (heightGraphLinearizedBilinear_gradient_continuousOn hs hf hη.contDiffOn hη.contDiffOn)
  have he : Function.support (graphPowerEnergy f u η k) ⊆ tsupport η := by
    intro z hz
    by_contra hn
    have hh : η z = 0 := by by_contra hh; exact hn (subset_tsupport η hh)
    exact hz (by simp [graphPowerEnergy, hh])
  have hcross : Function.support (graphPowerCross f u η k) ⊆ tsupport η := by
    intro z hz
    by_contra hn
    have hh : η z = 0 := by by_contra hh; exact hn (subset_tsupport η hh)
    exact hz (by simp [graphPowerCross, hh])
  have hh : Function.support (graphPowerError f u η k) ⊆ tsupport η := by
    intro z hz
    by_contra hn
    have hd := fderiv_of_notMem_tsupport ℝ hn
    exact hz (by simp [graphPowerError, heightGraphLinearizedBilinear, graphHorizontalGradient, hd])
  exact ⟨locallyContinuous_integrable_of_support_subset hE hc hsupp he,
    locallyContinuous_integrable_of_support_subset hC hc hsupp hcross,
    locallyContinuous_integrable_of_support_subset hH hc hsupp hh⟩

theorem graphPowerEnergy_nonneg (f u η : ℂ → ℝ) (k : ℕ) (z : ℂ) :
    0 ≤ graphPowerEnergy f u η k z := by
  unfold graphPowerEnergy
  apply mul_nonneg _ (heightGraphLinearizedBilinear_nonneg _ _ _)
  apply mul_nonneg (sq_nonneg _)
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem graphPower_young (f u η : ℂ → ℝ) (k : ℕ) (z : ℂ) :
    -graphPowerCross f u η k z ≤ graphPowerEnergy f u η k z/2 +
      2*graphPowerError f u η k z := by
  have hh := heightGraphLinearizedBilinear_young f z (graphHorizontalGradient u z)
    (graphHorizontalGradient η z) (η z*u z^k) (u z^(k+1))
  convert! hh using 1 <;>
    simp only [graphPowerCross, graphPowerEnergy, graphPowerError, pow_add, pow_mul, pow_one] <;> ring

theorem graphPowerTest_flux {f u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hη : ContDiff ℝ ∞ η)
    (hsupp : tsupport η ⊆ s) (k : ℕ) (z : ℂ) :
    (∑ i : Fin 2, (∑ j : Fin 2, heightGraphLinearizedMatrix f z i j *
      fderiv ℝ u z (complexCartesianVector j)) *
        fderiv ℝ (graphPowerTest u η (2*k+1)) z (complexCartesianVector i)) =
      (2*(k : ℝ)+1)*graphPowerEnergy f u η k z + graphPowerCross f u η k z := by
  by_cases hz : z ∈ tsupport η
  · simp_rw [graphPowerTest_fderiv hs hu hη (hsupp hz)]
    simp [Fin.sum_univ_two, complexCartesianVector, heightGraphLinearizedMatrix,
      heightGraphPrincipalMatrix, graphPowerEnergy, graphPowerCross,
      heightGraphLinearizedBilinear, graphHorizontalGradient]
    <;> ring
  · have hzero : η z = 0 := by by_contra hh; exact hz (subset_tsupport η hh)
    have ht : z ∉ tsupport (graphPowerTest u η (2*k+1)) :=
      fun h ↦ hz (graphPowerTest_tsupport u η _ h)
    rw [fderiv_of_notMem_tsupport ℝ ht]
    simp [graphPowerEnergy, graphPowerCross, hzero]

theorem graphHorizontalGradient_pow {u : ℂ → ℝ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (n : ℕ) :
    graphHorizontalGradient (fun w ↦ u w^n) z =
      ((n : ℝ)*u z^(n-1)) • graphHorizontalGradient u z := by
  have he := (hu.hasFDerivAt.pow n).fderiv
  unfold graphHorizontalGradient
  rw [he]
  apply Complex.ext <;> simp [smul_apply, nsmul_eq_mul, ← Complex.ofReal_pow]

theorem heightGraphLinearizedBilinear_smul_diag (f : ℂ → ℝ) (z v : ℂ) (r : ℝ) :
    heightGraphLinearizedBilinear f z (r • v) (r • v) =
      r^2*heightGraphLinearizedBilinear f z v v := by
  simp [heightGraphLinearizedBilinear]
  <;> ring

theorem graphPower_energy_eq {f u η : ℂ → ℝ} {s : Set ℂ}
    (hs : IsOpen s) (hu : ContDiffOn ℝ ∞ u s) (hsupp : tsupport η ⊆ s)
    (k : ℕ) (z : ℂ) :
    graphDerivativeCutoffEnergy f (fun w ↦ u w^(k+1)) η z =
      ((k : ℝ)+1)^2*graphPowerEnergy f u η k z := by
  by_cases hz : z ∈ tsupport η
  · unfold graphDerivativeCutoffEnergy
    rw [graphHorizontalGradient_pow
      ((hu.contDiffAt (hs.mem_nhds (hsupp hz))).differentiableAt (by simp)),
      heightGraphLinearizedBilinear_smul_diag]
    simp [graphPowerEnergy, pow_mul, mul_pow]
    <;> ring
  · have hzero : η z = 0 := by by_contra hh; exact hz (subset_tsupport η hh)
    simp [graphDerivativeCutoffEnergy, graphPowerEnergy, hzero]

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- Actual polynomial tests yield the nonlinear iteration energy identity. -/
theorem ArticleExteriorMinimalSurface.graph_power_energy_identity
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ {z : ℂ | G.radius < ‖z‖}) (v : ℂ) (k : ℕ) :
    (2*(k : ℝ)+1)*(∫ z, graphPowerEnergy G.height (fun w ↦ fderiv ℝ G.height w v) η k z) =
      -(∫ z, graphPowerCross G.height (fun w ↦ fderiv ℝ G.height w v) η k z) := by
  have hs := isOpen_complexExterior G.radius
  have hu : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ G.height w v) {z : ℂ | G.radius < ‖z‖} :=
    (G.height_smooth.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have ht := graphPowerTest_contDiff hs hu hη hsupp (2*k+1)
  have htc : HasCompactSupport (graphPowerTest (fun w ↦ fderiv ℝ G.height w v) η (2*k+1)) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (graphPowerTest_tsupport _ η _)
  have hh := S.graph_linearized_weak_equation F G _ ht htc
    ((graphPowerTest_tsupport _ η _).trans hsupp) v
  simp_rw [graphPowerTest_flux hs hu hη hsupp] at hh
  obtain ⟨hE, hC, _⟩ := graphPowerCutoffs_integrable hs G.height_smooth hu hη hc hsupp k
  rw [integral_add (hE.const_mul _) hC, integral_const_mul] at hh
  linarith

/-- Uniform-in-power weighted energy estimate, without sign assumptions on
any original directional derivative. -/
theorem ArticleExteriorMinimalSurface.graph_power_caccioppoli
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ {z : ℂ | G.radius < ‖z‖}) (v : ℂ) (k : ℕ) :
    (∫ z, graphPowerEnergy G.height (fun w ↦ fderiv ℝ G.height w v) η k z) ≤
      4*(∫ z, graphPowerError G.height (fun w ↦ fderiv ℝ G.height w v) η k z) := by
  have hs := isOpen_complexExterior G.radius
  have hu : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ G.height w v) {z : ℂ | G.radius < ‖z‖} :=
    (G.height_smooth.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  obtain ⟨hE, hC, hH⟩ := graphPowerCutoffs_integrable hs G.height_smooth hu hη hc hsupp k
  have hi := integral_mono hC.neg ((hE.div_const 2).add (hH.const_mul 2))
    (graphPower_young G.height (fun w ↦ fderiv ℝ G.height w v) η k)
  simp only [Pi.neg_apply, Pi.add_apply] at hi
  rw [integral_neg, integral_add (hE.div_const 2) (hH.const_mul 2), integral_div, integral_const_mul] at hi
  have hid := S.graph_power_energy_identity F G η hη hc hsupp v k
  have hnon : 0 ≤ (∫ z, graphPowerEnergy G.height (fun w ↦ fderiv ℝ G.height w v) η k z) :=
    MeasureTheory.integral_nonneg (fun z ↦ graphPowerEnergy_nonneg G.height (fun w ↦ fderiv ℝ G.height w v) η k z)
  have hcoef : (1 : ℝ) ≤ 2*(k : ℝ)+1 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef hnon
  linarith

/-- The actual gradient energy of every positive integer power has only
quadratic growth in that power, suitable for the Sobolev iteration. -/
theorem ArticleExteriorMinimalSurface.graph_integer_power_energy
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (η : ℂ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hsupp : tsupport η ⊆ {z : ℂ | G.radius < ‖z‖}) (v : ℂ) (k : ℕ) :
    (∫ z, graphDerivativeCutoffEnergy G.height (fun w ↦ (fderiv ℝ G.height w v)^(k+1)) η z) ≤
      4*((k : ℝ)+1)^2*(∫ z, graphPowerError G.height (fun w ↦ fderiv ℝ G.height w v) η k z) := by
  have hs := isOpen_complexExterior G.radius
  have hu : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ G.height w v) {z : ℂ | G.radius < ‖z‖} :=
    (G.height_smooth.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  simp_rw [graphPower_energy_eq hs hu hsupp]
  rw [integral_const_mul]
  have hh := S.graph_power_caccioppoli F G η hη hc hsupp v k
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ((k : ℝ)+1))]

end SteklovLean.Realization.Finite



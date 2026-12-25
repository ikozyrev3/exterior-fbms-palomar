module

public import SteklovLean.Realization.Analytic.ArticleDoublingHalfCentreSeparation
public import SteklovLean.Realization.Analytic.FilledConormalMultiplierC1Jet
public import SteklovLean.Realization.Analytic.FullLiftHeightNormDoubling
public import SteklovLean.Realization.Analytic.FullLiftOwnTrace
public import SteklovLean.Realization.Analytic.HalfDataLinearLiftNeumann
public import SteklovLean.Realization.Analytic.Holder.CircleC1Product
public import SteklovLean.Realization.Analytic.HolePoissonHalfNeumann

@[expose] public section

/-! Complements for lem:lift in the doubling: the Neumann condition of the lift from a half cut on the whole edge
`t = a` outside the closed holes; the conormal derivative trace of the lift from a full cut at its own cut; and the
positive distance between all the centres of the doubling. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory Filter Interface
local instance localInstance_5edda7d2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- For even data the cut-off Poisson extension is even in the first coordinate. -/
theorem holeCartesianFixedCutoffComplexValue_even {R : ℝ} {α : ℝ≥0} (f : EvenCircleC2Jet α) (x y : ℝ) :
    holeCartesianFixedCutoffComplexValue R f.val ⟨-x, y⟩ = holeCartesianFixedCutoffComplexValue R f.val ⟨x, y⟩ := by
  by_cases hz : (⟨x, y⟩ : ℂ) = 0
  · have hx : x = 0 := congrArg Complex.re hz
    rw [hx, neg_zero]
  set z : ℂ := ⟨x, y⟩ with hzdef
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 : Complex.equivRealProdCLM z = realPolarPoint ‖z‖ z.arg :=
    Prod.ext (Complex.norm_mul_cos_arg z).symm (Complex.norm_mul_sin_arg z).symm
  have h2 : Complex.equivRealProdCLM (⟨-x, y⟩ : ℂ) = realPolarPoint ‖z‖ (Real.pi - z.arg) := by
    refine Prod.ext ?_ ?_
    · change -x = ‖z‖ * Real.cos (Real.pi - z.arg)
      rw [Real.cos_pi_sub, mul_neg, Complex.norm_mul_cos_arg z]
    · change y = ‖z‖ * Real.sin (Real.pi - z.arg)
      rw [Real.sin_pi_sub, Complex.norm_mul_sin_arg z]
  unfold holeCartesianFixedCutoffComplexValue
  rw [h1, h2, holeCartesianFixedCutoffValue_polar R _ hr, holeCartesianFixedCutoffValue_polar R _ hr]
  unfold holeFixedCutoffValue
  congr 1
  have h := holeExteriorPoissonValue_reflection f R ‖z‖ (z.arg : AddCircle (2 * Real.pi))
  exact h

/-- The periodized main part from a centre `t₀` with even data is even in `t` around `t₀`. -/
theorem filledPhysicalPeriodizedSeed_even {d : ℝ} (t0 : Ici (filledDoublingA d)) (θ0 R : ℝ) {α : ℝ≥0}
    (f : EvenCircleC2Jet α) (s θ : ℝ) :
    filledPhysicalPeriodizedSeed t0 θ0 R f.val (t0.val - s, θ) =
      filledPhysicalPeriodizedSeed t0 θ0 R f.val (t0.val + s, θ) := by
  unfold filledPhysicalPeriodizedSeed physicalCentrePeriodization verticalPeriodization
  refine tsum_congr fun n => ?_
  set k := filledDoublingScale d t0.val
  have h := holeCartesianFixedCutoffComplexValue_even (R := R) f (k * s)
    (k * (θ - θ0) + (n : ℝ) * (2 * Real.pi * k))
  have e1 : (⟨k * (t0.val - s - t0.val), k * (θ - θ0)⟩ : ℂ) + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I =
      ⟨-(k * s), k * (θ - θ0) + (n : ℝ) * (2 * Real.pi * k)⟩ := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re]
      change k * (t0.val - s - t0.val) + _ = -(k * s); ring
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have e2 : (⟨k * (t0.val + s - t0.val), k * (θ - θ0)⟩ : ℂ) + (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I =
      ⟨k * s, k * (θ - θ0) + (n : ℝ) * (2 * Real.pi * k)⟩ := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re]
      change k * (t0.val + s - t0.val) + _ = k * s; ring
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  exact (congrArg _ e1).trans (h.trans (congrArg _ e2).symm)

/-- A function that is even around `c` and differentiable at `c` has zero derivative there. -/
theorem hasDerivAt_zero_of_even {g : ℝ → ℝ} {c : ℝ} (hg : DifferentiableAt ℝ g c)
    (he : ∀ s, g (c - s) = g (c + s)) : HasDerivAt g 0 c := by
  have h1 := hg.hasDerivAt
  have h2 : HasDerivAt (fun x => g (2 * c - x)) (deriv g c * -1) c := by
    have h3 : HasDerivAt (fun x : ℝ => 2 * c - x) (-1) c := (hasDerivAt_id c).const_sub (2 * c)
    have h4 : HasDerivAt g (deriv g c) (2 * c - c) := by rw [show 2 * c - c = c by ring]; exact h1
    exact h4.comp c h3
  have h5 : (fun x => g (2 * c - x)) = g := by
    funext x
    have := he (x - c)
    rw [show c - (x - c) = 2 * c - x by ring, show c + (x - c) = x by ring] at this
    exact this
  rw [h5] at h2
  have h6 := h1.unique h2
  have h7 : deriv g c = 0 := by linarith
  rwa [h7] at h1

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

include hR in
/-- The derivative in `t` of the main part with even data vanishes on the edge through its centre. -/
theorem halfSeed_edge_derivative (f : EvenCircleC2Jet α) (q : CompactFourSource α)
    (hq : ∀ z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0),
      R < ‖z‖ → values q.val z = holeGlobalResidualPointValue hd0.le hd t θ0 R f.val z) (θ : ℝ)
    (hout : ∀ n : ℤ, R < ‖(⟨filledDoublingScale d t.val * (t.val - t.val),
      filledDoublingScale d t.val * (θ - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t.val) : ℝ) : ℂ) * Complex.I‖) :
    HasDerivAt (fun s => filledPhysicalPeriodizedSeed t θ0 R f.val (s, θ)) 0 t.val := by
  have hseed := (filledPhysicalPeriodizedSeed_native_residual hd0.le hd t t θ0 θ hR f.val q.val q.property hq hout).1
  have h1 : DifferentiableAt ℝ (fun s : ℝ => (s, θ)) t.val :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  have h2 : DifferentiableAt ℝ (filledPhysicalPeriodizedSeed t θ0 R f.val) (t.val, θ) :=
    hseed.differentiableAt (by norm_num)
  exact hasDerivAt_zero_of_even (h2.comp t.val h1) fun s => filledPhysicalPeriodizedSeed_even t θ0 R f s θ

include hd0 in
/-- The derivative in `t` of the correction vanishes on the edge. -/
theorem correction_edge_derivative (z : ℝ × FilledC2HolderJet (filledDoublingA d) α)
    (hz : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ z.1 z.2 θ = 0) (θ : ℝ) :
    HasDerivWithinAt (fun s => filledNativeOmegaCorrection hd hα1.le hδ.le hδ1.le z.1 z.2 (s, θ)) 0
      (Ici (filledDoublingA d)) (filledDoublingA d) := by
  have hc := neumannJet_hasDerivWithinAt (filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2)
    (filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le _ _ hz) θ
  exact hc.congr (fun s hs => (filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le _ _ (s, θ) hs).symm)
    (filledNativeCorrectionC2Jet_value hd0.le hd hα1.le hδ.le hδ1.le _ _ (filledDoublingA d, θ)
      (le_refl (filledDoublingA d))).symm

include hR in
/-- The Neumann condition of main part minus correction, for even data and any correction with zero Robin value. -/
theorem evenLift_neumann (hcentre : t.val = filledDoublingA d) (f : CircleC2Jet α) (hf : f ∈ evenCircleC2Submodule α)
    (q : CompactFourSource α)
    (hq : ∀ z ∈ filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val, θ0),
      R < ‖z‖ → values q.val z = holeGlobalResidualPointValue hd0.le hd t θ0 R f z)
    (z : ℝ × FilledC2HolderJet (filledDoublingA d) α)
    (hz : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ z.1 z.2 θ = 0) (θ : ℝ)
    (hout : ∀ n : ℤ, R < ‖(⟨filledDoublingScale d t.val * (t.val - t.val),
      filledDoublingScale d t.val * (θ - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t.val) : ℝ) : ℂ) * Complex.I‖) :
    HasDerivWithinAt (fun s => filledPeriodizedHomogeneousSeed hd hα1.le hδ.le hδ1.le t θ0 R f z.1 z.2 (s, θ)) 0
      (Ici (filledDoublingA d)) (filledDoublingA d) := by
  have h1 := halfSeed_edge_derivative hd0 hd t θ0 hR ⟨f, hf⟩ q hq θ hout
  have h2 := correction_edge_derivative hd0 hd hα1 hδ hδ1 z hz θ
  have key : ∀ (g c : ℝ → ℝ) (a b : ℝ), b = a → HasDerivAt g 0 b → HasDerivWithinAt c 0 (Ici a) a →
      HasDerivWithinAt (fun s => g s - c s) 0 (Ici a) a := by
    rintro g c a _ rfl hg hc
    simpa only [sub_zero] using hg.hasDerivWithinAt.fun_sub hc
  exact key _ _ _ _ hcentre h1 h2

/-- **The Neumann condition of the lift from a half cut** at every point of the edge `t = a` outside the closed hole
and its periodic images. -/
theorem halfDataLiftValue_neumann (hcentre : t.val = filledDoublingA d) (f : HalfMeanZeroC2Jet α) (θ : ℝ)
    (hout : ∀ n : ℤ, R < ‖(⟨filledDoublingScale d t.val * (t.val - t.val),
      filledDoublingScale d t.val * (θ - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t.val) : ℝ) : ℂ) * Complex.I‖) :
    HasDerivWithinAt (fun s => halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f (s, θ)) 0
      (Ici (filledDoublingA d)) (filledDoublingA d) :=
  evenLift_neumann hd0 hd t θ0 hR hα1 hδ hδ1 hcentre (halfMeanZeroC2ExtensionCLM α f).val
    (halfMeanZeroC2ExtensionCLM_mem_even α f)
    (halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 (halfMeanZeroC2ExtensionCLM α f))
    (halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 (halfMeanZeroC2ExtensionCLM α f)).2.1
    (halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 (halfMeanZeroC2ExtensionCLM α f))
    (halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 (halfMeanZeroC2ExtensionCLM α f)).2.1
    θ hout

end

section
variable {d δ R L : ℝ} {α : ℝ≥0} (hd0 : 0 < d) (hd : d ≤ 1 / 2)
  (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1)

/-- **The traces of the lift from a full cut at its own cut, with the metric conormal derivative.** -/
theorem fullBoundaryLiftValue_own_conormal
    (hfull : 4 ≤ filledDoublingScale d t.val * (t.val - filledDoublingA d))
    (ht : t.val ≤ filledDoublingT d + L) (f : CircleMeanZeroC2Jet α) :
    ∃ (V : CircleC2Jet α) (W : CircleC1Jet α),
      ‖V‖ + ‖W‖ ≤ 256 * (1 + 2 * Real.exp 2) * R * (|poissonNormalHolderConstant α| * ‖f‖) +
        (256 * (1 + 2 * Real.exp 2) + 1) * holeNativeTraceErrorBound α δ L d t.val R ‖f‖ ∧
      ∀ θ : AddCircle (2 * Real.pi),
        fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f
          (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) θ R) = f.val.val.1 θ + V.val.1 θ ∧
        filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t.val) (t.val, θ0) θ R
          (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) =
          values (poissonNormalHolderCLM hα hα1 f.val).val.1 θ + values W.val.1 θ := by
  have h := fullBoundaryLiftValue_own_traces hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 ht f
  obtain ⟨V, W, hVW, h⟩ := h
  let D := filledConormalMultiplierDifferenceC1Jet hd0.le hd t hR.le hR1 hα1.le
  let N := poissonNormalHolderCLM hα hα1 f.val
  refine ⟨V, circleC1JetProduct D (N + W) + W, ?_, fun θ => ⟨(h θ).1, ?_⟩⟩
  · have hD := norm_filledConormalMultiplierDifferenceC1Jet_le hd0.le hd t hR.le hR1 hα1.le
    have hN : ‖N‖ ≤ |poissonNormalHolderConstant α| * ‖f‖ :=
      ((poissonNormalHolderCLM hα hα1).le_opNorm f.val).trans
        (mul_le_mul_of_nonneg_right ((norm_poissonNormalHolderCLM_le hα hα1).trans (le_abs_self _)) (norm_nonneg _))
    have h1 := norm_circleC1JetProduct_le D (N + W)
    have h2 : ‖circleC1JetProduct D (N + W)‖ ≤ 256 * (1 + 2 * Real.exp 2) * R * (‖N‖ + ‖W‖) := by
      refine h1.trans ?_
      calc 4 * ‖D‖ * ‖N + W‖ ≤ 4 * (64 * (1 + 2 * Real.exp 2) * R) * (‖N‖ + ‖W‖) := by
            have := norm_add_le N W
            gcongr
        _ = _ := by ring
    have h3 := norm_add_le (circleC1JetProduct D (N + W)) W
    have hV := norm_nonneg V
    have hW := norm_nonneg W
    have hA : 0 ≤ 256 * (1 + 2 * Real.exp 2) := by positivity
    have h4 : 256 * (1 + 2 * Real.exp 2) * R * ‖N‖ ≤
        256 * (1 + 2 * Real.exp 2) * R * (|poissonNormalHolderConstant α| * ‖f‖) := by gcongr
    have h5 : 256 * (1 + 2 * Real.exp 2) * R * ‖W‖ ≤ 256 * (1 + 2 * Real.exp 2) * (‖V‖ + ‖W‖) := by
      calc 256 * (1 + 2 * Real.exp 2) * R * ‖W‖ ≤ 256 * (1 + 2 * Real.exp 2) * 1 * ‖W‖ := by gcongr
        _ ≤ _ := by rw [mul_one]; gcongr; linarith
    have h6 := mul_le_mul_of_nonneg_left hVW (by positivity : 0 ≤ 256 * (1 + 2 * Real.exp 2) + 1)
    linarith
  · have h1 := (h θ).2
    have e : filledPhysicalCutScaledConormalTrace d (filledDoublingScale d t.val) (t.val, θ0) θ R
        (fullBoundaryLiftValue hd0 hd t θ0 hfull hR hR1 hα hα1 hδ hδ1 f) =
        (filledDoublingScale d t.val /
          filledDoublingScale d (filledPhysicalRadialCurve (filledDoublingScale d t.val) (t.val, θ0) θ R).1) *
        (values N.val.1 θ + values W.val.1 θ) := by
      rw [← h1]; unfold filledPhysicalCutScaledConormalTrace; ring
    rw [e]
    change _ = values N.val.1 θ +
      ((filledDoublingScale d t.val / filledDoublingScale d
        (t.val + R * circleCosine (2 * Real.pi) 1 θ / filledDoublingScale d t.val) - 1) *
          (values N.val.1 θ + values W.val.1 θ) + values W.val.1 θ)
    change filledDoublingScale d t.val / filledDoublingScale d
      (t.val + R * 1 * circleCosine (2 * Real.pi) 1 θ / filledDoublingScale d t.val) * _ = _
    rw [mul_one]
    ring

end

/-- A gap of the angles on the circle bounds the distance to all periodic images. -/
theorem angle_gap_images {g s θ0 θ1 : ℝ}
    (h : g ≤ dist (θ1 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi))) (m : ℤ) :
    g ≤ ‖(⟨s, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖ := by
  have e : (θ1 : AddCircle (2 * Real.pi)) - (θ0 : AddCircle (2 * Real.pi)) =
      ((θ1 - θ0 + m * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [AddCircle.coe_add, AddCircle.coe_sub]
    have : ((m * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
    rw [this, add_zero]
  rw [dist_eq_norm, e] at h
  have h1 : ‖((θ1 - θ0 + m * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi))‖ ≤ |θ1 - θ0 + m * (2 * Real.pi)| :=
    QuotientAddGroup.norm_mk_le_norm
  exact h.trans (h1.trans (Complex.abs_im_le_norm (⟨s, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)))

/-- **The distances between the centres of the doubling** are bounded below by one `g > 0` for all small `d`,
including all periodic images. Assumes the data `offsets`, `angles` and `halfAngles`, proved for the balanced data in `Analytic.DoublingInstance`. -/
theorem doubling_centre_gap {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (angles : ExactDoublingFullCentreAngles γ) (halfAngles : ExactDoublingHalfCentreAngles β) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      (∀ i j : Fin γ, i ≠ j → ∀ θ0 θ1 : ℝ, (θ0 : AddCircle (2 * Real.pi)) = angles.angle d i →
        (θ1 : AddCircle (2 * Real.pi)) = angles.angle d j → ∀ (s : ℝ) (m : ℤ),
          g ≤ ‖(⟨s, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) ∧
      (∀ i j : Fin β, i ≠ j → ∀ θ0 θ1 : ℝ, (θ0 : AddCircle (2 * Real.pi)) = halfAngles.angle d i →
        (θ1 : AddCircle (2 * Real.pi)) = halfAngles.angle d j → ∀ (s : ℝ) (m : ℤ),
          g ≤ ‖(⟨s, θ1 - θ0 + m * (2 * Real.pi)⟩ : ℂ)‖) ∧
      ∀ (i : Fin γ) (y : ℝ), g ≤ ‖(⟨filledDoublingT d + offsets.shift d i - filledDoublingA d, y⟩ : ℂ)‖ ∧
        g ≤ ‖(⟨filledDoublingA d - (filledDoublingT d + offsets.shift d i), y⟩ : ℂ)‖ := by
  have h1 := exact_doubling_full_centres_eventually_uniformly_angle_separated angles
  have h2 := exact_doubling_half_centres_eventually_uniformly_angle_separated halfAngles
  obtain ⟨g1, hg1, h1⟩ := h1
  obtain ⟨g2, hg2, h2⟩ := h2
  refine ⟨min 1 (min g1 g2), lt_min one_pos (lt_min hg1 hg2), min_le_left _ _, ?_⟩
  filter_upwards [h1, h2, exact_doubling_centres_eventually_unit_bounded offsets,
    Ioo_mem_nhdsGT (show (0 : ℝ) < Real.exp (-1) by positivity)] with d h1 h2 hx hd
  refine ⟨fun i j hij θ0 θ1 e0 e1 s m => angle_gap_images ?_ m, fun i j hij θ0 θ1 e0 e1 s m => angle_gap_images ?_ m,
    fun i y => ?_⟩
  · rw [e0, e1]; exact ((min_le_right _ _).trans (min_le_left _ _)).trans (h1 j i hij.symm)
  · rw [e0, e1]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (h2 j i hij.symm)
  · have hlog : 1 ≤ Real.log (1 / d) := by
      rw [one_div, Real.log_inv, le_neg, ← Real.log_exp (-1)]
      exact Real.log_le_log hd.1 hd.2.le
    have hx1 := (abs_le.mp (hx i)).1
    have h3 : 1 ≤ filledDoublingT d + offsets.shift d i - filledDoublingA d := by
      unfold filledDoublingT; linarith
    refine ⟨(min_le_left _ _).trans (h3.trans ((le_abs_self _).trans (Complex.abs_re_le_norm
      (⟨filledDoublingT d + offsets.shift d i - filledDoublingA d, y⟩ : ℂ)))), (min_le_left _ _).trans ?_⟩
    refine le_trans ?_ (Complex.abs_re_le_norm (⟨filledDoublingA d - (filledDoublingT d + offsets.shift d i), y⟩ : ℂ))
    exact le_trans (by linarith) (neg_le_abs _)


end Steklov.Realization.Analytic

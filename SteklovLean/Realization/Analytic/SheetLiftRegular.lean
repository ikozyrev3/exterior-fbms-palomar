module

public import SteklovLean.Realization.Analytic.FilledSeedExteriorRegularity
public import SteklovLean.Realization.Analytic.HalfDataLinearLiftNeumann
public import SteklovLean.Realization.Analytic.LogPoleHomogeneousField
public import SteklovLean.Realization.Analytic.SheetJetRegular

@[expose] public section

/-! The constructed monopoles and lifts are `C¹` up to the boundary `t = a` outside their holes. -/

noncomputable section
open scoped NNReal Topology
open Set Filter
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_377c39ee_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {a : ℝ} {u v : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

theorem line_t_of_contDiffAt (hu : ContDiffAt ℝ 2 u p) : HasDerivAt (fun t => u (t, p.2)) (fderiv ℝ u p (1, 0)) p.1 :=
  (hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.1 (line_t p)

theorem line_θ_of_contDiffAt (hu : ContDiffAt ℝ 2 u p) : HasDerivAt (fun θ => u (p.1, θ)) (fderiv ℝ u p (0, 1)) p.2 :=
  (hu.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2 (line_θ p)

/-- A field `s - w`, where `s` is `C²` near `p` and `w` comes from a jet, is regular at `p`, also on the boundary. -/
theorem regularAt_sub_jet {α : ℝ≥0} {U : FilledC2HolderJet a α} (hp : a ≤ p.1) (hu : ContDiffAt ℝ 2 u p)
    (hv : ∀ q : ℝ × ℝ, a ≤ q.1 → v q = values (U.val 0) (sheetJetPoint a q))
    (hint : ∀ q : ℝ × ℝ, a < q.1 → ContDiffAt ℝ 2 v q) : RegularAt a (fun q => u q - v q) p := by
  have hvr := jet_regularAt hv hint hp
  have hc : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 u q := hu.eventually (by simp)
  have hd (e : ℝ × ℝ) : ContinuousAt (fun q => fderiv ℝ u q e) p := (fderiv_apply_differentiableAt hu e).continuousAt
  have hr (q : ℝ × ℝ) (hq : a ≤ q.1) (h : ContDiffAt ℝ 2 u q) :
      radialD a (fun q => u q - v q) q = fderiv ℝ u q (1, 0) - radialD a v q := by
    have h1 := filledC2HolderJet_radial_derivative U 0 ⟨q.1, hq⟩ (q.2 : AddCircle (2 * Real.pi))
    have h2 : DifferentiableWithinAt ℝ (fun t => v (t, q.2)) (Ici a) q.1 :=
      (h1.congr (fun t ht => hv (t, q.2) ht) (hv q hq)).differentiableWithinAt
    exact ((line_t_of_contDiffAt h).hasDerivWithinAt.sub h2.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici a q.1 hq)
  have ha (q : ℝ × ℝ) (hq : a ≤ q.1) (h : ContDiffAt ℝ 2 u q) :
      angularD (fun q => u q - v q) q = fderiv ℝ u q (0, 1) - angularD v q := by
    have h1 := filledC2HolderJet_angular_derivative U 0 (halfLineRetraction a q.1) q.2
    have h2 : DifferentiableAt ℝ (fun θ => v (q.1, θ)) q.2 :=
      (HasDerivAt.congr_of_eventuallyEq h1 (Eventually.of_forall fun θ => hv (q.1, θ) hq)).differentiableAt
    exact ((line_θ_of_contDiffAt h).sub h2.hasDerivAt).deriv
  refine ⟨hu.continuousAt.continuousWithinAt.sub hvr.value, ?_, ?_, fun h => hu.sub (hint p h), ?_⟩
  · refine ((hd (1, 0)).continuousWithinAt.sub hvr.radial).congr_of_eventuallyEq ?_ (hr p hp hu)
    filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with q h1 h2
    exact hr q h2 h1
  · refine ((hd (0, 1)).continuousWithinAt.sub hvr.angular).congr_of_eventuallyEq ?_ (ha p hp hu)
    filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with q h1 h2
    exact ha q h2 h1
  · filter_upwards [nhdsWithin_le_nhds hc, hvr.lines] with q h1 h2
    exact ⟨(line_t_of_contDiffAt h1).differentiableAt.differentiableWithinAt.sub h2.1,
      (line_θ_of_contDiffAt h1).differentiableAt.sub h2.2⟩

end

section
variable {d δ R : ℝ} {α : ℝ≥0}

theorem regularAt_sub_correction (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) {s : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1)
    (hs : ContDiffAt ℝ 2 s p) :
    RegularAt (filledDoublingA d) (fun q => s q - filledNativeOmegaCorrection hd hα1 hδ hδ1 C U q) p :=
  regularAt_sub_jet (U := filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U) hp hs
    (fun q hq => (filledNativeCorrectionC2Jet_value hd0 hd hα1 hδ hδ1 C U q hq).symm)
    (fun q hq => contDiffAt_filledNativeOmegaCorrection hd0 hd hα1 hδ hδ1 C U q hq)

/-- The monopole is regular on the closed sheet outside its hole, and also on its own cut. -/
theorem logPoleHomogeneousField_regularAt (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (t0 : Ici (filledDoublingA d)) (ht0 : t0.val = filledDoublingA d) (θ0 : ℝ) (hR : 0 < R)
    (hR1 : R ≤ 1) {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1)
    (hout : ∀ n : ℤ, R ≤ ‖(⟨filledDoublingScale d t0.val * (p.1 - t0.val), filledDoublingScale d t0.val * (p.2 - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t0.val) : ℝ) : ℂ) * Complex.I‖) :
    RegularAt (filledDoublingA d) (logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1) p :=
  regularAt_sub_correction hd0.le hd hα1.le hδ.le hδ1.le _ _ hp
    (logPolePhysicalPeriodizedSeed_native_residual hd0.le hd hα1.le t0 ⟨p.1, hp⟩ θ0 p.2 hR hR1 (by rw [ht0]; exact hp) hout).1

/-- The lift is regular on the closed sheet outside its hole. -/
theorem halfDataLiftValue_regularAt (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) (f : HalfMeanZeroC2Jet α) {p : ℝ × ℝ} (hp : filledDoublingA d ≤ p.1)
    (hout : ∀ n : ℤ, R < ‖(⟨filledDoublingScale d t.val * (p.1 - t.val), filledDoublingScale d t.val * (p.2 - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * filledDoublingScale d t.val) : ℝ) : ℂ) * Complex.I‖) :
    RegularAt (filledDoublingA d) (halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) p :=
  regularAt_sub_correction hd0.le hd hα1.le hδ.le hδ1.le _ _ hp
    (filledPhysicalPeriodizedSeed_contDiffAt_exterior hd0.le hd hR t θ0 _ p hout)

theorem filledCorrection_periodic (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) (t θ : ℝ) :
    filledNativeOmegaCorrection hd hα1 hδ hδ1 C U (t, θ + 2 * Real.pi) = filledNativeOmegaCorrection hd hα1 hδ hδ1 C U (t, θ) := by
  simp only [filledNativeOmegaCorrection, filledUnitCoordinateLift]
  rw [filledDoublingArticleOmega_angle_independent hd0 hd t (θ + 2 * Real.pi) θ]
  have e : (((0 : ℝ) + (θ + 2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = (((0 : ℝ) + θ : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [zero_add, zero_add]
    exact AddCircle.coe_add_period (2 * Real.pi) θ
  rw [e]

theorem halfDataLiftValue_periodic (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ)
    (hδ1 : δ < 1) (f : HalfMeanZeroC2Jet α) (s θ : ℝ) :
    halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f (s, θ + 2 * Real.pi) =
      halfDataLiftValue hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f (s, θ) :=
  congrArg₂ (· - ·) (physicalCentrePeriodization_angular_periodic _ _ _ s θ)
    (filledCorrection_periodic hd0.le hd hα1.le hδ.le hδ1.le _ _ s θ)

theorem logPoleHomogeneousField_periodic (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (s θ : ℝ) :
    logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1 (s, θ + 2 * Real.pi) =
      logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1 (s, θ) :=
  congrArg₂ (· - ·) (physicalCentrePeriodization_angular_periodic _ _ _ s θ)
    (filledCorrection_periodic hd0.le hd hα1.le hδ.le hδ1.le _ _ s θ)


end

end Steklov.Realization.Analytic

module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Analytic.Holder.CircleC2ModeJet
public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift
public import SteklovLean.Realization.Analytic.NeckFlatMixedBoundaryAmplitude
public import SteklovLean.Realization.Analytic.NeckHomogeneousInteriorSeries

@[expose] public section

/-! Uniformly convergent genuine mixed boundary reconstruction on every interior strip. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_f1c035aa_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalFlatMixedBoundaryPairTerm {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (s : ℝ) (k : ℕ) : C(AddCircle (2*Real.pi),ℝ) :=
  globalFlatMixedBoundaryAmplitude S q false k s • circleC2ModeValue (k+2) false +
    globalFlatMixedBoundaryAmplitude S q true k s • circleC2ModeValue (k+2) true

def globalFlatMixedBoundaryCircle {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (s : ℝ) : C(AddCircle (2*Real.pi),ℝ) := ∑' k, globalFlatMixedBoundaryPairTerm S q s k

def globalFlatMixedBoundaryMajorant {α : ℝ≥0} (δ : ℝ) (q : Source GlobalAngularCylinder α)
    (k : ℕ) : ℝ := 32*‖q‖*Real.exp (-((k+2 : ℕ) : ℝ)*δ)

theorem norm_globalFlatMixedBoundaryPairTerm_le {S δ s : ℝ} (hS : 1 ≤ S)
    (hδ : 0 ≤ δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (k : ℕ) :
    ‖globalFlatMixedBoundaryPairTerm S q s k‖ ≤ globalFlatMixedBoundaryMajorant δ q k := by
  have hb (sine : Bool) :
      ‖globalFlatMixedBoundaryAmplitude S q sine k s • circleC2ModeValue (k+2) sine‖ ≤
        16*‖q‖*Real.exp (-((k+2 : ℕ) : ℝ)*δ) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_circleC2ModeValue_le _ _) (abs_nonneg _)).trans
      (by simpa only [mul_one] using abs_globalFlatMixedBoundaryAmplitude_le hS hδ hs q sine k)
  exact (norm_add_le _ _).trans ((add_le_add (hb false) (hb true)).trans_eq (by
    unfold globalFlatMixedBoundaryMajorant
    ring))

theorem summable_globalFlatMixedBoundaryMajorant {α : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (q : Source GlobalAngularCylinder α) : Summable (globalFlatMixedBoundaryMajorant δ q) := by
  simpa only [globalFlatMixedBoundaryMajorant,pow_zero,one_mul] using!
    (summable_shifted_frequency_damping 0 hδ).mul_left (32*‖q‖)

theorem hasSum_globalFlatMixedBoundaryPairTerm {S δ s : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) :
    HasSum (globalFlatMixedBoundaryPairTerm S q s) (globalFlatMixedBoundaryCircle S q s) :=
  ((summable_globalFlatMixedBoundaryMajorant hδ q).of_norm_bounded
    (fun k => norm_globalFlatMixedBoundaryPairTerm_le hS hδ.le hs q k)).hasSum

theorem globalFlatMixedBoundaryCircle_value {S δ s : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (θ : AddCircle (2*Real.pi)) :
    globalFlatMixedBoundaryCircle S q s θ = ∑' k, globalFlatMixedBoundaryPairTerm S q s k θ :=
  ((ContinuousMap.evalCLM ℝ θ).hasSum (hasSum_globalFlatMixedBoundaryPairTerm hS hδ hs q)).tsum_eq.symm

theorem continuous_globalFlatMixedBoundaryPairTerm {α : ℝ≥0} (S : ℝ)
    (q : Source GlobalAngularCylinder α) (k : ℕ) :
    Continuous (fun p : GlobalAngularCylinder => globalFlatMixedBoundaryPairTerm S q p.1 k p.2) := by
  change Continuous (fun p : GlobalAngularCylinder =>
    globalFlatMixedBoundaryAmplitude S q false k p.1 * circleC2ModeValue (k+2) false p.2 +
      globalFlatMixedBoundaryAmplitude S q true k p.1 * circleC2ModeValue (k+2) true p.2)
  exact (((continuous_globalFlatMixedBoundaryAmplitude S q false k).comp continuous_fst).mul
    ((circleC2ModeValue (k+2) false).continuous.comp continuous_snd)).add
    (((continuous_globalFlatMixedBoundaryAmplitude S q true k).comp continuous_fst).mul
      ((circleC2ModeValue (k+2) true).continuous.comp continuous_snd))

theorem continuous_globalFlatMixedBoundaryCircle_strip {S δ : ℝ} (hS : 1 ≤ S)
    (hδ : 0 < δ) {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    Continuous (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
      globalFlatMixedBoundaryCircle S q p.1.val p.2) := by
  have he : (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
      globalFlatMixedBoundaryCircle S q p.1.val p.2) =
      fun p => ∑' k, globalFlatMixedBoundaryPairTerm S q p.1.val k p.2 := by
    funext p
    exact globalFlatMixedBoundaryCircle_value hS hδ p.1.property q p.2
  rw [he]
  have hc (k : ℕ) : Continuous
      (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
        globalFlatMixedBoundaryPairTerm S q p.1.val k p.2) := by
    have h := (continuous_globalFlatMixedBoundaryPairTerm S q k).comp
      (show Continuous (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) => (p.1.val,p.2)) by fun_prop)
    simpa only [Function.comp_def] using! h
  exact continuous_tsum hc (summable_globalFlatMixedBoundaryMajorant hδ q)
    (fun k p => ((globalFlatMixedBoundaryPairTerm S q p.1.val k).norm_coe_le_norm p.2).trans
      (norm_globalFlatMixedBoundaryPairTerm_le hS hδ.le p.1.property q k))

end Steklov.Realization.Analytic.Neck

module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Analytic.Holder.CircleC2ModeJet
public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift
public import SteklovLean.Realization.Analytic.NeckFlatBoundaryHessianAmplitude
public import SteklovLean.Realization.Analytic.NeckHomogeneousInteriorSeries

@[expose] public section

/-! Uniformly convergent genuine boundary Hessian reconstruction on every interior strip. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_83259c85_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def globalFlatBoundaryHessianPairTerm {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (s : ℝ) (k : ℕ) : C(AddCircle (2*Real.pi),ℝ) :=
  globalFlatBoundaryHessianAmplitude S q false k s • circleC2ModeValue (k+2) false +
    globalFlatBoundaryHessianAmplitude S q true k s • circleC2ModeValue (k+2) true

def globalFlatBoundaryHessianCircle {α : ℝ≥0} (S : ℝ) (q : Source GlobalAngularCylinder α)
    (s : ℝ) : C(AddCircle (2*Real.pi),ℝ) := ∑' k, globalFlatBoundaryHessianPairTerm S q s k

def globalFlatBoundaryHessianMajorant {α : ℝ≥0} (δ : ℝ) (q : Source GlobalAngularCylinder α)
    (k : ℕ) : ℝ := 8*‖q‖*Real.exp (-((k+2 : ℕ) : ℝ)*δ)

theorem norm_globalFlatBoundaryHessianPairTerm_le {S δ s : ℝ} (hS : 0 < S)
    (hδ : 0 ≤ δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (k : ℕ) :
    ‖globalFlatBoundaryHessianPairTerm S q s k‖ ≤ globalFlatBoundaryHessianMajorant δ q k := by
  have hb (sine : Bool) :
      ‖globalFlatBoundaryHessianAmplitude S q sine k s • circleC2ModeValue (k+2) sine‖ ≤
        4*‖q‖*Real.exp (-((k+2 : ℕ) : ℝ)*δ) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_circleC2ModeValue_le _ _) (abs_nonneg _)).trans
      (by simpa only [mul_one] using abs_globalFlatBoundaryHessianAmplitude_le hS hδ hs q sine k)
  exact (norm_add_le _ _).trans ((add_le_add (hb false) (hb true)).trans_eq (by
    unfold globalFlatBoundaryHessianMajorant
    ring))

theorem summable_globalFlatBoundaryHessianMajorant {α : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (q : Source GlobalAngularCylinder α) : Summable (globalFlatBoundaryHessianMajorant δ q) := by
  simpa only [globalFlatBoundaryHessianMajorant,pow_zero,one_mul] using!
    (summable_shifted_frequency_damping 0 hδ).mul_left (8*‖q‖)

theorem hasSum_globalFlatBoundaryHessianPairTerm {S δ s : ℝ} (hS : 0 < S)
    (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) :
    HasSum (globalFlatBoundaryHessianPairTerm S q s) (globalFlatBoundaryHessianCircle S q s) :=
  ((summable_globalFlatBoundaryHessianMajorant hδ q).of_norm_bounded
    (fun k => norm_globalFlatBoundaryHessianPairTerm_le hS hδ.le hs q k)).hasSum

theorem globalFlatBoundaryHessianCircle_value {S δ s : ℝ} (hS : 0 < S)
    (hδ : 0 < δ) (hs : s ∈ Icc (-S+δ) (S-δ)) {α : ℝ≥0}
    (q : Source GlobalAngularCylinder α) (θ : AddCircle (2*Real.pi)) :
    globalFlatBoundaryHessianCircle S q s θ = ∑' k, globalFlatBoundaryHessianPairTerm S q s k θ :=
  ((ContinuousMap.evalCLM ℝ θ).hasSum (hasSum_globalFlatBoundaryHessianPairTerm hS hδ hs q)).tsum_eq.symm

theorem continuous_globalFlatBoundaryHessianPairTerm {α : ℝ≥0} (S : ℝ)
    (q : Source GlobalAngularCylinder α) (k : ℕ) :
    Continuous (fun p : GlobalAngularCylinder => globalFlatBoundaryHessianPairTerm S q p.1 k p.2) := by
  change Continuous (fun p : GlobalAngularCylinder =>
    globalFlatBoundaryHessianAmplitude S q false k p.1 * circleC2ModeValue (k+2) false p.2 +
      globalFlatBoundaryHessianAmplitude S q true k p.1 * circleC2ModeValue (k+2) true p.2)
  exact (((continuous_globalFlatBoundaryHessianAmplitude S q false k).comp continuous_fst).mul
    ((circleC2ModeValue (k+2) false).continuous.comp continuous_snd)).add
    (((continuous_globalFlatBoundaryHessianAmplitude S q true k).comp continuous_fst).mul
      ((circleC2ModeValue (k+2) true).continuous.comp continuous_snd))

theorem continuous_globalFlatBoundaryHessianCircle_strip {S δ : ℝ} (hS : 0 < S)
    (hδ : 0 < δ) {α : ℝ≥0} (q : Source GlobalAngularCylinder α) :
    Continuous (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
      globalFlatBoundaryHessianCircle S q p.1.val p.2) := by
  have he : (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
      globalFlatBoundaryHessianCircle S q p.1.val p.2) =
      fun p => ∑' k, globalFlatBoundaryHessianPairTerm S q p.1.val k p.2 := by
    funext p
    exact globalFlatBoundaryHessianCircle_value hS hδ p.1.property q p.2
  rw [he]
  have hc (k : ℕ) : Continuous
      (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) =>
        globalFlatBoundaryHessianPairTerm S q p.1.val k p.2) := by
    have h := (continuous_globalFlatBoundaryHessianPairTerm S q k).comp
      (show Continuous (fun p : Icc (-S+δ) (S-δ) × AddCircle (2*Real.pi) => (p.1.val,p.2)) by fun_prop)
    simpa only [Function.comp_def] using! h
  exact continuous_tsum hc (summable_globalFlatBoundaryHessianMajorant hδ q)
    (fun k p => ((globalFlatBoundaryHessianPairTerm S q p.1.val k).norm_coe_le_norm p.2).trans
      (norm_globalFlatBoundaryHessianPairTerm_le hS hδ.le p.1.property q k))

end Steklov.Realization.Analytic.Neck

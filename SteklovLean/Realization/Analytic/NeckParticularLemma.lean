module

public import SteklovLean.Realization.Analytic.NeckFullParticularSolutionCLM
public import SteklovLean.Realization.Analytic.NeckHalfC1NormalTrace
public import SteklovLean.Realization.Analytic.NeckHalfNormalizedGauge
public import SteklovLean.Realization.Analytic.NeckPhysicalSourceGaugeBounds

@[expose] public section

/-! **lem:neckpart**: particular solutions on the necks `[-S,S] × 𝕀`, with core sources and gauges. The four statements are: full
neck, half neck, and the same with the reflection `φ ↦ -φ` imposed, where only the first modes that survive the symmetry carry a
source and a gauge (`cos φ` at a full neck, none at a half neck). `ForceProfileCutoff` is the fixed function `χ` of the article. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set MeasureTheory
local instance localInstance_b58cefc8_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The constant of lem:neckpart; it depends only on `χ` and `α`. -/
def neckParticularConstant (χ : ForceProfileCutoff) (α : ℝ≥0) : ℝ := gaugedFullSourceUniformConstant χ α+16*Real.pi

theorem neckParticularConstant_nonneg (χ : ForceProfileCutoff) (α : ℝ≥0) : 0 ≤ neckParticularConstant χ α :=
  add_nonneg (gaugedFullSourceUniformConstant_nonneg χ α) (by positivity)

theorem le_neckParticular_height {χ : ForceProfileCutoff} {α : ℝ≥0} {S x y v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : v ≤ gaugedFullSourceUniformConstant χ α*(1+S)^2*max x y) : v ≤ neckParticularConstant χ α*(1+S)^2*(x+y) := by
  have h0 := gaugedFullSourceUniformConstant_nonneg χ α
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (max_le_add_of_nonneg hx hy)
    (hx.trans (le_max_left _ _)) (mul_nonneg (neckParticularConstant_nonneg χ α) (sq_nonneg _)))
  exact le_add_of_nonneg_right (by positivity)

theorem le_neckParticular_coefficient {χ : ForceProfileCutoff} {α : ℝ≥0} {S x y v : ℝ} (hS : 1 ≤ S) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : v ≤ 16*Real.pi*x) : v ≤ neckParticularConstant χ α*(1+S)^2*(x+y) := by
  have h0 := gaugedFullSourceUniformConstant_nonneg χ α
  have h1 : 1 ≤ (1+S)^2 := one_le_pow₀ (by linarith)
  have h2 : 16*Real.pi ≤ neckParticularConstant χ α := le_add_of_nonneg_left h0
  exact h.trans (mul_le_mul (h2.trans (le_mul_of_one_le_right (neckParticularConstant_nonneg χ α) h1))
    (le_add_of_nonneg_right hy) hx (mul_nonneg (neckParticularConstant_nonneg χ α) (sq_nonneg _)))

/-- `B` bounds the height and its value and outgoing derivative traces at both ends of a full neck. -/
structure FullNeckBound {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (B : ℝ) : Prop where
  height : ‖U‖ ≤ B
  value : ∀ right : Bool, ‖neckC2HeightTraceCLM hS.le α (cylinderEndpoint hS right) U‖ ≤ B
  normal : ∀ right : Bool, ‖neckC2NormalTraceCLM hS α right U‖ ≤ B

/-- The same for a half neck; the traces are in the spaces `T_H` with the Neumann condition. -/
structure HalfNeckBound {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : neckAngularInvariantJetSubmodule hS.le α) (B : ℝ) : Prop where
  height : ‖U‖ ≤ B
  value : ∀ right : Bool, ‖neckHalfC2HeightTraceCLM hS.le α (cylinderEndpoint hS right) U‖ ≤ B
  normal : ∀ right : Bool, ‖neckHalfC1NormalTraceCLM hS α right U‖ ≤ B

theorem FullNeckBound.of_height {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {U : NeckC2HolderJet hS.le α} {B : ℝ} (h : ‖U‖ ≤ B) :
    FullNeckBound hS U B :=
  ⟨h,fun _ => (norm_neckC2HeightTraceCLM_apply_le hS.le α _ U).trans h,
    fun right => (norm_neckC2NormalTraceCLM_apply_le hS α right U).trans h⟩

theorem HalfNeckBound.of_height {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {U : neckAngularInvariantJetSubmodule hS.le α} {B : ℝ}
    (h : ‖U‖ ≤ B) : HalfNeckBound hS U B :=
  ⟨h,fun _ => (norm_neckHalfC2HeightTraceCLM_apply_le hS.le α _ U).trans h,
    fun right => (norm_neckHalfC1NormalTraceCLM_apply_le hS α right U).trans h⟩

/-- The gauge of a full neck: the Fourier coefficient of `cos φ` (`false`) or `sin φ` (`true`) of the height at the waist. -/
def fullNeckGauge {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (sine : Bool) : ℝ :=
  2*continuousAngularMomentCLM sine 1 (neckSourceAngularSliceCLM α ⟨0,by linarith,hS.le⟩ U.val.1)

/-- The gauge of a half neck: the Fourier coefficient of `sin φ` of the height at the waist. -/
def halfNeckGauge {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) : ℝ :=
  (2/Real.pi)*∫ θ in (-(Real.pi/2))..(Real.pi/2), Real.sin θ*values U.val.1 (⟨0,by linarith,hS.le⟩,(θ : AddCircle (2*Real.pi)))

/-- **lem:neckpart, full neck.** -/
theorem neckpart_full (χ : ForceProfileCutoff) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {S : ℝ} (hS : 1 ≤ S)
    (q : AngularSource S α) (g : ℝ × ℝ) :
    ∃ (U : NeckC2HolderJet (show 0 ≤ S by linarith) α) (z : ℝ × ℝ),
      (∀ t θ, neckCompatibleJacobiSlice U t θ-fullCoreSource χ t.val*
        (z.1*circleCosine (2*Real.pi) 1 θ+z.2*circleSine (2*Real.pi) 1 θ) = values q (t,θ)) ∧
      fullNeckGauge (show 0 < S by linarith) U false = g.1 ∧ fullNeckGauge (show 0 < S by linarith) U true = g.2 ∧
      ‖z‖ ≤ neckParticularConstant χ α*(1+S)^2*(‖q‖+‖g‖) ∧
      FullNeckBound (show 0 < S by linarith) U (neckParticularConstant χ α*(1+S)^2*(‖q‖+‖g‖)) := by
  refine ⟨(fullNeckParticularSolutionCLM χ hS hα0 hα1 (q,g)).1,(fullNeckParticularSolutionCLM χ hS hα0 hα1 (q,g)).2,
    fun t θ => ?_,?_,?_,?_,FullNeckBound.of_height (le_neckParticular_height (norm_nonneg q) (norm_nonneg g)
      (norm_fullNeckParticularJetCLM_apply_le χ hS hα0 hα1 (q,g)))⟩
  · have h := fullNeckParticularSolutionCLM_equation χ hS hα0 hα1 (q,g) t θ
    simpa only [realCirclePair,Nat.cast_one] using h
  · exact fullNeckParticularSolutionCLM_first_gauge χ hS hα0 hα1 (q,g) false
  · exact fullNeckParticularSolutionCLM_first_gauge χ hS hα0 hα1 (q,g) true
  · have h := norm_fullNeckParticularCorrectionCLM_apply_le χ hS (α := α) (q,(0 : ℝ × ℝ))
    have h0 : ‖(q,(0 : ℝ × ℝ))‖ = ‖q‖ := by rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg q)]
    rw [h0] at h
    exact le_neckParticular_coefficient hS (norm_nonneg q) (norm_nonneg g) h

/-- **lem:neckpart, half neck.** The height is invariant under `φ ↦ π - φ`, which contains the Neumann condition on the sides. -/
theorem neckpart_half (χ : ForceProfileCutoff) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {S : ℝ} (hS : 1 ≤ S)
    (q : HalfAngularSource S α) (g : ℝ) :
    ∃ (U : neckAngularInvariantJetSubmodule (show 0 ≤ S by linarith) α) (z : ℝ),
      (∀ p : HalfAngularCylinder S, neckCompatibleJacobiSlice U.val p.1 (p.2.val : AddCircle (2*Real.pi))-
        halfCoreSource χ p.1.val*(z*Real.sin p.2.val) = values q p) ∧
      (∀ (t : Icc (-S) S) (right : Bool), HasDerivAt
        (fun θ : ℝ => values U.val.val.1 (t,(θ : AddCircle (2*Real.pi)))) 0 (neckNeumannSideAngle right)) ∧
      halfNeckGauge (show 0 < S by linarith) U.val = g ∧
      |z| ≤ neckParticularConstant χ α*(1+S)^2*(‖q‖+|g|) ∧
      HalfNeckBound (show 0 < S by linarith) U (neckParticularConstant χ α*(1+S)^2*(‖q‖+|g|)) := by
  refine ⟨⟨halfNeckParticularJet χ hS hα0 hα1 q g,(mem_neckAngularInvariantJetSubmodule_iff _ _ _).mpr
      (halfNeckParticularJet_angularInvariant χ hS hα0 hα1 q g)⟩,halfNeckParticularCoefficient χ hS q,fun p => ?_,
    halfNeckParticularJet_side_derivative χ hS hα0 hα1 q g,halfNeckSineWaistIntegral_eq_gauge χ hS hα0 hα1 q g,?_,
    HalfNeckBound.of_height (le_neckParticular_height (norm_nonneg q) (abs_nonneg g) (norm_halfNeckParticularJet_le χ hS hα0 hα1 q g))⟩
  · have h := halfNeckParticularJet_coordinate_equation χ hS hα0 hα1 q g p
    rw [circleFirstSine_real,mul_assoc] at h
    exact h
  · refine le_neckParticular_coefficient hS (norm_nonneg q) (abs_nonneg g) ((abs_halfNeckParticularCoefficient_le χ hS q).trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) Real.pi_pos.le) (norm_nonneg q)


end Steklov.Realization.Analytic.Neck



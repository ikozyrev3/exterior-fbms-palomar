module

public import SteklovLean.Realization.Analytic.NeckAngularNeumannProjection
public import SteklovLean.Realization.Analytic.NeckGaugedFullSource
public import SteklovLean.Realization.Analytic.NeckHalfFirstReflection
public import SteklovLean.Realization.Analytic.NeckHalfSourceExtension

@[expose] public section

/-! Actual Neumann particular field for an arbitrary half-cylinder source.
The half-interval compatible trace carrier and exact article waist gauge adapter remain separate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set

def halfNeckParticularData {S : ℝ} {α : ℝ≥0} (q : HalfAngularSource S α) (g : ℝ) : NeckSourceGaugeData S α :=
  ((halfNeckSourceExtensionCLM S α q,(0,g)),(0,0))

def halfNeckParticularJet (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : HalfAngularSource S α) (g : ℝ) :
    NeckC2HolderJet (show 0 ≤ S by linarith) α :=
  neckAngularNeumannProjectionCLM (show 0 ≤ S by linarith) α
    (gaugedFullSourceCompatibleCLM χ hS hα0 hα1 (halfNeckParticularData q g))

def halfNeckParticularCoefficient (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S) {α : ℝ≥0}
    (q : HalfAngularSource S α) : ℝ :=
  jointFirstSourceCoefficient χ (show 0 < S by linarith) (halfNeckSourceExtensionCLM S α q) true/2

theorem halfNeck_symmetrized_first_equation {j k p a b c d q : ℝ}
    (h0 : j-p*(a*c+b*d) = q) (h1 : k-p*(-a*c+b*d) = q) :
    (1/2 : ℝ)*(j+k)-(2*p)*(b/2)*d = q := by linarith

theorem halfNeckParticularJet_coordinate_equation (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : HalfAngularSource S α) (g : ℝ)
    (p : HalfAngularCylinder S) :
    neckCompatibleJacobiSlice (halfNeckParticularJet χ hS hα0 hα1 q g) p.1 (p.2.val : AddCircle (2*Real.pi))-
      halfCoreSource χ p.1.val*halfNeckParticularCoefficient χ hS q*
        circleSine (2*Real.pi) 1 (p.2.val : AddCircle (2*Real.pi)) = values q p := by
  let x := halfNeckParticularData q g
  let U := gaugedFullSourceCompatibleCLM χ hS hα0 hα1 x
  let z := halfNeckInclusion S p
  have he := congrArg (fun f : AngularSource S α => values f z)
    (neckAngularNeumannProjectionCLM_jacobi (show 0 ≤ S by linarith) hα1.le U)
  have he' : neckCompatibleJacobiSlice (neckAngularNeumannProjectionCLM (show 0 ≤ S by linarith) α U) z.1 z.2 =
      (1/2 : ℝ)*(neckCompatibleJacobiSlice U z.1 z.2+
        neckCompatibleJacobiSlice U z.1 ((Real.pi : AddCircle (2*Real.pi))-z.2)) := by
    exact he
  have h0 := gaugedFullSourceCompatibleCLM_coordinate_equation χ hS hα0 hα1 x z.1 z.2
  have h1 := gaugedFullSourceCompatibleCLM_coordinate_equation χ hS hα0 hα1 x z.1 ((Real.pi : AddCircle (2*Real.pi))-z.2)
  rw [realCircleFirstPair_reflection] at h1
  have hq0 : values x.1.1 z = values q p := by
    change values q (halfNeckFold S (halfNeckInclusion S p)) = _
    rw [halfNeckFold_inclusion]
  have hq1 : values x.1.1 (z.1,(Real.pi : AddCircle (2*Real.pi))-z.2) = values q p := by
    change values q (halfNeckFold S (neckAngularReflectionPoint S (halfNeckInclusion S p))) = _
    rw [halfNeckFold_reflection,halfNeckFold_inclusion]
  rw [hq0] at h0
  rw [hq1] at h1
  unfold realCirclePair at h0
  change neckCompatibleJacobiSlice (neckAngularNeumannProjectionCLM (show 0 ≤ S by linarith) α U) z.1 z.2-
    (2*fullCoreSource χ z.1.val)*(jointFirstSourceCoefficient χ (show 0 < S by linarith) x.1.1 true/2)*
      circleSine (2*Real.pi) 1 z.2 = _
  rw [he']
  simp only [Nat.cast_one] at h0
  exact halfNeck_symmetrized_first_equation h0 h1

theorem halfNeckParticularJet_side_derivative (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : HalfAngularSource S α) (g : ℝ)
    (s : Icc (-S) S) (right : Bool) :
    HasDerivAt (fun θ : ℝ => values (halfNeckParticularJet χ hS hα0 hα1 q g).val.1
      (s,(θ : AddCircle (2*Real.pi)))) 0 (neckNeumannSideAngle right) :=
  neckAngularNeumannProjectionCLM_side_derivative (show 0 ≤ S by linarith) α _ s right

theorem norm_halfNeckParticularData {S : ℝ} {α : ℝ≥0} (q : HalfAngularSource S α) (g : ℝ) :
    ‖halfNeckParticularData q g‖ = max ‖q‖ |g| := by
  change max (max ‖halfNeckSourceExtensionCLM S α q‖ (max ‖(0 : ℝ)‖ ‖g‖)) (max ‖(0 : ℝ)‖ ‖(0 : ℝ)‖) = _
  simp only [norm_halfNeckSourceExtension_apply,norm_zero,Real.norm_eq_abs,max_self,
    max_eq_right (abs_nonneg g),max_eq_left (le_max_of_le_left (norm_nonneg q))]

theorem norm_halfNeckParticularJet_le (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (q : HalfAngularSource S α) (g : ℝ) :
    ‖halfNeckParticularJet χ hS hα0 hα1 q g‖ ≤
      (gaugedFullSourceUniformConstant χ α*(1+S)^2)*max ‖q‖ |g| := by
  have h := (norm_neckAngularNeumannProjectionCLM_apply_le (show 0 ≤ S by linarith) α
    (gaugedFullSourceCompatibleCLM χ hS hα0 hα1 (halfNeckParticularData q g))).trans
      (norm_gaugedFullSourceCompatibleCLM_uniform_le χ hS hα0 hα1 (halfNeckParticularData q g))
  simpa only [norm_halfNeckParticularData] using! h


theorem abs_halfNeckParticularCoefficient_le (χ : ForceProfileCutoff) {S : ℝ} (hS : 1 ≤ S)
    {α : ℝ≥0} (q : HalfAngularSource S α) :
    |halfNeckParticularCoefficient χ hS q| ≤ 8*Real.pi*‖q‖ := by
  have h := gaugedFullSourceCompatibleCLM_source_coefficient_bound χ hS (halfNeckParticularData q 0)
  simp only [norm_halfNeckParticularData,abs_zero,max_eq_left (norm_nonneg q)] at h
  have hb : |jointFirstSourceCoefficient χ (show 0 < S by linarith) (halfNeckSourceExtensionCLM S α q) true| ≤ 16*Real.pi*‖q‖ :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans h
  unfold halfNeckParticularCoefficient
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end Steklov.Realization.Analytic.Neck

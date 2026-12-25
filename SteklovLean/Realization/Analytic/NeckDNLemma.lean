module

public import SteklovLean.Realization.Analytic.NeckCompatibleDirichletProblem
public import SteklovLean.Realization.Analytic.NeckCompatibleProjectedComparison
public import SteklovLean.Realization.Analytic.NeckHalfCompatibleDirichletProblem
public import SteklovLean.Realization.Analytic.NeckHalfMeanZeroDtN
public import SteklovLean.Realization.Analytic.NeckHalfNonconstantIntrinsicEquation
public import SteklovLean.Realization.Analytic.NeckMeanZeroDtN
public import SteklovLean.Realization.Analytic.NeckParticularLemma
public import SteklovLean.Realization.Analytic.NeckZeroDataUniqueness

@[expose] public section

/-! **lem:neckDN**: homogeneous neck solutions with zero gauges, the first-mode core sources being allowed. The map from the
nonconstant end values to the outgoing end derivatives is `|∂_φ| ⊕ |∂_φ| + E` with `‖E‖ ≤ C (1+S) e^{-2S}`; all nonconstant end values
are attained; a solution is determined by its end values, without any condition on its radial mode. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Interface Set
local instance localInstance_dc797491_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The necks are long: `S ≥ neckDNThreshold`, a universal number. -/
def neckDNThreshold : ℝ := max firstDNThreshold zeroNonresonanceThreshold

theorem firstDNThreshold_le_neckDN {S : ℝ} (hS : neckDNThreshold ≤ S) : firstDNThreshold ≤ S := (le_max_left _ _).trans hS

theorem neckDN_one_lt {S : ℝ} (hS : neckDNThreshold ≤ S) : 1 < S := firstDNThreshold_one_lt.trans_le (firstDNThreshold_le_neckDN hS)

theorem neckDN_pos {S : ℝ} (hS : neckDNThreshold ≤ S) : 0 < S := zero_lt_one.trans (neckDN_one_lt hS)

theorem neckDN_nonresonant {S : ℝ} (hS : neckDNThreshold ≤ S) : sharpField S ≠ 0 :=
  (sharpField_pos_of_long_neck ((le_max_right _ _).trans hS)).ne'

/-- Homogeneous solutions on a full neck: `ℒ_cat U = p_F (z₁ cos φ + z₂ sin φ)` with zero gauges. -/
structure IsFullNeckHomogeneous (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α)
    (z : ℝ × ℝ) : Prop where
  equation : ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ θ, neckCompatibleJacobiSlice U t θ =
    fullCoreSource χ t.val*(z.1*circleCosine (2*Real.pi) 1 θ+z.2*circleSine (2*Real.pi) 1 θ)
  gauge : ∀ sine : Bool, fullNeckGauge hS U sine = 0

/-- Homogeneous solutions on a half neck: `ℒ_cat U = z p_H sin φ` with zero gauge and the Neumann condition on the sides. -/
structure IsHalfNeckHomogeneous (χ : ForceProfileCutoff) {S : ℝ} (hS : 0 < S) {α : ℝ≥0}
    (U : neckAngularInvariantJetSubmodule hS.le α) (z : ℝ) : Prop where
  equation : ∀ t : Icc (-S) S, t.val ∈ Ioo (-S) S → ∀ x : NeckHalfAngle,
    neckCompatibleJacobiSlice U.val t (x.val : AddCircle (2*Real.pi)) = halfCoreSource χ t.val*(z*Real.sin x.val)
  gauge : halfNeckGauge hS U.val = 0

theorem fullNeckGauge_eq_moment {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (sine : Bool) :
    fullNeckGauge hS U sine = 2*neckMomentContinuation hS.le U.val.1 sine 1 0 := by
  have h := neckMomentContinuation_on_interval hS.le U.val.1 sine 1 ⟨0,by linarith,hS.le⟩
  exact congrArg (fun x : ℝ => 2*x) h.symm

set_option maxHeartbeats 800000 in
/-- **lem:neckDN, uniqueness on a full neck.** -/
theorem IsFullNeckHomogeneous.unique {χ : ForceProfileCutoff} {S : ℝ} (hS : neckDNThreshold ≤ S) {α : ℝ≥0}
    {U V : NeckC2HolderJet (neckDN_pos hS).le α} {z w : ℝ × ℝ} (hU : IsFullNeckHomogeneous χ (neckDN_pos hS) U z)
    (hV : IsFullNeckHomogeneous χ (neckDN_pos hS) V w)
    (h : ∀ right θ, values U.val.1 (cylinderEndpoint (neckDN_pos hS) right,θ) =
      values V.val.1 (cylinderEndpoint (neckDN_pos hS) right,θ)) : U = V ∧ z = w := by
  have h0 := compatible_zero_of_zero_data χ (neckDN_one_lt hS) (neckDN_nonresonant hS) (U-V) (z.1-w.1) (z.2-w.2)
    (by
      intro t ht θ
      have h1 := hU.equation t ht θ
      have h2 := hV.equation t ht θ
      rw [neckCompatibleJacobiSlice_sub,ContinuousMap.sub_apply,h1,h2]
      simp only [realCirclePair,Nat.cast_one]
      ring)
    (by
      intro sine
      have h1 := (fullNeckGauge_eq_moment (neckDN_pos hS) U sine).symm.trans (hU.gauge sine)
      have h2 := (fullNeckGauge_eq_moment (neckDN_pos hS) V sine).symm.trans (hV.gauge sine)
      have h3 := neckMomentContinuation_sub (neckDN_pos hS).le U.val.1 V.val.1 sine 1 0
      exact h3.trans (by linarith))
    (fun θ => sub_eq_zero.mpr (h false θ)) (fun θ => sub_eq_zero.mpr (h true θ))
  exact ⟨sub_eq_zero.mp h0.2.2,Prod.ext (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2.1)⟩

set_option maxHeartbeats 800000 in
/-- A half neck solution is a full neck solution, invariant under `φ ↦ π - φ`. -/
theorem IsHalfNeckHomogeneous.full {χ : ForceProfileCutoff} {S : ℝ} {hS : 0 < S} {α : ℝ≥0}
    {U : neckAngularInvariantJetSubmodule hS.le α} {z : ℝ} (hU : IsHalfNeckHomogeneous χ hS U z) :
    IsFullNeckHomogeneous χ hS U.val (0,2*z) := by
  have hR := (mem_neckAngularInvariantJetSubmodule_iff hS.le α U.val).mp U.property
  constructor
  · intro t ht θ
    have hJ (φ : AddCircle (2*Real.pi)) : neckCompatibleJacobiSlice U.val t ((Real.pi : AddCircle (2*Real.pi))-φ) =
        neckCompatibleJacobiSlice U.val t φ := congrArg (fun V : NeckC2HolderJet hS.le α => neckCompatibleJacobiSlice V t φ) hR
    have he : neckCompatibleJacobiSlice U.val t θ = halfCoreSource χ t.val*(z*circleSine (2*Real.pi) 1 θ) := by
      obtain ⟨x,hx|hx⟩ := exists_halfAngle_or_reflection θ
      · rw [← hx,circleFirstSine_real]
        exact hU.equation t ht x
      · rw [← hx,hJ,circleFirstSine_reflection,circleFirstSine_real]
        exact hU.equation t ht x
    rw [he]
    unfold halfCoreSource
    ring
  · intro sine
    let F := neckSourceAngularSliceCLM α ⟨0,by linarith,hS.le⟩ U.val.val.1
    have hF : ∀ θ, F ((Real.pi : AddCircle (2*Real.pi))-θ) = F θ := fun θ =>
      congrArg (fun V : NeckC2HolderJet hS.le α => values V.val.1 (⟨0,by linarith,hS.le⟩,θ)) hR
    change 2*continuousAngularMomentCLM sine 1 F = 0
    cases sine
    · have he : halfReflectedCircleMap F = F := by ext θ; exact hF θ
      have hm := first_cosine_moment_halfReflection F
      rw [he] at hm
      linarith only [hm]
    · exact (first_sine_coefficient_eq_half_integral F hF).trans hU.gauge

set_option maxHeartbeats 800000 in
/-- **lem:neckDN, uniqueness on a half neck.** -/
theorem IsHalfNeckHomogeneous.unique {χ : ForceProfileCutoff} {S : ℝ} (hS : neckDNThreshold ≤ S) {α : ℝ≥0}
    {U V : neckAngularInvariantJetSubmodule (neckDN_pos hS).le α} {z w : ℝ} (hU : IsHalfNeckHomogeneous χ (neckDN_pos hS) U z)
    (hV : IsHalfNeckHomogeneous χ (neckDN_pos hS) V w)
    (h : ∀ right (x : NeckHalfAngle), values U.val.val.1 (cylinderEndpoint (neckDN_pos hS) right,(x.val : AddCircle (2*Real.pi))) =
      values V.val.val.1 (cylinderEndpoint (neckDN_pos hS) right,(x.val : AddCircle (2*Real.pi)))) : U = V ∧ z = w := by
  have hinv (W : neckAngularInvariantJetSubmodule (neckDN_pos hS).le α) (t : Icc (-S) S) (φ : AddCircle (2*Real.pi)) :
      values W.val.val.1 (t,(Real.pi : AddCircle (2*Real.pi))-φ) = values W.val.val.1 (t,φ) :=
    congrArg (fun V : NeckC2HolderJet (neckDN_pos hS).le α => values V.val.1 (t,φ))
      ((mem_neckAngularInvariantJetSubmodule_iff (neckDN_pos hS).le α W.val).mp W.property)
  have h0 := hU.full.unique hS hV.full (by
    intro right θ
    obtain ⟨x,hx|hx⟩ := exists_halfAngle_or_reflection θ
    · rw [← hx]
      exact h right x
    · rw [← hx]
      exact (hinv U _ _).trans ((h right x).trans (hinv V _ _).symm))
  have h2 : 2*z = 2*w := congrArg Prod.snd h0.2
  exact ⟨Subtype.ext h0.1,by linarith⟩

set_option maxHeartbeats 1600000 in
/-- **lem:neckDN, full neck.** `E` is the error operator between the spaces `(T²₀)² → (T¹₀)²`. For every pair `p` of nonconstant end
values there is a homogeneous solution with these values, it is unique, its outgoing derivatives are `(|∂_φ| ⊕ |∂_φ| + E) p`, and it
is bounded by `p`. The constants depend only on `χ` and `α`. -/
theorem neckDN_full (χ : ForceProfileCutoff) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {S : ℝ} (hS : neckDNThreshold ≤ S) :
    ∃ E : (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] (CircleMeanZeroC1Jet α × CircleMeanZeroC1Jet α),
      ‖E‖ ≤ nonconstantDirichletErrorConstant*(1+S)*Real.exp (-2*S) ∧
      ∀ p : CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α, ∃ (U : NeckC2HolderJet (neckDN_pos hS).le α) (z : ℝ × ℝ),
        IsFullNeckHomogeneous χ (neckDN_pos hS) U z ∧
        (∀ θ, values U.val.1 (cylinderEndpoint (neckDN_pos hS) false,θ) = p.1.val.val.1 θ) ∧
        (∀ θ, values U.val.1 (cylinderEndpoint (neckDN_pos hS) true,θ) = p.2.val.val.1 θ) ∧
        neckC2NormalTraceCLM (neckDN_pos hS) α false U = (meanZeroAbsDerivativeCLM hα0 hα1 p.1+(E p).1).val ∧
        neckC2NormalTraceCLM (neckDN_pos hS) α true U = (meanZeroAbsDerivativeCLM hα0 hα1 p.2+(E p).2).val ∧
        ‖U‖ ≤ nonconstantCompatibleBound χ α*‖p‖ ∧ ‖z‖ ≤ 32*Real.pi^2*Real.exp (-S)*‖p‖ ∧
        ∀ V w, IsFullNeckHomogeneous χ (neckDN_pos hS) V w →
          (∀ θ, values V.val.1 (cylinderEndpoint (neckDN_pos hS) false,θ) = p.1.val.val.1 θ) →
          (∀ θ, values V.val.1 (cylinderEndpoint (neckDN_pos hS) true,θ) = p.2.val.val.1 θ) → V = U ∧ w = z := by
  have hS1 := firstDNThreshold_le_neckDN hS
  refine ⟨meanZeroDtNErrorCLM χ hS1 hα0 hα1,norm_meanZeroDtNErrorCLM_le χ hS1 hα0 hα1,fun p => ?_⟩
  have hp := nonconstantCompatibleCLM_solves_dirichlet_problem χ hS1 hα0 hα1 p.1.val p.2.val
    ((mem_circleMeanZeroC2Submodule_iff p.1.val).mp p.1.property) ((mem_circleMeanZeroC2Submodule_iff p.2.val).mp p.2.property)
  have hD := DFunLike.congr_fun (meanZeroDtNCLM_eq_principal_add_error χ hS1 (α := α) hα0 hα1) p
  have hsol : IsFullNeckHomogeneous χ (neckDN_pos hS) (nonconstantCompatibleCLM χ hS1 hα0 hα1 (p.1.val,p.2.val))
      (nonconstantFirstSourceCoefficient χ S p.1.val p.2.val false,nonconstantFirstSourceCoefficient χ S p.1.val p.2.val true) := by
    constructor
    · intro t ht θ
      have h := compatibleProjectedDirichletProblem_coordinate hp t ht θ
      simpa only [realCirclePair,Nat.cast_one] using h
    · intro sine
      have h := hp.2.2.2.1 sine
      exact (fullNeckGauge_eq_moment (neckDN_pos hS) _ sine).trans (by rw [h,mul_zero])
  have hz (sine : Bool) : |nonconstantFirstSourceCoefficient χ S p.1.val p.2.val sine| ≤ 32*Real.pi^2*Real.exp (-S)*‖p‖ := by
    have h1 := nonconstantFirstSourceCoefficient_bound χ hS1 hα1.le p.1.val p.2.val sine
    have h2 : ‖p.1.val‖+‖p.2.val‖ ≤ 2*‖p‖ := by linarith [norm_fst_le p,norm_snd_le p,show ‖p.1.val‖ = ‖p.1‖ from rfl,
      show ‖p.2.val‖ = ‖p.2‖ from rfl]
    calc _ ≤ 16*Real.pi^2*(‖p.1.val‖+‖p.2.val‖)*Real.exp (-S) := h1
      _ ≤ 16*Real.pi^2*(2*‖p‖)*Real.exp (-S) := by gcongr
      _ = _ := by ring
  refine ⟨nonconstantCompatibleCLM χ hS1 hα0 hα1 (p.1.val,p.2.val),
    (nonconstantFirstSourceCoefficient χ S p.1.val p.2.val false,nonconstantFirstSourceCoefficient χ S p.1.val p.2.val true),
    hsol,hp.2.2.2.2.1,hp.2.2.2.2.2,?_,?_,norm_nonconstantCompatibleCLM_apply_le χ hS1 hα0 hα1 (p.1.val,p.2.val),
    max_le (hz false) (hz true),fun V w hV hl hr => hV.unique hS hsol ?_⟩
  · exact congrArg (fun q : CircleMeanZeroC1Jet α × CircleMeanZeroC1Jet α => q.1.val) hD
  · exact congrArg (fun q : CircleMeanZeroC1Jet α × CircleMeanZeroC1Jet α => q.2.val) hD
  · intro right θ
    cases right
    · exact (hl θ).trans (hp.2.2.2.2.1 θ).symm
    · exact (hr θ).trans (hp.2.2.2.2.2 θ).symm

theorem IsHalfNeckHomogeneous.of_problem {χ : ForceProfileCutoff} {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {f g : HalfNeumannC2Jet α}
    {U : neckAngularInvariantJetSubmodule hS.le α} {z : ℝ} (h : HalfCompatibleProjectedDirichletProblem χ hS f g U z) :
    IsHalfNeckHomogeneous χ hS U z := by
  constructor
  · intro t ht x
    refine (halfCompatibleProjectedDirichletProblem_coordinate h t ht x).trans ?_
    rw [circleFirstSine_real,mul_assoc]
  · unfold HalfCompatibleProjectedDirichletProblem at h
    exact h.2.2.2.1

theorem halfProblem_endpoint {χ : ForceProfileCutoff} {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {f g : HalfNeumannC2Jet α}
    {U : neckAngularInvariantJetSubmodule hS.le α} {z : ℝ} (h : HalfCompatibleProjectedDirichletProblem χ hS f g U z) :
    (∀ x : NeckHalfAngle, values U.val.val.1 (cylinderEndpoint hS false,(x.val : AddCircle (2*Real.pi))) = f.val.val.1 x) ∧
    (∀ x : NeckHalfAngle, values U.val.val.1 (cylinderEndpoint hS true,(x.val : AddCircle (2*Real.pi))) = g.val.val.1 x) := by
  unfold HalfCompatibleProjectedDirichletProblem at h
  exact h.2.2.2.2

theorem norm_projection_le {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0} (V : NeckC2HolderJet hS α) {b c m n : ℝ} (hb : 0 ≤ b)
    (hV : ‖V‖ ≤ b*m) (hm : m ≤ c*n) : ‖neckAngularInvariantProjectionCLM hS α V‖ ≤ b*(c*n) :=
  ((norm_neckAngularInvariantProjectionCLM_apply_le hS α V).trans hV).trans (mul_le_mul_of_nonneg_left hm hb)

set_option maxHeartbeats 1600000 in
/-- The height on the half neck is bounded by its end values, uniformly in `S`. -/
theorem norm_halfNonconstantCompatibleCLM_le (χ : ForceProfileCutoff) {S : ℝ} (hS : firstDNThreshold ≤ S) {α : ℝ≥0}
    (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (p : HalfNeumannC2Jet α × HalfNeumannC2Jet α) :
    ‖halfNonconstantCompatibleCLM χ hS hα0 hα1 p‖ ≤ nonconstantCompatibleBound χ α*(halfNeumannC2ExtensionConstant*‖p‖) :=
  norm_projection_le (zero_le_one.trans (firstDNThreshold_one_le.trans hS))
    (nonconstantCompatibleCLM χ hS hα0 hα1 (halfNeumannBoundaryExtensionCLM α p)) ((norm_nonneg _).trans (norm_nonconstantCompatibleCLM_le χ hS hα0 hα1))
    (norm_nonconstantCompatibleCLM_apply_le χ hS hα0 hα1 (halfNeumannBoundaryExtensionCLM α p))
    (norm_halfNeumannBoundaryExtensionCLM_apply_le α p)

set_option maxHeartbeats 1600000 in
/-- **lem:neckDN, half neck.** The spaces are those with the Neumann condition at `φ = ±π/2`; `|∂_φ|` is given by the frequencies
of the basis `1, cos 2nφ, sin (2n+1)φ` (`halfMeanZeroPrincipalEndCLM_fourier_value`). -/
theorem neckDN_half (χ : ForceProfileCutoff) {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {S : ℝ} (hS : neckDNThreshold ≤ S) :
    ∃ E : (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ] (HalfMeanZeroC1Jet α × HalfMeanZeroC1Jet α),
      ‖E‖ ≤ halfNeumannC2ExtensionConstant*(nonconstantDirichletErrorConstant*(1+S)*Real.exp (-2*S)) ∧
      ∀ p : HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α,
      ∃ (U : neckAngularInvariantJetSubmodule (neckDN_pos hS).le α) (z : ℝ),
        IsHalfNeckHomogeneous χ (neckDN_pos hS) U z ∧
        (∀ x : NeckHalfAngle, values U.val.val.1 (cylinderEndpoint (neckDN_pos hS) false,(x.val : AddCircle (2*Real.pi))) =
          p.1.val.val.val.1 x) ∧
        (∀ x : NeckHalfAngle, values U.val.val.1 (cylinderEndpoint (neckDN_pos hS) true,(x.val : AddCircle (2*Real.pi))) =
          p.2.val.val.val.1 x) ∧
        (∀ right : Bool, neckHalfC1NormalTraceCLM (neckDN_pos hS) α right U =
          (halfMeanZeroPrincipalEndCLM hα0 hα1 right p+(if right then (E p).2 else (E p).1)).val) ∧
        ‖U‖ ≤ nonconstantCompatibleBound χ α*(halfNeumannC2ExtensionConstant*‖p‖) ∧
        |z| ≤ 16*Real.pi^2*halfNeumannC2ExtensionConstant*Real.exp (-S)*‖p‖ ∧
        ∀ V w, IsHalfNeckHomogeneous χ (neckDN_pos hS) V w →
          (∀ x : NeckHalfAngle, values V.val.val.1 (cylinderEndpoint (neckDN_pos hS) false,(x.val : AddCircle (2*Real.pi))) =
            p.1.val.val.val.1 x) →
          (∀ x : NeckHalfAngle, values V.val.val.1 (cylinderEndpoint (neckDN_pos hS) true,(x.val : AddCircle (2*Real.pi))) =
            p.2.val.val.val.1 x) → V = U ∧ w = z := by
  have hS1 := firstDNThreshold_le_neckDN hS
  refine ⟨halfMeanZeroDtNErrorCLM χ hS1 hα0 hα1,norm_halfMeanZeroDtNErrorCLM_le χ hS1 hα0 hα1,fun p => ?_⟩
  have hp := halfMeanZeroCompatibleCLM_solves_dirichlet_problem χ hS1 hα0 hα1 p
  have hsol := IsHalfNeckHomogeneous.of_problem (hS := neckDN_pos hS) hp
  have hend := halfProblem_endpoint (hS := neckDN_pos hS) hp
  have he : 0 ≤ halfNeumannC2ExtensionConstant := by unfold halfNeumannC2ExtensionConstant; positivity
  refine ⟨halfMeanZeroCompatibleCLM χ hS1 hα0 hα1 p,halfNonconstantFirstSourceCoefficient χ S p.1.val p.2.val,
    hsol,hend.1,hend.2,?_,?_,?_,fun V w hV hl hr => hV.unique hS hsol ?_⟩
  · intro right
    have h := DFunLike.congr_fun (halfMeanZeroNormalTraceCLM_eq_principal_add_error χ hS1 (α := α) hα0 hα1 right) p
    cases right <;> exact congrArg Subtype.val h
  · exact norm_halfNonconstantCompatibleCLM_le χ hS1 hα0 hα1 (p.1.val,p.2.val)
  · have h1 := halfNonconstantFirstSourceCoefficient_bound χ hS1 hα1.le p.1.val p.2.val
    have h2 : ‖p.1.val‖+‖p.2.val‖ ≤ 2*‖p‖ := by linarith [norm_fst_le p,norm_snd_le p,show ‖p.1.val‖ = ‖p.1‖ from rfl,
      show ‖p.2.val‖ = ‖p.2‖ from rfl]
    calc _ ≤ (8*Real.pi^2*halfNeumannC2ExtensionConstant)*(‖p.1.val‖+‖p.2.val‖)*Real.exp (-S) := h1
      _ ≤ (8*Real.pi^2*halfNeumannC2ExtensionConstant)*(2*‖p‖)*Real.exp (-S) := by gcongr
      _ = _ := by ring
  · intro right x
    cases right
    · exact (hl x).trans (hend.1 x).symm
    · exact (hr x).trans (hend.2 x).symm

end Steklov.Realization.Analytic.Neck



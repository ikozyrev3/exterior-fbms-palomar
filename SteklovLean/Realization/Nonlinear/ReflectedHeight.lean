module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.BrokenReflectionAction
public import SteklovLean.Realization.Analytic.GenusZeroReflections

@[expose] public section

/-! **The reflected height exists, with a bound.** The radii `κ` of the height norms of the sheets need not be symmetric, so a reflection need not preserve the norm. But it commutes with `𝒜₀` and does not increase the norm of the data; hence the reflection of `x` has norm at most `‖𝒜₀⁻¹‖ ‖𝒜₀‖ ‖x‖`. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Set Filter Interface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_370d1a29_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem norm_halfSourceNeg_le (α : ℝ≥0) (q : Source NeckHalfAngle α) : ‖halfSourceNegCLM α q‖ ≤ ‖q‖ := norm_nonexpandingSourcePullback_le halfAngleNegMap halfAngleNeg_isometry.lipschitzWith q

theorem norm_halfNeg_le (f : BoundedContinuousFunction NeckHalfAngle ℝ) : ‖halfNegCLM f‖ ≤ ‖f‖ :=
  (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm (halfAngleNeg x)

theorem norm_halfSourceTo_le {S S' : ℝ} (h : S' = S) (α : ℝ≥0) (q : HalfAngularSource S' α) : ‖halfSourceTo h α q‖ ≤ ‖q‖ := by
  subst h
  exact norm_nonexpandingSourcePullback_le (halfNeckNegMap _) (halfNeckNegMap_isometry _).lipschitzWith q

theorem norm_halfC2Neg_le (α : ℝ≥0) (F : HalfNeumannC2Jet α) : ‖halfC2NegCLM α F‖ ≤ ‖F‖ := by
  have a1 : ‖halfNegCLM F.val.val.1‖ ≤ ‖F.val.val‖ := (norm_halfNeg_le _).trans (norm_fst_le _)
  have a2 : ‖-halfNegCLM F.val.val.2.1‖ ≤ ‖F.val.val‖ := (norm_neg _).trans_le ((norm_halfNeg_le _).trans ((norm_fst_le _).trans (norm_snd_le _)))
  have a3 : ‖halfSourceNegCLM α F.val.val.2.2‖ ≤ ‖F.val.val‖ := (norm_halfSourceNeg_le α _).trans ((norm_snd_le _).trans (norm_snd_le _))
  exact max_le a1 (max_le a2 a3)

theorem norm_halfC1Neg_le (α : ℝ≥0) (F : HalfNeumannC1Jet α) : ‖halfC1NegCLM α F‖ ≤ ‖F‖ := by
  have a1 : ‖halfNegCLM F.val.val.1‖ ≤ ‖F.val.val‖ := (norm_halfNeg_le _).trans (norm_fst_le _)
  have a2 : ‖-halfSourceNegCLM α F.val.val.2‖ ≤ ‖F.val.val‖ := (norm_neg _).trans_le ((norm_halfSourceNeg_le α _).trans (norm_snd_le _))
  exact max_le a1 a2

theorem norm_sourceReflect_le {ι : Type*} {a : ℝ} (D : SheetSourceData ι a) (c : ℝ)
    (hD : ∀ p : FilledCylinder a, p ∈ sheetClosedDomain D.τ D.c D.Sh → cylReflect c p ∈ sheetClosedDomain D.τ D.c D.Sh) (hρ : ∀ p : FilledCylinder a, D.ρ (cylReflect c p) = D.ρ p) (q : D.Space) : ‖sourceReflect D c hD hρ q‖ ≤ ‖q‖ := by
  have h : ‖sourceReflect D c hD hρ‖ ≤ 1 := by
    unfold sourceReflect
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (ContinuousLinearMap.le_of_opNorm_le _ h q).trans_eq (one_mul _)

section broken
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {ς : EH → EH} {c : I → ℝ} {ςS : ∀ i, Fin (T i).β → Fin (T i).β}

/-- **The reflection does not increase the norm of the data.** -/
theorem norm_dataReflect_le (hr : IsBrokenReflection SH T eH ς c ςS) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p) (y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) :
    ‖dataReflect hr hρ y‖ ≤ ‖y‖ := by
  have n0 := norm_nonneg y
  have a1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have a2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
  have b1 : ‖y.1.2‖ ≤ ‖y‖ := (norm_snd_le _).trans a1
  have b2 : ‖y.1.2.2‖ ≤ ‖y‖ := (norm_snd_le _).trans b1
  have b3 : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le _).trans a2
  have c1 : ‖y.1.1‖ ≤ ‖y‖ := (norm_fst_le _).trans a1
  have c2 : ‖y.1.2.1‖ ≤ ‖y‖ := (norm_fst_le _).trans b1
  refine max_le (max_le c1 (max_le c2 (max_le ?_ ?_))) (max_le ?_ (max_le ?_ ?_))
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun e => ?_
    exact (norm_halfSourceTo_le (hr.length e) α (y.1.2.2.1 (ς e))).trans ((norm_le_pi_norm y.1.2.2.1 (ς e)).trans ((norm_fst_le _).trans b2))
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun e => ?_
    exact (norm_neg (y.1.2.2.2 (ς e))).trans_le ((norm_le_pi_norm y.1.2.2.2 (ς e)).trans ((norm_snd_le _).trans b2))
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun i => ?_
    refine (norm_sourceReflect_le (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src (c i) ((hr.sheet i).closed_reflect) (fun p => congrArg (· / filledDoublingScale (T i).d p.1.val) (hρ i p)) (y.2.1 i)).trans ?_
    exact (norm_le_pi_norm y.2.1 i).trans ((norm_fst_le _).trans a2)
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun j => ?_
    match j with
    | .inl k => exact (norm_le_pi_norm y.2.2.1 (.inl k)).trans ((norm_fst_le _).trans b3)
    | .inr k => exact (norm_halfC2Neg_le α (y.2.2.1 (.inr (endPerm ς k)))).trans ((norm_le_pi_norm y.2.2.1 (.inr (endPerm ς k))).trans ((norm_fst_le _).trans b3))
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun j => ?_
    match j with
    | .inl k => exact (norm_le_pi_norm y.2.2.2 (.inl k)).trans ((norm_snd_le _).trans b3)
    | .inr k => exact (norm_halfC1Neg_le α (y.2.2.2 (.inr (endPerm ς k)))).trans ((norm_le_pi_norm y.2.2.2 (.inr (endPerm ς k))).trans ((norm_snd_le _).trans b3))

variable {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {C Λ0 : ℝ} {K r1 Kκ : I → ℝ}

/-- **The reflected height exists and has norm at most `b a ‖x‖`**, `a` and `b` being the bounds of `𝒜₀` and of its inverse. -/
theorem exists_reflectedHeight (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {Kmax a b : ℝ} (hKmax : ∀ i, K i ≤ Kmax) (hinv : ReferenceSolvable hF hH T R α δ c0 χ eF eH C Λ0 Kmax b)
    {e : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (he : ∀ x y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y ↔ e x = y) (hb0 : 0 ≤ b) (ha : ∀ x, ‖e x‖ ≤ a * ‖x‖) (hb : ∀ y, ‖e.symm y‖ ≤ b * ‖y‖)
    (hr : IsBrokenReflection SH T eH ς c ςS) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p) (x : BrokenHeights hF hH T hR α δ) :
    ∃ x' : BrokenHeights hF hH T hR α δ, IsReflectedHeight hr x x' ∧ (∀ y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y → IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' (dataReflect hr hρ y)) ∧ ‖x'‖ ≤ b * (a * ‖x‖) := by
  have k : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH (e.symm (dataReflect hr hρ (e x))) (dataReflect hr hρ (e x)) := (he _ _).mpr (e.apply_symm_apply _)
  refine ⟨e.symm (dataReflect hr hρ (e x)), IsBrokenImage.isReflectedHeight h hKmax hinv hr hρ ((he x (e x)).mpr rfl) k, fun y hy => (he x y).mp hy ▸ k, (hb _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left ((norm_dataReflect_le hr hρ (e x)).trans (ha x)) hb0
end broken

/-- Every height has a reflection, of norm at most `q` times its norm, and `𝒜₀` commutes with the reflections. -/
def HasReflections (χ : ForceProfileCutoff) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (δ c0 : ℝ) {EF EH I J : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R)
    (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)
    {ς : J → EH → EH} {c : J → I → ℝ} {ςS : ∀ (_ : J) i, Fin (T i).β → Fin (T i).β} (hr : ∀ k, IsBrokenReflection SH T eH (ς k) (c k) (ςS k)) (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
    (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p) (q : ℝ) : Prop :=
  ∀ k, ∀ hρ : (∀ i p, 𝔯 i (cylReflect (c k i) p) = 𝔯 i p), ∀ x : BrokenHeights hF hH T hR α δ, ∃ x' : BrokenHeights hF hH T hR α δ, IsReflectedHeight (hr k) x x' ∧
    (∀ y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y → IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' (dataReflect (hr k) hρ y)) ∧ ‖x'‖ ≤ q * ‖x‖

/-- `𝒜₀` is an isomorphism with the bounds `a X` and `q`, and the heights have reflections with the bound `q a X`; for all scale functions, the second for the invariant ones. -/
def HasReflectedOperator (χ : ForceProfileCutoff) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (δ C K1 Λ0 c0 : ℝ) (N0 : ℕ) {EF EH I J : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (T : I → ReferenceSheet) {R : ℝ} (hR : 0 < R)
    (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)
    {ς : J → EH → EH} {c : J → I → ℝ} {ςS : ∀ (_ : J) i, Fin (T i).β → Fin (T i).β} (hr : ∀ k, IsBrokenReflection SH T eH (ς k) (c k) (ςS k)) (a : ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ (𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
    (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p) {X : ℝ} {K r1 : I → ℝ},
    IsReferenceScaleFamily T R C Λ0 K1 X N0 K r1 𝔯 → 0 ≤ X →
    (∃ e : BrokenHeights hF hH T hR α δ ≃L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, (∀ x y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y ↔ e x = y) ∧ (∀ x, ‖e x‖ ≤ a X * ‖x‖) ∧ ∀ y, ‖e.symm y‖ ≤ q * ‖y‖) ∧
    ∀ k, ∀ hρ : (∀ i p, 𝔯 i (cylReflect (c k i) p) = 𝔯 i p), ∀ x : BrokenHeights hF hH T hR α δ, ∃ x' : BrokenHeights hF hH T hR α δ, IsReflectedHeight (hr k) x x' ∧
      (∀ y, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y → IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' (dataReflect (hr k) hρ y)) ∧ ‖x'‖ ≤ q * (a X * ‖x‖)

theorem HasReflectedOperator.reflections {χ : ForceProfileCutoff} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {δ C K1 Λ0 c0 : ℝ} {N0 : ℕ} {EF EH I J : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R}
    {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}
    {ς : J → EH → EH} {c : J → I → ℝ} {ςS : ∀ (_ : J) i, Fin (T i).β → Fin (T i).β} {hr : ∀ k, IsBrokenReflection SH T eH (ς k) (c k) (ςS k)} {a : ℝ → ℝ} {q : ℝ} (h : HasReflectedOperator χ hα1 δ C K1 Λ0 c0 N0 T hR hF hH eF eH hr a q)
    {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} (h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p) {X : ℝ} {K r1 : I → ℝ}
    (hs : IsReferenceScaleFamily T R C Λ0 K1 X N0 K r1 𝔯) (hX : 0 ≤ X) : HasReflections χ hα1 δ c0 T hR hF hH eF eH hr 𝔯 h𝔯 (q * a X) := fun k hρ x =>
  ((h 𝔯 h𝔯 hs hX).2 k hρ x).imp fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans_eq (mul_assoc _ _ _).symm⟩

theorem exists_reflected_operator {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ (χ : ForceProfileCutoff) {EF EH I J : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (T : I → ReferenceSheet) {R Kκ q : ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
      {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} (hR : 0 < R) {ς : J → EH → EH} {c : J → I → ℝ} {ςS : ∀ (_ : J) i, Fin (T i).β → Fin (T i).β} (hr : ∀ k, IsBrokenReflection SH T eH (ς k) (c k) (ςS k)), 0 ≤ q →
      (∀ i j, filledDoublingA (T i).d + 1 ≤ ((T i).tF j).val) → (∀ i j, ((T i).tF j).val + 1 < filledDoublingT (T i).d + 12) → 4 * R * Kκ ≤ 1 →
      (∀ i, SheetHeightRadii (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) (T i).κ Kκ) → ReferenceSolvable hF hH T R α δ c0 χ eF eH C Λ0 (K1 * (1 + |Real.log R|) ^ N0) q →
      HasReflectedOperator χ hα1.le δ C K1 Λ0 c0 N0 T hR hF hH eF eH hr (fun X => neckOperatorConstant χ + A * X ^ N + 7) q := by
  refine (exists_reference_operator_of_solvable hα hα1 N0 hδ hδ1 hC hΛ0 hc0 hK1).elim fun A h => h.elim fun N h => ⟨A, N, h.1, ?_⟩
  intro χ EF EH I J _ _ _ SF SH T R Kκ q hF hH eF eH hR ς c ςS hr hq hfar htop hsmall hrad hinv 𝔯 h𝔯 X K r1 hs hX
  have hadm (i) : (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) Kκ :=
    ⟨hα, hα1, hδ, hδ1, hc0, hC, hΛ0, hs.one_le_K i, hs.r1_pos i, hs.r1_le i, hsmall, hfar i, htop i, hrad i, hs.scale i⟩
  refine (h.2 χ T hR hq hfar htop hsmall hrad hinv 𝔯 h𝔯 hs hX).elim fun e he => ⟨⟨e, he⟩, fun k hρ x => ?_⟩
  exact exists_reflectedHeight (Kκ := fun _ => Kκ) hadm hs.K_le_log hinv he.1 hq he.2.1 he.2.2 (hr k) hρ x

/-- **thm:reference for the doubling with genus zero, with the reflections of the heights**: the same radii `κ` serve for the operator and for the bound of the reflections. -/
theorem genusZero_reference_reflect (χ : ForceProfileCutoff) {α : ℝ≥0} {b : ℕ} (hb : 1 ≤ b) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∃ (A B : ℝ) (N n : ℕ) (A' : ℝ) (N' : ℕ), 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ A' ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2)
      (hR : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d)
      (hF : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
      (hH : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)),
      ∀ tF θF θH, ∀ hθ : ∀ j, (θH j : AddCircle (2 * Real.pi)) = articleRegularPolygonAngle b j,
        ∃ (κ : Bool → Fin 0 ⊕ Fin b → ℝ) (G : Bool → (Fin 0 ⊕ Fin b → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin b → ℝ)),
          (∀ i v, G i v = (articleDoublingGreenMatrix (genusZeroOffsets hb) (halfPoleRegularMatrix (genusZeroPoles hb)) d).mulVec v) ∧
          (∀ i, SheetHeightRadii (sheetTau tF) (mixAngle θF θH) (sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) tF) (κ i)
            (B * (1 + |Real.log (articleDoublingCutRadius (genusZeroOffsets hb) d)|) ^ n)) ∧
          HasReflectedOperator χ hα1.le δ C K1 Λ0 c0 N0
            (fun i : Bool => (doublingSheetData hd0 hd tF θF θH (articleDoublingGreenMatrix (genusZeroOffsets hb) (halfPoleRegularMatrix (genusZeroPoles hb)) d)).toSheet (κ i) (G i))
            hR hF hH (doublingEquiv 0) (doublingEquiv b)
            (genusZero_isBrokenReflection hb hd0 hd tF θF θH hθ (articleDoublingGreenMatrix (genusZeroOffsets hb) (halfPoleRegularMatrix (genusZeroPoles hb)) d) κ G)
            (fun X => neckOperatorConstant χ + A' * X ^ N' + 7) (A * articleDoublingReferenceLogScale (genusZeroOffsets hb) d ^ N) := by
  obtain ⟨A, B, N, n, hA, hB, h⟩ := doubling_reference_theorem_zero χ hb (genusZeroOffsets hb) (genusZeroPoles hb) (genusZeroWaists b) rfl hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0
  obtain ⟨A', N', hA', h'⟩ := exists_reflected_operator hα hα1 N0 hδ.le hδ1.le hC hΛ0 hc0 hK1
  have hsT := articleDoublingReferenceLogScale_tendsto_atTop (genusZeroOffsets hb)
  refine ⟨A, B, N, n, A', N', hA, hB, hA', ?_⟩
  filter_upwards [h, (genusZeroOffsets hb).waistScale_pos, hsT.eventually (eventually_operator_small hB n), hsT.eventually (eventually_ge_atTop 0)] with d hd1 hτ h3 h4
  obtain ⟨hd0, hd, hF, hH, hinv⟩ := hd1
  have hRe : articleDoublingCutRadius (genusZeroOffsets hb) d = 5 / 2 * Real.exp (-articleDoublingReferenceLogScale (genusZeroOffsets hb) d / 2) :=
    articleDoublingReferenceCutRadius_eq_exp (genusZeroOffsets hb) hτ
  have hR : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d := by
    rw [hRe]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  refine ⟨hd0, hd, hR, hF, hH, fun tF θF θH hθ => ?_⟩
  refine (hinv tF θF θH hθ).elim fun κ k => k.elim fun G k => ⟨κ, G, k.1, k.2.1, ?_⟩
  exact h' χ (fun i : Bool => (doublingSheetData hd0 hd tF θF θH
      (articleDoublingGreenMatrix (genusZeroOffsets hb) (halfPoleRegularMatrix (genusZeroPoles hb)) d)).toSheet (κ i) (G i)) hR
    (genusZero_isBrokenReflection hb hd0 hd tF θF θH hθ _ κ G) (mul_nonneg hA (pow_nonneg h4 N)) (fun _ j => j.elim0) (fun _ j => j.elim0)
    (h3 _ hR hRe) k.2.1 k.2.2


end Steklov.Realization.Nonlinear

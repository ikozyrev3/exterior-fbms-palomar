module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.MixedReflectionAction
public import SteklovLean.Realization.Analytic.NormalizedForceBall

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **Every height on a doubling has a reflection**, `γ, b ≥ 1`. The reference problem has at most one solution, for all radii `κ` and matrices `G` of the height norm (`normalized_reference_unique`), and the scale functions can be chosen invariant under
`θ ↦ -θ`. So the geometric reflection of a height for the force `F` belongs to the height space, with the norm bound `‖𝒜₀‖ ‖𝒜₀⁻¹‖` (`doubling_height_reflection`). -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_54e18fdb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **Scale functions that depend only on the heights and the distances to the centres are invariant** under the reflections, with full and half centres. -/
theorem ReferenceSheet.IsMixedReflection.scale_invariant {T : ReferenceSheet} {c : ℝ} {ςF : Fin T.γ → Fin T.γ} {ςH : Fin T.β → Fin T.β} (h : T.IsMixedReflection c ςF ςH)
    {𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ} (h𝔯 : ScaleInvariant (sheetTau T.tF) (mixAngle T.θF T.θH) 𝔯) (p : FilledCylinder (filledDoublingA T.d)) :
    𝔯 (cylReflect c p) = 𝔯 p := by
  have inv (j : Fin T.γ ⊕ Fin T.β) : ReferenceSheet.mixPerm ςF ςH (ReferenceSheet.mixPerm ςF ςH j) = j := by
    match j with
    | .inl k => exact congrArg Sum.inl (h.involF k)
    | .inr k => exact congrArg Sum.inr (h.involH k)
  refine h𝔯 (cylReflect c) (fun _ => rfl) (fun p s => ⟨fun hs j => ?_, fun hs j => ?_⟩) p
  · obtain ⟨e1, -, e3⟩ := h.centre (R := 1) (ReferenceSheet.mixPerm ςF ςH j)
    have k := hs (ReferenceSheet.mixPerm ςF ςH j)
    rw [inv] at e1 e3
    rw [← e1, centreDist_reflect e3] at k
    exact k
  · obtain ⟨e1, -, e3⟩ := h.centre (R := 1) j
    have k := hs (ReferenceSheet.mixPerm ςF ςH j)
    rw [e1] at k
    exact k.trans_eq (centreDist_reflect e3 p).symm

section unique
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ}

/-- The radii and matrices of the norms do not enter the uniqueness of the reference solution. -/
theorem HasReferenceInverse.unique {χ : ForceProfileCutoff} {α : ℝ≥0} {δ B C K1 Λ0 c0 : ℝ} {n N0 : ℕ} {P : I → ReferenceSheetData} {R : ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
    {eF : EF × Bool ≃ Σ i, Fin (P i).γ} {eH : EH × Bool ≃ Σ i, Fin (P i).β} {b : ℝ} (h : HasReferenceInverse χ α δ B C K1 Λ0 c0 n N0 P R hF hH eF eH b)
    (κ : ∀ i, Fin (P i).γ ⊕ Fin (P i).β → ℝ) (G : ∀ i, (Fin (P i).γ ⊕ Fin (P i).β → ℝ) ≃L[ℝ] (Fin (P i).γ ⊕ Fin (P i).β → ℝ)) :
    ReferenceUnique χ hF hH (fun i => (P i).toSheet (κ i) (G i)) R α δ C Λ0 c0 eF eH (K1 * (1 + |Real.log R|) ^ N0) := by
  obtain ⟨κ₀, G₀, -, -, h⟩ := h
  intro qF gF qH gH 𝔯 q j0 j1 J hJ a1 a2 a3 a4 a5 a6 a7 UF zF UH zH u v t UF' zF' UH' zH' u' v' t' s s'
  obtain ⟨_, _, _, _, _, _, _, -, -, k⟩ := h qF gF qH gH 𝔯 q j0 j1 hJ a1 a2 a3 a4 a5 a6 a7
  have k1 := k UF zF UH zH u v t ⟨s.necks, fun i => ⟨(s.fields i).1, (s.fields i).2, (s.fields i).3, (s.fields i).4, (s.fields i).5⟩, fun i => ⟨(s.traces i).1, (s.traces i).2, (s.traces i).3, (s.traces i).4⟩⟩
  have k2 := k UF' zF' UH' zH' u' v' t' ⟨s'.necks, fun i => ⟨(s'.fields i).1, (s'.fields i).2, (s'.fields i).3, (s'.fields i).4, (s'.fields i).5⟩, fun i => ⟨(s'.traces i).1, (s'.traces i).2, (s'.traces i).3, (s'.traces i).4⟩⟩
  exact ⟨k1.1.trans k2.1.symm, k1.2.1.trans k2.2.1.symm, k1.2.2.1.trans k2.2.2.1.symm, k1.2.2.2.1.trans k2.2.2.2.1.symm, fun i p hp => (k1.2.2.2.2 i p hp).trans (k2.2.2.2.2 i p hp).symm⟩
end unique

variable {α : ℝ≥0}

/-- **Uniqueness for the reference problem of the doublings**, uniformly on the force ball and for all radii and matrices of the norm. -/
theorem normalized_reference_unique (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (N0 : ℕ) {C K1 Λ0 c0 : ℝ} (hC : 1 ≤ C) (hK1 : 1 ≤ K1) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 →
      let q := normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)
      ∀ (hF : ∀ e, neckDNThreshold ≤ q.len (.inl e)) (hH : ∀ e, neckDNThreshold ≤ q.len (.inr e)) tF θF θH, q.Centres tF θF θH →
        ∀ (κ : Bool → Fin γ ⊕ Fin b → ℝ) (G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)),
          ReferenceUnique χ hF hH (fun r => (doublingSheetData hd hd1 tF θF θH q.matrix).toSheet (κ r) (G r)) q.R α δ C Λ0 c0 (doublingEquiv γ) (doublingEquiv b)
            (K1 * (1 + |Real.log q.R|) ^ N0) := by
  let P : ℕ → ℝ → DoublingData γ b → Prop := fun _ d q => ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hF : ∀ e, neckDNThreshold ≤ q.len (.inl e)) (hH : ∀ e, neckDNThreshold ≤ q.len (.inr e)) tF θF θH,
    q.Centres tF θF θH → ∀ (κ : Bool → Fin γ ⊕ Fin b → ℝ) (G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)),
      ReferenceUnique χ hF hH (fun r => (doublingSheetData hd hd1 tF θF θH q.matrix).toSheet (κ r) (G r)) q.R α δ C Λ0 c0 (doublingEquiv γ) (doublingEquiv b) (K1 * (1 + |Real.log q.R|) ^ N0)
  obtain ⟨_, h⟩ := normalized_of_paths (P := P) (fun _ _ _ _ _ _ h => h) fun D y w h hw => by
    obtain ⟨A, B, N, n, -, -, h1⟩ := doubling_reference_theorem χ NeZero.one_le NeZero.one_le (scaleFullPoles h hw) (pathHalfPoles h) (scaleWaists h hw) rfl
      hα hα1 hδ hδ1 N0 hC hK1 hΛ0 hc0
    refine ⟨0, h1.mono fun d h1 hd hd1 hF hH tF θF θH hc κ G => ?_⟩
    obtain ⟨_, _, _, _, hinv⟩ := h1
    exact (hinv tF θF θH hc.1 hc.2.1 hc.2.2).unique κ G
  filter_upwards [h] with d h hd hd1 F hF'
  obtain ⟨_, h⟩ := h
  exact h F hF' hd hd1


end Steklov.Realization.Analytic

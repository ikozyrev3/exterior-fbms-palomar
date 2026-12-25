module

public import SteklovLean.Realization.Assembly.MainConditional
public import SteklovLean.Realization.Assembly.SheetConvergence
public import SteklovLean.Realization.Assembly.StackingConvergence

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! # thm:stacking in one statement

Premise: `stackingHeightsSharp` (proved in `stackingHeightsSharp_all`), the conclusion of thm:existence with the weighted estimate of the second
derivatives. The convergence is with all derivatives, up to the free boundary (`convergesSmoothly`); `convergesToAnnulus` gives in addition the
`C^{2,α}` convergence of global parametrizations on compact sets. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter Metric Function
open scoped ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Embedding
  SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- The conclusion of thm:existence for the stackings, with the estimate of the second derivatives on the sheets. -/
def stackingHeightsSharp (gamma B m : ℕ) : Prop :=
  ∃ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle) (α : ℝ)
    (P : StackingParameters (stackingPhaseCountExcess gamma B) m) (α' δ' C₀ : ℝ) (N : ℕ) (K₀ : ℝ → ℝ),
    (0 < α ∧ α < 1) ∧ P.Admissible ∧ (0 < α' ∧ α' < 1) ∧ (0 < δ' ∧ δ' < 1) ∧ 0 < C₀ ∧
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ f y E O sc R, StackingMember gamma B m v α P τ f y E O sc R ∧
      ∃ (ν : E3 → E3) (β : Phase × ℝ → Phase) (w : E3 → ℝ),
        minimalHeight (caseSurface gamma B m v P.χ P.W P.q τ y E O) R
          (fun (k : Finset.Icc 1 (m+2)) x => outerSheet (4/5) (caseField gamma B m v P.q τ y k) (cylinderPoint T₀ x))
          α' δ' (C₀*|Real.log τ|^N*τ^2) ν β w ∧
        ∀ k ∈ Finset.Icc 1 (m+2), sheetHeights α'
          (markAngle (ell := m+2) (k := k) (stackingPhysicalAngle (stackingPhaseCountExcess gamma B) m v y))
          (sheetMap (caseField gamma B m v P.q τ y k)) w K₀ (Real.sqrt τ) (C₀*|Real.log τ|^N*τ^2)

theorem stackingHeightsSharp.heights {gamma B m : ℕ} (h : stackingHeightsSharp gamma B m) : stackingHeights gamma B m := by
  obtain ⟨v,α,P,α',δ',C₀,N,K₀,ha,hP,hα,hδ,hC,ex⟩ := h
  refine ⟨v,α,P,α',δ',C₀,N,ha,hP,hα,hδ,hC,ex.mono fun τ h => ?_⟩
  obtain ⟨f,y,E,O,sc,R,mem,ν,β,w,H,-⟩ := h
  exact ⟨f,y,E,O,sc,R,mem,ν,β,w,H⟩


end SteklovLean.Realization.Assembly

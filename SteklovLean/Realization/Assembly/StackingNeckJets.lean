module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.UniformSpace.Dini
public import SteklovLean.Realization.Analytic.DoublingNeckJets
public import SteklovLean.Realization.Analytic.NeckJetLimit
public import SteklovLean.Realization.Assembly.StackingNeckCharts
public import SteklovLean.Realization.Assembly.SurfacePair

@[expose] public section

/-! **The first jets of the corrected half necks of the stackings are continuous in the force**, up to the edges, and so is the flux of the graph through the ends of the cores (`SurfaceFamily.HasHalfJets.flux`). The local charts of the necks are those of the limits of the curvature. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic Jets Collar Holder Neck Interface Steklov.Realization.Nonlinear
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_6d9f3ce6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- **The first jets of the graphs over the half necks of the stackings have limits**, up to the edges. `U x` are the heights of the necks of the surface `x`, moved to the neck of the length `S₀`. -/
theorem stacking_neck_jets {n : ℕ → ℕ} {m : ℕ} {W : ℝ × ℝ → ℝ × ℝ} {χ ψ : ℝ → ℝ} {κ κ' d r₀ A β q τ C : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {X : Type} [TopologicalSpace X] {z : X → StackingNormalizedHeightInput n m}
    {i : ℕ} {j : Fin (stackingHeightSourceCount n i)} (est : NeckEstimates χ ψ C A r₀ β τ) (nc : NecksContinuous W χ ψ κ κ' d r₀ A β v q τ univ z i j) {S₀ : ℝ} (h2 : 2 < S₀) {len : X → ℝ}
    (hlen : ∀ x, len x = heightLength v q τ i j (z x)) (str : ∀ x, ∀ a b : ℝ, |neckStretch S₀ (len x) a - neckStretch S₀ (len x) b - (a - b)| ≤ 1 / 2 * |a - b|)
    {k : X → ℝ → ℝ} (lk : ∀ x, NeckLink S₀ (len x) (neckStretch S₀ (len x)) (k x))
    {Y : X → ℝ × ℝ → ExteriorAmbient} (hY : ∀ x, IsStackNeck W χ ψ κ' d r₀ A β v q τ (z x) i j (Y x)) (ext : ∀ x (p : Pl), |p.1| < len x → |p.2| ≤ Real.pi / 2 → 1 ≤ ‖Y x p‖)
    {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hβ : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    (hS : 0 ≤ S₀) {θ : ℝ≥0} {U : X → NeckC2HolderJet hS θ} (cU : Continuous U) (small : ∀ x (p : Pl), |p.1| < S₀ → |heightJet hS (U x) 0 p| < η) {u : X → Pl → ℝ} (hu : ∀ x, ∀ p : Pl, |p.1| < S₀ → u x (neckStretch S₀ (len x) p.1, p.2) = heightJet hS (U x) 0 p)
    (x₀ : X) {s φ₀ : ℝ} (hs : |s| < len x₀) (hφ : φ₀ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    HasJetLimit (fun x => auxiliaryChartGraph flow (Y x) (chartNormal (Y x)) (u x)) s (Ioo (-(Real.pi / 2)) (Real.pi / 2)) x₀ φ₀ := by
  obtain rfl : len = fun x => heightLength v q τ i j (z x) := funext hlen
  have ks := link_inverse_lt h2 (lk x₀) hs
  obtain ⟨𝒳, h⟩ := stacking_neck_local_chart est nc h2 (mem_univ x₀) (str x₀) (fun x _ => hY x) (q₀ := (k x₀ s, φ₀)) ks.le hφ
  rw [nhdsWithin_univ] at h
  have cv : Continuous fun x => neckVector W κ v q τ i j (z x) := continuousOn_univ.mp nc.1
  have cl : Continuous fun x => heightLength v q τ i j (z x) := (continuous_snd.comp continuous_snd).comp cv
  have at0 : Y x₀ (neckStretch S₀ (heightLength v q τ i j (z x₀)) (k x₀ s), φ₀) = 𝒳 (_, (k x₀ s, φ₀)) := pure_le_prod_within h.2.2.2 hφ
  refine h.neck_jet_limit isOpen_Ioo (fun q hq => Ioo_subset_Icc_self hq.2) ((cv.prodMk cl).tendsto x₀) (cl.tendsto x₀) lk str fl hβ hV ?_ hS cU.continuousAt (small x₀ _ ks) ks fun x q hq _ => hu x q hq
  rw [← at0, (lk x₀).right]
  exact ext x₀ (s, φ₀) hs (abs_le.mpr hφ)

namespace SurfaceFamily
variable {X : Type*} {o : X} {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {hα1 : (B.α : ℝ) ≤ 1} {c0 : ℝ} (𝓕 : SurfaceFamily o EF EH I γ β B hα1 c0)

/-- The graph of the height `u x` over the half neck `e` of the surface `x`. -/
def graphH (flow : Phase × ℝ → Phase) (u : ∀ x, 𝓕.Heights x) (e : EH) (x : X) : Pl → E3 :=
  auxiliaryChartGraph flow ((𝓕.G x).placedH e) (chartNormal ((𝓕.G x).placedH e)) (heightJet (neckDN_pos (𝓕.hH x e)).le ((u x).1.2.2.1 e).val 0)

/-- The first jets of the graphs of `u x` over the half necks have limits in `x` and the angle, up to the edges. -/
def HasHalfJets [TopologicalSpace X] (flow : Phase × ℝ → Phase) (u : ∀ x, 𝓕.Heights x) : Prop :=
  ∀ e x₀ (s φ₀ : ℝ), |s| < 𝓕.SH x₀ e → φ₀ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) → HasJetLimit (𝓕.graphH flow u e) s (Ioo (-(Real.pi / 2)) (Real.pi / 2)) x₀ φ₀

/-- The jets of all heights of size less than `η` which are continuous after the transport to the surface `o` have limits, if the necks lie in the exterior. -/
def HasMovedJets [TopologicalSpace X] (flow : Phase × ℝ → Phase) (η : ℝ) : Prop :=
  (∀ x e (p : Pl), |p.1| < 𝓕.SH x e → |p.2| ≤ Real.pi / 2 → 1 ≤ ‖(𝓕.G x).placedH e p‖) → ∀ {eX eY}, 𝓕.IsTransport eX eY → ∀ {u : ∀ x, 𝓕.Heights x}, Continuous (fun x => eX x (u x)) → (∀ x, ‖u x‖ < η) → 𝓕.HasHalfJets flow u

variable {𝓕} {flow : Phase × ℝ → Phase} {u : ∀ x, 𝓕.Heights x}

end SurfaceFamily

/-- The first jets of the graphs of `u x` from those of the same functions `w x` in the space of the smaller exponent. -/
theorem SurfacePair.halfJets {X : Type*} [TopologicalSpace X] {o : X} {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {hβ1 : (B.α : ℝ) ≤ 1} {c0 : ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {δ : ℝ} {𝓠 : SurfacePair o EF EH I γ β B hβ1 c0 α hα1 δ}
    (ext : 𝓠.high.IsExterior) {flow : Phase × ℝ → Phase} {η R : ℝ} {χ : ForceProfileCutoff} {eF : EF × Bool ≃ Σ i, Fin (γ i)} {eH : EH × Bool ≃ Σ i, Fin (β i)}
    (jets : 𝓠.low.HasMovedJets flow η)
    {u : ∀ x, 𝓠.high.Heights x} {w : ∀ x, 𝓠.low.Heights x} (h : 𝓠.IsContinuousSolution χ eF eH flow R u w) (small : ∀ x, ‖w x‖ < η) : 𝓠.high.HasHalfJets flow u := by
  obtain ⟨eX, eY, tr, cw⟩ := h.height
  have key := jets (fun x e p h1 h2 => ((ext x).neckH e p ⟨h1.le, h2⟩).trans_eq (congrArg norm (zero_add _).symm)) tr cw small
  intro e x s φ hs hφ
  have k := key e x s φ hs hφ
  have eg : 𝓠.low.graphH flow w e = 𝓠.high.graphH flow u e := funext fun x =>
    congrArg (fun g : Pl → ℝ => auxiliaryChartGraph flow ((𝓠.high.G x).placedH e) (chartNormal ((𝓠.high.G x).placedH e)) g) (congrFun ((h.same x).neckH e) 0)
  exact eg ▸ k


end SteklovLean.Realization.Assembly

module

public import SteklovLean.Realization.Analytic.DoublingActualInverse
public import SteklovLean.Realization.Assembly.StackingGivenSolved
public import SteklovLean.Realization.Assembly.StackingMemberSurface
public import SteklovLean.Realization.Assembly.StackingMovedLinks
public import SteklovLean.Realization.Assembly.StackingPair
public import SteklovLean.Realization.Assembly.StackingSurfaceTransport

@[expose] public section

/-! # The family of stackings over the ball of forces

For every small `τ` the members of the family with the forces `‖f‖ ≤ r` form one `StackPair`. The solutions of the projected equation on these surfaces are part of the conclusion. -/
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
local instance localInstance_0ae4f29d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega


section general
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {T : I → ReferenceSheet} {R : ℝ}

/-- The exact free boundary for all heights of the ball of radius `Rb`. -/
def FreeBelow (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (hR : 0 < R) (α : ℝ≥0) (δ Rb : ℝ) : Prop :=
  ∀ u : BrokenHeights hF hH T hR α δ, ‖u‖ ≤ Rb → G.HasFreeBoundary hF hH hR δ flow u

/-- The equation has a solution of norm at most `Rb`, which is a global height. -/
def HasGlobalSolution (G : SurfaceCharts EF EH I T) (flow : Phase × ℝ → Phase) {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {hR : 0 < R} (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)
    (χ : ForceProfileCutoff) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
    (D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯) (Rb : ℝ) : Prop :=
  ∃ u : BrokenHeights hF hH T hR α δ, IsGlobalSolution G flow hF hH hR eF eH χ hα1 D Rb u

theorem _root_.Steklov.Realization.Analytic.PieceDifferences.IsNear.mono {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ}
    {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p} {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1}
    {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {ε ε' : ℝ} (h : D.IsNear χ hα1 eF eH ε) (hε : ε ≤ ε') : D.IsNear χ hα1 eF eH ε' := by
  obtain ⟨𝒜₀, 𝒜, h1, h2, h3⟩ := h
  exact ⟨𝒜₀, 𝒜, h1, h2, h3.trans hε⟩
end general

namespace SurfaceFamily
variable {X : Type*} {o : X} {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {hα1 : (B.α : ℝ) ≤ 1} {c0 : ℝ} (𝓕 : SurfaceFamily o EF EH I γ β B hα1 c0)
  {χ : ForceProfileCutoff} {eF : EF × Bool ≃ Σ i, Fin (γ i)} {eH : EH × Bool ≃ Σ i, Fin (β i)} {flow : Phase × ℝ → Phase}

theorem hasOperators_of {s : ℝ} (h : ∀ x, ∃ ε, (𝓕.D x).HasIsomorphism χ hα1 eF eH ε s) : 𝓕.HasOperators χ eF eH (2 * s) := by
  intro x
  obtain ⟨ε, -, h⟩ := h x
  exact h

theorem HasOperators.mono {𝓕 : SurfaceFamily o EF EH I γ β B hα1 c0} {s s' : ℝ} (h : 𝓕.HasOperators χ eF eH s) (hs : s ≤ s') : 𝓕.HasOperators χ eF eH s' := by
  intro x
  obtain ⟨𝒜, h1, h2⟩ := h x
  exact ⟨𝒜, h1, fun y => (h2 y).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg y))⟩

theorem isFree_of {Rb : ℝ} (h : ∀ x, FreeBelow (𝓕.G x) flow (𝓕.hF x) (𝓕.hH x) B.pos B.α B.δ Rb) (x : X) (u : 𝓕.Heights x) (hu : ‖u‖ ≤ Rb) : 𝓕.IsFree flow x u := h x u hu
end SurfaceFamily

/-- The bridges of a glued stacking as they are used by `stacking_given_nonlinear`. -/
theorem StackSurface.bridgesGiven {n : ℕ → ℕ} {m : ℕ} {W : Pl → Pl} {κ' d r₀ A β C₁ q τ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} (S : StackSurface W κ' d r₀ A β C₁ v q τ z) :
    IsStackingBridgesGiven v z q τ A r₀ β S.B (fun i j => heightGap W v q τ z i j) S.outer := by
  intro i hi j
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  let e : StackBridge n m := ⟨⟨i, by omega⟩, j⟩
  refine ⟨(S.graph e).2, S.edge e, fun sign hs => ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
  · exact S.side e true
  · exact S.side e false

section
variable {n : ℕ → ℕ} {m : ℕ} {W : Pl → Pl} {κ' d r₀ A β C₁ q τ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The sheet `i` of the data `z` with the radii `κ` and the matrices `Q`. -/
abbrev stackSheetT (τ : ℝ) (α : ℝ≥0) (δ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (κ : ∀ i : Fin (m + 2), Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)
    (Q : ∀ i : Fin (m + 2), (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)) (i : Fin (m + 2)) : ReferenceSheet := ((stackingSheetBase τ α δ).sheet (stackingSheetMarks v z.2.1 i (κ i) (Q i))).T

/-- The radii of the norms on one surface. -/
def StackRadii (τ : ℝ) (α : ℝ≥0) (δ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (k : ℕ) (κ : ∀ i : Fin (m + 2), Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)
    (Q : ∀ i : Fin (m + 2), (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)) : Prop :=
  ∀ i, let mk := stackingSheetMarks v z.2.1 i (κ i) (Q i)
    SheetHeightRadii (sheetTau mk.tF) (mixAngle mk.θF mk.θH) (sheetHole (stackingSheetBase τ α δ).R mk.tF) (κ i) (k * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ k)

/-- **The operator and the remainder of one glued stacking** for all scale functions with the constants `12`, `12`, `K1`, `20`. -/
def StackSurface.HasEquation (S : StackSurface W κ' d r₀ A β C₁ v q τ z) (χ : ForceProfileCutoff) (ψ : ℝ → ℝ) (flow : Phase × ℝ → Phase) (c0 K1 ε s r K : ℝ) (hH : ∀ e, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ z e))
    (κ : ∀ i : Fin (m + 2), Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) (Q : ∀ i : Fin (m + 2), (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)) (Sol : ∀ 𝔯 h𝔯, PieceDifferences (EF := Empty) (SF := fun e => e.elim) (fun e => e.elim) hH (stackSheetT τ α δ v z κ Q) (stackingSheetBase τ α δ).pos α δ c0 𝔯 h𝔯 → Prop) : Prop :=
  ∀ 𝔯 h𝔯, (∀ i, ∃ K r1 : Unit → ℝ, IsReferenceScaleFamily (fun _ : Unit => stackSheetT τ α δ v z κ Q i) (stackingSheetBase τ α δ).R 12 12 K1 (25 / 7) 20 K r1 (fun _ => 𝔯 i)) →
    (S.charts hα hα1 hδ hδ1 χ.χ ψ κ Q).HasRemainder (α := α) (SF := fun e => e.elim) (fun e => e.elim) hH (stackingSheetBase τ α δ).pos δ c0 𝔯 h𝔯 flow r K ∧
    ∃ D : PieceDifferences (EF := Empty) (SF := fun e => e.elim) (fun e => e.elim) hH (stackSheetT τ α δ v z κ Q) (stackingSheetBase τ α δ).pos α δ c0 𝔯 h𝔯, D.Reads hα1.le (S.charts hα hα1 hδ hδ1 χ.χ ψ κ Q) ∧
      D.HasIsomorphism χ hα1.le (noFullEnds _) (stackEnds n m) ε s ∧ Sol 𝔯 h𝔯 D

/-- One scale function on every sheet gives a family on all sheets. -/
theorem scaleFamily_of_unit {I : Type} {T : I → ReferenceSheet} {R C Λ0 K1 X : ℝ} {N0 : ℕ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ} (h : ∀ i, ∃ K r1 : Unit → ℝ, IsReferenceScaleFamily (fun _ : Unit => T i) R C Λ0 K1 X N0 K r1 (fun _ => 𝔯 i)) :
    ∃ K r1 : I → ℝ, IsReferenceScaleFamily T R C Λ0 K1 X N0 K r1 𝔯 := by
  choose K r1 s using h
  exact ⟨fun i => K i (), fun i => r1 i (), fun i => (s i).one_le_K (), fun i => (s i).r1_pos (), fun i => (s i).r1_le (), fun i => (s i).K_le_log (), fun i => (s i).d_le (), fun i => (s i).K_le (), fun i => (s i).r1_inv_le (), fun i => (s i).scale ()⟩
end

/-- **The larger exponent**: `stacking_given_solved` for the surface of a member. -/
theorem StackSurface.high_equation {flow : Phase × ℝ → Phase} {gamma B m : ℕ} {ψ : ℝ → ℝ} {β : ℝ≥0} (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {δ' : ℝ} (hδ' : 0 < δ') (hδ1' : δ' < 1) {c0 K1 ε s r K C C₁ τ κ' d r₀ A q : ℝ} {N k : ℕ} {W : Pl → Pl}
    {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle} {z : StackingNormalizedHeightInput (stackingPhaseCountExcess gamma B) m} (S : StackSurface W κ' d r₀ A β C₁ v q τ z) (χ : ForceProfileCutoff)
    (h : stackingGivenSolved gamma B m v W q τ z S.B S.outer S.Z flow χ ψ hβ hβ1 hδ' hδ1' c0 12 12 K1 20 ε s r K C N k) :
    ∃ (hH : ∀ e, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) (κ : ∀ i : Fin (m + 2), Fin 0 ⊕ Fin (stackHoles (stackingPhaseCountExcess gamma B) m i) → ℝ)
      (Q : ∀ i : Fin (m + 2), (Fin 0 ⊕ Fin (stackHoles (stackingPhaseCountExcess gamma B) m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles (stackingPhaseCountExcess gamma B) m i) → ℝ)), StackRadii τ β δ' v z k κ Q ∧
      (S.charts hβ hβ1 hδ' hδ1' χ.χ ψ κ Q).IsExterior (fun e => e.elim) (fun e => stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) (stackingSheetBase τ β δ').R ∧
      FreeBelow (S.charts hβ hβ1 hδ' hδ1' χ.χ ψ κ Q) flow (SF := fun e => e.elim) (fun e => e.elim) hH (stackingSheetBase τ β δ').pos β δ' (C * |Real.log τ| ^ N * τ ^ 2) ∧
      S.HasEquation hβ hβ1 hδ' hδ1' χ ψ flow c0 K1 ε s r K hH κ Q fun _ _ D => HasGlobalSolution (S.charts hβ hβ1 hδ' hδ1' χ.χ ψ κ Q) flow (noFullEnds _) (stackEnds _ m) χ hβ1.le D (C * |Real.log τ| ^ N * τ ^ 2) := by
  obtain ⟨hR, hF, hH, -, κ, G, rad, ext, free, main⟩ := h
  refine ⟨hH, κ, G, rad, ext, free, fun 𝔯 h𝔯 fam => ?_⟩
  obtain ⟨K', r1, fam⟩ := scaleFamily_of_unit fam
  obtain ⟨rem, D, rd, iso, sol⟩ := main 𝔯 h𝔯 K' r1 fam
  exact ⟨rem, D, rd, iso, sol⟩

section
variable {n : ℕ → ℕ} {m : ℕ} {X : Type} [TopologicalSpace X] {z : X → StackingNormalizedHeightInput n m} {o : X} {W : Pl → Pl} {κ' d r₀ A A₂ C₁ ρ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {χ : ForceProfileCutoff} {ψ : ℝ → ℝ}
  {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {β : ℝ≥0} {hβ : 0 < (β : ℝ)} {hβ1 : (β : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {δ' : ℝ} {hδ' : 0 < δ'} {hδ1' : δ' < 1} {c0 C Λ0 K1 : ℝ} {N0 k k' : ℕ}

theorem StackSurfaces.hasOperators (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ.χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) {s : ℝ} (h : ∀ x, ∃ ε, (𝓢.D x).HasIsomorphism χ hα1.le (noFullEnds _) (stackEnds n m) ε s) :
    𝓢.family.HasOperators χ (noFullEnds _) (stackEnds n m) (2 * s) := 𝓢.family.hasOperators_of h

/-- `‖𝒜_M - 𝒜₀‖ ≤ s'` on every surface of the family. -/
theorem StackSurfaces.isNear (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ.χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) {ε s s' : ℝ} (hε : 0 ≤ ε) (hs : 2 * ε ≤ s') (h : ∀ x, (𝓢.D x).HasIsomorphism χ hα1.le (noFullEnds _) (stackEnds n m) ε s) (x : X) :
    (𝓢.D x).IsNear χ hα1.le (noFullEnds _) (stackEnds n m) s' := ((h x).isNear hε).mono hs

/-- The graphs of all heights of norm at most `R` have the exact free boundary, on every surface of the family. -/
def StackSurfaces.FreeBall (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ.χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) (flow : Phase × ℝ → Phase) (R : ℝ) : Prop :=
  ∀ x, FreeBelow ((𝓢.S x).charts hα hα1 hδ hδ1 χ.χ ψ (𝓢.κ x) (𝓢.Q x)) flow (SF := fun e => e.elim) (fun e => e.elim) (𝓢.hH x) (stackingSheetBase τ α δ).pos α δ R

theorem StackSurfaces.FreeBall.isFree {𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ.χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k} {flow : Phase × ℝ → Phase} {R : ℝ} (h : 𝓢.FreeBall flow R) (x : X) (u : 𝓢.family.Heights x) (hu : ‖u‖ ≤ R) : 𝓢.family.IsFree flow x u :=
  𝓢.family.isFree_of h x u hu

/-- The charts of the collars of the surface satisfy the estimates of the collar charts and are smooth up to the edge. -/
def StackSurface.IsCharted {n : ℕ → ℕ} {m : ℕ} {W : Pl → Pl} {κ' d r₀ A β C₁ q τ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} (S : StackSurface W κ' d r₀ A β C₁ v q τ z) : Prop :=
  IsStackingChartFamily v z q τ (2 * C₁) S.B (fun i j => heightGap W v q τ z i j) S.outer S.Z ∧
    ∀ x : StackBridge n m × Bool, CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v z (x.1.1.val + 1) x.1.2).toReal (heightSheets v q τ z ((endSheet x).val + 1)) (S.Z x) ∧ EdgeSmooth (5 / 2 * Real.sqrt τ) (S.Z x)

/-- The projected equation has a solution on every surface of the family. -/
def StackSurfaces.HasSolutions (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ.χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) (flow : Phase × ℝ → Phase) (R : ℝ) : Prop :=
  ∀ x, HasGlobalSolution ((𝓢.S x).charts hα hα1 hδ hδ1 χ.χ ψ (𝓢.κ x) (𝓢.Q x)) flow (noFullEnds _) (stackEnds n m) χ hα1.le (𝓢.D x) R

/-- **The pair with all estimates and solutions**: continuous data, links, operators and remainders for both exponents, and for the larger exponent the exterior, the free boundary and the solutions with the bound `R`. -/
structure StackPair.IsSolved (𝓠 : StackPair z o W κ' d r₀ A A₂ C₁ ρ v q τ χ.χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0 C Λ0 K1 N0 k k') (flow : Phase × ℝ → Phase) (Cl Cl' : ℝ) (l l' : ℕ) (s r K s' r' K' R : ℝ) : Prop where
  data : IsContinuousData v q τ d z
  linkL : 𝓠.low.IsLinked Cl l
  linkH : 𝓠.high.IsLinked Cl' l'
  opL : 𝓠.low.family.HasOperators χ (noFullEnds _) (stackEnds n m) s
  remL : 𝓠.low.family.HasRemainders flow r K
  opH : 𝓠.high.family.HasOperators χ (noFullEnds _) (stackEnds n m) s'
  remH : 𝓠.high.family.HasRemainders flow r' K'
  ext : 𝓠.high.family.IsExterior
  free : 𝓠.high.FreeBall flow R
  sol : 𝓠.high.HasSolutions flow R
  /-- `‖𝒜_M - 𝒜₀‖ ≤ s' √τ` on the fixed broken spaces. -/
  near : ∀ x, (𝓠.high.D x).IsNear χ hβ1.le (noFullEnds _) (stackEnds n m) (s' * Real.sqrt τ)
end

/-- **The family over the ball of forces.** `P` are the parameters of a family of stackings whose middle graphs have base points smaller than `κ`; `κ` depends only on `W`, `d` and the numbers of the poles. The radius `r` and all constants do not depend on `τ`. -/
theorem exists_stackPair {η : ℝ} {U : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η U flow) (hflow : ContDiffOn ℝ ∞ flow (U ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hU : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ U) (gamma B m : ℕ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α β : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) (hαβ : α ≤ β) {δ δ' : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ' : 0 < δ') (hδ1' : δ' < 1) {c0 : ℝ} (hc0 : 0 < c0)
    {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i + 1) → Real.Angle) (P : StackingParameters (stackingPhaseCountExcess gamma B) m), P.Admissible → P.W = W → P.d = d → P.κ ≤ κ → ∀ χ : ForceProfileCutoff, χ.χ = P.χ →
      ∃ (r C₁ ρ K1 Cl Cl' A R D A' R' D' C : ℝ) (k k' l l' N N' N₁ : ℕ), (0 < r ∧ r ≤ P.r) ∧ 0 < C₁ ∧ (0 < ρ ∧ ρ ≤ 1 / 4) ∧ 1 ≤ K1 ∧ (0 ≤ A ∧ 0 < R ∧ 0 ≤ D) ∧ (0 ≤ A' ∧ 0 < R' ∧ 0 ≤ D') ∧ 0 < C ∧
        ∀ᶠ τ : ℝ in 𝓝[>] 0, (∀ f, ‖f‖ ≤ P.r → ∃ y V O sc R, StackingMember gamma B m v β P τ f y V O sc R) →
          ∀ hr : (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) ∈ closedBall 0 r,
          ∃ 𝓠 : StackPair (X := closedBall (0 : StackingFinitePhases (stackingPhaseCountExcess gamma B) m) r) (fun f => stackInput P.psi τ f.1) ⟨0, hr⟩ P.W P.κ P.d P.r₀ P.A (4 * P.A) C₁ ρ v P.q τ χ.χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0 12 12 K1 20 k k',
            (∀ f, (∃ sc R, StackingMember gamma B m v β P τ f.1 (stackInput P.psi τ f.1) (𝓠.high.S f).B (𝓠.high.S f).outer sc R) ∧ (𝓠.high.S f).IsCharted) ∧
            𝓠.IsSolved flow Cl Cl' l l' (2 * (A * |Real.log τ| ^ N)) (R * τ) (D / τ) (2 * (A' * |Real.log τ| ^ N')) (R' * τ) (D' / τ) (C * |Real.log τ| ^ N₁ * τ ^ 2) := by
  let n := stackingPhaseCountExcess gamma B
  obtain ⟨κ, ρ₁, K₁, hκ, hρ₁, hK₁, surf⟩ := exists_memberSurface fl hflow hη hU gamma B m hβ hβ1 hW hd
  refine ⟨κ, hκ, fun v P hP hPW hPd hPκ χ hχ => ?_⟩
  obtain ⟨C₁, hC₁, surf⟩ := surf v P hP hPW hPd hPκ
  obtain ⟨⟨hq, hq1⟩, hPr, -, -, hr₀, hA, -, hCh, hd', -, smooth⟩ := id hP
  obtain ⟨ρ, D₀, hρ, hρ1, hD₀, links⟩ := stacking_links_family v smooth hq hq1 hd'
  obtain ⟨e₀, K1, he₀, hK1, scales⟩ := stacking_moved_scales hρ hρ1 hd' n m
  have h12 : (1 : ℝ) ≤ 12 := by norm_num
  have h12' : (0 : ℝ) ≤ 12 := by norm_num
  obtain ⟨E', A'₀, R', D', C, N'₀, N₁, k', ⟨hE', hA'₀⟩, hR', hD', hC, high⟩ := stacking_given_solved fl hflow hη hU gamma B m hψ h0 h1 hM hβ hβ1 hδ' hδ1' hc0 v P hP χ hχ 20 hC₁ hρ₁ hK₁ h12 h12' hK1
  obtain ⟨E, A, R, D, N, k, -, hA₂, hR, hD, low⟩ := stacking_given_nonlinear fl hflow hη hU n m χ hψ h0 h1 hM hα hα1 hδ hδ1 20 h12 hK1 h12' hc0 (Ch := P.C) hq hq1 hd' (A₀ := 4 * P.A) hr₀ hC₁ hρ₁ hK₁
  let A' := max A'₀ E'
  let N' := N'₀ + 2
  have hA' : 0 ≤ A' := hA'₀.trans (le_max_left _ _)
  obtain ⟨r₁, Cl, l, hr₁, linkL⟩ := links α δ k hα hα1.le hδ.le hδ1.le
  obtain ⟨r₂, Cl', l', hr₂, linkH⟩ := links β δ' k' hβ hβ1.le hδ'.le hδ1'.le
  obtain ⟨r₃, hr₃, cont⟩ := stackInput_continuousOn smooth
  let r := min (min P.r r₃) (min (min r₁ r₂) (e₀ / D₀))
  have rP : r ≤ P.r := (min_le_left _ _).trans (min_le_left _ _)
  have r3 : r ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have r1 : r ≤ r₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have r2 : r ≤ r₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have r0 : D₀ * r ≤ e₀ := by
    have h : r ≤ e₀ / D₀ := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hD₀] at h
    linarith
  refine ⟨r, C₁, ρ, K1, Cl, Cl', A, R, D, A', R', D', C, k, k', l, l', N, N', N₁, ⟨lt_min (lt_min hPr hr₃) (lt_min (lt_min hr₁ hr₂) (by positivity)), rP⟩, hC₁, ⟨hρ, hρ1⟩, hK1, ⟨hA₂, hR, hD⟩, ⟨hA', hR', hD'⟩, hC, ?_⟩
  have large : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ |Real.log t| := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop 1
  filter_upwards [surf, scales, high, low, linkL, linkH, cont, large, self_mem_nhdsWithin] with τ surf scales high low linkL linkH cont lg (ht : 0 < τ) mem hr
  have sA : 2 * (A'₀ * |Real.log τ| ^ N'₀) ≤ 2 * (A' * |Real.log τ| ^ N') := by
    have a : A'₀ * |Real.log τ| ^ N'₀ ≤ A' * |Real.log τ| ^ N' := mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ lg (Nat.le_add_right _ _)) (by positivity) hA'
    linarith
  have sE : 2 * (E' * (Real.sqrt τ * |Real.log τ| ^ 2)) ≤ 2 * (A' * |Real.log τ| ^ N') * Real.sqrt τ := by
    have a : E' * |Real.log τ| ^ 2 ≤ A' * |Real.log τ| ^ N' := mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ lg (Nat.le_add_left _ _)) (by positivity) hA'
    nlinarith [mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg τ)]
  let X := closedBall (0 : StackingFinitePhases n m) r
  let o : X := ⟨0, hr⟩
  let z : X → StackingNormalizedHeightInput n m := fun f => stackInput P.psi τ f.1
  have nX (x : X) : ‖x.1‖ ≤ r := mem_closedBall_zero_iff.mp x.2
  have ex (x : X) : ∃ S : StackSurface P.W P.κ P.d P.r₀ P.A β C₁ v P.q τ (z x), goodHeights v P.q τ P.d (z x) ∧ (∃ sc R, StackingMember gamma B m v β P τ x.1 (z x) S.B S.outer sc R) ∧ IsMemberSurface flow ρ₁ K₁ S.B S.outer S := by
    obtain ⟨y, V, O, sc, R, h⟩ := mem x.1 ((nX x).trans rP)
    have e : y = z x := h.1
    subst e
    obtain ⟨good, S, hS⟩ := surf _ _ _ _ _ _ h
    have e1 := hS.middle
    have e2 := hS.outer
    subst e1 e2
    exact ⟨S, good, ⟨sc, R, h⟩, hS⟩
  choose S good mem' hS using ex
  have hi (x : X) := (S x).high_equation hβ hβ1 hδ' hδ1' χ ((mem' x).elim fun sc h => h.elim fun R h => high x.1 _ _ _ sc R h (S x).Z (hS x).charts (hS x).piece (hS x).quadratic (hS x).edges)
  choose hH κ' Q' rad' ext free eqH using hi
  have gr (x : X) := (S x).graph_exponent hA.le ht hα (NNReal.coe_le_coe.mpr hαβ)
  have lo (x : X) : ∃ (κ : ∀ i : Fin (m + 2), Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) (Q : ∀ i : Fin (m + 2), (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)), StackRadii τ α δ v (z x) k κ Q ∧
      ((S x).regraph (gr x)).HasEquation hα hα1 hδ hδ1 χ ψ flow c0 K1 (E * (Real.sqrt τ * |Real.log τ| ^ 2)) (A * |Real.log τ| ^ N) (R * τ) (D / τ) (hH x) κ Q fun _ _ _ => True := by
    have b : ‖(z x).2.2‖ ≤ P.C := (mem' x).elim fun sc h => h.elim fun R h => h.2.2.1.1.1.le
    obtain ⟨hR0, hF, hH0, low⟩ := low v (z x) rfl b (good x).2.1 (good x).2.2
    obtain ⟨-, κ, Q, -, rad, op⟩ := low _ _ _ ((S x).regraph (gr x)).bridgesGiven (S x).Z (hS x).charts (fun y => ((hS x).piece y).1) (hS x).quadratic
    refine ⟨κ, Q, rad, fun 𝔯 h𝔯 fam => ?_⟩
    obtain ⟨K', r1', fam⟩ := scaleFamily_of_unit fam
    obtain ⟨o1, o2⟩ := op 𝔯 h𝔯 fam
    obtain ⟨Df, rd, iso⟩ := o1.exists_isomorphism
    exact ⟨o2, Df, rd, iso, trivial⟩
  choose κL QL rad eqL using lo
  have lkL (x : X) := linkL x.1 ((nX x).trans r1)
  have lkH (x : X) := linkH x.1 ((nX x).trans r2)
  have sL (x : X) (i) := (lkL x).1 (good o).2.1 i
  have sH (x : X) (i) := (lkH x).1 (good o).2.1 i
  obtain ⟨𝔯, moved, props⟩ := scales v (fun x : X => (z x).2.1) o (good o).2.1 (fun i => (sH o i).1) (fun x i => (sH x i).2.1) (fun x i j => ((sH x i).2.2.1 j).trans ((mul_le_mul_of_nonneg_left (nX x) hD₀.le).trans r0))
    (fun x i => ⟨_, _, _, _, _, (sH x i).2.2.2 (κ' o i) (κ' x i) (Q' o i) (Q' x i) (rad' o i) (rad' x i)⟩)
  choose remH DH rdH isoH solH using fun x => eqH x (𝔯 x) (fun i => (props β δ' x i (κ' x i) (Q' x i)).1) fun i => (props β δ' x i (κ' x i) (Q' x i)).2
  choose remL DL rdL isoL _ using fun x => eqL x (𝔯 x) (fun i => (props β δ' x i (κ' x i) (Q' x i)).1) fun i => (props α δ x i (κL x i) (QL x i)).2
  let 𝓗 : StackSurfaces z o P.W P.κ P.d P.r₀ P.A C₁ ρ v P.q τ χ.χ ψ hβ hβ1 hδ' hδ1' c0 12 12 K1 20 k' :=
    ⟨S, κ', Q', rad', hH, 𝔯, fun x i => (props β δ' x i (κ' x i) (Q' x i)).1, moved, fun x i => (props β δ' x i (κ' x i) (Q' x i)).2, DH, rdH⟩
  let 𝓠 : StackPair z o P.W P.κ P.d P.r₀ P.A (4 * P.A) C₁ ρ v P.q τ χ.χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0 12 12 K1 20 k k' :=
    ⟨𝓗, gr, κL, QL, rad, fun x i => (props α δ x i (κL x i) (QL x i)).2, DL, rdL⟩
  have cz : ContinuousOn (stackInput P.psi τ) (closedBall 0 r) := cont.mono (closedBall_subset_closedBall r3)
  have exact' : ∀ f ∈ closedBall (0 : StackingFinitePhases n m) r, stackingPhysicalExactEquations n m v P.q τ |Real.log τ| (stackInput P.psi τ f) f := fun f hf => (mem' ⟨f, hf⟩).elim fun sc h => h.elim fun R h => h.2.1
  refine ⟨𝓠, fun x => ⟨mem' x, (hS x).charts, (hS x).piece⟩, ?_, ?_, ?_, 𝓠.low.hasOperators fun x => ⟨_, isoL x⟩, remL, (𝓗.hasOperators fun x => ⟨_, isoH x⟩).mono sA, remH, ext, free, solH, 𝓗.isNear (by positivity) sE isoH⟩
  · exact ⟨continuousOn_iff_continuous_restrict.mp cz, fun e => continuousOn_iff_continuous_restrict.mp (stackGapSlope_continuousOn v hq ht cz exact' e.1 e.2), good⟩
  · exact ⟨fun i => (sL o i).1, fun x i => (sL x i).2.1, fun x i => (sL x i).2.2.2 (κL o i) (κL x i) (QL o i) (QL x i) (rad o i) (rad x i), fun e => ((lkL o).2 e).1, fun x e => ((lkL x).2 e).2.2.1, fun x e => ((lkL x).2 e).2.2.2⟩
  · exact ⟨fun i => (sH o i).1, fun x i => (sH x i).2.1, fun x i => (sH x i).2.2.2 (κ' o i) (κ' x i) (Q' o i) (Q' x i) (rad' o i) (rad' x i), fun e => ((lkH o).2 e).1, fun x e => ((lkH x).2 e).2.2.1, fun x e => ((lkH x).2 e).2.2.2⟩


end SteklovLean.Realization.Assembly

module

public import SteklovLean.Realization.Assembly.StackingNeckTransport
public import SteklovLean.Realization.Assembly.StackingSheetOperatorForce
public import SteklovLean.Realization.Assembly.SurfaceFamily

@[expose] public section

/-! # Families of glued stackings

`StackSurface` is one glued stacking: the middle graphs, the outer sheets and the charts of the collars. `StackSurfaces` is one stacking with its operator for every parameter; nothing about the
choice is assumed to be continuous. `StackSurfaces.family` is the corresponding `SurfaceFamily`. -/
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
local instance localInstance_08b70b64_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
variable {n : ℕ → ℕ} {m : ℕ}

/-- **One glued stacking** for the data `z`: the middle graphs `B`, the outer sheets and the charts `Z` of the collars. -/
structure StackSurface (W : Pl → Pl) (κ' d r₀ A β C₁ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) where
  B : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ
  outer : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ × ℝ → ℝ
  Z : StackBridge n m × Bool → ℂ → ExteriorAmbient
  graph : ∀ e : StackBridge n m, bridgeGraph W κ' d r₀ A β v q τ z (e.1.val + 1) e.2 (B (e.1.val + 1) e.2)
  edge : ∀ e : StackBridge n m, plateauEdge τ (B (e.1.val + 1) e.2) (heightGap W v q τ z (e.1.val + 1) e.2)
  side : ∀ (e : StackBridge n m) (r : Bool), IsOuterGraph v q τ z (e.1.val + 1) e.2 (endSign r) (outer (e.1.val + 1) e.2 (endSign r))
  collar : ∀ (e : StackBridge n m) (r : Bool), IsCollarGraph W C₁ v q τ z (e.1.val + 1) e.2 (endSign r) (B (e.1.val + 1) e.2) (Z (e, r))
  piece : ∀ (e : StackBridge n m) (r : Bool), CollarPiece (1 / 20) C₁ τ (stackingPhysicalAngle n m v z (e.1.val + 1) e.2).toReal (heightSheets v q τ z ((endSheet (e, r)).val + 1)) (Z (e, r))

/-- The charts of the collars of the sheet `i + 1`, indexed by its marks. -/
def sheetCollars (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient) (i : Fin (m + 2)) (k : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1)) : ℂ → ExteriorAmbient :=
  Z (holeEnd n m i ((holeMark n m i).symm k))

theorem markSide_holeMark (i : Fin (m + 2)) (j : Fin (stackHoles n m i)) : markSide (holeMark n m i j) = endSign (holeEnd n m i j).2 := by
  have h : endSheet (holeEnd n m i j) = i := endSheet_stackEnds_symm (n := n) (m := m) ⟨i, j⟩
  have hv := congrArg Fin.val h
  have e : (holeMark n m i j).1.val.val = (holeEnd n m i j).1.1.val + 1 := rfl
  unfold markSide endSign
  rw [e]
  rcases hr : (holeEnd n m i j).2 with _ | _
  · have : (endSheet (holeEnd n m i j)).val = (holeEnd n m i j).1.1.val := by unfold Steklov.Realization.Analytic.endSheet; rw [hr]; rfl
    rw [ite_eq_left (by omega)]
    simp
  · have : (endSheet (holeEnd n m i j)).val = (holeEnd n m i j).1.1.val + 1 := by unfold Steklov.Realization.Analytic.endSheet; rw [hr]; rfl
    rw [ite_eq_right (by omega)]
    simp

section one
variable {W : Pl → Pl} {κ' d r₀ A β C₁ q τ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m}

theorem StackSurface.isSheetCollars (S : StackSurface W κ' d r₀ A β C₁ v q τ z) (i : Fin (m + 2)) : IsSheetCollars W κ' d r₀ A β C₁ v q τ z (i.val + 1) (sheetCollars S.Z i) := by
  intro l
  obtain ⟨j, rfl⟩ := (holeMark n m i).surjective l
  have h : endSheet (holeEnd n m i j) = i := endSheet_stackEnds_symm (n := n) (m := m) ⟨i, j⟩
  have eZ : sheetCollars S.Z i (holeMark n m i j) = S.Z (holeEnd n m i j) := by unfold sheetCollars; rw [Equiv.symm_apply_apply]
  rw [eZ, markSide_holeMark]
  refine ⟨⟨S.B _ _, S.outer _ _, S.graph (holeEnd n m i j).1, S.side (holeEnd n m i j).1 (holeEnd n m i j).2, S.collar (holeEnd n m i j).1 (holeEnd n m i j).2⟩, ?_⟩
  have p := S.piece (holeEnd n m i j).1 (holeEnd n m i j).2
  have h' : endSheet ((holeEnd n m i j).1, (holeEnd n m i j).2) = i := h
  rw [h'] at p
  exact p

variable {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
/-- The charts of the glued stacking. -/
def StackSurface.charts (S : StackSurface W κ' d r₀ A β C₁ v q τ z) (χ ψ : ℝ → ℝ) (κ : ∀ i, Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) (G : ∀ i, (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)) :
    SurfaceCharts Empty (StackBridge n m) (Fin (m + 2)) fun i => ((stackingSheetBase τ α δ).sheet (stackingSheetMarks v z.2.1 i (κ i) (G i))).T :=
  stackingCharts hα hα1 hδ hδ1 v z q τ χ ψ S.B (fun i j => heightGap W v q τ z i j) S.outer S.Z κ G

/-- The necks of the glued stacking are its half necks. -/
theorem StackSurface.isStackNeck (S : StackSurface W κ' d r₀ A β C₁ v q τ z) (ht : 0 < τ) (ht1 : τ < 1) (χ ψ : ℝ → ℝ) (κ G) (e : StackBridge n m) :
    IsStackNeck W χ ψ κ' d r₀ A β v q τ z (e.1.val + 1) e.2 ((S.charts hα hα1 hδ hδ1 χ ψ κ G).placedH e) := by
  refine ⟨S.B (e.1.val + 1) e.2, S.outer (e.1.val + 1) e.2, S.graph e, S.edge e, funext fun p => ?_⟩
  refine (zero_add _).trans ?_
  change stackFrame _ _ _ (stackingHalfNeck τ χ ψ (stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) _ _ _ _ _ p) = _
  rw [stackingCutLength_waist v q ht ht1 z e]
  rfl
end one

/-- The map of the sheet `i` of the phases `w₀` to the sheet of the phases `w`. -/
def stackMove (ρ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (w₀ w : StackingFinitePhases n m) (i : Fin (m + 2)) : ℝ × ℝ → ℝ × ℝ :=
  moveMap ρ (sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)) (stackSheetShift w₀ w i) 0

/-- The inverse of `stackMove`. -/
def stackMoveInv (ρ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (w₀ w : StackingFinitePhases n m) (i : Fin (m + 2)) : ℝ × ℝ → ℝ × ℝ :=
  moveInv ρ (sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)) (stackSheetShift w₀ w i) 0

/-- **One glued stacking with its operator for every parameter.** -/
structure StackSurfaces {X : Type} (z : X → StackingNormalizedHeightInput n m) (o : X) (W : Pl → Pl) (κ' d r₀ A C₁ ρ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (χ ψ : ℝ → ℝ)
    {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (c0 C Λ0 K1 : ℝ) (N0 k : ℕ) where
  S : ∀ x, StackSurface W κ' d r₀ A α C₁ v q τ (z x)
  κ : ∀ (_ : X) i, Fin 0 ⊕ Fin (stackHoles n m i) → ℝ
  Q : ∀ (_ : X) i, (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)
  radii : ∀ x i, let mk := stackingSheetMarks v (z x).2.1 i (κ x i) (Q x i)
    SheetHeightRadii (sheetTau mk.tF) (mixAngle mk.θF mk.θH) (sheetHole (stackingSheetBase τ α δ).R mk.tF) (κ x i) (k * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ k)
  hH : ∀ x e, neckDNThreshold ≤ stackingCutLength |Real.log τ| (bridgeWeight v q τ (z x) e)
  𝔯 : ∀ (_ : X) (_ : Fin (m + 2)), FilledCylinder (filledDoublingA (-(7 / 25))) → ℝ
  h𝔯 : ∀ x i, let mk := stackingSheetMarks v (z x).2.1 i (κ x i) (Q x i)
    ∀ p ∈ sheetClosedDomain (sheetTau mk.tF) (mixAngle mk.θF mk.θH) (sheetHole (stackingSheetBase τ α δ).R mk.tF), 0 ≤ 𝔯 x i p
  moved : ∀ x i p, 𝔯 x i (cylinderMap (filledDoublingA (-(7 / 25))) (stackMove ρ v (z o).2.1 (z x).2.1 i) p) = 𝔯 o i p
  scale : ∀ x i, ∃ K r1 : Unit → ℝ, IsReferenceScaleFamily (fun _ : Unit => ((stackingSheetBase τ α δ).sheet (stackingSheetMarks v (z x).2.1 i (κ x i) (Q x i))).T) (stackingSheetBase τ α δ).R C Λ0 K1 (25 / 7) N0 K r1 (fun _ => 𝔯 x i)
  D : ∀ x, PieceDifferences (EF := Empty) (SF := fun e => e.elim) (fun e => e.elim) (hH x) (fun i => ((stackingSheetBase τ α δ).sheet (stackingSheetMarks v (z x).2.1 i (κ x i) (Q x i))).T) (stackingSheetBase τ α δ).pos α δ c0 (𝔯 x) (h𝔯 x)
  reads : ∀ x, (D x).Reads hα1.le ((S x).charts hα hα1 hδ hδ1 χ ψ (κ x) (Q x))

namespace StackSurfaces
variable {X : Type} {z : X → StackingNormalizedHeightInput n m} {o : X} {W : Pl → Pl} {κ' d r₀ A C₁ ρ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {χ ψ : ℝ → ℝ}
  {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {c0 C Λ0 K1 : ℝ} {N0 k : ℕ}
  (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k)

/-- The family of glued surfaces. -/
def family : SurfaceFamily o Empty (StackBridge n m) (Fin (m + 2)) (fun _ => 0) (stackHoles n m) (stackingSheetBase τ α δ) hα1.le c0 where
  m := fun x i => stackingSheetMarks v (z x).2.1 i (𝓢.κ x i) (𝓢.Q x i)
  SF := fun _ e => e.elim
  SH := fun x e => stackingCutLength |Real.log τ| (bridgeWeight v q τ (z x) e)
  hF := fun _ e => e.elim
  hH := 𝓢.hH
  𝔯 := 𝓢.𝔯
  h𝔯 := 𝓢.h𝔯
  Φ := fun x => stackMove ρ v (z o).2.1 (z x).2.1
  moved := 𝓢.moved
  G := fun x => (𝓢.S x).charts hα hα1 hδ hδ1 χ ψ (𝓢.κ x) (𝓢.Q x)
  D := 𝓢.D
  reads := 𝓢.reads

/-- **The surfaces of the family are linked with the surface `o`**: the identifications of the sheets and of the necks. -/
structure IsLinked (Cl : ℝ) (l : ℕ) : Prop where
  apart : ∀ i, MovesApart ρ (sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v (z o).2.1 i))
  small : ∀ x i, SmallMove ρ (sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v (z o).2.1 i)) (stackSheetShift (z o).2.1 (z x).2.1 i) 0
  sheet : ∀ x i, SheetLink (stackingSheetBase τ α δ) Cl (l * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ l) (𝓢.family.m o i) (𝓢.family.m x i) (stackMove ρ v (z o).2.1 (z x).2.1 i) ∧
    SheetLink (stackingSheetBase τ α δ) Cl (l * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ l) (𝓢.family.m x i) (𝓢.family.m o i) (stackMoveInv ρ v (z o).2.1 (z x).2.1 i)
  long : ∀ e, 4 ≤ 𝓢.family.SH o e
  stretch : ∀ x e, ∀ a b : ℝ, |neckStretch (𝓢.family.SH o e) (𝓢.family.SH x e) a - neckStretch (𝓢.family.SH o e) (𝓢.family.SH x e) b - (a - b)| ≤ 1 / 2 * |a - b|
  neck : ∀ x e, ∃ h, NeckLink (𝓢.family.SH o e) (𝓢.family.SH x e) (neckStretch (𝓢.family.SH o e) (𝓢.family.SH x e)) h

variable {𝓢}
theorem IsLinked.hasLinks {Cl : ℝ} {l : ℕ} (h : 𝓢.IsLinked Cl l) : 𝓢.family.HasLinks :=
  ⟨fun e => e.elim, fun e => by linarith [h.long e], fun _ e => e.elim, h.neck, fun x i => ⟨_, _, (h.sheet x i).1⟩⟩

theorem IsLinked.movedFamily [TopologicalSpace X] {Cl : ℝ} {l : ℕ} (h : 𝓢.IsLinked Cl l) (cz : Continuous z) (good : ∀ x, goodHeights v q τ d (z x)) (i : Fin (m + 2)) :
    MovedFamily W κ' d r₀ A α C₁ ρ v q τ z (z o).2.1 i fun x => sheetCollars (𝓢.S x).Z i := by
  have eτ : sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0) = fun _ => T₀ := stack_sheetTau v (z o).2.1 i 0 (𝓢.Q o i)
  exact ⟨cz, good, eτ ▸ h.apart i, fun x => eτ ▸ h.small x i, fun x => (𝓢.S x).isSheetCollars i⟩

/-- **The conditions on the sheets of the surfaces.** -/
theorem areAdmissible (hc0 : 0 < c0) (hC : 1 ≤ C) (hΛ : 0 ≤ Λ0) (small : 4 * (stackingSheetBase τ α δ).R * (k * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ k) ≤ 1) :
    𝓢.family.AreAdmissible C Λ0 (k * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ k) := by
  intro x
  choose K r1 s using 𝓢.scale x
  exact ⟨fun i => K i (), fun i => r1 i (), fun _ => k * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ k, fun _ => le_rfl, fun i =>
    ⟨hα, hα1, hδ.le, hδ1.le, hc0, hC, hΛ, (s i).one_le_K (), (s i).r1_pos (), (s i).r1_le (), small, fun j => j.elim0, fun j => j.elim0, 𝓢.radii x i, (s i).scale ()⟩⟩
end StackSurfaces


end SteklovLean.Realization.Assembly

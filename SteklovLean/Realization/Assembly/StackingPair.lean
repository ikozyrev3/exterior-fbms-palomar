module

public import SteklovLean.Realization.Analytic.HolderExponent
public import SteklovLean.Realization.Assembly.StackingScaleForce
public import SteklovLean.Realization.Assembly.StackingSurfaces
public import SteklovLean.Realization.Assembly.SurfacePair

@[expose] public section

/-! # Glued stackings in the spaces of two exponents

`StackPair` is one family of glued stackings with the norms and the operators of two exponents. The surfaces, the charts and the scale functions are the same for both exponents. -/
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
local instance localInstance_384ec732_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
variable {n : ℕ → ℕ} {m : ℕ}


/-- **The data of the half bridges of the stackings with a smaller exponent.** Only the estimate of the half gap depends on the exponent. -/
theorem halfInnerData_exponent {A r t a c β β' : ℝ} {B : ℝ → ℝ → ℝ} {g : ℂ → ℝ} (hA : 0 ≤ A) (ht : 0 < t) (h0 : 0 < β') (hb : β' ≤ β) (h : halfInnerData A r t a c β B g) : halfInnerData (4 * A) r t a c β' B g := by
  obtain ⟨a1, a2, a3, a4, a5, gap, sm⟩ := SteklovLean.Realization.Flux.halfInnerData_mono h ht (by linarith : A ≤ 4 * A)
  obtain ⟨-, -, -, -, -, gap', -⟩ := h
  refine ⟨a1, a2, a3, a4, a5, fun r hr => ?_, sm⟩
  obtain ⟨g1, g2⟩ := gap' r hr
  have w := MemScaledHolder.exponent g1 g2 h0 hb (by norm_num : (1 : ℝ) ≤ 4) fun x hx y hy => dist_halfAnnulus hx hy
  exact ⟨w.1, w.2.trans_eq (by ring)⟩

/-- The same glued stacking with the estimate of the middle graphs for another exponent. -/
def StackSurface.regraph {W : Pl → Pl} {κ' d r₀ A A₂ β β₂ C₁ q τ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} (S : StackSurface W κ' d r₀ A β C₁ v q τ z)
    (g : ∀ e : StackBridge n m, bridgeGraph W κ' d r₀ A₂ β₂ v q τ z (e.1.val + 1) e.2 (S.B (e.1.val + 1) e.2)) : StackSurface W κ' d r₀ A₂ β₂ C₁ v q τ z :=
  ⟨S.B, S.outer, S.Z, g, S.edge, S.side, S.collar, S.piece⟩

theorem StackSurface.graph_exponent {W : Pl → Pl} {κ' d r₀ A β β₂ C₁ q τ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {z : StackingNormalizedHeightInput n m} (S : StackSurface W κ' d r₀ A β C₁ v q τ z) (hA : 0 ≤ A) (ht : 0 < τ) (h0 : 0 < β₂) (hb : β₂ ≤ β)
    (e : StackBridge n m) : bridgeGraph W κ' d r₀ (4 * A) β₂ v q τ z (e.1.val + 1) e.2 (S.B (e.1.val + 1) e.2) :=
  ⟨(S.graph e).1, halfInnerData_exponent hA ht h0 hb (S.graph e).2⟩

/-- **One family of glued stackings with the operators for two exponents** `α` and `β`. -/
structure StackPair {X : Type} (z : X → StackingNormalizedHeightInput n m) (o : X) (W : Pl → Pl) (κ' d r₀ A A₂ C₁ ρ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (χ ψ : ℝ → ℝ)
    {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {β : ℝ≥0} (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {δ' : ℝ} (hδ' : 0 < δ') (hδ1' : δ' < 1) (c0 C Λ0 K1 : ℝ) (N0 k k' : ℕ) where
  high : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hβ hβ1 hδ' hδ1' c0 C Λ0 K1 N0 k'
  graph : ∀ x (e : StackBridge n m), bridgeGraph W κ' d r₀ A₂ α v q τ (z x) (e.1.val + 1) e.2 ((high.S x).B (e.1.val + 1) e.2)
  κ : ∀ (_ : X) i, Fin 0 ⊕ Fin (stackHoles n m i) → ℝ
  Q : ∀ (_ : X) i, (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)
  radii : ∀ x i, let mk := stackingSheetMarks v (z x).2.1 i (κ x i) (Q x i)
    SheetHeightRadii (sheetTau mk.tF) (mixAngle mk.θF mk.θH) (sheetHole (stackingSheetBase τ α δ).R mk.tF) (κ x i) (k * (1 + |Real.log (stackingSheetBase τ α δ).R|) ^ k)
  scale : ∀ x i, ∃ K r1 : Unit → ℝ, IsReferenceScaleFamily (fun _ : Unit => ((stackingSheetBase τ α δ).sheet (stackingSheetMarks v (z x).2.1 i (κ x i) (Q x i))).T) (stackingSheetBase τ α δ).R C Λ0 K1 (25 / 7) N0 K r1 (fun _ => high.𝔯 x i)
  D : ∀ x, PieceDifferences (EF := Empty) (SF := fun e => e.elim) (fun e => e.elim) (high.hH x) (fun i => ((stackingSheetBase τ α δ).sheet (stackingSheetMarks v (z x).2.1 i (κ x i) (Q x i))).T) (stackingSheetBase τ α δ).pos α δ c0 (high.𝔯 x) (high.h𝔯 x)
  reads : ∀ x, (D x).Reads hα1.le (((high.S x).regraph (graph x)).charts hα hα1 hδ hδ1 χ ψ (κ x) (Q x))

namespace StackPair
variable {X : Type} {z : X → StackingNormalizedHeightInput n m} {o : X} {W : Pl → Pl} {κ' d r₀ A A₂ C₁ ρ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {χ ψ : ℝ → ℝ}
  {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {β : ℝ≥0} {hβ : 0 < (β : ℝ)} {hβ1 : (β : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {δ' : ℝ} {hδ' : 0 < δ'} {hδ1' : δ' < 1} {c0 C Λ0 K1 : ℝ} {N0 k k' : ℕ}
  (𝓠 : StackPair z o W κ' d r₀ A A₂ C₁ ρ v q τ χ ψ hα hα1 hβ hβ1 hδ hδ1 hδ' hδ1' c0 C Λ0 K1 N0 k k')

/-- The same surfaces with the norms of the exponent `α`. -/
def low : StackSurfaces z o W κ' d r₀ A₂ C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k where
  S := fun x => (𝓠.high.S x).regraph (𝓠.graph x)
  κ := 𝓠.κ
  Q := 𝓠.Q
  radii := 𝓠.radii
  hH := 𝓠.high.hH
  𝔯 := 𝓠.high.𝔯
  h𝔯 := 𝓠.high.h𝔯
  moved := 𝓠.high.moved
  scale := 𝓠.scale
  D := 𝓠.D
  reads := 𝓠.reads

/-- The pair of families of surfaces. -/
def pair : SurfacePair o Empty (StackBridge n m) (Fin (m + 2)) (fun _ => 0) (stackHoles n m) (stackingSheetBase τ β δ') hβ1.le c0 α hα1.le δ where
  high := 𝓠.high.family
  κ := 𝓠.κ
  Q := 𝓠.Q
  D := 𝓠.D
  reads := 𝓠.reads

end StackPair

/-- **The scale functions of a family of stackings**: one function on every sheet of the surface `o`, moved to the other surfaces. The conclusion holds for all radii and matrices of the norms and for all exponents. -/
theorem stacking_moved_scales {ρ d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (hd : 0 < d) (n : ℕ → ℕ) (m : ℕ) :
    ∃ e₀ K1 : ℝ, 0 < e₀ ∧ 1 ≤ K1 ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} (x : X → StackingFinitePhases n m) (o : X), stackingPhaseMetricSeparated n m v (x o) d →
      (∀ i, MovesApart ρ (sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v (x o) i))) →
      (∀ y i, SmallMove ρ (sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v (x o) i)) (stackSheetShift (x o) (x y) i) 0) →
      (∀ y i j, ‖stackShift (x o) (x y) i j‖ ≤ e₀) →
      (∀ y i, ∃ (B : SheetBase (-(7 / 25))) (C K : ℝ) (m₀ m₁ : SheetMarks 0 (stackHoles n m i) (-(7 / 25))), SheetLink B C K m₀ m₁ (stackMove ρ v (x o) (x y) i) ∧ SheetLink B C K m₁ m₀ (stackMoveInv ρ v (x o) (x y) i)) →
      ∃ 𝔯 : ∀ (_ : X) (_ : Fin (m + 2)), FilledCylinder (filledDoublingA (-(7 / 25))) → ℝ,
        (∀ y i p, 𝔯 y i (cylinderMap (filledDoublingA (-(7 / 25))) (stackMove ρ v (x o) (x y) i) p) = 𝔯 o i p) ∧
        ∀ (α : ℝ≥0) (δ : ℝ) (y : X) (i : Fin (m + 2)) κ Q,
          let mk := stackingSheetMarks v (x y) i κ Q
          (∀ p ∈ sheetClosedDomain (sheetTau mk.tF) (mixAngle mk.θF mk.θH) (sheetHole (stackingSheetBase τ α δ).R mk.tF), 0 ≤ 𝔯 y i p) ∧
          ∃ K r1 : Unit → ℝ, IsReferenceScaleFamily (fun _ : Unit => ((stackingSheetBase τ α δ).sheet mk).T) (stackingSheetBase τ α δ).R 12 12 K1 (25 / 7) 20 K r1 (fun _ => 𝔯 y i) := by
  have h2 : (0 : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) := by norm_num
  have h2' : ((1 / 2 : ℝ≥0) : ℝ) < 1 := by rw [NNReal.coe_div]; norm_num
  obtain ⟨Ks, hKs, scales⟩ := stacking_reference_scales (δ := 1 / 2) h2 h2' (by norm_num) (by norm_num) hd (stackHoles n m)
  obtain ⟨e₀, K1, he₀, hK1, trans⟩ := stacking_scale_transport hρ hρ1 (by norm_num : (1 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 3) hKs 10 n m
  refine ⟨e₀, K1, he₀, hK1, ?_⟩
  filter_upwards [trans] with τ trans v X x o sep ap sm bd links
  obtain ⟨K, r1, 𝔯₀, -, fam, -⟩ := scales |Real.log τ| (stackAngles v (x o)) (dist_stackAngles v sep) (fun _ _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ _)
  refine ⟨fun y i p => 𝔯₀ i (cylinderMap (filledDoublingA (-(7 / 25))) (stackMoveInv ρ v (x o) (x y) i) p), fun y i q => ?_, fun α δ y i κ Q => ?_⟩
  · obtain ⟨_, _, _, _, _, l1, l2⟩ := links y i
    obtain ⟨_, _, s1, -⟩ := l1.exists_map
    obtain ⟨_, _, s2, -⟩ := l2.exists_map
    refine (congrArg (𝔯₀ i) (s1.cylinderMap_leftInverse s2 (sm y i).inv_map q)).trans ?_
    refine (congrArg (𝔯₀ i) (cylinderMap_of_eq (fun p => (sm o i).inv_eq ?_) q)).symm
    have e : stackSheetShift (x o) (x o) i = 0 := by
      funext j
      match j with
      | .inr j => exact Prod.ext rfl (sub_self _)
      | .inl j => exact j.elim0
    rw [e, moveMap_zero]
  · have fam' : IsReferenceScaleFamily (fun _ : Unit => ((stackingSheetBase τ α δ).sheet (stackingSheetMarks v (x o) i κ Q)).T) (stackingSheetBase τ α δ).R 3 3 Ks (25 / 7) 10 (fun _ => K i) (fun _ => r1 i) (fun _ => 𝔯₀ i) :=
      ⟨fun _ => fam.one_le_K i, fun _ => fam.r1_pos i, fun _ => fam.r1_le i, fun _ => fam.K_le_log i, fun _ => fam.d_le i, fun _ => fam.K_le i, fun _ => fam.r1_inv_le i, fun _ => fam.scale i⟩
    have := trans v (x o) (x y) i (ap i) (sm y i) (bd y i) α δ κ κ Q Q _ _ (𝔯₀ i) fam'
    rw [show (4 : ℝ) * 3 = 12 by norm_num] at this
    exact this


end SteklovLean.Realization.Assembly

module

public import SteklovLean.Realization.Analytic.SheetTransport
public import SteklovLean.Realization.Assembly.StackingSurfaces

@[expose] public section

/-! # The operators of the glued stackings are continuous in the parameter

For every family of glued stackings that are linked with the surface `o`, the glued operators, transported by `neckStretch` on the necks and by `stackMove` on the sheets, are continuous in
the operator norm, with polynomial bounds of the transports; and the curvature of one moved height is continuous at the inner points. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
open Steklov.Realization.Analytic Jets Collar Holder Neck Interface Steklov.Realization.Nonlinear
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_a418f73d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
variable {n : ℕ → ℕ} {m : ℕ}

/-- The data of a family depend continuously on the parameter. -/
structure IsContinuousData {X : Type} [TopologicalSpace X] (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ d : ℝ) (z : X → StackingNormalizedHeightInput n m) : Prop where
  input : Continuous z
  slope : ∀ e : StackBridge n m, Continuous fun x => heightSlope v q τ (z x) (e.1.val + 1) e.2
  good : ∀ x, goodHeights v q τ d (z x)

/-- The half necks of the interface `i + 1` of every family of glued stackings are continuous. -/
def NecksCommon (n : ℕ → ℕ) (m : ℕ) (W : Pl → Pl) (χ ψ : ℝ → ℝ) (κ κ' d r₀ A β C₁ q τ : ℝ) (i : Fin (m + 1)) : Prop :=
  ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (z : X → StackingNormalizedHeightInput n m), IsContinuousData v q τ d z → (∀ x, StackSurface W κ' d r₀ A β C₁ v q τ (z x)) →
    ∀ j : Fin (n i.val + 1), NecksContinuous W χ ψ κ κ' d r₀ A β v q τ univ z (i.val + 1) j

theorem exists_necksCommon {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) (i : Fin (m + 1)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (χ : ForceProfileCutoff) (κ' A r₀ β q C₁ : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → ∀ᶠ τ : ℝ in 𝓝[>] 0, NecksCommon n m W χ.χ ψ κ κ' d r₀ A β C₁ q τ i := by
  obtain ⟨κ, hκ, fn⟩ := stacking_neck_functions hW n m hd (i.val + 1) ⟨Nat.succ_pos _, by omega⟩ hψ h0 h1
  refine ⟨κ, hκ, fun χ κ' A r₀ β q C₁ hκ' hr₀ hq hq1 => (fn χ.χ χ.smooth χ.even χ.tsupport_subset χ.nonneg (force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero) κ' A r₀ β q hκ' hr₀ hq hq1).mono fun τ fn v X _ z cz S j => ?_⟩
  exact fn v univ z j ⟨cz.input.continuousOn, fun x _ => cz.good x, (cz.slope ⟨i, j⟩).continuousOn, fun x _ => ⟨_, (S x).graph ⟨i, j⟩⟩⟩

/-- **The half necks of a family**: they are continuous and satisfy the estimates. -/
theorem stacking_necks_common {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (χ : ForceProfileCutoff) (κ' A r₀ q C₁ : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → ∃ (κn : Fin (m + 1) → ℝ) (Cn : ℝ), ∀ᶠ τ : ℝ in 𝓝[>] 0, NeckEstimates χ.χ ψ Cn A r₀ α τ ∧
      ∀ i, NecksCommon n m W χ.χ ψ (κn i) κ' d r₀ A α C₁ q τ i := by
  choose κn hκn fn using fun i : Fin (m + 1) => exists_necksCommon hW n m hd hψ h0 h1 i
  refine ⟨Finset.univ.inf' Finset.univ_nonempty κn, (Finset.lt_inf'_iff _).mpr fun i _ => hκn i, fun χ κ' A r₀ q C₁ hκ' hr₀ hq hq1 => ?_⟩
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨Cn, est⟩ := exists_neckEstimates χ.smooth χ.even χ.tsupport_subset χ.nonneg hm hψ h0 h1 hM (A := A) hr₀ hα hα1
  exact ⟨κn, Cn, est.and (eventually_all.mpr fun i => fn i χ κ' A r₀ α q C₁ (hκ'.trans (Finset.inf'_le _ (Finset.mem_univ i))) hr₀ hq hq1)⟩

namespace StackSurfaces
section
variable {X : Type} [TopologicalSpace X] {z : X → StackingNormalizedHeightInput n m} {o : X} {W : Pl → Pl} {κ' d r₀ A C₁ ρ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {χ ψ : ℝ → ℝ}
  {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {c0 C Λ0 K1 : ℝ} {N0 k : ℕ}
  (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k)

/-- `eU` is the composition of the heights on the sheet `i` with `stackMove`. -/
def IsSheetMove (i : Fin (m + 2)) (eU : ∀ x, ((stackingSheetBase τ α δ).sheet (𝓢.family.m x i)).Space ≃L[ℝ] ((stackingSheetBase τ α δ).sheet (𝓢.family.m o i)).Space) : Prop :=
  ∀ x u, ∀ p ∈ ((stackingSheetBase τ α δ).sheet (𝓢.family.m o i)).closed, ((stackingSheetBase τ α δ).sheet (𝓢.family.m o i)).toFun (eU x u) p = ((stackingSheetBase τ α δ).sheet (𝓢.family.m x i)).toFun u (𝓢.family.Φ x i p)

/-- `eQ` is the composition of the sources on the sheet `i` with `stackMove`. -/
def IsSourceMove (i : Fin (m + 2)) (eQ : ∀ x, ((stackingSheetBase τ α δ).source (𝓢.family.m x i) c0 (𝓢.family.𝔯 x i) (𝓢.family.h𝔯 x i)).Space ≃L[ℝ] ((stackingSheetBase τ α δ).source (𝓢.family.m o i) c0 (𝓢.family.𝔯 o i) (𝓢.family.h𝔯 o i)).Space) : Prop :=
  ∀ x q, ∀ p ∈ sheetClosedDomain (sheetTau (𝓢.family.m o i).tF) (mixAngle (𝓢.family.m o i).θF (𝓢.family.m o i).θH) (sheetHole (stackingSheetBase τ α δ).R (𝓢.family.m o i).tF),
    ((stackingSheetBase τ α δ).source (𝓢.family.m o i) c0 (𝓢.family.𝔯 o i) (𝓢.family.h𝔯 o i)).toFun (eQ x q) p = ((stackingSheetBase τ α δ).source (𝓢.family.m x i) c0 (𝓢.family.𝔯 x i) (𝓢.family.h𝔯 x i)).toFun q (cylinderMap (filledDoublingA (-(7 / 25))) (𝓢.family.Φ x i) p)

/-- The operators on the sheets, moved to the surface `o`, are continuous. -/
def SheetsContinuous : Prop :=
  ∀ i (Nm : ∀ x, ((stackingSheetBase τ α δ).sheet (𝓢.family.m x i)).Space →L[ℝ] ((stackingSheetBase τ α δ).source (𝓢.family.m x i) c0 (𝓢.family.𝔯 x i) (𝓢.family.h𝔯 x i)).Space),
    (∀ x, SheetOperatorData.IsSheetOperator ⟨(stackingSheetBase τ α δ).sheet (𝓢.family.m x i), c0, 𝓢.family.𝔯 x i, 𝓢.family.h𝔯 x i⟩ ((𝓢.family.G x).X i) (Nm x)) →
    ∀ eU eQ, 𝓢.IsSheetMove i eU → 𝓢.IsSourceMove i eQ →
      Continuous fun x => (eQ x : ((stackingSheetBase τ α δ).source (𝓢.family.m x i) c0 (𝓢.family.𝔯 x i) (𝓢.family.h𝔯 x i)).Space →L[ℝ] ((stackingSheetBase τ α δ).source (𝓢.family.m o i) c0 (𝓢.family.𝔯 o i) (𝓢.family.h𝔯 o i)).Space).comp
        ((Nm x).comp ((eU x).symm : ((stackingSheetBase τ α δ).sheet (𝓢.family.m o i)).Space →L[ℝ] ((stackingSheetBase τ α δ).sheet (𝓢.family.m x i)).Space))

/-- The conormals at the holes, moved to the surface `o`, are continuous. -/
def CutsContinuous : Prop :=
  ∀ i eU, 𝓢.IsSheetMove i eU → ∀ j : Fin (stackHoles n m i), Continuous fun x => ((𝓢.family.D x).holeH i j).comp ((eU x).symm : ((stackingSheetBase τ α δ).sheet (𝓢.family.m o i)).Space →L[ℝ] ((stackingSheetBase τ α δ).sheet (𝓢.family.m x i)).Space)
end

theorem exists_sheetsContinuous {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ q C₁ Cl c0 C Λ0 K1 : ℝ) (N0 k l : ℕ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C₁ → 0 < c0 → 1 ≤ C → 0 ≤ Λ0 → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (z : X → StackingNormalizedHeightInput n m) (o : X), IsContinuousData v q τ d z →
        ∀ (χ ψ : ℝ → ℝ) (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k), 𝓢.IsLinked Cl l → 𝓢.SheetsContinuous := by
  obtain ⟨κ, hκ, cont⟩ := stacking_sheet_transported_continuous hW n m hd hα1.le hδ.le hδ1
  refine ⟨κ, hκ, fun ρ hρ hρ1 κ' A r₀ q C₁ Cl c0 C Λ0 K1 N0 k l hκ' hr₀ hq hq1 hC₁ hc0 hC hΛ => ?_⟩
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [cont ρ hρ hρ1 κ' A r₀ α q C₁ hκ' hr₀ hq hq1 hC₁, lt.eventually (eventually_operator_small (Nat.cast_nonneg (α := ℝ) k) k)] with τ cont small
  intro v X _ _ z o cz χ ψ 𝓢 lk i Nm hN eU eQ hU hQ
  obtain ⟨Ka, ra, Kκ, -, adm⟩ := areAdmissible (𝓢 := 𝓢) hc0 hC hΛ (small _ (stackingSheetBase τ α δ).pos rfl) o
  exact cont v z o i (fun x => sheetCollars (𝓢.S x).Z i) (lk.movedFamily cz.input cz.good i) (𝓢.κ o i) (𝓢.Q o i) (fun x => 𝓢.κ x i) (fun x => 𝓢.Q x i) (fun x => lk.sheet x i) c0 (𝓢.𝔯 o i) (fun x => 𝓢.𝔯 x i) (𝓢.h𝔯 o i) (fun x => 𝓢.h𝔯 x i)
    (fun x => 𝓢.moved x i) (adm i) (-(𝓢.D o).sheet i) ((𝓢.reads o).sheet i) Nm hN eU eQ hU hQ

theorem exists_cutsContinuous {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d : ℝ} (hd : 0 < d) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ q C₁ Cl c0 C Λ0 K1 : ℝ) (N0 k l : ℕ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C₁ → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (z : X → StackingNormalizedHeightInput n m) (o : X), IsContinuousData v q τ d z →
        ∀ (χ ψ : ℝ → ℝ) (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k), 𝓢.IsLinked Cl l → 𝓢.CutsContinuous := by
  obtain ⟨κ, hκ, cont⟩ := stacking_half_cut_transported_continuous (δ := δ) hW n m hd hα hα1.le
  refine ⟨κ, hκ, fun ρ hρ hρ1 κ' A r₀ q C₁ Cl c0 C Λ0 K1 N0 k l hκ' hr₀ hq hq1 hC₁ => ?_⟩
  filter_upwards [cont ρ hρ hρ1 κ' A r₀ α q C₁ hκ' hr₀ hq hq1 hC₁] with τ cont
  intro v X _ _ z o cz χ ψ 𝓢 lk i eU hU j
  refine cont v z o i (fun x => sheetCollars (𝓢.S x).Z i) (lk.movedFamily cz.input cz.good i) (𝓢.κ o i) (𝓢.Q o i) (fun x => 𝓢.κ x i) (fun x => 𝓢.Q x i) (fun x => (lk.sheet x i).1) (𝓢.radii o i) eU hU j (fun x => (𝓢.D x).holeH i j) fun x => ?_
  have h := (𝓢.reads x).holeH i j
  have e : sheetCollars (𝓢.S x).Z i (holeMark n m i j) = (𝓢.S x).Z (holeEnd n m i j) := by unfold sheetCollars; rw [Equiv.symm_apply_apply]
  rw [e]
  have eC : filledDoublingC (-(7 / 25)) = 4 / 5 := filledDoublingC_stacking
  have hR : (4 / 5 : ℝ) = filledDoublingC ((stackingSheetBase τ α δ).sheet (stackingSheetMarks v (z x).2.1 i (𝓢.κ x i) (𝓢.Q x i))).T.d := eC.symm
  rw [hR]
  exact h

/-- The isomorphisms of the sheets exist with the bound `M`. -/
def HasIsomorphisms {X : Type} {z : X → StackingNormalizedHeightInput n m} {o : X} {W : Pl → Pl} {κ' d r₀ A C₁ ρ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {χ ψ : ℝ → ℝ}
    {α : ℝ≥0} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ : ℝ} {hδ : 0 < δ} {hδ1 : δ < 1} {c0 C Λ0 K1 : ℝ} {N0 k : ℕ} (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k) (M : ℝ) : Prop :=
  ∀ x i, HasSheetIsomorphisms (stackingSheetBase τ α δ) (𝓢.family.m o i) (𝓢.family.m x i) c0 (𝓢.family.h𝔯 o i) (𝓢.family.h𝔯 x i) (𝓢.family.Φ x i) M

theorem exists_hasIsomorphisms (n : ℕ → ℕ) (m : ℕ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (Cl : ℝ) {c0 C Λ0 K1 : ℝ} (N0 l : ℕ) (hc0 : 0 < c0) (hC : 1 ≤ C) (hΛ : 0 ≤ Λ0) (hK1 : 1 ≤ K1) :
    ∃ (A' : ℝ) (N : ℕ), 0 ≤ A' ∧ ∀ {X : Type} {z : X → StackingNormalizedHeightInput n m} {o : X} {W : Pl → Pl} {κ' d r₀ A C₁ ρ : ℝ} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ : ℝ} {χ ψ : ℝ → ℝ} {k : ℕ}
      (𝓢 : StackSurfaces z o W κ' d r₀ A C₁ ρ v q τ χ ψ hα hα1 hδ hδ1 c0 C Λ0 K1 N0 k), 𝓢.IsLinked Cl l → 𝓢.HasIsomorphisms (A' * (25 / 7 * (1 + |Real.log (stackingSheetBase τ α δ).R|)) ^ N) := by
  obtain ⟨A', N, hA', iso⟩ := exists_sheet_isomorphisms Cl l N0 hC hc0 hΛ hK1
  refine ⟨A', N, hA', fun {X z o W κ' d r₀ A C₁ ρ v q τ χ ψ k} 𝓢 lk x i => ?_⟩
  obtain ⟨K₀, r₁, s₀⟩ := 𝓢.scale o i
  obtain ⟨K, r₂, s⟩ := 𝓢.scale x i
  exact iso (stackingSheetBase τ α δ) (𝓢.family.m o i) (𝓢.family.m x i) (𝓢.family.h𝔯 o i) (𝓢.family.h𝔯 x i) (by norm_num) (lk.sheet x i).1 (lk.sheet x i).2 (lk.small x i).inv_map (lk.small x i).map_inv s₀ s

end StackSurfaces
end SteklovLean.Realization.Assembly

module

public import SteklovLean.Realization.Analytic.SheetCutTransport
public import SteklovLean.Realization.Analytic.SheetOperatorTransport
public import SteklovLean.Realization.Assembly.StackingMovedForce

@[expose] public section

/-! # The operators and the conormals on the sheets of the stackings are continuous in the data

The sheets of all data are identified with the sheet of the phases `w₀` by `moveMap`. `stacking_sheet_operator_continuous`: the perturbations of
the reference operator, `stacking_sheet_transported_continuous`: the operators themselves, `stacking_half_cut_transported_continuous`: the
differences of the conormals at the holes. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale hiding markCoord patchPoint
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.StackOuter
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar Steklov.Realization.Analytic.Jets
open Steklov.Realization.Analytic.Interface Steklov.Realization.Analytic.Neck
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_0a6e2542_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {n : ℕ → ℕ} {m : ℕ}

local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

theorem stack_sheetTau (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (w₀ : StackingFinitePhases n m) (i : Fin (m + 2)) (κ₀ G₀) : sheetTau (stackingSheetMarks v w₀ i κ₀ G₀).tF = fun _ : Fin 0 ⊕ Fin (stackHoles n m i) => T₀ := by
  funext j
  match j with
  | .inl j => exact j.elim0
  | .inr j => exact filledDoublingA_stacking

theorem stack_sheetHole (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (w₀ : StackingFinitePhases n m) (i : Fin (m + 2)) (κ₀ G₀) {τ : ℝ} (ht : 0 < τ) (ht1 : τ < 1) (α : ℝ≥0) (δ : ℝ) :
    sheetHole (stackingSheetBase τ α δ).R (stackingSheetMarks v w₀ i κ₀ G₀).tF = fun _ : Fin 0 ⊕ Fin (stackHoles n m i) => 5 / 2 * Real.sqrt τ / (4 / 5) := by
  funext j
  change stackingRadius |Real.log τ| / filledDoublingScale _ (sheetTau (stackingSheetMarks v w₀ i κ₀ G₀).tF j) = _
  rw [stack_sheetTau, stackingRadius_abs_log ht ht1, filledDoublingScale_stacking, annulusRadius_side]

theorem stackSheetShift_self (w : StackingFinitePhases n m) (i : Fin (m + 2)) : stackSheetShift w w i = 0 := by
  funext j
  match j with
  | .inl j => exact j.elim0
  | .inr j => exact Prod.ext rfl (sub_self _)

/-- At the phases of the domain the moved sheet is the sheet. -/
theorem movedSheet_self (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ ρ : ℝ) (z : StackingNormalizedHeightInput n m) (i : Fin (m + 2)) (Z : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient) :
    movedSheet v q τ ρ z.2.1 z i Z = gluedSheet v q τ z (i.val + 1) Z := by
  funext p
  unfold movedSheet
  rw [stackSheetShift_self, moveMap_zero]

/-- The assumptions on a family of data and collars for the sheet `i + 1`, moved to the phases `w₀`. -/
structure MovedFamily (W : Pl → Pl) (κ' d r₀ A β C ρ : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) {X : Type} [TopologicalSpace X] (z : X → StackingNormalizedHeightInput n m) (w₀ : StackingFinitePhases n m) (i : Fin (m + 2))
    (Z : X → stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient) : Prop where
  continuous : Continuous z
  good : ∀ x, goodHeights v q τ d (z x)
  apart : MovesApart ρ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i))
  small : ∀ x, SmallMove ρ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)) (stackSheetShift w₀ (z x).2.1 i) 0
  collars : ∀ x, IsSheetCollars W κ' d r₀ A β C v q τ (z x) (i.val + 1) (Z x)

/-- **The perturbation of the reference operator on a sheet of the stackings is continuous in the data.** If it is bounded for one member, it is bounded for all members and continuous in the operator norm. -/
theorem stacking_sheet_operator_continuous {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d δ : ℝ} {α : ℝ≥0} (hd : 0 < d) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ β q C : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (z : X → StackingNormalizedHeightInput n m) (w₀ : StackingFinitePhases n m) (i : Fin (m + 2))
        (Z : X → stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient), MovedFamily W κ' d r₀ A β C ρ v q τ z w₀ i Z →
        ∀ κ₀ G₀ (c0 : ℝ) (𝔯 : FilledCylinder (filledDoublingA (-(7 / 25))) → ℝ) (h𝔯),
          let O : SheetOperatorData := ⟨(stackingSheetBase τ α δ).sheet (stackingSheetMarks v w₀ i κ₀ G₀), c0, 𝔯, h𝔯⟩
          ∀ {C' Λ0 K r1 Kκ : ℝ}, O.Admissible C' Λ0 K r1 Kκ → ∀ (x₁ : X) (L₁ : O.Space →L[ℝ] O.src.Space), O.IsPerturbation (movedSheet v q τ ρ w₀ (z x₁) i (Z x₁)) L₁ →
            ∃ L : X → O.Space →L[ℝ] O.src.Space, Continuous L ∧ ∀ x, O.IsPerturbation (movedSheet v q τ ρ w₀ (z x) i (Z x)) (L x) := by
  obtain ⟨κ, hκ, cont⟩ := stacking_sheet_continuity hW n m hd α.2 hα1 hδ hδ1
  refine ⟨κ, hκ, fun ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC => ?_⟩
  filter_upwards [cont ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with τ cont (ht : 0 < τ) (ht1 : τ < 1)
  intro v X _ _ z w₀ i Z F κ₀ G₀ c0 𝔯 h𝔯 O C' Λ0 K r1 Kκ adm x₁ L₁ hL₁
  obtain ⟨Wt, hWt, hw⟩ := SheetOperatorData.exists_weight_bound adm
  obtain ⟨L, hL, hL'⟩ := SheetOperatorData.exists_continuous_family isPreconnected_univ adm (X := fun x => movedSheet v q τ ρ w₀ (z x) i (Z x)) (fun x _ t θ => movedSheet_periodic t θ) (fun x₀ _ => by
    obtain ⟨Kp, hKp, h⟩ := cont v univ z F.continuous.continuousOn (fun x _ => F.good x) i w₀ F.apart (fun x _ => F.small x) Z (fun x _ => F.collars x) x₀ (mem_univ _) (fun p => min (O.weight p / Wt) 1) fun p => min_le_right _ _
    refine ⟨max Wt 1 * Kp, one_le_mul_of_one_le_of_one_le (le_max_right _ _) hKp, fun ε hε => (h ε hε).mono fun x hx => ?_⟩
    change SheetChartComparison α δ (filledDoublingA (-(7 / 25))) (sheetTau (stackingSheetMarks v w₀ i κ₀ G₀).tF) _ (sheetHole (stackingSheetBase τ α δ).R (stackingSheetMarks v w₀ i κ₀ G₀).tF) (filledDoublingScale (-(7 / 25))) _ _ _ _ _
    rw [stack_sheetTau, stack_sheetHole v w₀ i κ₀ G₀ ht ht1, filledDoublingA_stacking, filledDoublingScale_stacking]
    have hw' : ∀ p ∈ openSheet T₀ (fun _ => T₀) (mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v w₀ i)) (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)), O.weight p ≤ Wt := by
      have h := hw
      change ∀ p ∈ openSheet (filledDoublingA (-(7 / 25))) (sheetTau (stackingSheetMarks v w₀ i κ₀ G₀).tF) _ (sheetHole (stackingSheetBase τ α δ).R (stackingSheetMarks v w₀ i κ₀ G₀).tF), _ at h
      rw [stack_sheetTau, stack_sheetHole v w₀ i κ₀ G₀ ht ht1, filledDoublingA_stacking] at h
      exact h
    intro p hp
    obtain ⟨s, s1, s2, s3⟩ := hx p hp
    refine ⟨s, s1, ?_, s3⟩
    have hle : O.weight p / Wt ≤ 1 := (div_le_one hWt).mpr (hw' p hp)
    replace s2 : min (O.weight p / Wt) 1 ≤ Kp * s := s2
    rw [min_eq_left hle, div_le_iff₀ hWt] at s2
    have hs : 0 ≤ Kp * s := mul_nonneg (by linarith) s1.pos.le
    calc O.weight p ≤ Kp * s * Wt := s2
      _ ≤ Kp * s * max Wt 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) hs
      _ = _ := by ring) (mem_univ x₁) hL₁
  exact ⟨L, continuousOn_univ.mp hL, fun x => hL' x (mem_univ _)⟩

/-- **The operators on a sheet, moved to the sheet of the member `o`, are continuous in the data.** `eU x`, `eQ x` are the compositions with the identification `moveMap`, and `L₀` is the perturbation at `o`. -/
theorem stacking_sheet_transported_continuous {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d δ : ℝ} {α : ℝ≥0} (hd : 0 < d) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ β q C : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (z : X → StackingNormalizedHeightInput n m) (o : X) (i : Fin (m + 2))
        (Z : X → stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient), MovedFamily W κ' d r₀ A β C ρ v q τ z (z o).2.1 i Z →
        let B := stackingSheetBase τ α δ
        ∀ κ₀ G₀ (κ₁ : X → Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) (G : X → (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)),
        let m₀ := stackingSheetMarks v (z o).2.1 i κ₀ G₀
        let mk := fun x => stackingSheetMarks v (z x).2.1 i (κ₁ x) (G x)
        let Φ := fun x => moveMap ρ (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (stackSheetShift (z o).2.1 (z x).2.1 i) 0
        let Ψ := fun x => moveInv ρ (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (stackSheetShift (z o).2.1 (z x).2.1 i) 0
        ∀ {Cl Kl : ℝ}, (∀ x, SheetLink B Cl Kl m₀ (mk x) (Φ x) ∧ SheetLink B Cl Kl (mk x) m₀ (Ψ x)) →
        ∀ (c0 : ℝ) (𝔯₀ : FilledCylinder (filledDoublingA (-(7 / 25))) → ℝ) (𝔯 : X → FilledCylinder (filledDoublingA (-(7 / 25))) → ℝ) (h𝔯₀) (h𝔯 : ∀ x, ∀ p ∈ sheetClosedDomain (sheetTau (mk x).tF) (mixAngle (mk x).θF (mk x).θH) (sheetHole B.R (mk x).tF), 0 ≤ 𝔯 x p),
          (∀ x p, 𝔯 x (cylinderMap (filledDoublingA (-(7 / 25))) (Φ x) p) = 𝔯₀ p) →
          let O₀ : SheetOperatorData := ⟨B.sheet m₀, c0, 𝔯₀, h𝔯₀⟩
          ∀ {C' Λ0 K r1 Kκ : ℝ}, O₀.Admissible C' Λ0 K r1 Kκ → ∀ L₀ : O₀.Space →L[ℝ] O₀.src.Space, O₀.IsPerturbation (gluedSheet v q τ (z o) (i.val + 1) (Z o)) L₀ →
            ∀ (N : ∀ x, (B.sheet (mk x)).Space →L[ℝ] (B.source (mk x) c0 (𝔯 x) (h𝔯 x)).Space), (∀ x, SheetOperatorData.IsSheetOperator ⟨B.sheet (mk x), c0, 𝔯 x, h𝔯 x⟩ (gluedSheet v q τ (z x) (i.val + 1) (Z x)) (N x)) →
            ∀ (eU : ∀ x, (B.sheet (mk x)).Space ≃L[ℝ] (B.sheet m₀).Space) (eQ : ∀ x, (B.source (mk x) c0 (𝔯 x) (h𝔯 x)).Space ≃L[ℝ] (B.source m₀ c0 𝔯₀ h𝔯₀).Space),
              (∀ x u, ∀ p ∈ (B.sheet m₀).closed, (B.sheet m₀).toFun (eU x u) p = (B.sheet (mk x)).toFun u (Φ x p)) →
              (∀ x q, ∀ p ∈ sheetClosedDomain (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (sheetHole B.R m₀.tF),
                (B.source m₀ c0 𝔯₀ h𝔯₀).toFun (eQ x q) p = (B.source (mk x) c0 (𝔯 x) (h𝔯 x)).toFun q (cylinderMap (filledDoublingA (-(7 / 25))) (Φ x) p)) →
              Continuous fun x => (eQ x : _ →L[ℝ] (B.source m₀ c0 𝔯₀ h𝔯₀).Space).comp ((N x).comp ((eU x).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (mk x)).Space)) := by
  obtain ⟨κa, hκa, cont⟩ := stacking_sheet_operator_continuous hW n m hd hα1 hδ hδ1
  obtain ⟨κb, hκb, loc⟩ := stacking_moved_sheet_local hW n m hd
  refine ⟨min κa κb, lt_min hκa hκb, fun ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC => ?_⟩
  filter_upwards [cont ρ hρ hρ1 κ' A r₀ β q C (hκ'.trans (min_le_left _ _)) hr₀ hq hq1 hC, loc ρ hρ hρ1 κ' A r₀ β q C (hκ'.trans (min_le_right _ _)) hr₀ hq hq1 hC, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ cont loc (ht : 0 < τ) (ht1 : τ < 1)
  intro v X _ _ z o i Z F B κ₀ G₀ κ₁ G m₀ mk Φ Ψ Cl Kl links c0 𝔯₀ 𝔯 h𝔯₀ h𝔯 e𝔯 O₀ C' Λ0 K r1 Kκ adm L₀ hL₀ N hN eU eQ hU hQ
  have eτ : sheetTau m₀.tF = fun _ => T₀ := stack_sheetTau v (z o).2.1 i κ₀ G₀
  have eS : sheetHole B.R m₀.tF = fun _ => 5 / 2 * Real.sqrt τ / (4 / 5) := stack_sheetHole v (z o).2.1 i κ₀ G₀ ht ht1 α δ
  have eY (x) : (fun p => gluedSheet v q τ (z x) (i.val + 1) (Z x) (Φ x p)) = movedSheet v q τ ρ (z o).2.1 (z x) i (Z x) := by
    funext p
    change gluedSheet _ _ _ _ _ _ (moveMap ρ (sheetTau m₀.tF) _ _ _ p) = _
    rw [eτ]
    rfl
  obtain ⟨L, Lc, hL⟩ := cont v z (z o).2.1 i Z F κ₀ G₀ c0 𝔯₀ h𝔯₀ adm o L₀ (by rw [movedSheet_self]; exact hL₀)
  have good (x : X) (p : Pl) (h1 : filledDoublingA (-(7 / 25)) < p.1) (h2 : (B.sheet m₀).T.outside B.R p) : GoodAt (fun q' => gluedSheet v q τ (z x) (i.val + 1) (Z x) (Φ x q')) p := by
    rw [eY]
    have h1' := h1
    rw [filledDoublingA_stacking] at h1'
    have h3 : ∀ j, sheetHole B.R m₀.tF j < holeDist (sheetTau m₀.tF j) (mixAngle m₀.θF m₀.θH j) p := h2.2
    rw [eτ, eS] at h3
    obtain ⟨𝒴, h⟩ := (loc v univ z F.continuous.continuousOn (fun x _ => F.good x) i (z o).2.1 F.apart fun x _ => F.small x).2 Z (fun x _ => F.collars x) x (mem_univ _) p ⟨h1'.le, fun j => (h3 j).le⟩
    exact h.goodAt (pure_le_nhdsWithin (mem_univ x)) (continuous_fst.continuousAt.preimage_mem_nhds (Ici_mem_nhds h1'))
  have reads (x : X) : O₀.IsSheetOperator (movedSheet v q τ ρ (z o).2.1 (z x) i (Z x)) ((eQ x : _ →L[ℝ] (B.source m₀ c0 𝔯₀ h𝔯₀).Space).comp ((N x).comp ((eU x).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (mk x)).Space))) := by
    have sm : SmallMove ρ (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (stackSheetShift (z o).2.1 (z x).2.1 i) 0 := by rw [eτ]; exact F.small x
    rw [← eY]
    exact (hN x).transport (links x).1 (links x).2 sm.inv_map sm.map_inv (eU x) (eQ x) (hU x) (hQ x) (e𝔯 x) (good x)
  let T := fun x => (eQ x : _ →L[ℝ] (B.source m₀ c0 𝔯₀ h𝔯₀).Space).comp ((N x).comp ((eU x).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (mk x)).Space))
  have co : Continuous fun x => T o + L o - L x := continuous_const.sub Lc
  exact co.congr fun x => ((reads o).add_sub (hL o) (hL x)).unique adm (reads x)

/-- The collars of the stackings satisfy the conditions at the ends of the cuts. -/
theorem collarPiece_cutEndsFlat (C : ℝ) (hC : 0 ≤ C) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (θ : ℝ) (u : stackCylinder → ℝ) (Z : ℂ → ExteriorAmbient), CollarPiece (1 / 20) C τ θ u Z → CutEndsFlat (cutChart (5 / 2 * Real.sqrt τ) Z) := by
  obtain ⟨ε₀, h0, main⟩ := HalfPiece.cutEndsFlat
  filter_upwards [root_log_small (show 0 < min (1 / 10) (ε₀ / (C + 1)) by positivity), self_mem_nhdsWithin] with τ sml (ht : 0 < τ) θ u Z hZ
  have s0 := Real.sqrt_pos.mpr ht
  obtain ⟨a1, a2, -⟩ := sml
  replace a1 := a1.trans (min_le_left _ _)
  replace a2 := a2.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at a2
  have p : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
  exact main (1 / 20) (C * (Real.sqrt τ * |Real.log τ|)) (4 / 5) θ (5 / 2 * Real.sqrt τ) Z (by norm_num) (by norm_num) (by norm_num) (by positivity) (by linarith) (by positivity) (by nlinarith) ⟨hZ.1.2, hZ.2⟩

/-- **The conormals at the holes, moved to the sheet of the member `o`, are continuous in the data.** -/
theorem stacking_half_cut_transported_continuous {W : Pl → Pl} {δ₀ : ℝ} (hW : marksInverse W δ₀) (n : ℕ → ℕ) (m : ℕ) {d δ : ℝ} {α : ℝ≥0} (hd : 0 < d) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 4 → ∀ (κ' A r₀ β q C : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → 0 < C → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] [PreconnectedSpace X] (z : X → StackingNormalizedHeightInput n m) (o : X) (i : Fin (m + 2))
        (Z : X → stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient), MovedFamily W κ' d r₀ A β C ρ v q τ z (z o).2.1 i Z →
        let B := stackingSheetBase τ α δ
        ∀ κ₀ G₀ (κ₁ : X → Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) (G : X → (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin (stackHoles n m i) → ℝ)),
        let m₀ := stackingSheetMarks v (z o).2.1 i κ₀ G₀
        let mk := fun x => stackingSheetMarks v (z x).2.1 i (κ₁ x) (G x)
        let Φ := fun x => moveMap ρ (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (stackSheetShift (z o).2.1 (z x).2.1 i) 0
        ∀ {Cl Kl Kr : ℝ}, (∀ x, SheetLink B Cl Kl m₀ (mk x) (Φ x)) → SheetHeightRadii (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (sheetHole B.R m₀.tF) κ₀ Kr →
          ∀ eU : ∀ x, (B.sheet (mk x)).Space ≃L[ℝ] (B.sheet m₀).Space, (∀ x u, ∀ p ∈ (B.sheet m₀).closed, (B.sheet m₀).toFun (eU x u) p = (B.sheet (mk x)).toFun u (Φ x p)) →
          ∀ (j : Fin (stackHoles n m i)) (N : ∀ x, (B.sheet (mk x)).Space →L[ℝ] HalfNeumannC1Jet α),
            (∀ x, IsHalfFlatDifference (B.sheet (mk x)) (4 / 5) B.R ((mk x).θH j) (cutChart (5 / 2 * Real.sqrt τ) (Z x (holeMark n m i j))) (N x)) →
              Continuous fun x => (N x).comp ((eU x).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (mk x)).Space) := by
  obtain ⟨κ, hκ, loc⟩ := stacking_moved_sheet_local hW n m hd
  refine ⟨κ, hκ, fun ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC => ?_⟩
  obtain ⟨C₂, hC₂, cmp⟩ := stacking_chart_comparison n m (α := 0) (δ := 0) le_rfl zero_le_one le_rfl zero_lt_one hd hC.le
  filter_upwards [loc ρ hρ hρ1 κ' A r₀ β q C hκ' hr₀ hq hq1 hC, cmp, collarPiece_cutEndsFlat C hC.le, root_log_small (show 0 < ρ / 40 by positivity), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
    with τ loc cmp flat sml (ht : 0 < τ) (ht1 : τ < 1)
  intro v X _ _ z o i Z F B κ₀ G₀ κ₁ G m₀ mk Φ Cl Kl Kr links rad eU hU j N hN
  have s0 := Real.sqrt_pos.mpr ht
  have a1 := sml.1
  have eR : B.R = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  set R := 5 / 2 * Real.sqrt τ with hR
  have R0 : 0 < R := by positivity
  have hk : i.val + 1 ∈ Finset.Icc 1 (m + 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let c := mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v (z o).2.1 i)
  let ψ := polarMark T₀ (c (.inr j)) (4 / 5) R
  obtain ⟨cL, loc⟩ := loc v univ z F.continuous.continuousOn (fun x _ => F.good x) i (z o).2.1 F.apart fun x _ => F.small x
  have loc := loc Z fun x _ => F.collars x
  -- the collar in the coordinates of the domain
  have col (x : X) (w : ℂ) (hw : ‖w‖ < 37 / 20 * R) : Z x (holeMark n m i j) w = movedSheet v q τ ρ (z o).2.1 (z x) i (Z x) (centreMark T₀ (c (.inr j)) (4 / 5) w) := by
    have mm := moveMap_centreMark hρ hρ1 (Δ := stackSheetShift (z o).2.1 (z x).2.1 i) (μ := 0) F.apart (.inr j) (l := 4 / 5) (l' := 4 / 5) (by norm_num) (by simp) (z := w) (by linarith)
    unfold movedSheet
    rw [mm]
    have ang : ((c (.inr j) + (stackSheetShift (z o).2.1 (z x).2.1 i (.inr j)).2 : ℝ) : Real.Angle) = ((markAngle (stackingPhysicalAngle n m v (z x)) (holeMark n m i j) : ℝ) : Real.Angle) := by
      rw [← stackAngles_holeMark]
      exact stackShift_angle v (z o).2.1 (z x).2.1 i j
    have k : markCoord (markAngle (stackingPhysicalAngle n m v (z x)) (holeMark n m i j)) (centreMark (T₀ + (stackSheetShift (z o).2.1 (z x).2.1 i (.inr j)).1) (c (.inr j) + (stackSheetShift (z o).2.1 (z x).2.1 i (.inr j)).2) (4 / 5) w) = w := by
      change centreCoord T₀ _ (4 / 5) _ = w
      rw [← centreCoord_angle ang, show T₀ + (stackSheetShift (z o).2.1 (z x).2.1 i (.inr j)).1 = T₀ from add_zero _]
      exact centreCoord_centreMark (by norm_num) (by nlinarith [Real.pi_gt_three])
    have g := stackChart_near (u := heightSheets v q τ (z x) (i.val + 1)) (Z := Z x) ((cmp v q (z x) hq hq1 (F.good x).1 (F.good x).2.1 (F.good x).2.2 (i.val + 1) hk).1) (j := holeMark n m i j) (by rw [k]; exact hw)
    rw [k] at g
    exact g.symm
  have ψ1 (y : Pl) (hy : y.2 ∈ HalfAngle) : T₀ ≤ (ψ y).1 := by
    have : 0 ≤ Real.cos y.2 := Real.cos_nonneg_of_mem_Icc hy
    change T₀ ≤ (polarMark T₀ (c (.inr j)) (4 / 5) R y).1
    rw [polarMark_eq]
    exact le_add_of_nonneg_right (by positivity)
  have smooth : ContDiff ℝ ∞ ψ := polarMark_contDiff _ _ _ _
  have cut (x₀ : X) (y : ℝ) (hy : y ∈ HalfAngle) : ∃ 𝒳, IsLocalChart (𝓝[univ] x₀) (fun x => movedVector v q τ (z o).2.1 i (z x)) x₀ {q | q.2 ∈ HalfAngle} (fun x => cutChart B.R (Z x (holeMark n m i j))) (0, y) 𝒳 := by
    have nr : ‖(R : ℂ) * Complex.exp (Jets.planeC (0, y))‖ = R := by rw [norm_polar R R0, Real.exp_zero, mul_one]
    have dist : holeDist T₀ (c (.inr j)) (ψ (0, y)) = R / (4 / 5) := (holeDist_centreMark (by norm_num) (by rw [nr]; nlinarith [Real.pi_gt_three])).trans (by rw [nr])
    have mem : ψ (0, y) ∈ closedSheet T₀ (fun _ => T₀) c fun _ => R / (4 / 5) := by
      refine ⟨ψ1 _ hy, fun l => ?_⟩
      by_cases h : l = .inr j
      · rw [h, dist]
      · have h3 : R / (4 / 5) ≤ ρ := by rw [div_le_iff₀ (by norm_num)]; linarith
        have := F.apart (.inr j) l (Ne.symm h) (ψ (0, y)) (by rw [dist]; linarith)
        linarith
    obtain ⟨𝒴, h𝒴⟩ := loc x₀ (mem_univ _) (ψ (0, y)) mem
    refine ⟨_, h𝒴.comp_map (ψ := ψ) (smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (polarMark_jac (by norm_num) R0.ne' _) ?_ ?_⟩
    · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (smooth.continuous.continuousAt.mono_left nhdsWithin_le_nhds) (by filter_upwards [self_mem_nhdsWithin] with p hp using ψ1 p hp)
    · have near : ∀ᶠ p : Pl in 𝓝[{q | q.2 ∈ HalfAngle}] (0, y), Real.exp p.1 < 37 / 20 :=
        nhdsWithin_le_nhds ((Real.continuous_exp.comp continuous_fst).continuousAt.eventually (gt_mem_nhds (by simp; norm_num)))
      filter_upwards [tendsto_snd.eventually near] with p hp
      rw [eR]
      refine col p.1 _ ?_
      rw [norm_polar _ R0]
      nlinarith
  have far : ∀ j, filledDoublingA (-(7 / 25)) + 1 ≤ (m₀.tF j).val := fun j => j.elim0
  have reads (x : X) : IsHalfFlatDifference (B.sheet m₀) (filledDoublingC (-(7 / 25))) B.R (m₀.θH j) (cutChart B.R (Z x (holeMark n m i j))) ((N x).comp ((eU x).symm : (B.sheet m₀).Space →L[ℝ] (B.sheet (mk x)).Space)) :=
    IsHalfFlatDifference.transport (links x) (eU x) (hU x) j (by rw [filledDoublingC_stacking, eR]; have := hN x; rw [eR] at this; exact this)
  obtain ⟨L, Lc, hL⟩ := SheetHeightData.exists_continuous_half_cut (H := B.sheet m₀) isPreconnected_univ hα hα1 far rad j cL (W := fun x => cutChart B.R (Z x (holeMark n m i j)))
    (fun x _ => by rw [eR]; exact flat _ _ _ (F.collars x (holeMark n m i j)).2) (fun x₀ _ y hy => cut x₀ y hy) (mem_univ o) (reads o)
  exact (continuousOn_univ.mp Lc).congr fun x => SheetHeightData.halfFlatDifference_unique (H := B.sheet m₀) hα hα1 far rad j (hL x (mem_univ _)) (reads x)


end SteklovLean.Realization.Assembly

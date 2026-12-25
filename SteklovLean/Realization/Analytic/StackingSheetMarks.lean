module

public import SteklovLean.Realization.Analytic.StackingInstance
public import SteklovLean.Realization.Analytic.StackingReferenceTheorem
public import SteklovLean.Realization.Analytic.StackingSheetPerturbation

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the sheets of the reference operator of the stacking.** `holeMark`: the holes of the sheet `i` of `balanced_stacking_reference_operator` are the marks of the sheet `i + 1` of the
construction, with the same angles. Hence `stacking_reference_sheet_perturbation`: the operator estimate for exactly those reference sheets. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_43d68790_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {n : ℕ → ℕ} {m : ℕ}

theorem endSheet_val (e : StackBridge n m × Bool) : e.1.1.val + 1 = (endSheet e).val + 1 - 1 ∨ e.1.1.val + 1 = (endSheet e).val + 1 := by
  obtain ⟨⟨i, j⟩, c⟩ := e
  cases c
  · exact .inr rfl
  · exact .inl rfl

/-- The mark of an end of a bridge. -/
def endMark (i : Fin (m + 2)) (e : {e : StackBridge n m × Bool // endSheet e = i}) : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) :=
  ⟨⟨⟨e.1.1.1.val + 1, by omega⟩, Nat.succ_pos _, by have := endSheet_val e.1; rw [e.2] at this; exact this⟩, e.1.1.2⟩

theorem endMark_bijective (i : Fin (m + 2)) : Function.Bijective (endMark (n := n) i) := by
  constructor
  · rintro ⟨⟨⟨⟨a, ha⟩, j⟩, c⟩, h⟩ ⟨⟨⟨⟨b, hb⟩, l⟩, c'⟩, h'⟩ e
    obtain ⟨e1, e2⟩ := Sigma.mk.inj e
    have e1 : a + 1 = b + 1 := congrArg (fun x => x.val.val) e1
    obtain rfl : a = b := Nat.succ_injective e1
    obtain rfl : j = l := eq_of_heq e2
    have h0 := congrArg Fin.val (h.trans h'.symm)
    cases c <;> cases c'
    · rfl
    · exact absurd h0 (by change ¬ a = a + 1; omega)
    · exact absurd h0 (by change ¬ a + 1 = a; omega)
    · rfl
  · rintro ⟨⟨⟨r, hr⟩, r0, rk⟩, j⟩
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt r0)
    change a + 1 = i.val + 1 - 1 ∨ a + 1 = i.val + 1 at rk
    rcases rk with h | h
    · exact ⟨⟨(⟨⟨a, by omega⟩, j⟩, true), Fin.ext (by change a + 1 = i.val; omega)⟩, rfl⟩
    · exact ⟨⟨(⟨⟨a, by omega⟩, j⟩, false), Fin.ext (by change a = i.val; omega)⟩, rfl⟩

/-- **The holes of the sheet `i` are the marks of the sheet `i + 1`.** -/
def holeMark (n : ℕ → ℕ) (m : ℕ) (i : Fin (m + 2)) : Fin (stackHoles n m i) ≃ stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) :=
  (Fintype.equivFin {e : StackBridge n m × Bool // endSheet e = i}).symm.trans (Equiv.ofBijective _ (endMark_bijective i))

theorem physicalAngle_bridge (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (e : StackBridge n m) :
    stackingPhysicalAngle n m v z (e.1.val + 1) e.2 = bridgePhase v z.2.1 e :=
  stackingPhysicalAngle_active n m v z e.1 e.2

/-- The angles agree. -/
theorem stackAngles_holeMark (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (i : Fin (m + 2)) (j : Fin (stackHoles n m i)) :
    stackAngles v z.2.1 i j = markAngle (stackingPhysicalAngle n m v z) (holeMark n m i j) :=
  congrArg Real.Angle.toReal (physicalAngle_bridge v z ((Fintype.equivFin {e : StackBridge n m × Bool // endSheet e = i}).symm j).1.1).symm

theorem stackingRadius_abs_log {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := by
  unfold stackingRadius
  rw [abs_of_neg (Real.log_neg h0 h1), neg_neg, Real.exp_half, Real.exp_log h0]

/-- **prop:operator on the sheets of the reference operator of the stacking.** `T` is the sheet `i` of `balanced_stacking_reference_operator` with any radii `κ` and any matrix. -/
theorem stacking_reference_sheet_perturbation (n : ℕ → ℕ) (m : ℕ) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ d C₁ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ0 : 0 < δ) (hδ : δ < 1) (hd : 0 < d)
    (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      let R := stackingRadius |Real.log τ|
      ∀ i : Fin (m + 2), let θ := markAngle (ell := m + 2) (k := i.val + 1) a
        ∀ Z : stackMarks (m + 2) (stackingHeightSourceCount n) (i.val + 1) → ℂ → ExteriorAmbient, (∀ j, CollarPiece (1 / 20) C₁ τ (θ j) (u (i.val + 1)) (Z j)) →
        ∀ (κ) (G), let T := (stackingSheetData hα hα1 hδ0 hδ R (stackHoles n m i) (stackAngles v z.2.1 i)).toSheet κ G
        ∀ {Kκ r1 K Y M : ℝ} (𝔯 : FilledCylinder (filledDoublingA T.d) → ℝ)
          (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF), 0 ≤ 𝔯 p) {w : ℝ × ℝ → ℝ},
          4 * R * Kκ ≤ 1 → SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ Kκ → 1 / |T.d| ≤ Y → 0 < r1 → r1 ≤ 1 → 1 ≤ K →
          r1⁻¹ ≤ K1 * Y ^ N0 → K ≤ K1 * Y ^ N0 →
          IsPregluingSheetScale T.d (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) (filledDoublingT T.d + 12) C K r1 Λ0 𝔯 →
          0 ≤ M → (∀ p, T.outside R p → RegularAt (filledDoublingA T.d) w p) → (∀ t θ, w (t, θ + 2 * Real.pi) = w (t, θ)) →
          SheetHeightBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ (filledDoublingT T.d + 12) w M →
          ∃ g : (T.sourceData R α δ c0 𝔯 h𝔯).Space, ‖g‖ ≤ A * Y ^ N * (Real.sqrt τ * |Real.log τ| ^ 2) * M ∧ ∀ p, filledDoublingA T.d < p.1 → T.outside R p →
            (T.sourceData R α δ c0 𝔯 h𝔯).toFun g (sheetJetPoint (filledDoublingA T.d) p) = 𝔯 (sheetJetPoint (filledDoublingA T.d) p) ^ 2 *
              (filledDoublingNativeGlobalConjugatedJacobi T.pole.le T.le_half w p - chartJacobi (stackChart τ θ (u (i.val + 1)) Z) w p) := by
  obtain ⟨A, N, hA, main⟩ := stacking_sheet_perturbation n m hα hα1.le N0 hδ0.le hδ hd hC₁ hC hΛ0 hc0 hK1
  refine ⟨A, N, hA, ?_⟩
  filter_upwards [main, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with τ main ht ht1
  have hR : stackingRadius |Real.log τ| = 5 / 2 * Real.sqrt τ := stackingRadius_abs_log ht ht1
  intro v q z hq hq1 hz sep data β a s u
  rw [hR]
  intro R i θ Z hZ κ G T
  exact main v q z hq hq1 hz sep data (i.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) Z hZ T rfl rfl ((Equiv.emptySum (Fin 0) _).trans (holeMark n m i)) (fun j =>
    match j with
    | .inl j => j.elim0
    | .inr j => stackAngles_holeMark v z i j)


end Steklov.Realization.Analytic

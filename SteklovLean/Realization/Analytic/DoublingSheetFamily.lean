module

public import SteklovLean.Realization.Analytic.DoublingSheetContinuity
public import SteklovLean.Realization.Analytic.SheetOperatorDifference

@[expose] public section

/-! **lem:continuity: the interior operators of the sheets of the doubling are continuous in the force.** On the height and source spaces of a sheet for the force `0` the perturbations `𝔯² (J_C - J_{X_F})`, `X_F = Y_F ∘ moveMap_F`, are
bounded for all forces of the ball and depend continuously on the force in the operator norm. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_e2b8d1e3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {γ b : ℕ} [NeZero γ] [NeZero b]

theorem forceShift_zero (d : ℝ) : forceShift γ b d 0 = 0 := by
  funext j
  cases j <;> simp [forceShift]

theorem heightDilation_zero {ι : Type*} (τ : ι → ℝ) : heightDilation τ (0 : ι → ℝ × ℝ) = 0 := by
  funext j
  simp [heightDilation, (Real.cosh_pos (τ j)).ne']

theorem moveMap_zero {ι : Type*} [Fintype ι] (ρ : ℝ) (τ c : ι → ℝ) (p : ℝ × ℝ) : moveMap ρ τ c 0 0 p = p := by
  simp [moveMap, moveSum, moveField, moveFlat]

/-- The identification of the sheets for the force `0` is the identity. -/
theorem moveMap_force_zero (ρ d : ℝ) (τ c : Fin γ ⊕ Fin b → ℝ) (p : ℝ × ℝ) : moveMap ρ τ c (forceShift γ b d 0) (heightDilation τ (forceShift γ b d 0)) p = p := by
  rw [forceShift_zero, heightDilation_zero, moveMap_zero]

/-- The chart of a glued sheet is periodic. -/
theorem IsGluedSheet.periodic {d : ℝ} {hu : 0 < realizationCriticalParameter d} {hu1 : realizationCriticalParameter d < 1} {r : Bool} {C : ℝ} {F : IndependentDoublingForces γ b} {X : ℝ × ℝ → ExteriorAmbient}
    (h : IsGluedSheet hu hu1 r C F X) (t θ : ℝ) : X (t, θ + 2 * Real.pi) = X (t, θ) := by
  obtain ⟨z, hz, r₃, h, a, α, K, K', B, gap, P, v, ZF, ZH, dF, dH, gF, gH, e⟩ := h
  rw [e]
  exact gluedChart_periodic (doublingOuter_periodic _ _) t θ

/-- **The interior operator of a sheet of the doubling as a function of the force.** `O` is any sheet with the centres of the force `0`, the radius `(5/2)√τ` and any admissible scale function; `Y F` are charts of the glued sheets for all
forces of the ball. If the perturbation is bounded for the force `0` (`doubling_perturbation_map`), it is bounded for all forces of the ball and continuous in the force in the operator norm. -/
theorem doubling_sheet_operator_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 ≤ (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
      ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 → ∀ κ G,
        let m₀ := doublingSheetMarks z₀ κ G
        let B := doublingSheetBase γ b hd hd1 α δ
        let τ := sheetTau m₀.tF
        let c := mixAngle m₀.θF m₀.θH
        ForceMoves γ b d ρ τ c → ∀ (c0 : ℝ) (𝔯 : FilledCylinder (filledDoublingA d) → ℝ) (h𝔯 : ∀ p ∈ sheetClosedDomain τ c (sheetHole B.R m₀.tF), 0 ≤ 𝔯 p),
          let O : SheetOperatorData := ⟨B.sheet m₀, c0, 𝔯, h𝔯⟩
          ∀ {C' Λ0 K r1 Kκ : ℝ}, O.Admissible C' Λ0 K r1 Kκ → ∀ (r : Bool) (Y : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient),
            (∀ F ∈ closedBall 0 (d ^ 2), IsGluedSheet hu hu1 r C F (Y F)) → ∀ L₀ : O.Space →L[ℝ] O.src.Space, O.IsPerturbation (Y 0) L₀ →
              ∃ L : IndependentDoublingForces γ b → O.Space →L[ℝ] O.src.Space, L 0 = L₀ ∧ ContinuousOn L (closedBall 0 (d ^ 2)) ∧
                ∀ F ∈ closedBall 0 (d ^ 2), O.IsPerturbation (fun q => Y F (moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) q)) (L F) := by
  filter_upwards [doubling_sheet_continuity γ b hC hρ hρ1 hα hα1 hδ hδ1, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d cont hd hd1
  change 0 < d at hd
  obtain ⟨hu, hu1, cont⟩ := cont
  refine ⟨hd, hd1.le, hu, hu1, fun z₀ hz₀ κ G => ?_⟩
  intro m₀ B τ c mv c0 𝔯 h𝔯 O C' Λ0 K r1 Kκ adm r Y hY L₀ hL₀
  have h0 : (0 : IndependentDoublingForces γ b) ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) := mem_closedBall_self (by positivity)
  let X := fun (F : IndependentDoublingForces γ b) (q : ℝ × ℝ) => Y F (moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) q)
  have X0 : X 0 = Y 0 := funext fun q => congrArg (Y 0) (moveMap_force_zero ρ d τ c q)
  have hL₀' : O.IsPerturbation (X 0) L₀ := by rw [X0]; exact hL₀
  have per (F) (hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) (t θ : ℝ) : X F (t, θ + 2 * Real.pi) = X F (t, θ) := by
    have h1 := moveMap_periodic ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) (t, θ)
    dsimp only at h1
    change Y F (moveMap _ _ _ _ _ (t, θ + 2 * Real.pi)) = Y F (moveMap _ _ _ _ _ (t, θ))
    rw [h1, ← (hY F hF).periodic (moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) (t, θ)).1]
    congr 1
    ext <;> simp
  obtain ⟨W, hW, hw⟩ := SheetOperatorData.exists_weight_bound adm
  obtain ⟨L, hL, hL'⟩ := SheetOperatorData.exists_continuous_family (convex_closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)).isPreconnected adm (X := X) per (fun F₀ hF₀ => by
    obtain ⟨Kp, hKp, h⟩ := cont z₀ hz₀ mv F₀ hF₀ r Y hY (fun p => min (O.weight p / W) 1) fun p => min_le_right _ _
    refine ⟨max W 1 * Kp, one_le_mul_of_one_le_of_one_le (le_max_right _ _) hKp, fun ε hε => (h ε hε).mono fun F hF p hp => ?_⟩
    obtain ⟨s, s1, s2, s3⟩ := hF p hp
    refine ⟨s, s1, ?_, s3⟩
    have hle : O.weight p / W ≤ 1 := (div_le_one hW).mpr (hw p hp)
    replace s2 : min (O.weight p / W) 1 ≤ Kp * s := s2
    rw [min_eq_left hle, div_le_iff₀ hW] at s2
    have hs : 0 ≤ Kp * s := mul_nonneg (by linarith) s1.pos.le
    calc O.weight p ≤ Kp * s * W := s2
      _ ≤ Kp * s * max W 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) hs
      _ = _ := by ring) h0 hL₀'
  exact ⟨L, (hL' 0 h0).unique adm hL₀', hL, hL'⟩


end Steklov.Realization.Analytic

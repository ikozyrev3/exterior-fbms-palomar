module

public import SteklovLean.Realization.Analytic.StackingHeights
public import SteklovLean.Realization.Analytic.StackingSheetChart

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the charts of the sheets of the constructed stacking.** `stacking_chart_comparison`: for the waists, angles and heights of the construction the chart of every sheet, with its
collars, is compared with the critical catenoid with the error `C √τ |log τ|²`. `stack_pieces`: the collars of the half bridges give the collars of all marks of a sheet. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_fd72674d_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

theorem root_log_sq_small {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.sqrt τ * |Real.log τ| ^ 2 ≤ κ := by
  have h1 : Tendsto (fun t => Real.log t * t ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have h2 := h1.pow 2
  rw [zero_pow two_ne_zero] at h2
  filter_upwards [h2.eventually_le_const hκ, self_mem_nhdsWithin] with t h ht
  have ht : 0 < t := ht
  refine le_of_eq_of_le ?_ h
  rw [mul_pow, sq_abs, ← Real.rpow_natCast (t ^ (1 / 4 : ℝ)), ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow]
  norm_num
  ring

/-- The error of the sheet at the radius of the cut. -/
theorem stackPatchError_cut {τ : ℝ} (hτ : 0 < τ) (hl : 1 ≤ |Real.log τ|) :
    τ * |Real.log τ| * (1 + |Real.log (35 / 16 * (5 / 2 * Real.sqrt τ) / 40)|) / (35 / 16 * (5 / 2 * Real.sqrt τ)) ≤ 9 * (Real.sqrt τ * |Real.log τ| ^ 2) := by
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have sq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt hτ.le
  have e1 : 35 / 16 * (5 / 2 * Real.sqrt τ) / 40 = 35 / 256 * Real.sqrt τ := by ring
  have e2 : |Real.log (35 / 256)| ≤ 7 := by
    have h1 : Real.log (35 / 256 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (35 / 256)⁻¹ by norm_num)
    rw [Real.log_inv] at h2
    rw [abs_of_nonpos h1]
    norm_num at h2 ⊢
    linarith
  have e3 : |Real.log (35 / 16 * (5 / 2 * Real.sqrt τ) / 40)| ≤ 7 + |Real.log τ| := by
    rw [e1, Real.log_mul (by norm_num) hr.ne', Real.log_sqrt hτ.le]
    refine (abs_add_le _ _).trans (add_le_add e2 ?_)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (Real.log τ)]
  rw [div_le_iff₀ (by positivity)]
  have h1 : 1 + |Real.log (35 / 16 * (5 / 2 * Real.sqrt τ) / 40)| ≤ 9 * |Real.log τ| := by linarith
  calc _ ≤ τ * |Real.log τ| * (9 * |Real.log τ|) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 9 * (τ * |Real.log τ| ^ 2) := by ring
    _ ≤ 175 / 32 * (9 * (τ * |Real.log τ| ^ 2)) := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = 175 / 32 * (9 * (Real.sqrt τ * Real.sqrt τ * |Real.log τ| ^ 2)) := by rw [sq]
    _ = _ := by ring

/-- The marks of a sheet are apart if their angles are separated by more than the diameter of two collars. -/
theorem marksApart_of_dist {J : Type} {τ d : ℝ} {θ : J → Real.Angle} (h : ∀ j k, j ≠ k → d < dist (θ j) (θ k)) (hd : 12 * Real.sqrt τ ≤ d) : MarksApart τ fun j => (θ j).toReal := by
  intro q j k hj hk
  by_contra ne
  have h1 := h j k ne
  rw [norm_markCoord] at hj hk
  have a1 := abs_wrap_le_holeDist T₀ (θ j).toReal q
  have a2 := abs_wrap_le_holeDist T₀ (θ k).toReal q
  rw [abs_wrap_eq_norm] at a1 a2
  have e (i : J) : ((q.2 - (θ i).toReal : ℝ) : Real.Angle) = (q.2 : Real.Angle) - θ i := by rw [Real.Angle.coe_sub, Real.Angle.coe_toReal]
  have b1 : ‖(q.2 : Real.Angle) - θ j‖ ≤ holeDist T₀ (θ j).toReal q := by rw [← e]; exact a1
  have b2 : ‖(q.2 : Real.Angle) - θ k‖ ≤ holeDist T₀ (θ k).toReal q := by rw [← e]; exact a2
  have h2 : dist (θ j) (θ k) ≤ ‖(q.2 : Real.Angle) - θ j‖ + ‖(q.2 : Real.Angle) - θ k‖ := by
    rw [dist_eq_norm, show θ j - θ k = ((q.2 : Real.Angle) - θ k) - ((q.2 : Real.Angle) - θ j) by abel, add_comm]
    exact norm_sub_le _ _
  have := Real.sqrt_nonneg τ
  linarith

/-- **prop:operator on the sheets of the stacking with their collars.** The constant `C₁` is the one of the collars. -/
theorem stacking_chart_comparison (n : ℕ → ℕ) (m : ℕ) {α δ d C₁ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hd : 0 < d) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      ∀ k ∈ Finset.Icc 1 (m + 2), let θ := markAngle (ell := m + 2) (k := k) a
        MarksApart τ θ ∧ ∀ Z : stackMarks (m + 2) (stackingHeightSourceCount n) k → ℂ → ExteriorAmbient, (∀ j, CollarPiece (1 / 20) C₁ τ (θ j) (u k) (Z j)) →
          ∀ (K : ℝ) (ρ : ℝ × ℝ → ℝ), 0 < K →
            (∀ p ∈ openSheet T₀ (fun _ => T₀) θ (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)), ρ p ≤ K ∧ ∀ j, ρ p ≤ K * holeDist T₀ (θ j) p) →
            SheetChartComparison α δ T₀ (fun _ => T₀) θ (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)) (annulusRadius (4 / 5)) ρ (90 * K) (C * (Real.sqrt τ * |Real.log τ| ^ 2))
              (fun p => annulusPosition (4 / 5) p.1 p.2) (stackChart τ θ (u k) Z) := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, main⟩ := stacking_sheet_comparison n m hα hα1 hδ0 hδ
  refine ⟨40 * Real.exp 4 * C₀ * 9 + 4 * Real.exp 4 * C₁, by positivity, ?_⟩
  filter_upwards [main, InitialError.root_log_small (show 0 < min (1 / 10) (d / 12) by positivity), root_log_sq_small (show 0 < ε₀ / 360 by positivity), self_mem_nhdsWithin] with τ main small sm2 ht
  have ht : 0 < τ := ht
  obtain ⟨sm, -, lg⟩ := small
  rw [le_min_iff] at sm
  intro v q z hq hq1 hz sep data β a s u k hk θ
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have err := stackPatchError_cut ht lg
  have hk' := Finset.mem_Icc.mp hk
  have apart : MarksApart τ θ := by
    refine marksApart_of_dist (d := d) (θ := fun j : stackMarks (m + 2) (stackingHeightSourceCount n) k => a j.1.val.val j.2) ?_ (by linarith [sm.2])
    rintro ⟨⟨⟨i, hi⟩, i0, ik⟩, j⟩ ⟨⟨⟨r, hr'⟩, r0, rk⟩, l⟩ ne
    change i = k - 1 ∨ i = k at ik
    change r = k - 1 ∨ r = k at rk
    have near : r = i ∨ r + 1 = i ∨ r = i + 1 := by omega
    refine marks_apart sep ⟨i0, hi⟩ ⟨r0, hr'⟩ near j l fun e => ne ?_
    obtain ⟨h1, h2⟩ := Sigma.mk.inj e
    subst h1
    rw [eq_of_heq h2]
  refine ⟨apart, fun Z hZ K ρ hK hρ => ?_⟩
  have res := stackChart_comparison (main v q z hq hq1 hz data k hk) hZ apart ht hα hα1 hδ0 hδ.le hC₀.le hC₁ hε₀ hK (by linarith [sm.1]) (by
    have h1 := (div_le_iff₀ (by positivity)).mp err
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right sm2 (show 0 ≤ 9 * (35 / 16 * (5 / 2 * Real.sqrt τ)) by positivity)
    linarith) hρ
  have le : stackPatchError C₀ τ (35 / 16 * (5 / 2 * Real.sqrt τ)) + 4 * Real.exp 4 * C₁ * (Real.sqrt τ * |Real.log τ|) ≤
      (40 * Real.exp 4 * C₀ * 9 + 4 * Real.exp 4 * C₁) * (Real.sqrt τ * |Real.log τ| ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left err (show 0 ≤ 40 * Real.exp 4 * C₀ by positivity)
    have h2 : Real.sqrt τ * |Real.log τ| ≤ Real.sqrt τ * |Real.log τ| ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hr.le
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * Real.exp 4 * C₁ by positivity)
    unfold stackPatchError
    linarith
  intro p hp
  obtain ⟨r, a1, a2, a3⟩ := res p hp
  exact ⟨r, a1, a2, fun E h1 h2 h3 h4 => (a3 E h1 h2 h3 h4).mono (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)⟩


end Steklov.Realization.Analytic

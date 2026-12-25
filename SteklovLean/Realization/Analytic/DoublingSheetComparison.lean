module

public import SteklovLean.Realization.Analytic.DoublingPieces
public import SteklovLean.Realization.Analytic.FullCollar
public import SteklovLean.Realization.Analytic.SheetPerturbationMap

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the charts of the sheets of the constructed doubling.** `doubling_chart_comparison`: for the constructed doubling, uniformly for forces `|F| ≤ d²`, the chart of each of the two
sheets, with its collars at all full and half centres, is compared with the critical catenoid with the error `C √τ |log τ| d⁻²¹`. `doubling_perturbation_map`: hence the difference of the
operators on such a sheet is a bounded linear map from the heights to the sources with this bound. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_7ee090d6_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem exp_criticalHeight {d : ℝ} (hd : 0 < d) (hd1 : d < 1 / 2) : Real.exp (realizationCriticalHeight d) ≤ Real.exp 2 * d⁻¹ ^ 10 := by
  obtain ⟨c0, c1⟩ : realizationCriticalParameter d ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have u3 : realizationCriticalParameter d ≤ 3 / 4 := by
    have : realizationCriticalParameter d ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have at3 : Real.artanh (realizationCriticalParameter d) ≤ 2 := by
    unfold Real.artanh
    have hq : (1 + realizationCriticalParameter d) / (1 - realizationCriticalParameter d) ≤ 9 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hq0 : 0 < (1 + realizationCriticalParameter d) / (1 - realizationCriticalParameter d) := div_pos (by linarith) (by linarith)
    have hs : Real.sqrt ((1 + realizationCriticalParameter d) / (1 - realizationCriticalParameter d)) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq0)]
  unfold realizationCriticalHeight
  rw [Real.exp_add, show (10 : ℝ) * Real.log (1 / d) = ((10 : ℕ) : ℝ) * Real.log (1 / d) by norm_num, Real.exp_nat_mul, Real.exp_log (by positivity), one_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr at3) (by positivity)

theorem doublingOuter_periodic {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) U W) (i : Fin 2) (x y : ℝ) :
    doublingOuter d τ A i (x, y + 2 * Real.pi) = doublingOuter d τ A i (x, y) := by
  unfold doublingOuter
  refine congrArg _ (Prod.ext rfl ?_)
  change ((y + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- The size of the logarithm at the distance `s = (35/8) e⁻³ √τ d¹⁰`. -/
theorem doubling_log_bound {d τ : ℝ} (hd : 0 < d) (hd1 : d < 1 / 2) (hτ : 0 < τ) (hl : 1 ≤ |Real.log τ|) :
    d⁻¹ + |Real.log (35 / 8 * Real.exp (-3) * Real.sqrt τ * d ^ 10 / 40)| ≤ 19 * (|Real.log τ| * d⁻¹) := by
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have e : 35 / 8 * Real.exp (-3) * Real.sqrt τ * d ^ 10 / 40 = 7 / 64 * Real.exp (-3) * Real.sqrt τ * d ^ 10 := by ring
  have k : |Real.log (7 / 64)| ≤ 4 := by
    have h1 : Real.log (7 / 64 : ℝ) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    rw [abs_of_nonpos h1, ← Real.log_inv, Real.log_le_iff_le_exp (by norm_num)]
    have h2 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h3]
    nlinarith [mul_self_nonneg (Real.exp 1), mul_le_mul h2 h2 (by norm_num) (by positivity)]
  have ld : |Real.log d| ≤ d⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos hd.le (by linarith)), ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hd)).trans (by linarith)
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hr.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, Real.log_sqrt hτ.le, Real.log_pow]
  have h : |Real.log (7 / 64) + -3 + Real.log τ / 2 + ((10 : ℕ) : ℝ) * Real.log d| ≤ 4 + 3 + |Real.log τ| / 2 + 10 * d⁻¹ := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k (by norm_num))) ?_)) ?_)
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · rw [abs_mul]
      norm_num
      exact ld
  have a1 : d⁻¹ ≤ |Real.log τ| * d⁻¹ := le_mul_of_one_le_left (by linarith) hl
  have a2 : |Real.log τ| ≤ |Real.log τ| * d⁻¹ := le_mul_of_one_le_right (by linarith) di
  linarith

/-- **The outer sheets of a family of doublings are compared with the catenoid.** -/
theorem sheet_comparison_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ → SheetComparison d (finiteDoublingWaistScale v₀ d) α δ ε₀ C A := by
  obtain ⟨L, hL, weights⟩ := DF.weights
  obtain ⟨_, _, seam⟩ := DF.seam
  obtain ⟨ε₀, C, h1, h2, main⟩ := window_sheet_comparison (I := U) (J := W) DF.pos (show 0 < 3 * L by positivity) hα hα1 hδ0 hδ
  refine ⟨ε₀, C, h1, h2, ?_⟩
  filter_upwards [weights, seam, DF.waist, DF.centres, main] with d weights seam waist cen main A v₀ hA
  obtain ⟨w1, w2, w3⟩ := weights A v₀ hA
  exact main _ (waist A v₀ hA) A (by unfold FieldChord.mass; linarith) (cen A v₀ hA) (seam A v₀ hA).1

/-- For every family of doublings: **prop:operator on the sheets of the doubling with their collars.** `Z j` is any collar map at the centre `j` with the error of the constructed collars (`doubling_half_piece`,
`doubling_full_piece`). -/
theorem doubling_chart_comparison_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α δ C₁ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (i : Fin 2) {J : Type} (e : J ≃ U ⊕ W) (t θ : J → ℝ), DoublingMarks A e t θ →
        let l := fun j => annulusRadius c (t j)
        CentresApart R t θ l ∧ ∀ Z : J → ℂ → ExteriorAmbient,
          (∀ j, ChartPiece (1 / 20) (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c (t j) (θ j) (l j) R (doublingOuter d τ A i) (Z j)) →
          ∀ (K : ℝ) (ρ : ℝ × ℝ → ℝ), 0 < K → (∀ p ∈ openSheet (Real.artanh c) t θ (fun j => R / l j), ρ p ≤ K ∧ ∀ j, ρ p ≤ K * holeDist (t j) (θ j) p) →
            SheetChartComparison α δ (Real.artanh c) t θ (fun j => R / l j) (annulusRadius c) ρ (90 * K) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 21))
              (fun p => annulusPosition c p.1 p.2) (gluedChart R t θ l (doublingOuter d τ A i) Z) := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, main⟩ := sheet_comparison_family DF hα hα1 hδ0 hδ
  obtain ⟨ε, hε, seam⟩ := DF.seam
  have gp := DF.pos
  let M := 19 * (8 / 35 * Real.exp 3)
  have hM : 0 < M := by positivity
  refine ⟨40 * Real.exp 5 * C₀ * M + 4 * Real.exp 4 * C₁, by positivity, ?_⟩
  filter_upwards [main, DF.waist, seam, DF.centres, full_centres_far 1, waist_eventually gp (root_log_small (show 0 < min (1 / 20) (ε / 8) by positivity)),
    waist_power gp (show 0 < ε₀ / 40 / M by positivity) 1 11, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d main waist seam cen far small power hd hd1 A v₀ hA c τ R i J e t θ marks l
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  obtain ⟨sm, _, lg⟩ := small _ hv
  change Real.sqrt τ ≤ _ at sm
  change 1 ≤ |Real.log τ| at lg
  rw [le_min_iff] at sm
  have pw : Real.sqrt τ * ((d⁻¹ + |Real.log τ|) ^ 1 * d⁻¹ ^ 11) ≤ ε₀ / 40 / M := power _ hv
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  have hR : 0 < R := by positivity
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have di0 : 0 < d⁻¹ := by linarith
  obtain ⟨c0, c1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
  have hW : Real.artanh c ≤ realizationCriticalHeight d := by
    unfold realizationCriticalHeight
    have : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [one_div]; exact di)
    linarith
  have gap := seam A v₀ hA
  have top (j) : t j ≤ realizationCriticalHeight d + 1 := by rw [marks.height]; exact gap.1 _
  have t0 (j) : 0 ≤ t j := by rw [marks.height]; exact a0.trans (seamPole A (e j)).1.2
  have hl (j) : 1 / 2 ≤ l j := by
    change 1 / 2 ≤ annulusRadius c (t j)
    rw [marks.height]
    rcases e j with u | w
    · exact le_trans (by norm_num) (far _ (cen A v₀ hA u))
    · change 1 / 2 ≤ annulusRadius c (Real.artanh c)
      rw [annulusRadius_boundary c0 c1]
      exact c2
  have lE (j) : l j ≤ Real.exp 3 * d⁻¹ ^ 10 := full_radius_power hd hd1 (t0 j) (top j)
  have apart : CentresApart R t θ l := marks.apart gap hl hR (by linarith [sm.2])
  refine ⟨apart, fun Z hZ K ρ hK hρ => ?_⟩
  let s := 35 / 8 * Real.exp (-3) * Real.sqrt τ * d ^ 10
  have hs : 0 < s := by positivity
  have hsl (j) : s ≤ 7 / 4 * R / l j := by
    rw [le_div_iff₀ (by linarith [hl j])]
    calc s * l j ≤ s * (Real.exp 3 * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_left (lE j) hs.le
      _ = 7 / 4 * R * (Real.exp (-3) * Real.exp 3) * (d * d⁻¹) ^ 10 := by simp only [s]; rw [eR]; ring
      _ = 7 / 4 * R := by rw [← Real.exp_add, mul_inv_cancel₀ hd.ne']; norm_num
  have hs1 : s ≤ 1 := by
    have h1 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h2 : d ^ 10 ≤ 1 := pow_le_one₀ hd.le (by linarith)
    calc s ≤ 35 / 8 * 1 * Real.sqrt τ * 1 := by simp only [s]; gcongr
      _ ≤ 1 := by linarith [sm.1]
  -- the error in terms of `d` and `τ`
  have err : τ * (d⁻¹ + |Real.log (s / 40)|) / s ≤ M * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 11) := by
    rw [div_le_iff₀ hs]
    calc τ * (d⁻¹ + |Real.log (s / 40)|) ≤ τ * (19 * (|Real.log τ| * d⁻¹)) := mul_le_mul_of_nonneg_left (doubling_log_bound hd hd1 ht lg) ht.le
      _ = 19 * (Real.sqrt τ * Real.sqrt τ) * (|Real.log τ| * d⁻¹) * (Real.exp 3 * Real.exp (-3)) * (d * d⁻¹) ^ 10 := by
          rw [← Real.exp_add, mul_inv_cancel₀ hd.ne', Real.mul_self_sqrt ht.le]; norm_num; ring
      _ = _ := by simp only [s, M]; ring
  have hsmall : τ * (d⁻¹ + |Real.log (s / 40)|) ≤ ε₀ * (s / 40) := by
    have h2 : Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 11 ≤ ε₀ / 40 / M := by
      refine le_trans ?_ pw
      rw [pow_one, mul_assoc]
      gcongr
      linarith
    rw [le_div_iff₀ hM] at h2
    have h3 := err.trans ((mul_comm _ _).trans_le h2)
    rw [div_le_iff₀ hs] at h3
    linarith
  have res := gluedChart_comparison (α := α) (δ := δ) (T := realizationCriticalHeight d + 2) (e := doublingPatchError C₀ d τ s) hZ apart hR (by linarith [sm.1]) hl (fun j => by linarith [top j]) a0 hα hα1 hδ.le
    (by positivity) (by unfold doublingPatchError; positivity) hK (fun p hp => (hρ p hp).2) fun p hp far' => by
      obtain ⟨r, q1, q2, q3⟩ := SheetComparison.away (main A v₀ hA) i hd ht hδ0 hδ.le hC₀.le hε₀ hK hR (by linarith [sm.1]) hs hs1 hl hW a0
        (fun x => ⟨e.symm x, by rw [marks.height, e.apply_symm_apply], by rw [marks.angle, e.apply_symm_apply]⟩) top hsl hsmall
        (Y' := gluedChart R t θ l (doublingOuter d τ A i) Z) (fun q hq hq' => gluedChart_away (fun j => by linarith [hl j]) (doublingOuter_periodic A i) hZ hq hq') hp.1.le (hρ p hp).1 (hρ p hp).2 far'
      exact ⟨r, q1, q2, fun E hE hEc hEb hEp => q3 E hE hEc hEb fun w hw => (hEp w hw).1.le⟩
  have le : doublingPatchError C₀ d τ s + 4 * Real.exp (realizationCriticalHeight d + 2) * (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) ≤
      (40 * Real.exp 5 * C₀ * M + 4 * Real.exp 4 * C₁) * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 21) := by
    have x0 := exp_criticalHeight hd hd1
    have x3 : Real.exp (realizationCriticalHeight d + 3) ≤ Real.exp 5 * d⁻¹ ^ 10 := by
      rw [Real.exp_add, show (5 : ℝ) = 2 + 3 by norm_num, Real.exp_add 2 3]
      have := mul_le_mul_of_nonneg_right x0 (Real.exp_pos 3).le
      linarith
    have x2 : Real.exp (realizationCriticalHeight d + 2) ≤ Real.exp 4 * d⁻¹ ^ 10 := by
      rw [Real.exp_add, show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add 2 2]
      have := mul_le_mul_of_nonneg_right x0 (Real.exp_pos 2).le
      linarith
    have y1 : doublingPatchError C₀ d τ s ≤ 40 * (Real.exp 5 * d⁻¹ ^ 10) * C₀ * (M * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 11)) := by
      unfold doublingPatchError
      gcongr
    have y2 : 4 * Real.exp (realizationCriticalHeight d + 2) * (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) ≤ 4 * (Real.exp 4 * d⁻¹ ^ 10) * (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) := by gcongr
    have y3 : 4 * (Real.exp 4 * d⁻¹ ^ 10) * (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) ≤ 4 * Real.exp 4 * C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 21) := by
      have h : 4 * (Real.exp 4 * d⁻¹ ^ 10) * (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) = 4 * Real.exp 4 * C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 20) := by ring
      rw [h]
      gcongr
      norm_num
    have y4 : 40 * (Real.exp 5 * d⁻¹ ^ 10) * C₀ * (M * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 11)) = 40 * Real.exp 5 * C₀ * M * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 21) := by ring
    linarith
  intro p hp
  obtain ⟨r, q1, q2, q3⟩ := res p hp
  exact ⟨r, q1, q2, fun E h1 h2 h3 h4 => (q3 E h1 h2 h3 h4).mono (mul_le_mul_of_nonneg_right le (Real.exp_pos _).le)⟩

/-- **prop:operator on the sheets of the doubling with their collars.** `Z j` is any collar map at the centre `j` with the error of the constructed collars (`doubling_half_piece`,
`doubling_full_piece`). -/
theorem doubling_chart_comparison (γ b : ℕ) [NeZero γ] [NeZero b] {α δ C₁ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (i : Fin 2) {J : Type} (e : J ≃ ZMod γ ⊕ ZMod b) (t θ : J → ℝ), DoublingMarks A e t θ →
        let l := fun j => annulusRadius c (t j)
        CentresApart R t θ l ∧ ∀ Z : J → ℂ → ExteriorAmbient,
          (∀ j, ChartPiece (1 / 20) (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c (t j) (θ j) (l j) R (doublingOuter d τ A i) (Z j)) →
          ∀ (K : ℝ) (ρ : ℝ × ℝ → ℝ), 0 < K → (∀ p ∈ openSheet (Real.artanh c) t θ (fun j => R / l j), ρ p ≤ K ∧ ∀ j, ρ p ≤ K * holeDist (t j) (θ j) p) →
            SheetChartComparison α δ (Real.artanh c) t θ (fun j => R / l j) (annulusRadius c) ρ (90 * K) (C * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 21))
              (fun p => annulusPosition c p.1 p.2) (gluedChart R t θ l (doublingOuter d τ A i) Z) := by
  obtain ⟨C, hC, h⟩ := doubling_chart_comparison_family (matched_doublingFamily γ b) hα hα1 hδ0 hδ hC₁
  exact ⟨C, hC, h.mono fun d h F hF z hz => h _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩⟩

/-- For every family of doublings: **prop:operator on the sheets of the constructed doubling, as a bounded map.** `O` is a sheet with the parameter `d`, the radius `R = (5/2)√τ` and centres at the poles of the construction. The
perturbation `𝔯² (J_C - J_Y)` for the chart `Y` of the sheet `i` is a bounded linear map of norm at most `A X^N √τ |log τ| d⁻²¹`. -/
theorem doubling_perturbation_map_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C₁ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (i : Fin 2) (O : SheetOperatorData) (e : Fin O.T.γ ⊕ Fin O.T.β ≃ U ⊕ W) {K r1 Kκ X : ℝ}, O.α = α → O.δ = δ → O.c0 = c0 → O.T.d = d → O.R = R → O.Admissible C Λ0 K r1 Kκ →
        1 / |d| ≤ X → r1⁻¹ ≤ K1 * X ^ N0 → K ≤ K1 * X ^ N0 → DoublingMarks A e (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) →
        let l := fun j => annulusRadius c (sheetTau O.T.tF j)
        ∀ Z : Fin O.T.γ ⊕ Fin O.T.β → ℂ → ExteriorAmbient,
          (∀ j, ChartPiece (1 / 20) (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c (sheetTau O.T.tF j) (mixAngle O.T.θF O.T.θH j) (l j) R (doublingOuter d τ A i) (Z j)) →
          ∃ L : O.Space →L[ℝ] O.src.Space, ‖L‖ ≤ B * X ^ N * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 21) ∧
            O.IsPerturbation (gluedChart R (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) l (doublingOuter d τ A i) Z) L := by
  obtain ⟨B, N, hB, main⟩ := SheetOperatorData.exists_perturbation_map hα hα1 N0 hδ0 hδ.le hC hΛ0 hc0 hK1
  obtain ⟨C₂, hC₂, comp⟩ := doubling_chart_comparison_family DF hα.le hα1 hδ0 hδ hC₁
  refine ⟨B * C₂, N, by positivity, ?_⟩
  filter_upwards [comp, self_mem_nhdsWithin] with d comp hd A v₀ hA c τ R i O e K r1 Kκ X e1 e2 e3 e4 e5 h hX hr hK marks l Z hZ
  change 0 < d at hd
  subst e4
  obtain ⟨-, cmp⟩ := comp A v₀ hA i e _ _ marks
  have cmp := cmp Z hZ
  obtain ⟨L, L1, L2⟩ := main O (Y' := gluedChart R (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) l (doublingOuter O.T.d τ A i) Z) e1 e2 e3 h hX hr hK
    (show 0 ≤ C₂ * (Real.sqrt τ * |Real.log τ| * O.T.d⁻¹ ^ 21) by positivity) (gluedChart_periodic (doublingOuter_periodic A i)) fun K' ρ hK' hρ => by
      rw [e5] at hρ ⊢
      exact cmp K' ρ hK' hρ
  exact ⟨L, L1.trans (le_of_eq (by ring)), L2⟩

/-- **prop:operator on the sheets of the constructed doubling, as a bounded map.** `O` is a sheet with the parameter `d`, the radius `R = (5/2)√τ` and centres at the poles of the construction. The
perturbation `𝔯² (J_C - J_Y)` for the chart `Y` of the sheet `i` is a bounded linear map of norm at most `A X^N √τ |log τ| d⁻²¹`. -/
theorem doubling_perturbation_map (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ C₁ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hC₁ : 0 ≤ C₁) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let c := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (i : Fin 2) (O : SheetOperatorData) (e : Fin O.T.γ ⊕ Fin O.T.β ≃ ZMod γ ⊕ ZMod b) {K r1 Kκ X : ℝ}, O.α = α → O.δ = δ → O.c0 = c0 → O.T.d = d → O.R = R → O.Admissible C Λ0 K r1 Kκ →
        1 / |d| ≤ X → r1⁻¹ ≤ K1 * X ^ N0 → K ≤ K1 * X ^ N0 → DoublingMarks A e (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) →
        let l := fun j => annulusRadius c (sheetTau O.T.tF j)
        ∀ Z : Fin O.T.γ ⊕ Fin O.T.β → ℂ → ExteriorAmbient,
          (∀ j, ChartPiece (1 / 20) (C₁ * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 10)) (Real.artanh c) c (sheetTau O.T.tF j) (mixAngle O.T.θF O.T.θH j) (l j) R (doublingOuter d τ A i) (Z j)) →
          ∃ L : O.Space →L[ℝ] O.src.Space, ‖L‖ ≤ B * X ^ N * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 21) ∧
            O.IsPerturbation (gluedChart R (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) l (doublingOuter d τ A i) Z) L := by
  obtain ⟨B, N, hB, h⟩ := doubling_perturbation_map_family (matched_doublingFamily γ b) hα hα1 N0 hδ0 hδ hC₁ hC hΛ0 hc0 hK1
  exact ⟨B, N, hB, h.mono fun d h F hF z hz => h _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩⟩


end Steklov.Realization.Analytic

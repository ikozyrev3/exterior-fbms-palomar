module

public import SteklovLean.Realization.Analytic.SheetPatch
public import SteklovLean.Realization.Analytic.StackingSheetOperator

@[expose] public section

/-! **prop:operator on the sheets of the stacking, away from the collars.** The patch comparison `SheetChartComparison` at the points whose distance to the marks is at least `s`,
from the comparison of the sheets with the critical catenoid. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_2d474076_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

theorem abs_wrap_le_chord (x : ℝ) : |wrap x| ≤ 3 * angleChord (x : Real.Angle) := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.coe_toReal (x : Real.Angle))
  have h1 := abs_wrap_le_shift x (-n)
  have h2 := angleChord_lower_bound_toReal (x : Real.Angle)
  have e : (x : Real.Angle).toReal = x + 2 * Real.pi * n := by linarith
  rw [e] at h2
  have h3 : |wrap x| ≤ |x + 2 * Real.pi * n| := h1.trans (le_of_eq (by push_cast; congr 1; ring))
  linarith

/-- The coordinate distance to a mark is bounded by the distance used on the wall. -/
theorem holeDist_le_wall (c : ℝ) {q : ℝ × ℝ} (hq : T₀ ≤ q.1) : holeDist T₀ c q ≤ 3 * (q.1 - T₀ + angleChord ((-c + q.2 : ℝ) : Real.Angle)) := by
  have h1 := abs_wrap_le_chord (q.2 - c)
  rw [show q.2 - c = -c + q.2 by ring] at h1
  have h2 : holeDist T₀ c q ≤ |q.1 - T₀| + |wrap (q.2 - c)| := by
    unfold holeDist
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [sq_abs (q.1 - T₀), sq_abs (wrap (q.2 - c)), abs_nonneg (q.1 - T₀), abs_nonneg (wrap (q.2 - c)),
      mul_nonneg (abs_nonneg (q.1 - T₀)) (abs_nonneg (wrap (q.2 - c)))]
  rw [abs_of_nonneg (by linarith : 0 ≤ q.1 - T₀), show q.2 - c = -c + q.2 by ring] at h2
  linarith

theorem abs_sub_le_holeDist (t0 c : ℝ) (q : ℝ × ℝ) : |q.1 - t0| ≤ holeDist t0 c q :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem stack_wall_le_two : T₀ ≤ 2 := by
  have h : T₀ = Real.log 9 / 2 := by
    rw [Real.artanh_eq_half_log (by norm_num [Set.mem_Icc])]
    norm_num
    ring
  have h9 : Real.log 9 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 := Real.add_one_le_exp (2 : ℝ)
    have h2 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    nlinarith
  linarith

/-- The error of the operator on the sheets of the stacking at the distance `s` from the marks. -/
def stackPatchError (C τ s : ℝ) : ℝ := 40 * Real.exp 4 * C * (τ * |Real.log τ| * (1 + |Real.log (s / 40)|) / s)

/-- **The patch comparison away from the marks.** The scale at the point `p` is `x/8` for a given `x ∈ [s, 1]` that is at most the distance to the marks, and `1` on the end. The chart `Y'` is
the outer sheet at the distance `19s/20` from the marks, and is arbitrary nearer to them. -/
theorem StackSheetComparison.patch {J : Type} {τ α δ ε₀ C s : ℝ} {v : J → ℝ} {u : stackCylinder → ℝ} (h : StackSheetComparison τ α δ ε₀ C v u) (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (hs : 0 < s) (hsmall : τ * |Real.log τ| * (1 + |Real.log (s / 40)|) ≤ ε₀ * (s / 40)) (hε₀ : 0 < ε₀) {Y' : ℝ × ℝ → ExteriorAmbient}
    (hY : ∀ q : ℝ × ℝ, T₀ ≤ q.1 → (∀ j, 19 / 20 * s ≤ holeDist T₀ (v j) q) → Y' q = outerSheet (4 / 5) u (cylinderPoint T₀ q)) {p : ℝ × ℝ} (hp : T₀ ≤ p.1) {x : ℝ}
    (hsx : s ≤ x) (hx1 : x ≤ 1) (hx : ∀ j, x ≤ holeDist T₀ (v j) p) :
    ∃ r, IsScaleAt (fun _ : J => T₀) v r p ∧ x ≤ 40 * r ∧ ∀ E : Set (ℝ × ℝ), IsOpen E → Convex ℝ E → E ⊆ ball 0 1 → (∀ w ∈ E, T₀ ≤ (patchPoint p.1 p.2 r w).1) →
      ChartComparison α (annulusRadius (4 / 5) p.1 * r) (stackPatchError C τ s * Real.exp (-δ * p.1)) E
        (fun w => annulusPosition (4 / 5) (patchPoint p.1 p.2 r w).1 (patchPoint p.1 p.2 r w).2) fun w => Y' (patchPoint p.1 p.2 r w) := by
  have x0 : 0 < x := hs.trans_le hsx
  set L := τ * |Real.log τ| with hL
  have L0 : 0 ≤ L := by positivity
  have hT := stack_wall_le_two
  have key : L * (1 + |Real.log (s / 40)|) / s * 40 * C ≤ stackPatchError C τ s * Real.exp (-4) := by
    unfold stackPatchError
    rw [← hL]
    refine le_of_eq ?_
    have : Real.exp 4 * Real.exp (-4) = 1 := by rw [← Real.exp_add]; norm_num
    linear_combination (-(40 * C * (L * (1 + |Real.log (s / 40)|) / s))) * this
  by_cases ht : p.1 ≤ T₀ + 2
  · have r0 : 0 < x / 40 := by positivity
    have hlog : |Real.log (x / 40)| ≤ |Real.log (s / 40)| := by
      have h1 : Real.log (s / 40) ≤ Real.log (x / 40) := Real.log_le_log (by positivity) (by linarith)
      have h2 : Real.log (x / 40) ≤ 0 := Real.log_nonpos r0.le (by linarith)
      rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
    have hnum : L * (1 + |Real.log (x / 40)|) ≤ L * (1 + |Real.log (s / 40)|) := mul_le_mul_of_nonneg_left (by linarith) L0
    refine ⟨x / 40, ⟨r0, by linarith, fun j => (by linarith : x / 40 ≤ x).trans (hx j)⟩, by linarith, fun E hE hEc hEb hEp => ?_⟩
    have far (w : ℝ × ℝ) (hw : w ∈ E) (j : J) : 19 / 20 * x ≤ holeDist T₀ (v j) (patchPoint p.1 p.2 (x / 40) w) := by
      have h1 := holeDist_sub_le T₀ (v j) p (patchPoint p.1 p.2 (x / 40) w)
      have h2 : dist p (patchPoint p.1 p.2 (x / 40) w) = x / 40 * dist 0 w := by
        rw [← dist_patchPoint (t := p.1) (θ := p.2) r0.le]; simp [patchPoint]
      have h3 : dist 0 w < 1 := by rw [dist_comm]; exact hEb hw
      rw [h2] at h1
      nlinarith [hx j]
    refine ((h.1 (x / 40) (x / 40) p.1 p.2 E hE hEc hEb r0 (by linarith) r0 le_rfl (hnum.trans (hsmall.trans (mul_le_mul_of_nonneg_left (by linarith) hε₀.le))) hp (by linarith)
      fun w hw => ⟨hEp w hw, fun j => ?_⟩).mono ?_).congr hE fun w hw => hY _ (hEp w hw) fun j => (by linarith : 19 / 20 * s ≤ 19 / 20 * x).trans (far w hw j)
    · have h1 := far w hw j
      have h2 := holeDist_le_wall (v j) (hEp w hw)
      change x / 40 ≤ (patchPoint p.1 p.2 (x / 40) w).1 - T₀ + angleChord ((-v j + (patchPoint p.1 p.2 (x / 40) w).2 : ℝ) : Real.Angle)
      linarith
    · have h1 : L * (1 + |Real.log (x / 40)|) / (x / 40) ≤ L * (1 + |Real.log (s / 40)|) / s * 40 := by
        rw [div_div_eq_mul_div, div_mul_eq_mul_div]
        exact div_le_div₀ (by positivity) (by linarith) hs hsx
      have h2 : Real.exp (-4) ≤ Real.exp (-δ * p.1) := Real.exp_le_exp.mpr (by nlinarith [wall_pos.trans hp])
      have h3 : 0 ≤ stackPatchError C τ s := by unfold stackPatchError; positivity
      calc _ ≤ C * (L * (1 + |Real.log (s / 40)|) / s * 40) := mul_le_mul_of_nonneg_left h1 hC
        _ = L * (1 + |Real.log (s / 40)|) / s * 40 * C := by ring
        _ ≤ _ := key.trans (mul_le_mul_of_nonneg_left h2 h3)
  · push Not at ht
    have hd (q : ℝ × ℝ) (hq : T₀ + 1 ≤ q.1) (j : J) : 1 ≤ holeDist T₀ (v j) q := by
      refine le_trans ?_ (abs_sub_le_holeDist T₀ (v j) q)
      rw [abs_of_nonneg (by linarith)]
      linarith
    refine ⟨1, ⟨one_pos, le_rfl, hd p (by linarith)⟩, by linarith, fun E hE hEc hEb hEp => ?_⟩
    have up (w : ℝ × ℝ) (hw : w ∈ E) : T₀ + 1 ≤ p.1 + w.1 := by
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp (hEb hw)
      have h2 := (abs_le.mp ((norm_fst_le w).trans h1.le)).1
      linarith
    have res := h.2 p.1 p.2 E hE hEc hEb hp up
    have eP (w : ℝ × ℝ) : patchPoint p.1 p.2 1 w = (p.1 + w.1, p.2 + w.2) := by simp [patchPoint]
    simp only [eP, mul_one]
    refine (res.mono ?_).congr hE fun w hw => hY _ (by have := up w hw; linarith) fun j => ?_
    · rw [neg_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h1 : L ≤ L * (1 + |Real.log (s / 40)|) / s := by
        rw [le_div_iff₀ hs]
        exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Real.log (s / 40))]) L0
      have h2 : (1 : ℝ) ≤ 40 * Real.exp 4 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
      unfold stackPatchError
      calc C * L ≤ C * (L * (1 + |Real.log (s / 40)|) / s) := mul_le_mul_of_nonneg_left h1 hC
        _ ≤ 40 * Real.exp 4 * (C * (L * (1 + |Real.log (s / 40)|) / s)) := le_mul_of_one_le_left (by positivity) h2
        _ = _ := by ring
    · linarith [hd (p.1 + w.1, p.2 + w.2) (up w hw) j]


end Steklov.Realization.Analytic

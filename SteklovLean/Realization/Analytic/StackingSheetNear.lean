module

public import SteklovLean.Realization.Analytic.RecentreBack
public import SteklovLean.Realization.Analytic.StackingHeights

@[expose] public section

/-! **prop:operator, the outer sheets of the stacking in the recentred frames.** `stack_sheet_near`: the graph of an outer sheet of a half bridge of the stacking (`stackSheetGraph`)
is the graph obtained from the tube of the mark: over each point `x` of the matching half annulus lies the point of the tube with coordinate close to `x` and with height the value of the
sheet divided by the length of the position. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Pl" => ℝ × ℝ
local notation "V" => ℂ × ℝ

/-- `recentreBack` is a left inverse of `recentre`. -/
theorem back_recentre {q : Pl} {y : V} (hy : (q, y) ∈ recentreOpen) : recentreBack q (recentre q y) = y := by
  obtain ⟨hd, hs⟩ := hy
  change 0 < sphereChartDenom (chartVec y) at hd
  let L := articleHalfRecenteringQTransposeLinearIsometryEquiv q.1 q.2
  let X := sphereChart (chartVec y)
  change L.symm X + sphereChartXAxis ≠ 0 at hs
  have e1 : chartVec (recentre q y) = sphereChartInverse (L.symm X) := by
    obtain ⟨h0, h1, h2⟩ := chartVec_coord (recentre q y)
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  change chartSplit (sphereChartInverse (L (sphereChart (chartVec (recentre q y))))) = y
  rw [e1, sphereChart_rightInverse _ hs, L.apply_symm_apply, sphereChartInverse_leftInverse_of_denom_pos _ hd, chartSplit_vec]

/-- **The outer sheets of the stacking near a mark.** -/
theorem stack_sheet_near {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ (θ : Real.Angle) (b p ρ : ℝ) (f : stackCylinder → ℝ) (S : Set stackCylinder) (g : Pl → stackCylinder) (h : Pl → ℝ),
    stackSheetGraph θ b p ρ f S g h → 0 < ρ → ρ ≤ δ → ‖((b, p) : Pl)‖ ≤ δ * ρ → (∀ y ∈ halfAnnulus ρ, |f (g y)| ≤ ρ) → ∀ x : ℂ, (x.re, x.im) ∈ halfAnnulus ρ →
      ∃ q : stackCylinder, ‖halfMark (4 / 5) θ q - x‖ ≤ η * ρ ∧
        recentreBack (b, p) (halfTube (4 / 5) θ.toReal (halfMark (4 / 5) θ q, f q / halfLength (4 / 5) θ.toReal (halfMark (4 / 5) θ q))) = (x, h (x.re, x.im)) := by
  have c0 : (0 : ℝ) < 4 / 5 := by norm_num
  have c1 : (4 / 5 : ℝ) < 1 := by norm_num
  obtain ⟨r', M, hr, hM, bd⟩ := tube_bounds_half stackBox_compact stackBox_range
  have M2 := hM 2
  obtain ⟨r₀, δ₀, D, hr₀, hδ₀, hD, near, -⟩ := recentre_uniform one_pos
  refine ⟨min (min (r' / 17) (r₀ / 9)) (min (η / (2 * (M 2 * 256 + 1))) (min (min δ₀ 1) (η / (2 * (D + 1))))), by positivity, ?_⟩
  intro θ b p ρ f S g h G hρ hρδ hq ctrl x hx
  have hle := le_refl (min (min (r' / 17) (r₀ / 9)) (min (η / (2 * (M 2 * 256 + 1))) (min (min δ₀ 1) (η / (2 * (D + 1))))))
  set δ := min (min (r' / 17) (r₀ / 9)) (min (η / (2 * (M 2 * 256 + 1))) (min (min δ₀ 1) (η / (2 * (D + 1)))))
  have hδ : 0 < δ := by positivity
  obtain ⟨⟨d1, d2⟩, d3, ⟨d4, d5⟩, d6⟩ : (δ ≤ r' / 17 ∧ δ ≤ r₀ / 9) ∧ δ ≤ η / (2 * (M 2 * 256 + 1)) ∧ (δ ≤ δ₀ ∧ δ ≤ 1) ∧ δ ≤ η / (2 * (D + 1)) := by
    simpa only [δ, le_min_iff] using hle
  rw [le_div_iff₀ (by positivity)] at d3 d6
  let q := g (x.re, x.im)
  let P := halfMark (4 / 5) θ q
  let s := f q / halfLength (4 / 5) θ.toReal P
  let y : V := (x, h (x.re, x.im))
  have hP0 := (halfMark_point c0 θ q).2.2
  have l1 := halfLength_one c0 c1 θ.toReal hP0
  have hs : |s| ≤ ρ := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le l1)]
    exact (div_le_self (abs_nonneg _) l1).trans (ctrl _ hx)
  have hP : ‖P‖ ≤ 16 * ρ := by
    have lift := G.base_lift _ hx
    have k (t : ℝ) (h : |t| ≤ ‖collarLift θ q‖) : |4 / 5 * t| ≤ 8 * ρ := by
      rw [abs_mul, abs_of_pos c0]; linarith [h.trans lift]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have h1 := k _ (norm_fst_le (collarLift θ q))
    have h2 := k _ (norm_snd_le (collarLift θ q))
    change |4 / 5 * (collarLift θ q).1| + |4 / 5 * (collarLift θ q).2| ≤ _
    linarith
  have nx : ‖x‖ ≤ 4 * ρ := by
    have h1 := hx.2.2
    rwa [show physicalRadiusFlatDisplacement (x.re, x.im) = ‖x‖ by rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl] at h1
  have ny : ‖y‖ < r₀ := max_lt (by linarith) (by have := G.height_le _ hx; change |h (x.re, x.im)| < _; linarith)
  have q1 : δ * ρ ≤ δ₀ := by
    have := mul_le_mul d4 (hρδ.trans d5) hρ.le hδ₀.le
    linarith
  obtain ⟨n1, -, n3⟩ := near (b, p) (hq.trans q1) y (mem_ball_zero_iff.mpr ny)
  -- the point of the sheet in the two frames
  have key : halfTube (4 / 5) θ.toReal (P, s) = recentre (b, p) y := by
    refine (half_sheet c0 c1 θ f q).trans ?_
    change chartSplit (sphereChartInverse ((halfFrame (4 / 5) θ).symm (outerSheet (4 / 5) f q))) = _
    have e : articlePregluingVerticalGraphPoint h (x.re, x.im) = chartVec y := by
      obtain ⟨h0, h1, h2⟩ := chartVec_coord y
      ext i; fin_cases i
      · exact Eq.trans (by simp [articlePregluingVerticalGraphPoint]; rfl) h0.symm
      · exact Eq.trans (by simp [articlePregluingVerticalGraphPoint]; rfl) h1.symm
      · exact Eq.trans (by simp [articlePregluingVerticalGraphPoint]; rfl) h2.symm
    rw [← G.graph _ hx, stackFrame_recentre, LinearIsometryEquiv.symm_apply_apply, e]
    rfl
  refine ⟨q, ?_, by rw [show halfTube (4 / 5) θ.toReal _ = _ from key]; exact back_recentre n1⟩
  have nz : ‖((P, s) : V)‖ ≤ 16 * ρ := max_le hP (hs.trans (by linarith))
  have two := tube_second (bd _ (mem_stackBox θ)) hr M2 (y := (P, s)) ⟨⟨hP0, mem_univ _⟩, mem_ball_zero_iff.mpr (nz.trans_lt (by linarith))⟩
  change ‖halfTube (4 / 5) θ.toReal (P, s) - _‖ ≤ _ at two
  rw [key] at two
  have t1 : ‖((P, s) : V) - y‖ ≤ M 2 * (16 * ρ) ^ 2 + D * (δ * ρ) := by
    have h1 : ((P, s) : V) - y = (recentre (b, p) y - y) - (recentre (b, p) y - (P, s)) := by abel
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    have h2 := two.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nz 2) M2)
    have h3 := n3.trans (mul_le_mul_of_nonneg_left hq hD)
    linarith
  refine (norm_fst_le (((P, s) : V) - y)).trans (t1.trans ?_)
  have t2 : M 2 * 256 * ρ ≤ η / 2 := by
    have := mul_le_mul_of_nonneg_left hρδ (show 0 ≤ M 2 * 256 by positivity)
    linarith
  have t3 : D * δ ≤ η / 2 := by linarith
  calc M 2 * (16 * ρ) ^ 2 + D * (δ * ρ) = (M 2 * 256 * ρ + D * δ) * ρ := by ring
    _ ≤ η * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le


end Steklov.Realization.Analytic.Collar

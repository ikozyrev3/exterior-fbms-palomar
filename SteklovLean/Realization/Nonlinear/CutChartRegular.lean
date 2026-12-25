module

public import SteklovLean.Realization.Nonlinear.CollarEdgeCharts

@[expose] public section

/-! **The collar charts of the constructed surfaces satisfy the hypothesis of `HalfCutGraph.change`**: they are `C³` at interior points of the ring and `C²` up to the edge. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_87c2ba99_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- A collar chart is `C³` at the interior points of the ring. -/
theorem halfPiece_interior {ε c θ R : ℝ} {Z : ℂ → ExteriorAmbient} (h : HalfPiece (1 / 20) ε c θ R Z) (hR : 0 < R) {y : ℂ} (y0 : 0 < y.re) (y1 : 3 / 4 * R < ‖y‖) (y2 : ‖y‖ < 7 / 4 * R) : ContDiffAt ℝ 3 Z y := by
  let s := 1 / 20 * R
  have hs : 0 < s := by positivity
  let r := min (1 / 2) (y.re / s)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have re (v : Pl) : (y + s • Jets.planeC v).re = y.re + s * v.1 := by simp [Jets.planeC_apply]
  have sz {v : Pl} (hv : v ∈ ball (0 : Pl) 1) : ‖s • Jets.planeC v‖ < 1 / 10 * R := by
    have hv' : ‖v‖ < 1 := by simpa using hv
    have a1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have a2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    have a3 : ‖Jets.planeC v‖ ≤ |v.1| + |v.2| := by simpa [Jets.planeC_apply] using Complex.norm_le_abs_re_add_abs_im (Jets.planeC v)
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    change 1 / 20 * R * _ < _
    nlinarith
  have cc := (h.2 1 s y (ball 0 r) (by norm_num) le_rfl le_rfl (by change 1 / 20 * R ≤ _; linarith) y0.le isOpen_ball (convex_ball _ _) (ball_subset_ball (min_le_left _ _)) (fun v hv => by
    have a1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have a2 : ‖v‖ < y.re / s := (show ‖v‖ < r by simpa using hv).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hs] at a2
    rw [re]
    nlinarith [neg_abs_le v.1]) fun v hv => by
      have b := sz hv
      have c1 := norm_sub_le_norm_add y (s • Jets.planeC v)
      have c2 := norm_add_le y (s • Jets.planeC v)
      constructor <;> linarith).2.2
  have sF := cc.1.smooth.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have sC : ContDiff ℝ 3 fun v : Pl => (AnnulusGraph.normalPhase c (markPoint c θ (y + s • Jets.planeC v))).1 := by
    have m : ContDiff ℝ 3 fun v : Pl => markPoint c θ (y + s • Jets.planeC v) := by
      have p : ContDiff ℝ 3 fun v : Pl => y + s • Jets.planeC v := contDiff_const.add (Jets.planeC.contDiff.const_smul s)
      exact (contDiff_const.add ((Complex.reCLM.contDiff.comp p).div_const c)).prodMk (contDiff_const.add ((Complex.imCLM.contDiff.comp p).div_const c))
    exact ((catPos_contDiff c).of_le (by simp)).comp m
  have sZ : ContDiffAt ℝ 3 (fun v : Pl => Z (y + s • Jets.planeC v)) 0 := by
    refine (sF.add sC.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp
  let back : ℂ → Pl := fun z => Complex.equivRealProdCLM (s⁻¹ • (z - y))
  have cb : ContDiff ℝ 3 back := Complex.equivRealProdCLM.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have b0 : back y = 0 := by simp [back]
  have eq (z : ℂ) : y + s • Jets.planeC (back z) = z := by
    have : Jets.planeC (back z) = s⁻¹ • (z - y) := by apply Complex.ext <;> simp [back, Jets.planeC_apply]
    rw [this, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  exact (ContDiffAt.comp y (g := fun v : Pl => Z (y + s • Jets.planeC v)) (by rw [b0]; exact sZ) cb.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun z => by simp only [comp_apply, eq])

/-- **The cut chart is `C²` on the closed strip**, on both sides of the cut. -/
theorem cutChart_regular {ε c θ R : ℝ} {Z : ℂ → ExteriorAmbient} (h : HalfPiece (1 / 20) ε c θ R Z) (he : EdgeSmooth R Z) (hR : 0 < R) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    ContDiffWithinAt ℝ 2 (cutChart R Z) {x | |x.2| ≤ Real.pi / 2} (0, φ) := by
  let y : Pl → ℂ := fun x => (R : ℂ) * Complex.exp (Jets.planeC x)
  have cy : ContDiff ℝ 2 y := contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp Jets.planeC.contDiff)
  have re (x : Pl) : (y x).re = R * (Real.exp x.1 * Real.cos x.2) := by simp [y, Jets.planeC_apply, Complex.exp_re]
  have n0 : ‖y (0, φ)‖ = R := by
    change ‖(R : ℂ) * Complex.exp (Jets.planeC (0, φ))‖ = _
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hR.le]
    simp [Jets.planeC_apply]
  have nn {x : Pl} (hx : |x.2| ≤ Real.pi / 2) : 0 ≤ (y x).re := by
    rw [re]
    exact mul_nonneg hR.le (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hx).1 (abs_le.mp hx).2))
  have k : ContDiffWithinAt ℝ 2 Z (side true) (y (0, φ)) := by
    rcases (nn (x := (0, φ)) hφ).lt_or_eq with c | c
    · exact ((halfPiece_interior h hR c (by rw [n0]; linarith) (by rw [n0]; linarith)).of_le (by norm_num)).contDiffWithinAt
    · exact he _ c.symm (by rw [n0]; linarith) (by rw [n0]; linarith)
  exact ContDiffWithinAt.comp (g := Z) (f := y) (0, φ) k cy.contDiffWithinAt fun x hx => nn hx


end Steklov.Realization.Nonlinear

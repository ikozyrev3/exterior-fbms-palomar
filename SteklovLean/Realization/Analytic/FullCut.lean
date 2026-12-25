module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import SteklovLean.Realization.Analytic.CutCoefficients
public import SteklovLean.Realization.Finite.StackGraphChart

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the auxiliary conormal on a full cut.** `FullPiece` is the comparison in the collar of a full centre, as `full_collar_operator` gives it on patches. `full_cut_coefficients`: on the
whole circle the coefficients of the auxiliary conormals of the critical catenoid and of the surface, multiplied by `R`, differ by `C ε` in `C^{1,α}`, with a universal constant `C`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Collar Metric SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- **The collar of a full centre** `(t₀, θ₀)` at the scale `l`, for a cut of radius `R` and a surface read through its collar map `Z`. -/
def FullPiece (σ ε c t₀ θ₀ l R : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  ∀ (α s : ℝ) (z₀ : ℂ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
    (∀ v ∈ ball (0 : ℝ × ℝ) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
    CollarComparison α (annulusRadius c (t₀ + z₀.re / l) * (s / l)) ε D (fun v => (normalPhase c (centreMark t₀ θ₀ l (z₀ + s • Jets.planeC v))).1) fun v => Z (z₀ + s • Jets.planeC v)

/-- The radius of the annulus changes at most by the factor `2` on intervals of length `1/2`. -/
theorem annulusRadius_half_le {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t x : ℝ) (hx : |x| ≤ 1 / 2) : annulusRadius c t / 2 ≤ annulusRadius c (t + x) := by
  have h1 : Real.cosh t / 2 ≤ Real.cosh (t + x) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have k (y : ℝ) (hy : |y| ≤ 1 / 2) : 1 / 2 ≤ Real.exp y := by linarith [Real.add_one_le_exp y, (abs_le.mp hy).1]
    have k1 := mul_le_mul_of_nonneg_left (k x hx) (Real.exp_pos t).le
    have k2 := mul_le_mul_of_nonneg_left (k (-x) (by rwa [abs_neg])) (Real.exp_pos (-t)).le
    rw [neg_add, Real.exp_add, Real.exp_add]
    linarith
  have := mul_le_mul_of_nonneg_left h1 (neckScale_pos hc hc1).le
  unfold annulusRadius
  linarith

/-- **The coefficients on a full cut.** -/
theorem full_cut_coefficients : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (σ ε c t₀ θ₀ R : ℝ) (Z : ℂ → ExteriorAmbient), σ ≤ 1 / 5 → 0 < c → c < 1 → 0 < R → 4 * R ≤ annulusRadius c t₀ →
    Real.artanh c + 1 ≤ t₀ → 0 ≤ ε → ε ≤ ε₀ → FullPiece σ ε c t₀ θ₀ (annulusRadius c t₀) R Z → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      let Y := cutChart R fun y => (normalPhase c (centreMark t₀ θ₀ (annulusRadius c t₀) y)).1
      HB1 univ α (C * ε) (fun φ => R * aux1 (chartEntries Y (0, φ)) - R * aux1 (chartEntries (cutChart R Z) (0, φ))) ∧
      HB1 univ α (C * ε) (fun φ => R * aux2 (chartEntries Y (0, φ)) - R * aux2 (chartEntries (cutChart R Z) (0, φ))) := by
  obtain ⟨ε₀, C, h0, hC, main⟩ := closeCharts_polar
  refine ⟨ε₀, 2 * (1 / 40 : ℝ)⁻¹ ^ 2 * C, h0, by positivity, ?_⟩
  intro σ ε c t₀ θ₀ R Z hσ c0 c1 hR hRl far hε hε0 hZ α hα hα1 Y
  set l := annulusRadius c t₀ with hl
  have l0 : 0 < l := by linarith
  set e := C * ε with he
  have e0 : 0 ≤ e := by positivity
  have Rl : R / l ≤ 1 / 4 := by rw [div_le_iff₀ l0]; linarith
  have Rl0 : 0 < R / l := by positivity
  have loc (φ : ℝ) :
      HB1 {s | |s| < 1 ∧ φ + 1 / 40 * s ∈ (univ : Set ℝ)} α e (fun s => R * aux1 (chartEntries Y (0, φ + 1 / 40 * s)) - R * aux1 (chartEntries (cutChart R Z) (0, φ + 1 / 40 * s))) ∧
      HB1 {s | |s| < 1 ∧ φ + 1 / 40 * s ∈ (univ : Set ℝ)} α e (fun s => R * aux2 (chartEntries Y (0, φ + 1 / 40 * s)) - R * aux2 (chartEntries (cutChart R Z) (0, φ + 1 / 40 * s))) := by
    set z₀ : ℂ := (R : ℂ) * Complex.exp (φ * Complex.I) with hz₀
    have nz : ‖z₀‖ = R := by rw [hz₀, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have zre : |z₀.re / l| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos l0]
      exact (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm z₀).trans_eq nz) l0.le).trans Rl
    have ere (v : ℝ × ℝ) : (z₀ + (R / 5) • Jets.planeC v).re = z₀.re + R / 5 * v.1 := by simp [Jets.planeC_apply]
    have eim (v : ℝ × ℝ) : (z₀ + (R / 5) • Jets.planeC v).im = z₀.im + R / 5 * v.2 := by simp [Jets.planeC_apply]
    have pt (v : ℝ × ℝ) : z₀ + (R / 5) • Jets.planeC (polarMap φ v) = polarCutPoint R φ v := polarMap_point φ R v
    have base (v : ℝ × ℝ) : normalPhase c (centreMark t₀ θ₀ l (z₀ + (R / 5) • Jets.planeC v)) = patchPhase c (t₀ + z₀.re / l) (θ₀ + z₀.im / l) (R / 5 / l) v := by
      have h : centreMark t₀ θ₀ l (z₀ + (R / 5) • Jets.planeC v) = (t₀ + z₀.re / l + R / 5 / l * v.1, θ₀ + z₀.im / l + R / 5 / l * v.2) := by
        refine Prod.ext ?_ ?_
        · change t₀ + (z₀ + (R / 5) • Jets.planeC v).re / l = _
          rw [ere]; ring
        · change θ₀ + (z₀ + (R / 5) • Jets.planeC v).im / l = _
          rw [eim]; ring
      rw [h]; rfl
    have col := hZ α (R / 5) z₀ (ball 0 (1 / 2)) hα hα1 (by have := mul_le_mul_of_nonneg_right hσ hR.le; linarith) (by linarith) isOpen_ball (convex_ball _ _) subset_rfl fun v hv => by
      have hv := mem_ball_zero_iff.mp hv
      have n1 : ‖(R / 5) • Jets.planeC v‖ ≤ 3 / 10 * R := by
        have n2 : ‖Jets.planeC v‖ ≤ 3 / 2 := by
          have h1 := abs_lt.mp ((norm_fst_le v).trans_lt hv)
          have h2 := abs_lt.mp ((norm_snd_le v).trans_lt hv)
          have h3 := Complex.sq_norm (Jets.planeC v)
          rw [Complex.normSq_apply, Jets.planeC_apply] at h3
          change ‖Jets.planeC v‖ ^ 2 = v.1 * v.1 + v.2 * v.2 at h3
          nlinarith [norm_nonneg (Jets.planeC v)]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ R / 5)
        linarith
      have n3 := norm_add_le z₀ ((R / 5) • Jets.planeC v)
      have n4 := norm_sub_norm_le z₀ (-((R / 5) • Jets.planeC v))
      rw [norm_neg, sub_neg_eq_add] at n4
      rw [nz] at n3 n4
      constructor <;> linarith
    have cl := col.2.2
    rw [show (fun v => (normalPhase c (centreMark t₀ θ₀ l (z₀ + (R / 5) • Jets.planeC v))).1) = fun v => (patchPhase c (t₀ + z₀.re / l) (θ₀ + z₀.im / l) (R / 5 / l) v).1 from funext fun v => by rw [base]] at cl
    have r5 : R / 5 / l = R / l / 5 := by ring
    have res := main α c (t₀ + z₀.re / l) (θ₀ + z₀.im / l) (R / 5 / l) ε φ (fun v => Z (z₀ + (R / 5) • Jets.planeC v)) (ball 0 1) (ball 0 (1 / 2)) isOpen_ball (convex_ball _ _) subset_rfl isOpen_ball (convex_ball _ _)
      (ball_subset_ball (by norm_num)) c0 c1 (fun v hv => by
        have h1 := abs_lt.mp ((norm_fst_le v).trans_lt (mem_ball_zero_iff.mp hv))
        have h2 := (abs_le.mp zre).1
        have h3 : -(1 / 4) ≤ R / 5 / l * v.1 := by rw [r5]; nlinarith [h1.1, h1.2]
        linarith) hα hα1 (by positivity) (by rw [r5]; linarith) hε hε0 (mapsTo_polarMap φ) cl
    simp only [← base, pt] at res
    set S := annulusRadius c (t₀ + z₀.re / l) * (R / 5 / l) with hS
    have lh := annulusRadius_half_le c0 c1 t₀ (z₀.re / l) (zre.trans (by norm_num))
    have hS8 : R / 10 ≤ S := by
      have h1 := mul_le_mul_of_nonneg_right lh (by positivity : 0 ≤ R / 5 / l)
      have h2 : l / 2 * (R / 5 / l) = R / 10 := by field_simp; ring
      rw [← hl, h2] at h1
      exact h1
    have S0 : 0 < S := by linarith
    have slice : {s | ((0 : ℝ), s) ∈ ball (0 : ℝ × ℝ) 1} = {s | |s| < 1 ∧ φ + 1 / 40 * s ∈ (univ : Set ℝ)} := by
      ext s
      change (0, s) ∈ ball (0 : ℝ × ℝ) 1 ↔ _
      rw [mem_ball_zero_iff, Prod.norm_def]
      simp
    have pp (s : ℝ) : patchPoint 0 φ (1 / 40) (0, s) = (0, φ + 1 / 40 * s) := by simp [patchPoint]
    have ch (W : ℂ → ExteriorAmbient) : (fun v => W (polarCutPoint R φ v)) = fun v => cutChart R W (patchPoint 0 φ (1 / 40) v) := funext fun v => by rw [polarCutPoint_patch]; rfl
    obtain ⟨c1', c2'⟩ : HB1 {s | ((0 : ℝ), s) ∈ ball (0 : ℝ × ℝ) 1} α e (fun s => S * aux1 (chartEntries (fun v => (normalPhase c (centreMark t₀ θ₀ l (polarCutPoint R φ v))).1) (0, s)) - S * aux1 (chartEntries (fun v => Z (polarCutPoint R φ v)) (0, s))) ∧
        HB1 {s | ((0 : ℝ), s) ∈ ball (0 : ℝ × ℝ) 1} α e (fun s => S * aux2 (chartEntries (fun v => (normalPhase c (centreMark t₀ θ₀ l (polarCutPoint R φ v))).1) (0, s)) - S * aux2 (chartEntries (fun v => Z (polarCutPoint R φ v)) (0, s))) := res.2.1 0
    rw [slice] at c1' c2'
    have f0 : 0 ≤ R / (40 * S) := by positivity
    have f1 : R / (40 * S) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have alg (R S a b : ℝ) (h : S ≠ 0) : R * a - R * b = R / (40 * S) * (S * ((1 / 40 : ℝ)⁻¹ * a) - S * ((1 / 40 : ℝ)⁻¹ * b)) := by field_simp
    constructor
    · refine ((c1'.const_mul f0 f1 (by positivity)).mono' (one_mul _).le).congr_on fun s _ => ?_
      rw [ch fun y => (normalPhase c (centreMark t₀ θ₀ l y)).1, ch Z, (aux_patch _ 0 φ (by norm_num) _).1, (aux_patch _ 0 φ (by norm_num) _).1, pp]
      exact alg R S _ _ S0.ne'
    · refine ((c2'.const_mul f0 f1 (by positivity)).mono' (one_mul _).le).congr_on fun s _ => ?_
      rw [ch fun y => (normalPhase c (centreMark t₀ θ₀ l y)).1, ch Z, (aux_patch _ 0 φ (by norm_num) _).2, (aux_patch _ 0 φ (by norm_num) _).2, pp]
      exact alg R S _ _ S0.ne'
  have ee : 2 * (1 / 40 : ℝ)⁻¹ ^ 2 * e = 2 * (1 / 40 : ℝ)⁻¹ ^ 2 * C * ε := by rw [he]; ring
  rw [← ee]
  exact ⟨HB1.glue isOpen_univ hα hα1 (by norm_num) (by norm_num) (by positivity) fun φ _ => (loc φ).1, HB1.glue isOpen_univ hα hα1 (by norm_num) (by norm_num) (by positivity) fun φ _ => (loc φ).2⟩


end Steklov.Realization.Analytic

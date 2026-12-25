module

public import SteklovLean.Realization.Analytic.PolarPatch
public import SteklovLean.Realization.Analytic.StackingSheetChart
public import SteklovLean.Realization.Finite.InitialHalfDone

@[expose] public section

/-! **prop:operator, the conormals along the cuts of the stacking.** `CollarPiece.polar`: in the logarithmic polar coordinates at a point `R e^{iφ}` of a cut, `R = 5/2 √τ`, the operator and the
conormals along the arcs about the mark of the constructed surface, read through its collar map, differ from those of the critical catenoid by `C √τ |log τ|`. The line `{v₁ = 0}` is the cut, so this
is the comparison of the normalized conormal derivatives there, in `C^{1,α}` along the cut. The points of the edge `φ = ± π/2` are allowed. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The point `R e^{iφ} e^{(v₁ + i v₂)/40}` in the coordinate of a mark. -/
def polarCutPoint (R φ : ℝ) (v : ℝ × ℝ) : ℂ := (R : ℂ) * Complex.exp (φ * Complex.I) * polarExp v

/-- The part of the unit square in the domain of the sheet. -/
def polarCutDomain (φ : ℝ) : Set (ℝ × ℝ) := ball 0 1 ∩ {v | |φ + v.2 / 40| < Real.pi / 2}

theorem polarCutPoint_re (R φ : ℝ) (v : ℝ × ℝ) : (polarCutPoint R φ v).re = R * Real.exp (v.1 / 40) * Real.cos (φ + v.2 / 40) := by
  have e : polarCutPoint R φ v = ((R * Real.exp (v.1 / 40) : ℝ) : ℂ) * Complex.exp ((φ + v.2 / 40 : ℝ) * Complex.I) := by
    have h : Jets.planeC v = (v.1 : ℂ) + v.2 * Complex.I := by rw [Jets.planeC_apply]; exact Complex.mk_eq_add_mul_I _ _
    rw [polarCutPoint, polarExp, h, mul_assoc, ← Complex.exp_add]
    push_cast
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem norm_polarCutPoint {R : ℝ} (hR : 0 ≤ R) (φ : ℝ) (v : ℝ × ℝ) : ‖polarCutPoint R φ v‖ = R * Real.exp (v.1 / 40) := by
  rw [polarCutPoint, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_polarExp, Complex.norm_real, Real.norm_of_nonneg hR]


theorem isOpen_polarCutDomain (φ : ℝ) : IsOpen (polarCutDomain φ) := isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const)

theorem convex_polarCutDomain (φ : ℝ) : Convex ℝ (polarCutDomain φ) := by
  refine (convex_ball _ _).inter fun x hx y hy a b ha hb hab => ?_
  have hx : |φ + x.2 / 40| < Real.pi / 2 := hx
  have hy : |φ + y.2 / 40| < Real.pi / 2 := hy
  change |φ + (a * x.2 + b * y.2) / 40| < Real.pi / 2
  have e : φ + (a * x.2 + b * y.2) / 40 = a * (φ + x.2 / 40) + b * (φ + y.2 / 40) := by linear_combination (-φ) * hab
  have h1 := mem_ball_zero_iff.mpr (show ‖φ + x.2 / 40‖ < Real.pi / 2 from hx)
  have h2 := mem_ball_zero_iff.mpr (show ‖φ + y.2 / 40‖ < Real.pi / 2 from hy)
  have h3 := mem_ball_zero_iff.mp (convex_ball (0 : ℝ) (Real.pi / 2) h1 h2 ha hb hab)
  rw [e]
  exact h3

theorem polarCutPoint_pos {R φ : ℝ} (hR : 0 < R) {v : ℝ × ℝ} (hv : v ∈ polarCutDomain φ) : 0 < (polarCutPoint R φ v).re := by
  rw [polarCutPoint_re]
  have h := abs_lt.mp (show |φ + v.2 / 40| < Real.pi / 2 from hv.2)
  exact mul_pos (mul_pos hR (Real.exp_pos _)) (Real.cos_pos_of_mem_Ioo ⟨by linarith, h.2⟩)

/-- **The comparison at the cut**, with one constant for all cuts, all points of the cut and all surfaces with collars of constant `C₁`. -/
theorem CollarPiece.polar {σ C₁ : ℝ} (hσ : σ ≤ 1 / 5) (hC₁ : 0 ≤ C₁) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (θ : ℝ) (u : stackCylinder → ℝ) (Z : ℂ → ExteriorAmbient), CollarPiece σ C₁ τ θ u Z →
    ∀ α φ : ℝ, 0 ≤ α → α ≤ 1 → |φ| ≤ Real.pi / 2 → let R := 5 / 2 * Real.sqrt τ
      ChartComparison α (annulusRadius (4 / 5) (T₀ + R * Real.cos φ / (4 / 5)) * (R / 4)) (C * (Real.sqrt τ * |Real.log τ|)) (polarCutDomain φ)
        (fun v => (normalPhase (4 / 5) (markPoint (4 / 5) θ (polarCutPoint R φ v))).1) (fun v => Z (polarCutPoint R φ v)) ∧
      AuxComparison α (annulusRadius (4 / 5) (T₀ + R * Real.cos φ / (4 / 5)) * (R / 4)) (C * (Real.sqrt τ * |Real.log τ|)) (polarCutDomain φ)
        (fun v => (normalPhase (4 / 5) (markPoint (4 / 5) θ (polarCutPoint R φ v))).1) (fun v => Z (polarCutPoint R φ v)) ∧
      RegularChart (polarCutDomain φ) (fun v => (normalPhase (4 / 5) (markPoint (4 / 5) θ (polarCutPoint R φ v))).1) ∧ RegularChart (polarCutDomain φ) fun v => Z (polarCutPoint R φ v) := by
  obtain ⟨ε₀, C, h0, hC, main⟩ := closeCharts_polar
  refine ⟨C * C₁, by positivity, ?_⟩
  filter_upwards [InitialError.root_log_small (show 0 < min (1 / 10) (ε₀ / (C₁ + 1)) by positivity), self_mem_nhdsWithin] with τ small ht
  have ht : 0 < τ := ht
  obtain ⟨sm, sl, -⟩ := small
  rw [le_min_iff] at sm sl
  intro θ u Z hZ α φ hα hα1 hφ R
  have hR : 0 < R := by positivity
  have R1 : R ≤ 1 / 4 := by simp only [R]; linarith [sm.1]
  set z₀ : ℂ := (R : ℂ) * Complex.exp (φ * Complex.I) with hz₀
  have zre : z₀.re = R * Real.cos φ := by rw [hz₀, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have z0 : 0 ≤ z₀.re := by rw [zre]; exact mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hφ).1, (abs_le.mp hφ).2⟩)
  have nz : ‖z₀‖ = R := by rw [hz₀, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
  let E : Set (ℝ × ℝ) := ball 0 (1 / 2) ∩ {v | 0 < (z₀ + (R / 5) • Jets.planeC v).re}
  have ere (v : ℝ × ℝ) : (z₀ + (R / 5) • Jets.planeC v).re = z₀.re + R / 5 * v.1 := by simp [Jets.planeC_apply]
  have eim (v : ℝ × ℝ) : (z₀ + (R / 5) • Jets.planeC v).im = z₀.im + R / 5 * v.2 := by simp [Jets.planeC_apply]
  have oE : IsOpen E := isOpen_ball.inter (by simp only [ere]; exact isOpen_lt continuous_const (by fun_prop))
  have cE : Convex ℝ E := by
    refine (convex_ball _ _).inter fun x hx y hy a b ha hb hab => ?_
    simp only [mem_ofPred_eq, ere] at hx hy ⊢
    change 0 < z₀.re + R / 5 * (a * x.1 + b * y.1)
    have e : z₀.re + R / 5 * (a * x.1 + b * y.1) = a * (z₀.re + R / 5 * x.1) + b * (z₀.re + R / 5 * y.1) := by linear_combination (-z₀.re) * hab
    rw [e]
    rcases ha.eq_or_lt with h | h
    · subst h
      rw [zero_add] at hab
      subst hab
      linarith
    · have := mul_pos h hx
      have := mul_nonneg hb hy.le
      linarith
  have pt (v : ℝ × ℝ) : z₀ + (R / 5) • Jets.planeC (polarMap φ v) = polarCutPoint R φ v := polarMap_point φ R v
  have base (v : ℝ × ℝ) : normalPhase (4 / 5) (markPoint (4 / 5) θ (z₀ + (R / 5) • Jets.planeC v)) = patchPhase (4 / 5) (T₀ + z₀.re / (4 / 5)) (θ + z₀.im / (4 / 5)) (R / 4) v := by
    have e : markPoint (4 / 5) θ (z₀ + (R / 5) • Jets.planeC v) = (T₀ + z₀.re / (4 / 5) + R / 4 * v.1, θ + z₀.im / (4 / 5) + R / 4 * v.2) := by
      refine Prod.ext ?_ ?_
      · change T₀ + (z₀ + (R / 5) • Jets.planeC v).re / (4 / 5) = _
        rw [ere]; ring
      · change θ + (z₀ + (R / 5) • Jets.planeC v).im / (4 / 5) = _
        rw [eim]; ring
    rw [e]; rfl
  have col := hZ.2 α (R / 5) z₀ E hα hα1 (by change σ * R ≤ R / 5; have := mul_le_mul_of_nonneg_right hσ hR.le; linarith) (by change R / 5 ≤ R / 2; linarith) z0 oE cE inter_subset_left (fun v hv => hv.2) fun v hv => by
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
    change 13 / 20 * R < _ ∧ _ < 37 / 20 * R
    constructor <;> linarith
  have cl := col.2.2
  have eS : annulusRadius (4 / 5) (T₀ + z₀.re / (4 / 5)) * (R / 5 / (4 / 5)) = annulusRadius (4 / 5) (T₀ + z₀.re / (4 / 5)) * (R / 4) := by ring
  rw [eS, show (fun v => (normalPhase (4 / 5) (markPoint (4 / 5) θ (z₀ + (R / 5) • Jets.planeC v))).1) = fun v => (patchPhase (4 / 5) (T₀ + z₀.re / (4 / 5)) (θ + z₀.im / (4 / 5)) (R / 4) v).1 from
    funext fun v => by rw [base]] at cl
  have e0 : 0 ≤ C₁ * (Real.sqrt τ * |Real.log τ|) := by positivity
  have e1 : C₁ * (Real.sqrt τ * |Real.log τ|) ≤ ε₀ := by
    have h1 := mul_le_mul_of_nonneg_left sl.2 hC₁
    refine h1.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have res := main α (4 / 5) (T₀ + z₀.re / (4 / 5)) (θ + z₀.im / (4 / 5)) (R / 4) (C₁ * (Real.sqrt τ * |Real.log τ|)) φ (fun v => Z (z₀ + (R / 5) • Jets.planeC v)) (polarCutDomain φ) E (isOpen_polarCutDomain φ) (convex_polarCutDomain φ)
    inter_subset_left oE cE (fun v hv => ball_subset_ball (by norm_num) hv.1) (by norm_num) (by norm_num) (fun v hv => by
      have h : 0 < (z₀ + (R / 5) • Jets.planeC v).re := hv.2
      rw [ere] at h
      have : z₀.re / (4 / 5) + R / 4 * v.1 = 5 / 4 * (z₀.re + R / 5 * v.1) := by ring
      linarith) hα hα1 (by positivity) (by linarith) e0 e1 (fun v hv => ⟨mapsTo_polarMap φ hv.1, by change 0 < (z₀ + (R / 5) • Jets.planeC (polarMap φ v)).re; rw [pt]; exact polarCutPoint_pos hR hv⟩) cl
  rw [mul_assoc C C₁, ← zre]
  simp only [← base, pt] at res
  exact res


end Steklov.Realization.Analytic

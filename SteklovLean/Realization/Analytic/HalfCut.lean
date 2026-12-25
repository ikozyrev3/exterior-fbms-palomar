module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import SteklovLean.Realization.Analytic.CutEnds

@[expose] public section

/-! **prop:operator, the coefficients of the auxiliary conormal on a half cut**, for every parameter `c ∈ [1/2, 1)` and an abstract size `ε` of the collar comparison (`HalfPiece`). This is the form
needed at the half centres of the doubling, where `c` depends on `d`. The proofs are those of the stacking (`CollarPiece`), with `4/5` replaced by `c` and `C √τ |log τ|` by `ε`; the constants do not
depend on `c`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- **The collar of a half centre** `θ` for a cut of radius `R` and a surface read through its collar map `Z`: orthogonality to the sphere on the edge and the comparison with the catenoid on patches. -/
def HalfPiece (σ ε c θ R : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  EdgeOrthogonal R Z ∧
  ∀ (α s : ℝ) (z₀ : ℂ) (D : Set (ℝ × ℝ)), 0 ≤ α → α ≤ 1 → σ * R ≤ s → s ≤ R / 2 → 0 ≤ z₀.re → IsOpen D → Convex ℝ D → D ⊆ ball 0 (1 / 2) →
    (∀ v ∈ D, 0 < (z₀ + s • Jets.planeC v).re) →
    (∀ v ∈ ball (0 : ℝ × ℝ) 1, 13 / 20 * R < ‖z₀ + s • Jets.planeC v‖ ∧ ‖z₀ + s • Jets.planeC v‖ < 37 / 20 * R) →
    CollarComparison α (annulusRadius c (Real.artanh c + z₀.re / c) * (s / c)) ε D (fun v => (normalPhase c (markPoint c θ (z₀ + s • Jets.planeC v))).1) fun v => Z (z₀ + s • Jets.planeC v)

/-- A critical catenoid meets the sphere orthogonally. -/
theorem catenoid_edgeOrthogonal_of {c : ℝ} (c0 : 0 < c) (c1 : c < 1) (R θ : ℝ) : EdgeOrthogonal R fun y => (normalPhase c (markPoint c θ y)).1 := by
  intro y hy _ _
  have e : markPoint c θ y = (Real.artanh c, θ + y.im / c) := by simp [markPoint, hy]
  have dm : HasFDerivAt (markPoint c θ) ((c⁻¹ • Complex.reCLM).prod (c⁻¹ • Complex.imCLM)) y := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := y)).const_smul c⁻¹ |>.const_add (Real.artanh c)
    have h2 := (Complex.imCLM.hasFDerivAt (x := y)).const_smul c⁻¹ |>.const_add θ
    refine (h1.prodMk h2).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    refine Prod.ext ?_ ?_ <;> simp [markPoint, div_eq_inv_mul]
  have cp : ContDiff ℝ ∞ (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition, annulusCoordinates, annulusRadius, annulusHeight] <;> fun_prop
  have dp := (cp.differentiable (by simp) (Real.artanh c, θ + y.im / c)).hasFDerivAt
  have dt : fderiv ℝ (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) (Real.artanh c, θ + y.im / c) (1, 0) = c • annulusPosition c (Real.artanh c) (θ + y.im / c) := by
    rw [← annulusTimeVector_boundary _ c0 c1]
    have l : HasDerivAt (fun t : ℝ => (t, θ + y.im / c)) ((1 : ℝ), (0 : ℝ)) (Real.artanh c) := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact (dp.comp_hasDerivAt (Real.artanh c) l).unique (annulus_time_derivative c (Real.artanh c) (θ + y.im / c))
  rw [← e] at dp
  refine ⟨?_, _, 1, one_pos, (dp.comp y dm).hasFDerivWithinAt, ?_⟩
  · dsimp only
    rw [e]
    have h := annulus_boundary_norm_sq c0 c1 (θ + y.im / c)
    rw [real_inner_self_eq_norm_sq] at h
    change ‖annulusPosition c (Real.artanh c) (θ + y.im / c)‖ = 1
    nlinarith [norm_nonneg (annulusPosition c (Real.artanh c) (θ + y.im / c))]
  · rw [e]
    have : (((c⁻¹ • Complex.reCLM).prod (c⁻¹ • Complex.imCLM)) (1 : ℂ)) = c⁻¹ • ((1 : ℝ), (0 : ℝ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [ContinuousLinearMap.comp_apply, this, map_smul, dt, smul_smul, inv_mul_cancel₀ c0.ne']
    dsimp only
    rw [e]
    rfl

/-- **The comparison at a half cut**, with one constant for all parameters. -/
theorem HalfPiece.polar : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (σ ε c θ R : ℝ) (Z : ℂ → ExteriorAmbient), σ ≤ 1 / 5 → 1 / 2 ≤ c → c < 1 → 0 < R → R ≤ 1 / 4 → 0 ≤ ε → ε ≤ ε₀ → HalfPiece σ ε c θ R Z →
    ∀ α φ : ℝ, 0 ≤ α → α ≤ 1 → |φ| ≤ Real.pi / 2 →
      ChartComparison α (annulusRadius c (Real.artanh c + R * Real.cos φ / c) * (R / 5 / c)) (C * ε) (polarCutDomain φ)
        (fun v => (normalPhase c (markPoint c θ (polarCutPoint R φ v))).1) (fun v => Z (polarCutPoint R φ v)) ∧
      AuxComparison α (annulusRadius c (Real.artanh c + R * Real.cos φ / c) * (R / 5 / c)) (C * ε) (polarCutDomain φ)
        (fun v => (normalPhase c (markPoint c θ (polarCutPoint R φ v))).1) (fun v => Z (polarCutPoint R φ v)) ∧
      RegularChart (polarCutDomain φ) (fun v => (normalPhase c (markPoint c θ (polarCutPoint R φ v))).1) ∧ RegularChart (polarCutDomain φ) fun v => Z (polarCutPoint R φ v) := by
  obtain ⟨ε₀, C, h0, hC, main⟩ := closeCharts_polar
  refine ⟨ε₀, C, h0, hC, ?_⟩
  intro σ ε c θ R Z hσ c2 c1 hR R1 e0 e1 hZ α φ hα hα1 hφ
  have c0 : 0 < c := by linarith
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
  have base (v : ℝ × ℝ) : normalPhase c (markPoint c θ (z₀ + (R / 5) • Jets.planeC v)) = patchPhase c (Real.artanh c + z₀.re / c) (θ + z₀.im / c) (R / 5 / c) v := by
    have e : markPoint c θ (z₀ + (R / 5) • Jets.planeC v) = (Real.artanh c + z₀.re / c + R / 5 / c * v.1, θ + z₀.im / c + R / 5 / c * v.2) := by
      refine Prod.ext ?_ ?_
      · change Real.artanh c + (z₀ + (R / 5) • Jets.planeC v).re / c = _
        rw [ere]; ring
      · change θ + (z₀ + (R / 5) • Jets.planeC v).im / c = _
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
  rw [show (fun v => (normalPhase c (markPoint c θ (z₀ + (R / 5) • Jets.planeC v))).1) = fun v => (patchPhase c (Real.artanh c + z₀.re / c) (θ + z₀.im / c) (R / 5 / c) v).1 from
    funext fun v => by rw [base]] at cl
  have res := main α c (Real.artanh c + z₀.re / c) (θ + z₀.im / c) (R / 5 / c) ε φ (fun v => Z (z₀ + (R / 5) • Jets.planeC v)) (polarCutDomain φ) E (isOpen_polarCutDomain φ) (convex_polarCutDomain φ)
    inter_subset_left oE cE (fun v hv => ball_subset_ball (by norm_num) hv.1) c0 c1 (fun v hv => by
      have h : 0 < (z₀ + (R / 5) • Jets.planeC v).re := hv.2
      rw [ere] at h
      have : z₀.re / c + R / 5 / c * v.1 = (z₀.re + R / 5 * v.1) / c := by ring
      have := div_pos h c0
      linarith) hα hα1 (by positivity) (by rw [div_le_iff₀ c0]; linarith) e0 e1 (fun v hv => ⟨mapsTo_polarMap φ hv.1, by change 0 < (z₀ + (R / 5) • Jets.planeC (polarMap φ v)).re; rw [pt]; exact polarCutPoint_pos hR hv⟩) cl
  rw [← zre]
  simp only [← base, pt] at res
  exact res

/-- **The coefficients of the auxiliary conormal on the open half cut.** -/
theorem HalfPiece.cut_coefficients : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (σ ε c θ R : ℝ) (Z : ℂ → ExteriorAmbient), σ ≤ 1 / 5 → 1 / 2 ≤ c → c < 1 → 0 < R → R ≤ 1 / 4 → 0 ≤ ε → ε ≤ ε₀ → HalfPiece σ ε c θ R Z →
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 → let Y := cutChart R fun y => (normalPhase c (markPoint c θ y)).1
      HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α (C * ε) (fun φ => R * aux1 (chartEntries Y (0, φ)) - R * aux1 (chartEntries (cutChart R Z) (0, φ))) ∧
      HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α (C * ε) (fun φ => R * aux2 (chartEntries Y (0, φ)) - R * aux2 (chartEntries (cutChart R Z) (0, φ))) := by
  obtain ⟨ε₀, C, h0, hC, main⟩ := HalfPiece.polar
  refine ⟨ε₀, 2 * (1 / 40 : ℝ)⁻¹ ^ 2 * C, h0, by positivity, ?_⟩
  intro σ ε c θ R Z hσ c2 c1 hR R1 hε hε0 hZ α hα hα1 Y
  have c0 : 0 < c := by linarith
  set e := C * ε with he
  have e0 : 0 ≤ e := by positivity
  have loc (φ : ℝ) (hφ : φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
      HB1 {s | |s| < 1 ∧ φ + 1 / 40 * s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} α e (fun s => R * aux1 (chartEntries Y (0, φ + 1 / 40 * s)) - R * aux1 (chartEntries (cutChart R Z) (0, φ + 1 / 40 * s))) ∧
      HB1 {s | |s| < 1 ∧ φ + 1 / 40 * s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} α e (fun s => R * aux2 (chartEntries Y (0, φ + 1 / 40 * s)) - R * aux2 (chartEntries (cutChart R Z) (0, φ + 1 / 40 * s))) := by
    have cc := main σ ε c θ R Z hσ c2 c1 hR R1 hε hε0 hZ α φ hα hα1 (abs_le.mpr ⟨hφ.1.le, hφ.2.le⟩)
    set S := annulusRadius c (Real.artanh c + R * Real.cos φ / c) * (R / 5 / c) with hS
    have cs : 0 ≤ Real.cos φ := (Real.cos_pos_of_mem_Ioo hφ).le
    have l := radius_half c2 c1 (t := Real.artanh c + R * Real.cos φ / c) (le_add_of_nonneg_right (by positivity))
    have hS8 : R / 10 ≤ S := by
      have h1 : R / 5 ≤ R / 5 / c := le_div_self (by positivity) c0 c1.le
      have := mul_le_mul l h1 (by positivity) (annulusRadius_pos c0 c1 _).le
      linarith
    have S0 : 0 < S := by linarith
    have slice : {s | ((0 : ℝ), s) ∈ polarCutDomain φ} = {s | |s| < 1 ∧ φ + 1 / 40 * s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)} := by
      ext s
      change (0, s) ∈ ball (0 : ℝ × ℝ) 1 ∧ |φ + s / 40| < Real.pi / 2 ↔ _
      rw [mem_ball_zero_iff, Prod.norm_def, abs_lt, show φ + s / 40 = φ + 1 / 40 * s by ring]
      simp
    have pp (s : ℝ) : patchPoint 0 φ (1 / 40) (0, s) = (0, φ + 1 / 40 * s) := by simp [patchPoint]
    have ch (W : ℂ → ExteriorAmbient) : (fun v => W (polarCutPoint R φ v)) = fun v => cutChart R W (patchPoint 0 φ (1 / 40) v) := funext fun v => by rw [polarCutPoint_patch]; rfl
    obtain ⟨c1, c2⟩ : HB1 {s | ((0 : ℝ), s) ∈ polarCutDomain φ} α e (fun s => S * aux1 (chartEntries (fun v => (normalPhase c (markPoint c θ (polarCutPoint R φ v))).1) (0, s)) - S * aux1 (chartEntries (fun v => Z (polarCutPoint R φ v)) (0, s))) ∧
        HB1 {s | ((0 : ℝ), s) ∈ polarCutDomain φ} α e (fun s => S * aux2 (chartEntries (fun v => (normalPhase c (markPoint c θ (polarCutPoint R φ v))).1) (0, s)) - S * aux2 (chartEntries (fun v => Z (polarCutPoint R φ v)) (0, s))) := cc.2.1 0
    rw [slice] at c1 c2
    have f0 : 0 ≤ R / (40 * S) := by positivity
    have f1 : R / (40 * S) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have alg (R S a b : ℝ) (h : S ≠ 0) : R * a - R * b = R / (40 * S) * (S * ((1 / 40 : ℝ)⁻¹ * a) - S * ((1 / 40 : ℝ)⁻¹ * b)) := by field_simp
    constructor
    · refine ((c1.const_mul f0 f1 (by positivity)).mono' (one_mul _).le).congr_on fun s _ => ?_
      rw [ch fun y => (normalPhase c (markPoint c θ y)).1, ch Z, (aux_patch _ 0 φ (by norm_num) _).1, (aux_patch _ 0 φ (by norm_num) _).1, pp]
      exact alg R S _ _ S0.ne'
    · refine ((c2.const_mul f0 f1 (by positivity)).mono' (one_mul _).le).congr_on fun s _ => ?_
      rw [ch fun y => (normalPhase c (markPoint c θ y)).1, ch Z, (aux_patch _ 0 φ (by norm_num) _).2, (aux_patch _ 0 φ (by norm_num) _).2, pp]
      exact alg R S _ _ S0.ne'
  have ee : 2 * (1 / 40 : ℝ)⁻¹ ^ 2 * e = 2 * (1 / 40 : ℝ)⁻¹ ^ 2 * C * ε := by rw [he]; ring
  rw [← ee]
  exact ⟨HB1.glue isOpen_Ioo hα hα1 (by norm_num) (by norm_num) (by positivity) fun φ hφ => (loc φ hφ).1, HB1.glue isOpen_Ioo hα hα1 (by norm_num) (by norm_num) (by positivity) fun φ hφ => (loc φ hφ).2⟩

/-- **The coefficients on the closed half cut.** `F₁`, `F₂` are the differences of the coefficients of the auxiliary conormal of the catenoid and of the surface: `F₁` is in `T¹`, and `F₂`
vanishes at the end points. -/
theorem HalfPiece.closed_cut_coefficients : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (σ ε c θ R : ℝ) (Z : ℂ → ExteriorAmbient), σ ≤ 1 / 5 → 1 / 2 ≤ c → c < 1 → 0 < R → R ≤ 1 / 4 → 0 ≤ ε → ε ≤ ε₀ → HalfPiece σ ε c θ R Z →
    ∀ α : ℝ, 0 < α → α ≤ 1 → let Y := cutChart R fun y => (normalPhase c (markPoint c θ y)).1
      ∃ F₁ F₂ : ℝ → ℝ, InT1 α (C * ε) F₁ ∧ HB1 HalfAngle α (C * ε) F₂ ∧ F₂ (Real.pi / 2) = 0 ∧ F₂ (-(Real.pi / 2)) = 0 ∧
        (∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), R * aux1 (chartEntries Y (0, φ)) - R * aux1 (chartEntries (cutChart R Z) (0, φ)) = F₁ φ) ∧
        ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), R * aux2 (chartEntries Y (0, φ)) - R * aux2 (chartEntries (cutChart R Z) (0, φ)) = F₂ φ := by
  obtain ⟨ε₁, C, h1, hC, main⟩ := HalfPiece.cut_coefficients
  obtain ⟨ε₂, C', h2, -, pol⟩ := HalfPiece.polar
  refine ⟨min ε₁ ε₂, C, lt_min h1 h2, hC, ?_⟩
  intro σ ε c θ R Z hσ g2 g1 hR R1 hε hε0 hZ α hα hα1 Y
  have c0 : 0 < c := by linarith
  have hpi : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨a1, a2⟩ := main σ ε c θ R Z hσ g2 g1 hR R1 hε (hε0.trans (min_le_left _ _)) hZ α hα.le hα1
  obtain ⟨F₁, F₁', c1, c1', d1, b1, b1', e1, e1'⟩ := HB1.exists_closed hpi hα a1
  obtain ⟨F₂, F₂', c2, -, d2, b2, b2', e2, -⟩ := HB1.exists_closed hpi hα a2
  have lim (φ₀ : ℝ) (he : φ₀ = Real.pi / 2 ∨ φ₀ = -(Real.pi / 2)) : F₁' φ₀ = 0 ∧ F₂ φ₀ = 0 := by
    obtain ⟨-, -, r1, r2⟩ := pol σ ε c θ R Z hσ g2 g1 hR R1 hε (hε0.trans (min_le_right _ _)) hZ α φ₀ hα.le hα1 (by
      have := Real.pi_pos
      rcases he with rfl | rfl
      · rw [abs_of_pos (by linarith)]
      · rw [abs_neg, abs_of_pos (by linarith)])
    obtain ⟨m1, m2, m3⟩ := (catenoid_edgeOrthogonal_of c0 g1 R θ).limits hR he r1
    obtain ⟨n1, n2, n3⟩ := EdgeOrthogonal.limits (W := Z) hZ.1 hR he r2
    have nb : (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.mp ?_
      rw [closure_Ioo hpi.ne]
      rcases he with rfl | rfl <;> constructor <;> linarith
    constructor
    · refine tendsto_nhds_unique (l := 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) ((c1'.tendsto φ₀).mono_left nhdsWithin_le_nhds) ?_
      have := (m2.const_mul R).sub (n2.const_mul R)
      rw [mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin, m3, n3] with φ h1 h2 h3
      rw [← e1' h1]
      exact ((h2.hasDerivAt.const_mul R).sub (h3.hasDerivAt.const_mul R)).deriv.symm
    · refine tendsto_nhds_unique (l := 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) ((c2.tendsto φ₀).mono_left nhdsWithin_le_nhds) ?_
      have := (m1.const_mul R).sub (n1.const_mul R)
      rw [mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with φ h1 using e2 h1
  exact ⟨F₁, F₂, ⟨F₁', d1, b1, b1', (lim _ (.inl rfl)).1, (lim _ (.inr rfl)).1⟩, ⟨b2, F₂', d2, b2'⟩, (lim _ (.inl rfl)).2, (lim _ (.inr rfl)).2, e1, e2⟩


end Steklov.Realization.Analytic

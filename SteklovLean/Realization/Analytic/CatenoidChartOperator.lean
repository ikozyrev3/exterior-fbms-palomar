module

public import SteklovLean.Realization.Analytic.ChartOperator
public import SteklovLean.Realization.Analytic.ReferenceSheetForward

@[expose] public section

/-! **The operator of the base chart is the reference operator.** For the chart `(t, θ) ↦ annulusPosition c t θ` of the critical catenoid the operator `chartJacobi`, in which the actual
surfaces are compared, coincides with the conjugated Jacobi operator of the reference sheet. In particular both use the same conjugating factor `Ω`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric SteklovLean.Realization.Finite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance localInstance_d1e186d9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The jet of the components of the chart of the catenoid with the scale `s` and the height function `h`. -/
def catenoidJet (s : ℝ) (h : ℝ → ℝ) : Fin 3 → Fin 6 → ℝ × ℝ → ℝ :=
  ![![fun p => s * Real.cosh p.1 * Real.cos p.2, fun p => s * Real.sinh p.1 * Real.cos p.2, fun p => -(s * Real.cosh p.1 * Real.sin p.2),
      fun p => s * Real.cosh p.1 * Real.cos p.2, fun p => -(s * Real.sinh p.1 * Real.sin p.2), fun p => -(s * Real.cosh p.1 * Real.cos p.2)],
    ![fun p => s * Real.cosh p.1 * Real.sin p.2, fun p => s * Real.sinh p.1 * Real.sin p.2, fun p => s * Real.cosh p.1 * Real.cos p.2,
      fun p => s * Real.cosh p.1 * Real.sin p.2, fun p => s * Real.sinh p.1 * Real.cos p.2, fun p => -(s * Real.cosh p.1 * Real.sin p.2)],
    ![fun p => h p.1, fun _ => s, 0, 0, 0, 0]]

/-- The jet of `e^{-L(t)}`. -/
def weightJet (L : ℝ → ℝ) : Fin 6 → ℝ × ℝ → ℝ :=
  ![fun p => Real.exp (-L p.1), fun p => -(deriv L p.1 * Real.exp (-L p.1)), 0,
    fun p => (deriv L p.1 ^ 2 - deriv (deriv L) p.1) * Real.exp (-L p.1), 0, 0]

theorem isJet_catenoidJet {s : ℝ} {h : ℝ → ℝ} (hh : ∀ t, HasDerivAt h s t) (k : Fin 3) : IsJet univ (catenoidJet s h k) := by
  have ch (t) := Real.hasDerivAt_cosh t
  have sh (t) := Real.hasDerivAt_sinh t
  have co (t) := Real.hasDerivAt_cos t
  have si (t) := Real.hasDerivAt_sin t
  fin_cases k
  · exact ⟨fun p _ => (((ch p.1).const_mul s).mul_const (Real.cos p.2)).hasDerivWithinAt,
      fun p _ => (((co p.2).const_mul (s * Real.cosh p.1)).congr_deriv (by simp [catenoidJet])).hasDerivWithinAt,
      fun p _ => (((sh p.1).const_mul s).mul_const (Real.cos p.2)).hasDerivWithinAt,
      fun p _ => (((co p.2).const_mul (s * Real.sinh p.1)).congr_deriv (by simp [catenoidJet])).hasDerivWithinAt,
      fun p _ => (((ch p.1).const_mul s).mul_const (Real.sin p.2)).neg.hasDerivWithinAt,
      fun p _ => ((si p.2).const_mul (s * Real.cosh p.1)).neg.hasDerivWithinAt⟩
  · exact ⟨fun p _ => (((ch p.1).const_mul s).mul_const (Real.sin p.2)).hasDerivWithinAt,
      fun p _ => ((si p.2).const_mul (s * Real.cosh p.1)).hasDerivWithinAt,
      fun p _ => (((sh p.1).const_mul s).mul_const (Real.sin p.2)).hasDerivWithinAt,
      fun p _ => ((si p.2).const_mul (s * Real.sinh p.1)).hasDerivWithinAt,
      fun p _ => (((ch p.1).const_mul s).mul_const (Real.cos p.2)).hasDerivWithinAt,
      fun p _ => (((co p.2).const_mul (s * Real.cosh p.1)).congr_deriv (by simp [catenoidJet])).hasDerivWithinAt⟩
  · exact ⟨fun p _ => (hh p.1).hasDerivWithinAt, fun p _ => (hasDerivAt_const p.2 (h p.1)).hasDerivWithinAt,
      fun p _ => (hasDerivAt_const p.1 s).hasDerivWithinAt, fun p _ => (hasDerivAt_const p.2 s).hasDerivWithinAt,
      fun p _ => (hasDerivAt_const p.1 (0 : ℝ)).hasDerivWithinAt, fun p _ => (hasDerivAt_const p.2 (0 : ℝ)).hasDerivWithinAt⟩

theorem isJet_weightJet {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) : IsJet univ (weightJet L) := by
  have d1 (t) : HasDerivAt L (deriv L t) t := (hL.differentiable (by simp) t).hasDerivAt
  have d2 (t) : HasDerivAt (deriv L) (deriv (deriv L) t) t := ((contDiff_infty_iff_deriv.mp hL).2.differentiable (by simp) t).hasDerivAt
  have e (t) : HasDerivAt (fun t => Real.exp (-L t)) (-(deriv L t * Real.exp (-L t))) t := (d1 t).neg.exp.congr_deriv (by simp only [Pi.neg_apply]; ring)
  exact ⟨fun p _ => (e p.1).hasDerivWithinAt, fun p _ => (hasDerivAt_const p.2 (Real.exp (-L p.1))).hasDerivWithinAt,
    fun p _ => (((d2 p.1).mul (e p.1)).neg.congr_deriv (by simp only [weightJet, Matrix.cons_val]; ring)).hasDerivWithinAt,
    fun p _ => (hasDerivAt_const p.2 (-(deriv L p.1 * Real.exp (-L p.1)))).hasDerivWithinAt,
    fun p _ => (hasDerivAt_const p.1 (0 : ℝ)).hasDerivWithinAt, fun p _ => (hasDerivAt_const p.2 (0 : ℝ)).hasDerivWithinAt⟩

/-- **The algebra**: the operator of the catenoid with a factor that depends only on `t`. -/
theorem conjJacobi_catenoid {a : Entry → ℝ} {s ch sh C T q l m : ℝ} (hs : 0 < s) (hch : 0 < ch) (h1 : ch ^ 2 = sh ^ 2 + 1) (h2 : C ^ 2 + T ^ 2 = 1) (hq : q ≠ 0)
    (h0 : (fun j => a (.inl (0, j))) = ![s * sh * C, -(s * ch * T), s * ch * C, -(s * sh * T), -(s * ch * C)])
    (h1' : (fun j => a (.inl (1, j))) = ![s * sh * T, s * ch * C, s * ch * T, s * sh * C, -(s * ch * T)])
    (h2' : (fun j => a (.inl (2, j))) = ![s, 0, 0, 0, 0]) (hw : (fun j => a (.inr j)) = ![q, -(l * q), 0, (l ^ 2 - m) * q, 0, 0]) (u : Fin 6 → ℝ) :
    (s * ch) ^ 2 * conjJacobi a u = u 3 + u 5 + 2 * l * u 1 + (m + l ^ 2 + 2 * (ch⁻¹) ^ 2) * u 0 := by
  have x (j) := congrFun h0 j
  have y (j) := congrFun h1' j
  have z (j) := congrFun h2' j
  have w (j) := congrFun hw j
  have x0 := x 0; have x1 := x 1; have x2 := x 2; have x3 := x 3; have x4 := x 4
  have y0 := y 0; have y1 := y 1; have y2 := y 2; have y3 := y 3; have y4 := y 4
  have z0 := z 0; have z1 := z 1; have z2 := z 2; have z3 := z 3; have z4 := z 4
  have w0 := w 0; have w1 := w 1; have w2 := w 2; have w3 := w 3; have w4 := w 4; have w5 := w 5
  simp only [Matrix.cons_val] at x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 z0 z1 z2 z3 z4 w0 w1 w2 w3 w4 w5
  have hT : T ^ 2 = 1 - C ^ 2 := by linarith
  set G := (s * ch) ^ 2 with hG
  have G0 : 0 < G := by positivity
  have d00 : dot a 0 0 = G := by simp only [dot, x0, y0, z0, hG]; linear_combination s ^ 2 * sh ^ 2 * h2 - s ^ 2 * h1
  have d01 : dot a 0 1 = 0 := by simp only [dot, x0, y0, z0, x1, y1, z1]; ring
  have d11 : dot a 1 1 = G := by simp only [dot, x1, y1, z1, hG]; linear_combination s ^ 2 * ch ^ 2 * h2
  have d20 : dot a 2 0 = s ^ 2 * ch * sh := by simp only [dot, x0, y0, z0, x2, y2, z2]; linear_combination s ^ 2 * ch * sh * h2
  have d21 : dot a 2 1 = 0 := by simp only [dot, x1, y1, z1, x2, y2, z2]; ring
  have d40 : dot a 4 0 = -(s ^ 2 * ch * sh) := by simp only [dot, x0, y0, z0, x4, y4, z4]; linear_combination -(s ^ 2 * ch * sh) * h2
  have d41 : dot a 4 1 = 0 := by simp only [dot, x1, y1, z1, x4, y4, z4]; ring
  have g : gdet a = G ^ 2 := by simp only [gdet, d00, d01, d11]; ring
  have sq : Real.sqrt (gdet a) = G := by rw [g, Real.sqrt_sq G0.le]
  have i1 : i11 a = G⁻¹ := by simp only [i11, d11, g]; field_simp
  have i2 : i12 a = 0 := by simp only [i12, d01]; ring
  have i3 : i22 a = G⁻¹ := by simp only [i22, d00, g]; field_simp
  have t2 : trip a 2 = -(s * G) := by simp only [trip, x0, y0, z0, x1, y1, z1, x2, y2, z2, hG]; linear_combination (-(s ^ 3 * ch ^ 2)) * h2
  have t3 : trip a 3 = 0 := by simp only [trip, x0, y0, z0, x1, y1, z1, x3, y3, z3]; ring
  have t4 : trip a 4 = s * G := by simp only [trip, x0, y0, z0, x1, y1, z1, x4, y4, z4, hG]; linear_combination (s ^ 3 * ch ^ 2) * h2
  have s2 : sff a 2 = -s := by simp only [sff, t2, sq]; field_simp
  have s3 : sff a 3 = 0 := by simp only [sff, t3]; ring
  have s4 : sff a 4 = s := by simp only [sff, t4, sq]; field_simp
  have n : normA a = 2 * s ^ 2 * (G⁻¹) ^ 2 := by simp only [normA, i1, i2, i3, s2, s3, s4]; ring
  simp only [conjJacobi, jacobi, chr1, chr2, n, i1, i2, i3, d20, d21, d40, d41, prodJet, Jets.recip, w0, w1, w2, w3, w4, w5, Matrix.cons_val]
  have hs0 := hs.ne'
  have hc0 := hch.ne'
  rw [hG]
  field_simp
  ring

/-- `Ω` along the critical catenoid. -/
theorem omega_annulus {d : ℝ} (p : ℝ × ℝ) : articleAuxiliaryRadialOmegaAmbient (annulusPosition (filledDoublingC d) p.1 p.2) = filledDoublingArticleOmega d p := by
  rw [filledDoublingArticleOmega, articleOmega_eq_auxiliary]
  congr 1

/-- **The operator of the base chart.** -/
theorem chartJacobi_annulus {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hu : ContDiffAt ℝ 2 u p) :
    chartJacobi (fun p => annulusPosition (filledDoublingC d) p.1 p.2) u p = filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p := by
  set c := filledDoublingC d with hc
  set s := neckScale c with hsd
  have hl : ∀ t, filledDoublingScale d t = s * Real.cosh t := fun t => rfl
  have s0 : 0 < s := by
    have h1 := filledDoublingScale_pos_all hd0 hd 0
    rwa [hl, Real.cosh_zero, mul_one] at h1
  set L := filledDoublingGlobalLogWeight d with hLd
  have hL : ContDiff ℝ ∞ L := contDiff_filledDoublingGlobalLogWeight hd0 hd
  have hh (t : ℝ) : HasDerivAt (annulusHeight c) s t := by
    unfold annulusHeight
    simpa using (((hasDerivAt_id t).sub_const (Real.artanh c)).const_mul s).const_add (Real.sqrt (1 - c ^ 2))
  have cY : ContDiff ℝ ∞ (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) := by
    apply (contDiff_piLp 2).2
    intro i
    fin_cases i <;> simp [annulusPosition, annulusCoordinates, annulusRadius, annulusHeight] <;> fun_prop
  have om (v : ℝ × ℝ) : articleAuxiliaryRadialOmegaAmbient (annulusPosition c v.1 v.2) = Real.exp (-L v.1) := by
    rw [omega_annulus, filledDoublingArticleOmega_eq_exp_globalLogWeight hd0 hd]
  have cW : ContDiff ℝ ∞ fun v : ℝ × ℝ => scalarEmb (articleAuxiliaryRadialOmegaAmbient (annulusPosition c v.1 v.2)) := by
    simp only [om]
    exact scalarEmb.toContinuousLinearMap.contDiff.comp ((hL.comp contDiff_fst).neg.exp)
  have jY (k) := isJet_jetOf isOpen_univ (cY.of_le (by norm_cast) : ContDiff ℝ 2 _).contDiffOn k
  have jW := isJet_jetOf isOpen_univ (cW.of_le (by norm_cast) : ContDiff ℝ 2 _).contDiffOn 0
  have eY (k : Fin 3) (j : Fin 5) : jetOf (fun x : ℝ × ℝ => annulusPosition c x.1 x.2) k j.succ p = catenoidJet s (annulusHeight c) k j.succ p :=
    (jY k).unique isOpen_univ (isJet_catenoidJet hh k) (c := 0) (fun v _ => by rw [add_zero]; fin_cases k <;> rfl) j p (mem_univ _)
  have w0 (v : ℝ × ℝ) : scalarJet (fun v => articleAuxiliaryRadialOmegaAmbient (annulusPosition c v.1 v.2)) 0 v = weightJet L 0 v := by
    simp [scalarJet, jetOf, scalarEmb, weightJet, om]
  have eW (j : Fin 6) : scalarJet (fun v => articleAuxiliaryRadialOmegaAmbient (annulusPosition c v.1 v.2)) j p = weightJet L j p := by
    refine Fin.cases (w0 p) (fun j => ?_) j
    exact jW.unique isOpen_univ (isJet_weightJet hL) (c := 0) (fun v _ => by rw [add_zero]; exact w0 v) j p (mem_univ _)
  have hch := Real.cosh_pos p.1
  have key := conjJacobi_catenoid (a := entries (jetOf fun x : ℝ × ℝ => annulusPosition c x.1 x.2)
      (scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (annulusPosition c v.1 v.2)) p) (s := s) (ch := Real.cosh p.1) (sh := Real.sinh p.1) (C := Real.cos p.2)
    (T := Real.sin p.2) (q := Real.exp (-L p.1)) (l := deriv L p.1) (m := deriv (deriv L) p.1) s0 hch (Real.cosh_sq p.1) (Real.cos_sq_add_sin_sq p.2) (Real.exp_pos _).ne'
    (by funext j; exact (eY 0 j).trans (by fin_cases j <;> rfl)) (by funext j; exact (eY 1 j).trans (by fin_cases j <;> rfl))
    (by funext j; exact (eY 2 j).trans (by fin_cases j <;> rfl)) (by funext j; exact (eW j).trans (by fin_cases j <;> rfl)) fun m => smoothJet u m p
  have ref := flatOp_eq_jacobi hd0 hd hu
  have pot : neckPotential p.1 = (Real.cosh p.1)⁻¹ ^ 2 := neckPotential_eq_sech_sq p.1
  have e : (s * Real.cosh p.1) ^ 2 * chartJacobi (fun p => annulusPosition c p.1 p.2) u p =
      (s * Real.cosh p.1) ^ 2 * filledDoublingNativeGlobalConjugatedJacobi hd0 hd u p := by
    rw [← hl, ← ref, hl]
    refine key.trans ?_
    simp only [flatOp, laplacian2, filledDoublingGlobalDrift, filledDoublingGlobalPotential, pot]
    change smoothJet u 3 p + smoothJet u 5 p + 2 * deriv L p.1 * smoothJet u 1 p + _ * u p = _
    ring
  exact mul_left_cancel₀ (pow_pos (mul_pos s0 hch) 2).ne' e


end Steklov.Realization.Analytic

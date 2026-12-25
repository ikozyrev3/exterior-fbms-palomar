module

public import SteklovLean.Realization.Analytic.FilledEndCutoffEstimate
public import SteklovLean.Realization.Analytic.HalfCorrectionFarSchauder

@[expose] public section

/-! For lem:lift: the correction of the canonical half-centre lift on the end. Second derivatives
at a point are read off the log-polar estimate around a nearby centre; this bounds the correction in `C^{1,α}`
on a strip of fixed height beyond the support of the source, and `filledEnd_cutoff_estimate` applies. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_3145ab46_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Second derivatives at `(t, θ)` from the log-polar jet around `(t + e^{-x}, θ)`, read at angle `π`. -/
theorem abs_second_le_reflectedDisk {b a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (J : FilledC2HolderJet b α) (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (ha : 0 ≤ a) (x : Ici a)
    (t : Ici b) (θ : ℝ) {S T : ℝ}
    (hS : filledUnitC2Size ((reflectedDiskJet hα J hB (t.val + Real.exp (-x.val)) θ a).jet ha hα1) x
      Real.pi ≤ S)
    (h1 : |values (J.val 1) (t, (θ : AddCircle (2 * Real.pi)))| ≤ T)
    (h2 : |values (J.val 2) (t, (θ : AddCircle (2 * Real.pi)))| ≤ T) (i : Fin 6) (hi : 3 ≤ i.val) :
    |values (J.val i) (t, (θ : AddCircle (2 * Real.pi)))| ≤ Real.exp (2 * x.val) * (S + T) := by
  set r := Real.exp (-x.val) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show a ≤ x.val from x.property])
  let w := reflectedDiskJet hα J hB (t.val + r) θ a
  have hz : (r * Real.cos Real.pi, r * Real.sin Real.pi) = ((-r, 0) : ℝ × ℝ) := by
    rw [Real.cos_pi, Real.sin_pi]; ext <;> simp
  have hnot : ¬ t.val < b := not_lt.mpr t.property
  have hw (j : Fin 6) : w.f j (-r, 0) = values (J.val j) (t, (θ : AddCircle (2 * Real.pi))) := by
    change values (filledNeumannReflectedCoordinates hα J hB j)
      (t.val + r + -r, ((θ + 0 : ℝ) : AddCircle (2 * Real.pi))) = _
    rw [add_neg_cancel_right, add_zero]
    exact filledNeumannReflectedCoordinates_restrict hα J hB j t _
  obtain ⟨-, -, -, c3, c4, c5⟩ := w.coordinates_real ha hα1 x Real.pi
  rw [← hr, hz, hw, hw, hw, hw, hw] at c3 c4 c5
  obtain ⟨s3, s4, s5⟩ := abs_second_le_filledUnitC2Size (w.jet ha hα1) x Real.pi
  set V1 := values (J.val 1) (t, (θ : AddCircle (2 * Real.pi)))
  set V2 := values (J.val 2) (t, (θ : AddCircle (2 * Real.pi)))
  set V3 := values (J.val 3) (t, (θ : AddCircle (2 * Real.pi)))
  set V4 := values (J.val 4) (t, (θ : AddCircle (2 * Real.pi)))
  set V5 := values (J.val 5) (t, (θ : AddCircle (2 * Real.pi)))
  have s3' : |r ^ 2 * V3 - r * V1| ≤ S := by
    refine le_trans (le_of_eq ?_) (s3.trans hS)
    exact congrArg abs (Eq.trans (by ring) c3.symm)
  have s4' : |r * V2 - r ^ 2 * V4| ≤ S := by
    refine le_trans (le_of_eq ?_) (s4.trans hS)
    exact congrArg abs (Eq.trans (by ring) c4.symm)
  have s5' : |r ^ 2 * V5 + r * V1| ≤ S := by
    refine le_trans (le_of_eq ?_) (s5.trans hS)
    exact congrArg abs (Eq.trans (by ring) c5.symm)
  have he : Real.exp (2 * x.val) * r ^ 2 = 1 := by
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have key {y : ℝ} (hy : r ^ 2 * |y| ≤ S + T) : |y| ≤ Real.exp (2 * x.val) * (S + T) := by
    calc |y| = Real.exp (2 * x.val) * (r ^ 2 * |y|) := by rw [← mul_assoc, he, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (Real.exp_pos _).le
  have hT : 0 ≤ T := (abs_nonneg _).trans h1
  have small {y : ℝ} (hy : |y| ≤ T) : |r * y| ≤ T := by
    rw [abs_mul, abs_of_pos hr0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans hy
  have g1 := abs_le.mp (small h1)
  have g2 := abs_le.mp (small h2)
  refine key ?_
  rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul]
  have hcase : i = 3 ∨ i = 4 ∨ i = 5 := by
    rcases i with ⟨n, hn⟩
    simp only [Fin.ext_iff]
    simp only at hi
    change n = 3 ∨ n = 4 ∨ n = 5
    omega
  rcases hcase with rfl | rfl | rfl
  · have := abs_le.mp s3'
    exact abs_le.mpr ⟨by linarith [this.1, this.2, g1.1, g1.2, g2.1, g2.2],
      by linarith [this.1, this.2, g1.1, g1.2, g2.1, g2.2]⟩
  · have := abs_le.mp s4'
    exact abs_le.mpr ⟨by linarith [this.1, this.2, g1.1, g1.2, g2.1, g2.2],
      by linarith [this.1, this.2, g1.1, g1.2, g2.1, g2.2]⟩
  · have := abs_le.mp s5'
    exact abs_le.mpr ⟨by linarith [this.1, this.2, g1.1, g1.2, g2.1, g2.2],
      by linarith [this.1, this.2, g1.1, g1.2, g2.1, g2.2]⟩

/-- A coordinate with bounded first derivatives on a strip has a bounded `C^{0,α}` norm there. -/
theorem norm_strip_le_of_derivatives {a : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (U : FilledC2HolderJet a α)
    (i : Fin 3) {l l' H : ℝ} (hH : 0 ≤ H)
    (h0 : ∀ p ∈ filledRadialStrip a l l',
      |values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) p| ≤ H)
    (hr : ∀ p ∈ filledRadialStrip a l l',
      |values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) p| ≤ H)
    (ha : ∀ p ∈ filledRadialStrip a l l',
      |values (U.val (filledC2EdgeIndices ⟨i.val + 3, by omega⟩).2) p| ≤ H)
    (h01 : (filledC2EdgeIndices ⟨i.val + 3, by omega⟩).1 =
      (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) :
    ‖sourceRestriction (filledRadialStrip a l l')
      (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1)‖ ≤ 2 * H := by
  refine norm_source_le_of_real_bounds _ (by positivity) (fun p => ?_) (fun p q => ?_)
  · exact (h0 p.val p.property).trans (by linarith)
  · change |values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) p.val -
      values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) q.val| ≤ _
    have hd : 0 ≤ dist p q := dist_nonneg
    rcases le_total (dist p q) 1 with h | h
    · have h2 : dist p q ≤ dist p q ^ (α : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hd h α.coe_nonneg hα1
      exact (filledStrip_lipschitz U i hH hr ha h01 p.property q.property).trans
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    · have h2 : 1 ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow h α.coe_nonneg
      have h3 := h0 p.val p.property
      have h4 := h0 q.val q.property
      calc _ ≤ 2 * H := (abs_sub _ _).trans (by linarith)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h2

/-- Bound for `Ω⁻¹` on `[a, a + h]`; universal. -/
def omegaInverseBound (h : ℝ) : ℝ := Real.exp (|articleOmegaLogProfile 0| + articleOmegaLogProfileBound 1 * h)

theorem one_le_omegaInverseBound {h : ℝ} (hh : 0 ≤ h) : 1 ≤ omegaInverseBound h :=
  Real.one_le_exp (add_nonneg (abs_nonneg _) (mul_nonneg (articleOmegaLogProfileBound_nonneg 1) hh))

theorem one_le_omega_mul {d t h : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (ht : filledDoublingA d ≤ t)
    (hth : t ≤ filledDoublingA d + h) : 1 ≤ omegaInverseBound h * filledOmegaRadial d t := by
  have hz : filledDoublingLogRadius d (filledDoublingA d) = 0 := by
    unfold filledDoublingLogRadius
    rw [filledDoublingRadiusSq_boundary hd0 hd, Real.log_one, zero_div]
  have h0 : filledDoublingGlobalLogWeight d (filledDoublingA d) = articleOmegaLogProfile 0 := by
    rw [filledDoublingGlobalLogWeight_eq_profile hd0 hd, hz]
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici (filledDoublingA d))
    (f := filledDoublingGlobalLogWeight d) (f' := deriv (filledDoublingGlobalLogWeight d))
    (fun y _ => (((contDiff_filledDoublingGlobalLogWeight hd0 hd).differentiable
      (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt)
    (fun y hy => by
      rw [Real.norm_eq_abs]; exact abs_deriv_filledDoublingGlobalLogWeight_le hd0 hd hy)
    (convex_Ici _) (mem_Ici.mpr (le_refl (filledDoublingA d))) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, h0, abs_of_nonneg (sub_nonneg.mpr ht)] at hm
  have h1 : filledDoublingGlobalLogWeight d t ≤
      |articleOmegaLogProfile 0| + articleOmegaLogProfileBound 1 * h := by
    have h2 := (abs_le.mp hm).2
    have h3 : articleOmegaLogProfileBound 1 * (t - filledDoublingA d) ≤ articleOmegaLogProfileBound 1 * h :=
      mul_le_mul_of_nonneg_left (by linarith) (articleOmegaLogProfileBound_nonneg 1)
    linarith [le_abs_self (articleOmegaLogProfile 0)]
  unfold omegaInverseBound filledOmegaRadial
  rw [← Real.exp_add]
  exact Real.one_le_exp (by linarith)

/-- The loss in passing from `Ω W` to `W` on `[a, a + h]`. -/
def omegaDivisionConstant (h : ℝ) : ℝ :=
  omegaInverseBound h * (1 + 2 * filledOmegaModeBound 1 + filledOmegaModeBound 2)

theorem one_le_omegaDivisionConstant {h : ℝ} (hh : 0 ≤ h) : 1 ≤ omegaDivisionConstant h := by
  have h1 := one_le_omegaInverseBound hh
  have h2 := filledOmegaModeBound_nonneg 1
  have h3 := filledOmegaModeBound_nonneg 2
  exact one_le_mul_of_one_le_of_one_le h1 (by linarith)

/-- Plain arithmetic of the division by `Ω`. -/
theorem omega_division_arithmetic {q m0 m1 m2 b1 b2 M W0 W1 W2 W3 W4 : ℝ} (hq : 1 ≤ q) (hm : 1 ≤ q * m0)
    (hm0 : 0 ≤ m0) (h1 : |m1| ≤ b1) (h2 : |m2| ≤ b2)
    (e0 : |m0 * W0| ≤ M) (e1 : |m1 * W0 + m0 * W1| ≤ M) (e2 : |m0 * W2| ≤ M)
    (e3 : |m2 * W0 + 2 * (m1 * W1) + m0 * W3| ≤ M) (e4 : |m1 * W2 + m0 * W4| ≤ M) :
    let Q := q * (1 + 2 * b1 + b2)
    |W0| ≤ Q ^ 3 * M ∧ |W1| ≤ Q ^ 3 * M ∧ |W2| ≤ Q ^ 3 * M ∧ |W3| ≤ Q ^ 3 * M ∧ |W4| ≤ Q ^ 3 * M := by
  intro Q
  have hb1 : 0 ≤ b1 := (abs_nonneg _).trans h1
  have hb2 : 0 ≤ b2 := (abs_nonneg _).trans h2
  have hM : 0 ≤ M := (abs_nonneg _).trans e0
  have hq0 : 0 ≤ q := by linarith
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hq (by linarith)
  have div {y Y : ℝ} (h : |m0 * y| ≤ Y) : |y| ≤ q * Y := by
    rw [abs_mul, abs_of_nonneg hm0] at h
    calc |y| ≤ q * m0 * |y| := le_mul_of_one_le_left (abs_nonneg _) hm
      _ = q * (m0 * |y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h hq0
  have up1 : q * M ≤ Q * M := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hq0 (by linarith)) hM
  have hQM : 0 ≤ Q * M := by positivity
  have hQM1 : M ≤ Q * M := le_mul_of_one_le_left hM hQ
  have hQM2 : Q * M ≤ Q ^ 2 * M := by nlinarith
  have hQM3 : Q ^ 2 * M ≤ Q ^ 3 * M := by nlinarith [mul_nonneg (sq_nonneg Q) hM]
  have w0 : |W0| ≤ Q * M := (div e0).trans up1
  have w2 : |W2| ≤ Q * M := (div e2).trans up1
  have prod {m b y Y : ℝ} (hm : |m| ≤ b) (hy : |y| ≤ Y) : |m * y| ≤ b * Y := by
    rw [abs_mul]; exact mul_le_mul hm hy (abs_nonneg _) ((abs_nonneg _).trans hm)
  have mid {y : ℝ} (h : |m0 * y| ≤ M + b1 * (Q * M)) : |y| ≤ Q ^ 2 * M := by
    refine (div h).trans ?_
    calc q * (M + b1 * (Q * M)) ≤ q * ((1 + 2 * b1 + b2) * (Q * M)) := by
          refine mul_le_mul_of_nonneg_left ?_ hq0
          nlinarith [mul_nonneg hb1 hQM, mul_nonneg hb2 hQM]
      _ = _ := by simp only [Q]; ring
  have w1 : |W1| ≤ Q ^ 2 * M := mid (by
    have h := abs_sub (m1 * W0 + m0 * W1) (m1 * W0)
    rw [add_sub_cancel_left] at h
    linarith [prod h1 w0])
  have w4 : |W4| ≤ Q ^ 2 * M := mid (by
    have h := abs_sub (m1 * W2 + m0 * W4) (m1 * W2)
    rw [add_sub_cancel_left] at h
    linarith [prod h1 w2])
  have w3 : |W3| ≤ Q ^ 3 * M := by
    have h := abs_sub (m2 * W0 + 2 * (m1 * W1) + m0 * W3) (m2 * W0 + 2 * (m1 * W1))
    rw [add_sub_cancel_left] at h
    have h' := abs_add_le (m2 * W0) (2 * (m1 * W1))
    rw [abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h'
    have p1 := prod h2 (w0.trans hQM2)
    have p2 := prod h1 w1
    refine (div (h.trans (add_le_add e3 (h'.trans (add_le_add p1
      (mul_le_mul_of_nonneg_left p2 (by norm_num))))))).trans ?_
    calc q * (M + (b2 * (Q ^ 2 * M) + 2 * (b1 * (Q ^ 2 * M)))) ≤
          q * ((1 + 2 * b1 + b2) * (Q ^ 2 * M)) := by
          refine mul_le_mul_of_nonneg_left ?_ hq0
          nlinarith
      _ = _ := by simp only [Q]; ring
  exact ⟨by linarith, by linarith, by linarith, w3, by linarith⟩

theorem filledDoublingA_le_two {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) : filledDoublingA d ≤ 2 := by
  by_contra h
  have h2 : 2 < filledDoublingA d := not_le.mp h
  have hz : Real.tanh (filledDoublingA d) ≤ 4 / 5 :=
    (zeroField_filledDoublingA hd0 hd).le.trans (filledDoublingC_upper hd0)
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq] at hz
  have h3 : 3 < Real.exp (filledDoublingA d) := by linarith [Real.add_one_le_exp (filledDoublingA d)]
  have h4 : Real.exp (filledDoublingA d) * Real.exp (-filledDoublingA d) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 : Real.exp (filledDoublingA d) ≤ 9 * Real.exp (-filledDoublingA d) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (filledDoublingA d)).le
  nlinarith

section
variable {d δ : ℝ} {α : ℝ≥0}

/-- If `Ω W` and its derivatives except `∂_θθ` are bounded by `M` on a strip `[a + l, a + 11]`, then `W` and
`W_t` are bounded in `C^{0,α}` there. -/
theorem norm_end_strip_le (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hα1 : (α : ℝ) ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α) {l l' M : ℝ} (hM : 0 ≤ M)
    (hl' : l' ≤ filledDoublingA d + 11)
    (h : ∀ p ∈ filledRadialStrip (filledDoublingA d) l l', ∀ i : Fin 6, i.val ≤ 4 →
      |values ((filledNativeCorrectionC2Jet hd0 hd hα1 hδ hδ1 C U).val i) p| ≤ M) :
    let W := filledCylinderEndC2Jet hα1 (filledDoublingA_nonneg hd) hδ hδ1 C U
    ‖sourceRestriction (filledRadialStrip (filledDoublingA d) l l') (W.val 0)‖ ≤
      2 * (omegaDivisionConstant 11 ^ 3 * M) ∧
    ‖sourceRestriction (filledRadialStrip (filledDoublingA d) l l') (W.val 1)‖ ≤
      2 * (omegaDivisionConstant 11 ^ 3 * M) := by
  intro W
  have hQ := one_le_omegaDivisionConstant (h := 11) (by norm_num)
  have hH : 0 ≤ omegaDivisionConstant 11 ^ 3 * M := by positivity
  have hW (p : FilledCylinder (filledDoublingA d)) (hp : p ∈ filledRadialStrip (filledDoublingA d) l l') :
      |values (W.val 0) p| ≤ omegaDivisionConstant 11 ^ 3 * M ∧
      |values (W.val 1) p| ≤ omegaDivisionConstant 11 ^ 3 * M ∧
      |values (W.val 2) p| ≤ omegaDivisionConstant 11 ^ 3 * M ∧
      |values (W.val 3) p| ≤ omegaDivisionConstant 11 ^ 3 * M ∧
      |values (W.val 4) p| ≤ omegaDivisionConstant 11 ^ 3 * M := by
    have e0 : |filledOmegaMode d 0 p.1.val * values (W.val 0) p| ≤ M := h p hp 0 (by decide)
    have e1 : |filledOmegaMode d 1 p.1.val * values (W.val 0) p +
        filledOmegaMode d 0 p.1.val * values (W.val 1) p| ≤ M := h p hp 1 (by decide)
    have e2 : |0 * values (W.val 0) p + filledOmegaMode d 0 p.1.val * values (W.val 2) p| ≤ M :=
      h p hp 2 (by decide)
    have e3 : |filledOmegaMode d 2 p.1.val * values (W.val 0) p +
        2 * (filledOmegaMode d 1 p.1.val * values (W.val 1) p) +
        filledOmegaMode d 0 p.1.val * values (W.val 3) p| ≤ M := h p hp 3 (by decide)
    have e4 : |0 * values (W.val 0) p + filledOmegaMode d 1 p.1.val * values (W.val 2) p +
        0 * values (W.val 1) p + filledOmegaMode d 0 p.1.val * values (W.val 4) p| ≤ M :=
      h p hp 4 (by decide)
    rw [zero_mul, zero_add] at e2
    rw [zero_mul, zero_add, zero_mul, add_zero] at e4
    exact omega_division_arithmetic (one_le_omegaInverseBound (by norm_num))
      (one_le_omega_mul hd0 hd p.1.property (hp.2.trans hl')) (Real.exp_pos _).le
      (abs_filledOmegaMode_le hd0 hd p.1.property 1) (abs_filledOmegaMode_le hd0 hd p.1.property 2)
      e0 e1 e2 e3 e4
  exact ⟨norm_strip_le_of_derivatives hα1 W 0 hH (fun p hp => (hW p hp).1) (fun p hp => (hW p hp).2.1)
      (fun p hp => (hW p hp).2.2.1) rfl,
    norm_strip_le_of_derivatives hα1 W 1 hH (fun p hp => (hW p hp).2.1) (fun p hp => (hW p hp).2.2.2.1)
      (fun p hp => (hW p hp).2.2.2.2) rfl⟩

end

theorem value_bound_arithmetic {P R ℓ T : ℝ} (hP : 0 ≤ P) (hR1 : R ≤ 1) (hℓ : 0 ≤ ℓ) (h : 4 * P * ℓ ≤ T) :
    P * R * ℓ ≤ T := by
  have h1 : 0 ≤ P * ℓ := mul_nonneg hP hℓ
  nlinarith

theorem scale_source_monotone {d s M T : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (α : ℝ≥0) (hM : 0 ≤ M)
    (hs : filledDoublingA d ≤ s) (hs' : s ≤ filledDoublingA d + 13)
    (h : 41472 * (filledDoublingScale d (filledDoublingA d + 13) ^ 2 * M) ≤ T) :
    41472 * (filledDoublingScale d s ^ 2 * (M / ((1 : ℝ) ^ 2 * (1 : ℝ) ^ (α : ℝ)))) ≤ T := by
  rw [one_pow, Real.one_rpow, one_mul, div_one]
  have h1 := (filledDoublingScale_sq_bounds hd0 hd hs hs' hs hs').1
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hM) (by norm_num)).trans h

/-- Bounds of the first three coordinates by `T` and of the second derivatives by `e^{2x}(ΛT + T)`. -/
theorem abs_le_of_reflectedDisk {b a : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (J : FilledC2HolderJet b α) (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (ha : 0 ≤ a) (x : Ici a)
    (t : Ici b) (θ : ℝ) {Λ T : ℝ} (hΛ : 0 ≤ Λ)
    (hS : filledUnitC2Size ((reflectedDiskJet hα J hB (t.val + Real.exp (-x.val)) θ a).jet ha hα1) x
      Real.pi ≤ Λ * T)
    (h0 : |values (J.val 0) (t, (θ : AddCircle (2 * Real.pi)))| ≤ T)
    (h1 : |values (J.val 1) (t, (θ : AddCircle (2 * Real.pi)))| ≤ T)
    (h2 : |values (J.val 2) (t, (θ : AddCircle (2 * Real.pi)))| ≤ T) (i : Fin 6) :
    |values (J.val i) (t, (θ : AddCircle (2 * Real.pi)))| ≤ Real.exp (2 * x.val) * ((Λ + 1) * T) := by
  have hT : 0 ≤ T := (abs_nonneg _).trans h0
  have hx : a ≤ x.val := x.property
  have hfirst : T ≤ Real.exp (2 * x.val) * ((Λ + 1) * T) :=
    (le_mul_of_one_le_left hT (by linarith)).trans
      (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by linarith)))
  by_cases hi : 3 ≤ i.val
  · exact (abs_second_le_reflectedDisk hα hα1 J hB ha x t θ hS h1 h2 i hi).trans_eq (by ring)
  · have hcase : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcase with rfl | rfl | rfl
    · exact h0.trans hfirst
    · exact h1.trans hfirst
    · exact h2.trans hfirst

/-- The correction and its derivatives on the strip `[a + 8, a + 11]`, just beyond the support of the source.
`T` bounds the gradient constant at heights in `[a + 9, a + 13]` and the source there; `k` is the number of
excluded strips. -/
theorem halfCorrection_strip_bounds {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1),
      t.val ≤ filledDoublingT d + L → ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ}, 0 < T → T ≤ K →
      (∀ b ∈ Icc (filledDoublingA d + 9) (filledDoublingA d + 13),
        4 * holeGlobalNativeStripLogRateConstant α δ L d t.val b ‖f‖ * (1 + |Real.log R|) ^ 2 ≤ T) →
      41472 * (filledDoublingScale d (filledDoublingA d + 13) ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖)) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 →
      ∀ p ∈ filledRadialStrip (filledDoublingA d) (filledDoublingA d + 8) (filledDoublingA d + 8 + 3),
      ∀ i : Fin 6, |values ((halfCorrectionJet hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f).val i) p| ≤
        Real.exp (10 * k) * (Λ * T) := by
  obtain ⟨Λ, hΛ, hfar⟩ := halfCorrection_far_schauder hα hα1
  refine ⟨Λ + 1, by linarith, ?_⟩
  intro d δ R L hd0 hd t θ0 hcentre hR hR1 hδ hδ1 ht f T K hT hTK hP hS hK k hk p hp i
  obtain ⟨u, ψ⟩ := p
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective ψ
  have hu1 : filledDoublingA d + 8 ≤ u.val := hp.1
  have hu2 : u.val ≤ filledDoublingA d + 8 + 3 := hp.2
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  let x : Ici (0 : ℝ) := ⟨5 * k, by simp only [mem_Ici]; positivity⟩
  have hr0 : 0 < Real.exp (-x.val) := Real.exp_pos _
  have hr1 : Real.exp (-x.val) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ x.val from x.property])
  let s : Ici (filledDoublingA d) := ⟨u.val + Real.exp (-x.val), by simp only [mem_Ici]; linarith⟩
  have hs1 : s.val + 1 ∈ Icc (filledDoublingA d + 9) (filledDoublingA d + 13) := by
    change filledDoublingA d + 9 ≤ u.val + Real.exp (-x.val) + 1 ∧
      u.val + Real.exp (-x.val) + 1 ≤ filledDoublingA d + 13
    constructor <;> linarith
  have hdist : 2 * 1 + Real.exp (-0) ≤ dist ((s, (θ : AddCircle (2 * Real.pi))) :
      FilledCylinder (filledDoublingA d)) (t, (θ0 : AddCircle (2 * Real.pi))) := by
    rw [neg_zero, Real.exp_zero, Prod.dist_eq]
    refine le_trans ?_ (le_max_left _ _)
    change _ ≤ dist (u.val + Real.exp (-x.val)) t.val
    rw [Real.dist_eq, hcentre]
    exact le_trans (by linarith) (le_abs_self _)
  have hM0 : 0 ≤ (holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖ :=
    mul_nonneg (mul_nonneg (add_nonneg (holeResidualSharpCompactConstant_nonneg hα)
      (holeGlobalMetricResidualConstant_nonneg hα)) hR.le) (norm_nonneg f)
  have hsize := hfar hd0 hd t θ0 hcentre hR hR1 hδ hδ1 ht one_pos le_rfl le_rfl s θ hdist f hT hTK
    (hP _ hs1) (scale_source_monotone hd0.le hd α hM0 (by linarith [hs1.1]) hs1.2 hS) hK k hk x (by change (0 : ℝ) + 5 * k ≤ 5 * k; linarith) Real.pi
  obtain ⟨b0, b1, b2⟩ := halfCorrectionJet_first_bounds hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 ht f
    (s.val + 1) (u, (θ : AddCircle (2 * Real.pi))) (by change u.val ≤ u.val + Real.exp (-x.val) + 1; linarith)
  have hP0 := holeGlobalNativeStripLogRateConstant_nonneg α δ L d t.val (s.val + 1) ‖f‖
  have hexp : Real.exp (2 * x.val) = Real.exp (10 * k) := by
    congr 1; change 2 * (5 * (k : ℝ)) = 10 * k; ring
  rw [← hexp]
  exact abs_le_of_reflectedDisk hα hα1.le _
    (halfCorrectionJet_neumann hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f) le_rfl x u θ (by linarith) hsize
    (b0.trans (value_bound_arithmetic hP0 hR1 (sq_nonneg _) (hP _ hs1)))
    (b1.trans (hP _ hs1)) (b2.trans (hP _ hs1)) i

/-- **The correction of the canonical half-centre lift on the end.** The limit `C` and the weighted `C^{0,α}`
norms of all six coordinates of `U` on `t > a + 10` are at most `A (1 + 1/|d|) e^{10k} T`, `A = A(α, δ)`. Here
`T` bounds the gradient constant of the correction at heights in `[a + 9, a + 13]` and the source there,
and `k` is the number of excluded strips, `α^k log (K/T) ≤ 1`, `K` the crude norm. -/
theorem halfCorrection_end_estimate {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ A : ℝ → ℝ, ∀ {d δ R L : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
      (hcentre : t.val = filledDoublingA d) (hR : 0 < R) (hR1 : R ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1),
      t.val ≤ filledDoublingT d + L → ∀ (f : CircleMeanZeroC2Jet α) {T K : ℝ}, 0 < T → T ≤ K →
      (∀ b ∈ Icc (filledDoublingA d + 9) (filledDoublingA d + 13),
        4 * holeGlobalNativeStripLogRateConstant α δ L d t.val b ‖f‖ * (1 + |Real.log R|) ^ 2 ≤ T) →
      41472 * (filledDoublingScale d (filledDoublingA d + 13) ^ 2 *
        ((holeResidualSharpCompactConstant α + holeGlobalMetricResidualConstant α) * R * ‖f‖)) ≤ T →
      129600 * (128 * filledOmegaC2JetBound * (filledCorrectionPolynomialConstant α δ L * (1 / |d|) ^ 41 *
        ((holeResidualSharpCompactConstant α / R) * ‖f‖) / R ^ (α : ℝ))) ≤ K →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 →
      let z := halfBoundaryCorrectionCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
      |z.1| ≤ A δ * (1 + |d|⁻¹) * (Real.exp (10 * k) * T) ∧
      ∀ i, ‖sourceRestriction {p : FilledCylinder (filledDoublingA d) | filledDoublingA d + 8 + 2 < p.1.val}
        (z.2.val i)‖ ≤ A δ * (1 + |d|⁻¹) * (Real.exp (10 * k) * T) := by
  obtain ⟨Λ, hΛ, h⟩ := halfCorrection_strip_bounds hα hα1
  refine ⟨fun δ => endCutoffConstant α δ * (Real.exp (δ * 10) *
    (2 * (omegaDivisionConstant 11 ^ 3 * Λ))), ?_⟩
  intro d δ R L hd0 hd t θ0 hcentre hR hR1 hδ hδ1 ht f T K hT hTK hP hS hK k hk z
  have hstrip := h hd0 hd t θ0 hcentre hR hR1 hδ hδ1 ht f hT hTK hP hS hK k hk
  have hM : 0 ≤ Real.exp (10 * k) * (Λ * T) := by positivity
  obtain ⟨n0, n1⟩ := norm_end_strip_le hd0.le hd hα1.le hδ.le hδ1.le z.1 z.2 hM (by linarith)
    (fun p hp i _ => hstrip p hp i)
  have hq := halfBoundaryResidualCLM_spec hd0.le hd t θ0 hcentre hR hR1 hα hα1 f
  have hc := halfBoundaryCorrectionCLM_spec hd0 hd t θ0 hcentre hR hR1 hα hα1 hδ hδ1 f
  have hzero (p : FilledCylinder (filledDoublingA d)) (hp : filledDoublingA d + 8 < p.1.val) :
      filledWeightedEndJacobi δ z.1 z.2 p = 0 := by
    rw [hc.1 p, filledPhysicalPeriodizedForcing_zero_far hd0.le hd t θ0 _
      (halfBoundaryCompactResidualCLM hd0 hd t θ0 hcentre hR hR1 hα hα1 f).property p
      (by rw [hcentre]; exact hp.le), mul_zero]
  obtain ⟨r0, r1⟩ := filledEnd_cutoff_estimate hα hα1 (filledDoublingC_lower hd) (filledDoublingC_upper hd0.le)
    hd hd0.ne' (filledDoublingA_nonneg hd) hδ hδ1 (zeroField_filledDoublingA hd0.le hd)
    (filledDoubling_critical_relation hd) z.1 z.2 (by linarith) hzero n0 n1
  have hK0 : 0 ≤ endCutoffConstant α δ := endCutoffConstant_nonneg α hδ hδ1
  have hQ := one_le_omegaDivisionConstant (h := 11) (by norm_num)
  have hfin : endCutoffConstant α δ * (1 + |d|⁻¹) * (Real.exp (δ * (filledDoublingA d + 8)) *
      (2 * (omegaDivisionConstant 11 ^ 3 * (Real.exp (10 * k) * (Λ * T))))) ≤
      endCutoffConstant α δ * (Real.exp (δ * 10) * (2 * (omegaDivisionConstant 11 ^ 3 * Λ))) * (1 + |d|⁻¹) *
        (Real.exp (10 * k) * T) := by
    have he : Real.exp (δ * (filledDoublingA d + 8)) ≤ Real.exp (δ * 10) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [filledDoublingA_le_two hd0.le hd]) hδ.le)
    calc _ ≤ endCutoffConstant α δ * (1 + |d|⁻¹) * (Real.exp (δ * 10) *
          (2 * (omegaDivisionConstant 11 ^ 3 * (Real.exp (10 * k) * (Λ * T))))) := by gcongr
      _ = _ := by ring
  exact ⟨r0.trans hfin, fun i => (r1 i).trans hfin⟩


end Steklov.Realization.Analytic

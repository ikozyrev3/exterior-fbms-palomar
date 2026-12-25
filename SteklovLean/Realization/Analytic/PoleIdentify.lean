module

public import Mathlib.Analysis.Normed.Group.Tannery
public import SteklovLean.Realization.Analytic.ArticleDoublingFullPoleFieldAdapter
public import SteklovLean.Realization.Analytic.FilledGreenCylinderWeakSource
public import SteklovLean.Realization.Analytic.MixedSheetUniqueness
public import SteklovLean.Realization.Analytic.PoleDuality

@[expose] public section

/-! The monopole of a full centre is the pole field, and its regular constant is the entry of the matrix of the pole fields. -/

noncomputable section
open Filter Set Topology MeasureTheory
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Interface

local instance localInstance_99fa1689_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem tendsto_radius_mul_log_pow (n : ℕ) :
    Tendsto (fun S : ℝ => S * (1 + |Real.log S|) ^ n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun S : ℝ => 1 - Real.log S) (𝓝[>] (0 : ℝ)) atTop := by
    refine (tendsto_atTop_add_const_left _ (1 : ℝ) (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)).congr fun S => ?_
    exact (sub_eq_add_neg _ _).symm
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp h1).const_mul (Real.exp 1)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with S hS
  have e1 : |Real.log S| = -Real.log S := abs_of_nonpos (Real.log_nonpos hS.1.le hS.2.le)
  have e2 : Real.exp 1 * Real.exp (-(1 - Real.log S)) = S := by
    rw [← Real.exp_add, show 1 + -(1 - Real.log S) = Real.log S by ring, Real.exp_log hS.1]
  simp only [Function.comp_apply]
  rw [e1, ← sub_eq_add_neg, mul_left_comm, e2, mul_comm]

/-- The conormal trace on a cut in terms of the flat radial derivative. -/
theorem conormal_eq_sideRadial {d k a t c σ S φ : ℝ} (hk : 0 < k) (hS : 0 < S) (hσ : σ = 1 ∨ σ = -1) {u : ℝ × ℝ → ℝ}
    (ha : a ≤ (sidePoint t c σ (arcPoint S φ)).1) (hu : ContDiffAt ℝ 2 u (sidePoint t c σ (arcPoint S φ))) :
    filledPhysicalCutScaledConormalTrace d k (t, c) (sideAngle σ φ : AddCircle (2 * Real.pi)) (S * k) u =
      -(k / filledDoublingScale d (sidePoint t c σ (arcPoint S φ)).1 * (S * sideRadial a t c σ u (arcPoint S φ))) := by
  have hc (r : ℝ) := curve_sideAngle k t c r hσ φ
  have e0 : S * k / k = S := by field_simp
  have e1 : filledPhysicalRadialCurve k (t, c) (sideAngle σ φ : AddCircle (2 * Real.pi)) (S * k) = sidePoint t c σ (arcPoint S φ) := by
    rw [hc, e0]
    rfl
  have hL := (hu.differentiableAt (by norm_num)).hasFDerivAt
  have hin : HasDerivAt (fun r : ℝ => sidePoint t c σ (r / k * Real.cos φ, r / k * Real.sin φ))
      (σ * (1 / k * Real.cos φ), 1 / k * Real.sin φ) (S * k) := by
    have h1 := ((hasDerivAt_id (S * k)).div_const k)
    exact ((((h1.mul_const (Real.cos φ)).const_mul σ).const_add t).prodMk ((h1.mul_const (Real.sin φ)).const_add c))
  have hL' : HasFDerivAt u (fderiv ℝ u (sidePoint t c σ (arcPoint S φ)))
      (sidePoint t c σ (S * k / k * Real.cos φ, S * k / k * Real.sin φ)) := by
    rw [e0]
    exact hL
  have h2 := HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => sidePoint t c σ (r / k * Real.cos φ, r / k * Real.sin φ)) (S * k) hL' hin
  have h3 : derivWithin (fun r => u (filledPhysicalRadialCurve k (t, c) (sideAngle σ φ : AddCircle (2 * Real.pi)) r)) (Ici (S * k))
      (S * k) = fderiv ℝ u (sidePoint t c σ (arcPoint S φ)) (σ * (1 / k * Real.cos φ), 1 / k * Real.sin φ) := by
    simp only [hc]
    exact h2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)
  have r1 : radialD a u (sidePoint t c σ (arcPoint S φ)) = fderiv ℝ u (sidePoint t c σ (arcPoint S φ)) (1, 0) :=
    (line_t_of_contDiffAt hu).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a _ ha)
  have r2 : angularD u (sidePoint t c σ (arcPoint S φ)) = fderiv ℝ u (sidePoint t c σ (arcPoint S φ)) (0, 1) :=
    (line_θ_of_contDiffAt hu).deriv
  have e2 : ((σ * (1 / k * Real.cos φ), 1 / k * Real.sin φ) : ℝ × ℝ) =
      (σ * (1 / k * Real.cos φ)) • ((1 : ℝ), (0 : ℝ)) + (1 / k * Real.sin φ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  unfold filledPhysicalCutScaledConormalTrace sideRadial
  rw [e1, h3, arcPoint_radius hS.le, r1, r2, e2, map_add, map_smul, map_smul]
  change _ = -(k / _ * (S * ((σ * (S * Real.cos φ) * _ + S * Real.sin φ * _) / S)))
  simp only [smul_eq_mul]
  field_simp

theorem radial_close {l k x w e : ℝ} (hk : 0 < k) (hlp : 0 < l) (he : 0 ≤ e) (he1 : e ≤ 1 / 2) (hl : |l - k| ≤ e * k)
    (hW : |w| ≤ e) (h : k / l * x = 1 - w) : |x - 1| ≤ 3 * e := by
  have e3 : x - 1 = (l - k) / k - l / k * w := by
    field_simp at h ⊢
    linarith
  have c1 : |(l - k) / k| ≤ e := by
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
    exact hl
  have c2 : |l / k| ≤ 2 := by
    have e4 : l / k = (l - k) / k + 1 := by field_simp; ring
    rw [e4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith
  rw [e3]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul c2 hW (abs_nonneg _) (by norm_num)
  linarith

theorem circleC2Jet_value_abs_le {α : ℝ≥0} (V : CircleC2Jet α) (θ : AddCircle (2 * Real.pi)) : |V.val.1 θ| ≤ ‖V‖ :=
  (ContinuousMap.norm_coe_le_norm V.val.1 θ).trans (norm_fst_le V.val)

theorem circleC1Jet_value_abs_le {α : ℝ≥0} (W : CircleC1Jet α) (θ : AddCircle (2 * Real.pi)) : |values W.val.1 θ| ≤ ‖W‖ :=
  (abs_values_le_norm W.val.1 θ).trans (norm_fst_le W.val)

section
variable {α : ℝ≥0} {d : ℝ} {hd0 : FilledPole d} {hd : d ≤ 1 / 2} {t : Ici (filledDoublingA d)} {c r0 D B K : ℝ} {p : ℝ × ℝ → ℝ}

/-- The traces at the own cut in flat coordinates, for all small radii. -/
theorem IsFullMonopole.own_points (h : IsFullMonopole α hd0 hd t c r0 D B p K) (hr0 : 0 < r0) (hD : 0 < D)
    (hgap : filledDoublingA d < t.val) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ S in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      |p (sidePoint t.val c σ (arcPoint S φ)) - (Real.log (S * filledDoublingScale d t.val) + K)| ≤ ε ∧
      |S * sideRadial (filledDoublingA d) t.val c σ p (arcPoint S φ) - 1| ≤ ε := by
  let k := filledDoublingScale d t.val
  have hk : 0 < k := filledDoublingScale_pos hd0.le hd t.property
  have hkc : Continuous (filledDoublingScale d) := by
    unfold filledDoublingScale
    fun_prop
  have hkS : Tendsto (fun S : ℝ => S * k) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun S : ℝ => S * k) (𝓝 0) (𝓝 (0 * k)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with S hS using mul_pos hS hk
  let e := min (1 / 2) (ε / 4)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 / 2 := min_le_left _ _
  have he2 : e ≤ ε / 4 := min_le_right _ _
  have herr : ∀ᶠ S in 𝓝[>] (0 : ℝ), B * (S * k * (1 + |Real.log (S * k)|) ^ 21) < e := by
    have h1 := ((tendsto_radius_mul_log_pow 21).comp hkS).const_mul B
    rw [mul_zero] at h1
    exact h1.eventually (gt_mem_nhds he)
  have hlog : ∀ᶠ S in 𝓝[>] (0 : ℝ), 1 / |d| ≤ D * (1 + |Real.log (S * k)|) := by
    have h1 : Tendsto (fun S : ℝ => D * (1 + |Real.log (S * k)|)) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_atTop_add_const_left _ _ (tendsto_abs_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hkS))).const_mul_atTop hD
    exact h1.eventually_ge_atTop _
  obtain ⟨η, hη, hηb⟩ := Metric.continuousAt_iff.mp (hkc.continuousAt (x := t.val)) (e * k) (by positivity)
  have hS1 (x : ℝ) (hx : 0 < x) : ∀ᶠ S in 𝓝[>] (0 : ℝ), S < x := by
    filter_upwards [Ioo_mem_nhdsGT hx] with S h using h.2
  filter_upwards [herr, hlog, self_mem_nhdsWithin, hS1 η hη, hS1 r0 hr0, hS1 (t.val - filledDoublingA d) (sub_pos.mpr hgap),
    hS1 (1 / k) (by positivity), hS1 1 one_pos] with S b1 b2 b3 b4 b5 b6 b7 b8 σ hσ φ hφ
  have hS : 0 < S := b3
  have hSk : S * k / k = S := by field_simp
  have hSk1 : S * k ≤ 1 := by
    have := (lt_div_iff₀ hk).mp b7
    exact this.le
  obtain ⟨V, W, hVW, htr⟩ := h.own (S * k) (by positivity) hSk1 (by exact lt_of_eq_of_lt hSk b5) b2
  obtain ⟨h1, h2⟩ := htr (sideAngle σ φ : AddCircle (2 * Real.pi))
  have hVW' : ‖V‖ + ‖W‖ < e := hVW.trans_lt b1
  have hV : |V.val.1 (sideAngle σ φ : AddCircle (2 * Real.pi))| ≤ e :=
    (circleC2Jet_value_abs_le V _).trans (by linarith [norm_nonneg W])
  have hW : |values W.val.1 (sideAngle σ φ : AddCircle (2 * Real.pi))| ≤ e :=
    (circleC1Jet_value_abs_le W _).trans (by linarith [norm_nonneg V])
  have eσ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hpt : |σ * (S * Real.cos φ)| ≤ S := by
    rw [abs_mul, eσ, one_mul, abs_mul, abs_of_pos hS]
    exact mul_le_of_le_one_right hS.le (Real.abs_cos_le_one φ)
  have hpa : filledDoublingA d < (sidePoint t.val c σ (arcPoint S φ)).1 := by
    change filledDoublingA d < t.val + σ * (S * Real.cos φ)
    linarith [(abs_le.mp hpt).1]
  have hdist : holeDist t.val c (sidePoint t.val c σ (arcPoint S φ)) = S := by
    have hs : IsHoleSides (filledDoublingA d) t.val (min S (t.val - filledDoublingA d)) ({1, -1} : Finset ℝ) := Or.inr ⟨rfl, by linarith [min_le_right S (t.val - filledDoublingA d)]⟩
    have hz : arcPoint S φ ∈ halfAnnulus S (min S (t.val - filledDoublingA d)) := by
      refine ⟨mul_nonneg hS.le (Real.cos_nonneg_of_mem_Icc hφ), (arcPoint_radius hS.le φ).ge, ?_⟩
      rw [arcPoint_radius hS.le, min_eq_left b6.le]
    have h3 := (hs.point (c := c) ((min_le_left _ _).trans_lt (by linarith [Real.pi_gt_three])) (σ := σ) (by simpa using hσ) hz).2
    rwa [arcPoint_radius hS.le] at h3
  have hC := (h.field.regular _ hpa.le fun _ => by rw [hdist]; exact hS).interior hpa
  refine ⟨?_, ?_⟩
  · have h1 := (congrArg p (curve_sideAngle k t.val c (S * k) hσ φ)).symm.trans h1
    rw [hSk] at h1
    change p (sidePoint t.val c σ (arcPoint S φ)) = _ at h1
    rw [h1, add_sub_cancel_left]
    exact hV.trans (he2.trans (by linarith))
  · have h2 := (conormal_eq_sideRadial (d := d) hk hS hσ hpa.le hC).symm.trans h2
    have hl : |filledDoublingScale d (sidePoint t.val c σ (arcPoint S φ)).1 - k| ≤ e * k := by
      refine (hηb ?_).le
      rw [Real.dist_eq]
      change |t.val + σ * (S * Real.cos φ) - t.val| < η
      rw [add_sub_cancel_left]
      exact hpt.trans_lt b4
    have hlp : 0 < filledDoublingScale d (sidePoint t.val c σ (arcPoint S φ)).1 := filledDoublingScale_pos hd0.le hd hpa.le
    exact (radial_close hk hlp he.le he1 hl hW (by linarith [h2])).trans (by linarith)

/-- The monopole of a full centre is a pole family (constant in `S`). -/
theorem IsFullMonopole.isPoleFamily (h : IsFullMonopole α hd0 hd t c r0 D B p K) (hr0 : 0 < r0) (hD : 0 < D)
    (hgap : filledDoublingA d < t.val) : IsPoleFamily hd0.le hd t.val c {1, -1} (fun _ => p) p := by
  have hpos : ∀ᶠ S in 𝓝[>] (0 : ℝ), 0 < S := self_mem_nhdsWithin
  obtain ⟨T, M, hM⟩ := h.field.bounded
  refine ⟨hpos.mono fun S hS q hq h' => h.field.regular q hq fun _ => hS.trans_le h',
    hpos.mono fun S hS q hq h' => h.field.jacobi_zero hq fun _ => hS.trans_le h',
    hpos.mono fun S hS θ h' => h.field.neumann θ fun _ => hS.trans_le h', Eventually.of_forall fun _ => h.field.periodic,
    ⟨T, Eventually.of_forall fun _ => ⟨M, hM⟩⟩, fun σ hσ ε hε => ?_, fun r T ε _ hε => Eventually.of_forall fun _ q _ _ _ => ?_,
    h.field.periodic, fun q hq h' => (h.field.regular q hq fun _ => h').value⟩
  · have hσ' : σ = 1 ∨ σ = -1 := by simpa using hσ
    have hk : 0 < filledDoublingScale d t.val := filledDoublingScale_pos hd0.le hd t.property
    have hsmall : Tendsto (fun S : ℝ => S * (1 + |Real.log S|) ^ 1 + S * (|Real.log (filledDoublingScale d t.val)| + |K| + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun S : ℝ => S * (|Real.log (filledDoublingScale d t.val)| + |K| + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (0 * _)) :=
        ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at h1
      simpa using (tendsto_radius_mul_log_pow 1).add h1
    filter_upwards [h.own_points hr0 hD hgap (lt_min one_pos hε), hsmall.eventually (gt_mem_nhds hε), hpos] with S h1 h2 hS φ hφ
    obtain ⟨g1, g2⟩ := h1 σ hσ' φ hφ
    refine ⟨?_, g2.trans (min_le_right _ _)⟩
    have g3 := g1.trans (min_le_left _ _)
    rw [Real.log_mul hS.ne' hk.ne'] at g3
    have g4 : |p (sidePoint t.val c σ (arcPoint S φ))| ≤ 1 + (|Real.log S| + |Real.log (filledDoublingScale d t.val)| + |K|) := by
      have t1 := abs_sub_abs_le_abs_sub (p (sidePoint t.val c σ (arcPoint S φ)))
        (Real.log S + Real.log (filledDoublingScale d t.val) + K)
      have t2 := abs_add_three (Real.log S) (Real.log (filledDoublingScale d t.val)) K
      linarith
    rw [abs_mul, abs_of_pos hS]
    refine (mul_le_mul_of_nonneg_left g4 hS.le).trans (le_trans ?_ h2.le)
    nlinarith
  · rw [sub_self, abs_zero]
    exact hε.le

/-- The representative of the Green kernel with pole `(s, φ)` that is continuous off the pole. -/
def greenRepresentative (d s c : ℝ) (y : ℝ × ℝ) : ℝ :=
  (filledGreenLogSingularOnCircle y.1 s ((y.2 - c : ℝ) : AddCircle (2 * Real.pi)) +
    filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d) y.1 s ((y.2 - c : ℝ) : AddCircle (2 * Real.pi))) /
      (2 * Real.pi)

theorem greenRepresentative_periodic (d s c t θ : ℝ) : greenRepresentative d s c (t, θ + 2 * Real.pi) = greenRepresentative d s c (t, θ) := by
  have e : ((θ + 2 * Real.pi - c : ℝ) : AddCircle (2 * Real.pi)) = ((θ - c : ℝ) : AddCircle (2 * Real.pi)) := by
    rw [show θ + 2 * Real.pi - c = θ - c + 2 * Real.pi by ring]
    exact AddCircle.coe_add_period (2 * Real.pi) _
  simp only [greenRepresentative, e]

/-- Off the height of the pole it is the Green kernel. -/
theorem greenRepresentative_eq {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {s : ℝ} (c : ℝ) (hs : filledDoublingA d ≤ s) {y : ℝ × ℝ}
    (hy : filledDoublingA d ≤ y.1) (hne : y.1 ≠ s) :
    filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) s y.1 (c : AddCircle (2 * Real.pi)) y.2 =
      greenRepresentative d s c y := by
  have h := articleFullBoundedPoleField_eq_log_singular_add_regularPart (filledDoublingC_lower hd) ((filledDoublingC_upper hd0).trans (by norm_num)) hd
    hy hs hne (y.2 : AddCircle (2 * Real.pi)) (c : AddCircle (2 * Real.pi))
  rw [articleFullBoundedPoleField_eq_two_pi_filledFullGreenKernel] at h
  rw [filledFullGreenKernel_symm, greenRepresentative, AddCircle.coe_sub, ← h]
  field_simp

/-- It is continuous off the pole, for a pole above the boundary. -/
theorem greenRepresentative_continuous {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) {s : ℝ} (c : ℝ) (hs : filledDoublingA d < s)
    {y : ℝ × ℝ} (hy : filledDoublingA d ≤ y.1) (hyc : 0 < holeDist s c y) :
    ContinuousWithinAt (greenRepresentative d s c) {q | filledDoublingA d ≤ q.1} y := by
  have hreg : ContinuousWithinAt (fun q : ℝ × ℝ => filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d) q.1 s
      ((q.2 - c : ℝ) : AddCircle (2 * Real.pi))) {q | filledDoublingA d ≤ q.1} y := by
    have h1 := continuous_filledGreenLogRegularPartOnCircle_joint (a := filledDoublingA d) (filledDoublingC_lower hd) ((filledDoublingC_upper hd0).trans (by norm_num)) hd
    have h2 : Continuous fun q : ℝ × ℝ => (((halfLineRetraction (filledDoublingA d) q.1, (⟨s, hs⟩ : Ioi (filledDoublingA d))),
        ((q.2 - c : ℝ) : AddCircle (2 * Real.pi))) : (Ici (filledDoublingA d) × Ioi (filledDoublingA d)) × AddCircle (2 * Real.pi)) :=
      ((continuous_fst.comp (continuous_sheetJetPoint (filledDoublingA d))).prodMk continuous_const).prodMk
        ((AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_snd.sub continuous_const))
    have e (q : ℝ × ℝ) (hq : filledDoublingA d ≤ q.1) : (halfLineRetraction (filledDoublingA d) q.1).val = q.1 := halfLineRetraction_eq hq
    refine (h1.comp h2).continuousWithinAt.congr (fun q hq => ?_) ?_
    · simp only [Function.comp_apply, e q hq]
    · simp only [Function.comp_apply, e y hy]
  have hsing : ContinuousAt (fun q : ℝ × ℝ => Real.log ‖(1 : ℂ) - Complex.exp ((-|q.1 - s| : ℝ) + (q.2 - c : ℝ) * Complex.I)‖) y := by
    refine ContinuousAt.log (by fun_prop) (norm_ne_zero_iff.mpr fun h0 => ?_)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h0).symm
    have h1 := congrArg Complex.re hn
    have h2 := congrArg Complex.im hn
    simp at h1 h2
    have h3 : y.1 = s := sub_eq_zero.mp h1
    refine hyc.ne' ?_
    have e : y = (s, c + n * (2 * Real.pi)) := Prod.ext h3 (by dsimp only; linarith)
    rw [e, holeDist_shift]
    simp [holeDist, wrap]
  refine ((hsing.continuousWithinAt.congr (fun q _ => ?_) ?_).add hreg).div_const _
  all_goals
    rw [filledGreenLogSingularOnCircle_coe, filledGreenLogSingularReal]
    congr 4
    apply Complex.ext <;> simp

/-- **The monopole of a full centre is the pole field**, conjugated by `Ω` and normalized at the centre. -/
theorem IsFullMonopole.eq_greenRepresentative (h : IsFullMonopole α hd0 hd t c r0 D B p K) (hr0 : 0 < r0) (hD : 0 < D)
    (hgap : filledDoublingA d < t.val) (y : ℝ × ℝ) (hy : filledDoublingA d ≤ y.1) (hyc : 0 < holeDist t.val c y) :
    p y = (filledDoublingArticleOmega d (t.val, c))⁻¹ * (filledDoublingArticleOmega d y *
      (2 * Real.pi * greenRepresentative d t.val c y)) := by
  have h1 := IsPoleFamily.eq_green (hd0 := hd0) (h.isPoleFamily hr0 hD hgap) (S00 := t.val - filledDoublingA d) t.property (Or.inr ⟨rfl, by linarith⟩)
    (sub_pos.mpr hgap) (fun q hq hq' => greenRepresentative_continuous hd0.le hd c hgap hq hq')
    (greenRepresentative_periodic d t.val c) (fun q hq hne => greenRepresentative_eq hd0.le hd c t.property hq hne) y hy hyc
  have e : (({1, -1} : Finset ℝ).card : ℝ) = 2 := by
    rw [Finset.card_pair (by norm_num)]
    norm_num
  rw [h1, e]
  ring

/-- **The regular constant of the monopole** is the physical regular coefficient of the pole field. -/
theorem IsFullMonopole.constant_eq (h : IsFullMonopole α hd0 hd t c r0 D B p K) (hr0 : 0 < r0) (hD : 0 < D)
    (hgap : filledDoublingA d + 11 ≤ t.val) :
    K = articleFullPhysicalRegularCoefficient (filledDoublingC d) d (filledDoublingA d) t.val t.val 0 True := by
  have hk := filledDoublingScale_pos hd0.le hd t.property
  have hgap' : filledDoublingA d < t.val := by linarith
  have hpos : ∀ᶠ S in 𝓝[>] (0 : ℝ), 0 < S := self_mem_nhdsWithin
  -- the limit from the traces
  have h1 : Tendsto (fun S : ℝ => p (t.val + S, c) - Real.log (S * filledDoublingScale d t.val)) (𝓝[>] (0 : ℝ)) (𝓝 K) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h.own_points hr0 hD hgap' (half_pos hε)] with S hS
    have h2 := (hS 1 (Or.inl rfl) 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).1
    have e : sidePoint t.val c 1 (arcPoint S 0) = (t.val + S, c) := by simp [sidePoint, arcPoint]
    rw [e] at h2
    rw [Real.dist_eq, show p (t.val + S, c) - Real.log (S * filledDoublingScale d t.val) - K =
      p (t.val + S, c) - (Real.log (S * filledDoublingScale d t.val) + K) by ring]
    linarith
  -- the limit from the formula
  have h2 : Tendsto (fun S : ℝ => filledGreenLogSingularOnCircle (t.val + (S : ℂ).re / 1) t.val
      (((S : ℂ).im / 1 : ℝ) : AddCircle (2 * Real.pi)) - Real.log ‖(S : ℂ)‖ + Real.log 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine (tendsto_filledGreenLogSingularOnCircle_physical_radius_remainder (k := 1) (s := t.val) one_pos).comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun S hS => by simpa using hS.ne'⟩
    have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  have h3 : Tendsto (fun S : ℝ => filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d) (t.val + S) t.val 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d) t.val t.val 0)) := by
    have g1 := continuous_filledGreenLogRegularPartOnCircle_joint (a := filledDoublingA d) (filledDoublingC_lower hd) ((filledDoublingC_upper hd0.le).trans (by norm_num)) hd
    have g2 : Continuous fun S : ℝ => (((halfLineRetraction (filledDoublingA d) (t.val + S), (⟨t.val, hgap'⟩ : Ioi (filledDoublingA d))),
        (0 : AddCircle (2 * Real.pi))) : (Ici (filledDoublingA d) × Ioi (filledDoublingA d)) × AddCircle (2 * Real.pi)) :=
      ((continuous_fst.comp ((continuous_sheetJetPoint (filledDoublingA d)).comp
        ((continuous_const.add continuous_id).prodMk (continuous_const (y := (0 : ℝ)))))).prodMk continuous_const).prodMk continuous_const
    have g3 := ((g1.comp g2).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have e0 : (halfLineRetraction (filledDoublingA d) (t.val + 0)).val = t.val := by
      rw [add_zero]
      exact halfLineRetraction_eq t.property
    simp only [Function.comp_apply, e0] at g3
    refine g3.congr' (hpos.mono fun S hS => ?_)
    have e1 : (halfLineRetraction (filledDoublingA d) (t.val + S)).val = t.val + S := halfLineRetraction_eq (by linarith)
    simp only [Function.comp_apply, e1]
  have h4 := (h2.add h3).sub_const (Real.log (filledDoublingScale d t.val))
  rw [zero_add] at h4
  have h5 : K = filledGreenLogRegularPartOnCircle (filledDoublingC d) d (filledDoublingA d) t.val t.val 0 -
      Real.log (filledDoublingScale d t.val) := by
    refine tendsto_nhds_unique h1 (h4.congr' (hpos.mono fun S hS => ?_))
    have hd1 : 0 < holeDist t.val c (t.val + S, c) := by
      simp only [holeDist, sub_self, add_sub_cancel_left]
      positivity
    have e1 := h.eq_greenRepresentative hr0 hD hgap' (t.val + S, c) (by dsimp only; linarith) hd1
    rw [articleOmega_end_eq_one hd0 hd _ hgap, articleOmega_end_eq_one hd0 hd (t.val + S, c) (by dsimp only; linarith), inv_one, one_mul,
      one_mul, greenRepresentative] at e1
    dsimp only
    rw [e1, Real.log_mul hS.ne' hk.ne']
    simp only [sub_self, AddCircle.coe_zero, Complex.ofReal_re, Complex.ofReal_im, div_one, Real.log_one, add_zero,
      Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    field_simp
    ring
  rw [h5]
  simp [articleFullPhysicalRegularCoefficient]

end

end Steklov.Realization.Analytic

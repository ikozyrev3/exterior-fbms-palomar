module

public import SteklovLean.Realization.Analytic.FilledNativeHalfCutErrorJets
public import SteklovLean.Realization.Analytic.PatchC2Norm
public import SteklovLean.Realization.Analytic.PeriodizedSeedExteriorHessianHolder
public import SteklovLean.Realization.Analytic.PeriodizedSeedExteriorValueBound

@[expose] public section

/-! For lem:lift: the periodized main part `v_R` at distance at least `b` from all images of the centre. Its
`C^{2,α}` norm there is at most `K(α) b⁻⁴ R ‖f‖`. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_1daf6041_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Points at distance at least `b` from all images `(0, mL)` of the origin. -/
def exteriorImages (L b : ℝ) : Set (ℝ × ℝ) :=
  {q | ∀ m : ℤ, b ≤ ‖Complex.equivRealProdCLM.symm (q + (0, (m : ℝ) * L))‖}

theorem holeCartesianFixedCutoffValue_abs_le {R b : ℝ} (hR : 0 < R) (hb : R < b) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle) = 0) (q : ℝ × ℝ)
    (hq : b ≤ ‖Complex.equivRealProdCLM.symm q‖) :
    |holeCartesianFixedCutoffValue R f.val.1 q| ≤
      filledRadialCutoffBound 0 * ((12 * R / b) * (firstHolderProjectionConstant α * ‖f‖)) :=
  holeCartesianFixedCutoffComplexValue_abs_le_exterior hR hb.le hα1 f hf (Complex.equivRealProdCLM.symm q) hq

theorem abs_four_sum_le (u : ℤ → ℝ) {B : ℝ} (hu : ∀ j, |u j| ≤ B) :
    |∑ j ∈ Finset.Icc (-2 : ℤ) 1, u j| ≤ 4 * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hu j).trans_eq ?_)
  have hs : (Finset.Icc (-2 : ℤ) 1).card = 4 := by rw [Int.card_Icc]; norm_num
  rw [Finset.sum_const, nsmul_eq_mul, hs]
  norm_num

theorem holeCartesianPeriodizedValue_abs_le {L R b : ℝ} (hL : 3 ≤ L) (hR : 0 < R) (hb : R < b) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle) = 0) {q : ℝ × ℝ}
    (hq : q ∈ exteriorImages L b) :
    |holeCartesianPeriodizedValue L R f q| ≤ holeExteriorSeedValueBound α R b ‖f‖ := by
  have hs := holeCartesianPeriodizedValue_local_four_sum (R := R) hL f q
  obtain ⟨n, he⟩ := hs
  refine (congrArg abs he.eq_of_nhds).le.trans ?_
  exact abs_four_sum_le _ fun j => holeCartesianFixedCutoffValue_abs_le hR hb hα1 f hf _ (hq (n + j))

theorem dist_symm_le (z w : ℝ × ℝ) :
    dist (Complex.equivRealProdCLM.symm z) (Complex.equivRealProdCLM.symm w) ≤ 2 * dist z w := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |(z - w).1| ≤ ‖z - w‖ := norm_fst_le (z - w)
  have h2 : |(z - w).2| ≤ ‖z - w‖ := norm_snd_le (z - w)
  change |(z - w).1| + |(z - w).2| ≤ _
  linarith

/-- Arithmetic of the exterior constants for `0 < b ≤ 1`. -/
theorem exterior_constants_le {b a : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    1 / b ≤ (b⁻¹) ^ 4 ∧ 1 / b ^ 2 ≤ (b⁻¹) ^ 4 ∧ 1 + 1 / b ^ 3 ≤ 2 * (b⁻¹) ^ 4 ∧
      1 / ((min b (1 / 2)) ^ a * (min b (1 / 2)) ^ 3) ≤ 16 * (b⁻¹) ^ 4 := by
  have h1 : 1 ≤ b⁻¹ := (one_le_inv₀ hb).mpr hb1
  have p (n : ℕ) (hn : n ≤ 4) : 1 / b ^ n ≤ (b⁻¹) ^ 4 := by
    rw [one_div, ← inv_pow]; exact pow_le_pow_right₀ h1 hn
  refine ⟨by simpa only [pow_one] using p 1 (by norm_num), p 2 (by norm_num), ?_, ?_⟩
  · linarith [p 3 (by norm_num), one_le_pow₀ h1 (n := 4)]
  · set c := min b (1 / 2) with hc
    have hc0 : 0 < c := lt_min hb (by norm_num)
    have hc1 : c ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have hcb : b / 2 ≤ c := le_min (by linarith) (by linarith)
    have hca : c ≤ c ^ a := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hc0.le hc1 ha ha1
    calc 1 / (c ^ a * c ^ 3) ≤ 1 / (b / 2) ^ 4 := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          calc (b / 2) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by positivity) hcb 4
            _ = c * c ^ 3 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hca (by positivity)
      _ = 16 * (b⁻¹) ^ 4 := by field_simp; norm_num

theorem exterior_holder_arithmetic {A B P R N X c Y d d' : ℝ} (hA : 0 ≤ A * P) (hB : 0 ≤ B * P) (hR : 0 ≤ R)
    (hN : 0 ≤ N) (hc : 1 / c ≤ 16 * X) (hY : Y ≤ 2 * X) (hd : d ≤ 2 * d') (hX : 0 ≤ X) (hd0 : 0 ≤ d := by positivity) :
    (4 * (A * P * R * N / c) + 8 * (B * Y * (P * R * N))) * d ≤
      (128 * (A * P) + 32 * (B * P)) * X * R * N * d' := by
  have h1 : A * P * R * N * (1 / c) ≤ A * P * R * N * (16 * X) := mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : B * P * R * N * Y ≤ B * P * R * N * (2 * X) := mul_le_mul_of_nonneg_left hY (by positivity)
  have h3 : 0 ≤ (64 * (A * P) + 16 * (B * P)) * X * R * N := by positivity
  calc _ = (4 * (A * P * R * N * (1 / c)) + 8 * (B * P * R * N * Y)) * d := by ring
    _ ≤ ((64 * (A * P) + 16 * (B * P)) * X * R * N) * d := mul_le_mul_of_nonneg_right (by linarith) hd0
    _ ≤ ((64 * (A * P) + 16 * (B * P)) * X * R * N) * (2 * d') := mul_le_mul_of_nonneg_left hd h3
    _ = _ := by ring

/-- **The main part away from the centre.** -/
theorem exists_exteriorSeed_patch_bound {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L R b : ℝ}, 3 ≤ L → 0 < R → 2 * R < 1 → R < b → b ≤ 1 → ∀ f : CircleC2Jet α,
      (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle) = 0 →
      PatchC2Bound α (exteriorImages L b) (holeCartesianPeriodizedValue L R f) (K * (b⁻¹) ^ 4 * R * ‖f‖) := by
  obtain ⟨Kh, hKh, hhess⟩ := holeCartesianPeriodizedValue_all_exterior_hessian_bound
  obtain ⟨Ks, Kq, hKs, hKq, hhol⟩ := holeCartesianPeriodizedValue_all_exterior_hessian_holder
  have hP : 0 ≤ poissonC2HolderConstant α := (norm_nonneg _).trans (norm_poissonC2HolderCLM_le hα hα1)
  have hQ : 0 ≤ firstHolderProjectionConstant α := by unfold firstHolderProjectionConstant; positivity
  have hN : 0 ≤ poissonNormalHolderConstant α := (norm_nonneg _).trans (norm_poissonNormalHolderCLM_le hα hα1)
  have c0 := filledRadialCutoffBound_nonneg 0
  have c1 := filledRadialCutoffBound_nonneg 1
  obtain ⟨V, hV⟩ : ∃ V, V = 48 * (filledRadialCutoffBound 0 * firstHolderProjectionConstant α) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 96 * (filledRadialCutoffBound 1 * firstHolderProjectionConstant α +
    filledRadialCutoffBound 0 * (poissonNormalHolderConstant α + firstHolderProjectionConstant α)) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 8 * (Kh * poissonC2HolderConstant α) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = 128 * (Kq * (1 + Real.pi ^ (α : ℝ)) * poissonC2HolderConstant α) +
    32 * (Ks * poissonC2HolderConstant α) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  have hQ0 : 0 ≤ Q := by rw [hQd]; positivity
  refine ⟨V + G + H + Q, by positivity, ?_⟩
  intro L R b hL hR hR2 hRb hb1 f hf
  have hb : 0 < b := hR.trans hRb
  obtain ⟨e1, e2, e3, e4⟩ := exterior_constants_le hb hb1 α.coe_nonneg hα1.le
  have hX : 0 ≤ (b⁻¹) ^ 4 := by positivity
  have hn := norm_nonneg f
  have hup {A : ℝ} (hA : A ≤ V + G + H + Q) : A * (b⁻¹) ^ 4 * R * ‖f‖ ≤ (V + G + H + Q) * (b⁻¹) ^ 4 * R * ‖f‖ := by
    gcongr
  refine patchC2Bound_of_contDiffAt (fun z hz => (hhess hL hR hR2 hRb hα hα1 f hf z hz).1) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz w hw => ?_)
  · refine (holeCartesianPeriodizedValue_abs_le hL hR hRb hα1.le f hf hz).trans (le_trans ?_
      (hup (A := V) (by linarith)))
    calc holeExteriorSeedValueBound α R b ‖f‖ = V * (1 / b) * R * ‖f‖ := by
          rw [hV]; unfold holeExteriorSeedValueBound; ring
      _ ≤ _ := by gcongr
  · refine (holeCartesianPeriodizedValue_all_exterior_gradient_bound hL hR hRb hα hα1 f hf z hz).trans (le_trans ?_
      (hup (A := G) (by linarith)))
    calc 4 * holeSeedGradientBound α R b ‖f‖ = 96 * (filledRadialCutoffBound 1 * firstHolderProjectionConstant α *
          (1 / b) + filledRadialCutoffBound 0 * (poissonNormalHolderConstant α + firstHolderProjectionConstant α) *
          (1 / b ^ 2)) * R * ‖f‖ := by unfold holeSeedGradientBound; ring
      _ ≤ 96 * (filledRadialCutoffBound 1 * firstHolderProjectionConstant α * (b⁻¹) ^ 4 +
          filledRadialCutoffBound 0 * (poissonNormalHolderConstant α + firstHolderProjectionConstant α) *
          (b⁻¹) ^ 4) * R * ‖f‖ := by gcongr
      _ = _ := by rw [hG]; ring
  · refine (hhess hL hR hR2 hRb hα hα1 f hf z hz).2.trans (le_trans ?_ (hup (A := H) (by linarith)))
    calc 4 * (Kh * (1 + 1 / b ^ 3) * (poissonC2HolderConstant α * R * ‖f‖)) ≤
          4 * (Kh * (2 * (b⁻¹) ^ 4) * (poissonC2HolderConstant α * R * ‖f‖)) := by gcongr
      _ = _ := by rw [hH]; ring
  · have hc (z : ℝ × ℝ) (hz : z ∈ exteriorImages L b) (m : ℤ) :
        b ≤ ‖Complex.equivRealProdCLM.symm z + (((m : ℝ) * L : ℝ) : ℂ) * Complex.I‖ := by
      have e : Complex.equivRealProdCLM.symm z + (((m : ℝ) * L : ℝ) : ℂ) * Complex.I =
          Complex.equivRealProdCLM.symm (z + (0, (m : ℝ) * L)) := by
        rw [← complex_vertical_shift_cartesian, ContinuousLinearEquiv.symm_apply_apply]
      rw [e]; exact hz m
    have h := hhol hL hR hR2 hRb hα hα1 f hf (Complex.equivRealProdCLM.symm z) (Complex.equivRealProdCLM.symm w)
      (hc z hz) (hc w hw)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    refine h.trans ?_
    have hd : dist (Complex.equivRealProdCLM.symm z) (Complex.equivRealProdCLM.symm w) ^ (α : ℝ) ≤
        2 * dist z w ^ (α : ℝ) := by
      refine (Real.rpow_le_rpow dist_nonneg (dist_symm_le z w) α.coe_nonneg).trans ?_
      rw [Real.mul_rpow (by norm_num) dist_nonneg]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _)
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα1.le
    have hr : 0 ≤ dist z w ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hup (A := Q) (by linarith)) hr)
    rw [hQd]
    exact exterior_holder_arithmetic (by positivity) (by positivity) hR.le hn e4 e3 hd (by positivity)


end Steklov.Realization.Analytic

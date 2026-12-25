module

public import SteklovLean.Realization.Finite.ArticleCollarQuotient

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Uniform height control on the forced core and the actual interpolation regions. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
open ScaledHolder
private theorem point_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {S : Set E} {r α : ℝ} {f : E → ℝ}
    (h : MemScaledHolder S n α r f) {z : E} (hz : z ∈ S) :
    |f z| ≤ scaledHolderNorm S n α r f := by
  have H := (mul_le_mul' (le_refl (ENNReal.ofReal (r^0)))
    (ofReal_norm_le_eSupNormOn S (iteratedFDerivWithin ℝ 0 f S) z hz)).trans
      (weighted_jet_sup_le_eScaledHolderNorm S n 0 α r f (by simp))
  have he := ENNReal.toReal_mono h.2.2.2.2.ne H
  simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs,scaledHolderNorm] using he

theorem forced_inner_height {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b ρ R α : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)
    (B : ℝ → ℝ → ℝ) (hRs : R ≤ 1/64)
    (hB : MemScaledHolder (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B))
    (hM : scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ R/64)
    (hzero : fderiv ℝ (Function.uncurry B) 0 = 0)
    (hmatch : R = 5/2 * ρ) (hkB : k = articleBridgeMiddleGraphTraceFreeCoefficient B)
    (hca : |b| * R ≤ a/64)
    {s φ : ℝ} (hφ : |φ| ≤ Real.pi/2) (hu : forcedFactor χ a k b s φ ≤ 2*ρ) :
    |forcedHalf χ a k b B s φ 2| ≤ 6*ρ := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  have hR' : 0 < R := by linarith
  have hK : |k| * R ≤ 3/64 := by
    rw [hkB]
    refine (mul_le_mul_of_nonneg_right
      (articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm_of_order_six
        R α B hR' hB) hR'.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hR')]
    change 3 * ScaledHolder.scaledHolderNorm _ _ _ _ (Function.uncurry B) * R ≤ _
    linarith [mul_le_mul_of_nonneg_right hM hR'.le]
  have hwaist : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  have hd := abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)
  have hw : a*Real.cosh s < R := by linarith
  have hsmall : (10+|k|/4)*R + 2*|b| *Real.cosh s ≤ 1/4 := by
    have H : |b| * Real.cosh s ≤ 1/64 := by
      apply le_of_mul_le_mul_left _ ha
      linarith [mul_le_mul_of_nonneg_left hw.le (abs_nonneg b)]
    linarith
  have hj : |forcedFactor χ a k b s φ| < R := by
    rw [abs_lt]
    constructor <;> linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  have h := forced_height_error hc he hs hn hm ha hk hb B hR' hB hM hzero hφ hw hsmall hj
  have hmem : ray φ (forcedFactor χ a k b s φ) ∈ Metric.ball (0 : Plane) R := by
    rw [Metric.mem_ball,dist_zero_right]
    refine lt_of_le_of_lt ((norm_prod_le_iff).mpr ?_) hj
    simp only [ray,Real.norm_eq_abs,abs_mul]
    exact ⟨mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _),
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)⟩
  have hf := (point_bound hB hmem).trans hM
  have hab : |s| ≤ Real.cosh s := by
    simpa using (Real.self_le_sinh_iff.mpr (abs_nonneg s)).trans (Real.sinh_lt_cosh |s|).le
  have hsa : |a*s| ≤ R := by
    rw [abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left hab ha.le).trans hw.le
  rw [abs_le] at h hf hsa ⊢
  constructor <;> linarith

theorem eventually_bridgeHeightBounds {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := articleInitialErrorRho t
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a c α : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (outer : ℝ → Plane → ℝ),
    0 < a → a ≤ K*t → |c| ≤ K*a →
    MemScaledHolder (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) →
    scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 →
    halfGapEstimate K t a c α v →
    (∀ x ∈ halfCollar ρ, R ≤ physicalRadiusFlatDisplacement x →
      physicalRadiusFlatDisplacement x ≤ 4*ρ → |Function.uncurry B x| ≤ ρ) →
    (∀ sign : ℝ, |sign| = 1 → ∀ x ∈ halfAnnulus ρ, |outer sign x| ≤ ρ) →
    bridgeHeightBounds χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c ρ B
      (gapPlane v) outer := by
  have hlim : Tendsto articleInitialErrorRho (𝓝[>] 0) (𝓝 0) := by
    unfold articleInitialErrorRho
    simpa using
      (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hRlim : Tendsto articleInitialErrorMatchingRadius (𝓝[>] 0) (𝓝 0) := by
    unfold articleInitialErrorMatchingRadius
    simpa using
      hlim.const_mul (5/2 : ℝ)
  have h1 := hRlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num))
  have h2 := hRlim.eventually (gt_mem_nhds (show 0 < 1/64/K by positivity))
  filter_upwards [self_mem_nhdsWithin,h1,h2,eventually_core_data K hK,eventually_gap_size hK] with t ht hRs hKR D G
  intro R ρ χ hc he hs hn hm a c α B v outer ha haw hca hB hM hz hv hmid hout
  change 0 < t at ht
  change R < 1/64 at hRs
  change R < 1/64/K at hKR
  have hp : 0 < ρ := Real.sqrt_pos.mpr ht
  have hR : 0 < R := mul_pos (by norm_num : (0:ℝ) < 5/2) hp
  have hsq : ρ^2 = t := articleInitialErrorRho_sq ht.le
  have hKR' := (lt_div_iff₀ hK).mp hKR
  have ha' : 4*a ≤ ρ := by
    rw [← hsq] at haw
    have hw : K*ρ < 1/4 := by
      rw [show R = 5/2*ρ from rfl] at hKR'
      linarith
    linarith [mul_lt_mul_of_pos_left hw hp]
  have hM' : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64 := by linarith [mul_lt_mul_of_pos_left hKR' hR]
  have hca' : |c| * R ≤ a/64 := by
    linarith [mul_le_mul_of_nonneg_right hca hR.le,mul_lt_mul_of_pos_left hKR' ha]
  obtain ⟨_,hk,hb,hr,_⟩ := D χ hc he hs hn hm a c α B ha haw hca hB hM hz
  have hi {s φ : ℝ} := forced_inner_height hc he hs hn hm ha hk hb hr B hRs.le hB hM' hz rfl rfl hca' (s := s) (φ := φ)
  refine ⟨fun s φ hφ hu => hi (s := s) hφ (by linarith),?_⟩
  intro sign hsg x hx
  have hplate : |articlePregluingPlateauGraph sign (Function.uncurry B) (gapPlane v) x| ≤ 6*ρ := by
    · let z : ℂ := ⟨x.1,x.2⟩
      have heq : ‖z‖^2 = articlePregluingRadiusSq x := by
        rw [Complex.sq_norm,Complex.normSq_apply]
        simp [z,articlePregluingRadiusSq,sq]
      have hu : ‖z‖ ≤ 4*ρ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (heq.trans_le hx.2.2)
      have hl : ρ ≤ ‖z‖ := (sq_le_sq₀ hp.le (norm_nonneg _)).mp (hx.2.1.trans_eq heq.symm)
      have hz' : z ∈ complexHalfAnnulus (Real.sqrt t) (4*Real.sqrt t) :=
        ⟨⟨hl,hu⟩,hx.1⟩
      obtain ⟨hlo,hhi⟩ := G a c α v ha haw hca hv z hz'
      have he' : physicalRadiusFlatDisplacement x = ‖z‖ :=
        (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (norm_nonneg _)).mp
          ((physicalRadiusFlatDisplacement_sq x).trans heq.symm)
      have hmx : |Function.uncurry B x| ≤ ρ := by
        rcases lt_or_ge (physicalRadiusFlatDisplacement x) R with hm'|hm'
        · have hx' : x ∈ Metric.ball (0 : Plane) R := by
            rw [Metric.mem_ball,dist_zero_right]
            exact (physicalRadiusFlatDisplacement_norm_bounds x).1.trans_lt hm'
          exact ((point_bound hB hx').trans hM').trans (by rw [show R = 5/2*ρ from rfl]; linarith)
        · exact hmid x hx hm' (he'.trans_le hu)
      apply (abs_add_le _ _).trans
      change |Function.uncurry B x| + |sign*v z| ≤ _
      rw [abs_mul,hsg,one_mul,abs_of_pos (ha.trans_le hlo)]
      linarith
  have ho : |articlePregluingOuterInterpolation ρ
      (articlePregluingPlateauGraph sign (Function.uncurry B) (gapPlane v)) (outer sign) x| ≤ 6*ρ := by
    rcases le_total (articlePregluingRadiusSq x) ((3*ρ)^2) with h|h
    · rw [articlePregluingOuterInterpolation_eq_plateau hp _ _ _ h]
      exact hplate
    · exact articlePregluingGraphBlend_abs_le_of_abs_le _ _ _ _ hplate
        ((hout sign hsg x (halfCollar_outer hp hx h)).trans (by linarith))
  unfold interpolant
  rcases le_total (articlePregluingRadiusSq x) ((2*ρ)^2) with h|h
  · apply articlePregluingGraphBlend_abs_le_of_abs_le _ _ _ _ _ ho
    have hu : ρ ≤ Real.sqrt (articlePregluingRadiusSq x) :=
      (Real.le_sqrt hp.le ((sq_nonneg _).trans hx.2.1)).mpr hx.2.1
    have hφ := half_angle_bound hx.1
    have ht' := (tailParam_spec hc he hs hn hm ha hk hb (hr.trans hu) hsg hφ).2.1
    exact hi hφ (ht'.trans_le (Real.sqrt_le_iff.mpr ⟨by positivity,h⟩))
  · rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ h]
    exact ho

end SteklovLean.Realization.Finite.BridgeScale

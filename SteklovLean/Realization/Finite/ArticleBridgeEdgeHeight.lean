module

public import SteklovLean.Realization.Finite.ArticleHalfBridgeFullEdgeSeamIncidence
public import SteklovLean.Realization.Finite.ArticleStackingHalfBridgeValid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Heights along the edges of a half bridge: half the logarithmic gap of its
waist, up to an error linear in the waist scale. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField ScaledHolder

private abbrev Plane := ℝ × ℝ

theorem sup_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {S : Set E}
    {r α : ℝ} {f : E → ℝ} (h : MemScaledHolder S n α r f) {z : E} (hz : z ∈ S) :
    |f z| ≤ scaledHolderNorm S n α r f := by
  have H := (mul_le_mul' (le_refl (ENNReal.ofReal (r^0)))
    (ofReal_norm_le_eSupNormOn S (iteratedFDerivWithin ℝ 0 f S) z hz)).trans
      (weighted_jet_sup_le_eScaledHolderNorm S n 0 α r f (by simp))
  have he := ENNReal.toReal_mono h.2.2.2.2.ne H
  simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs,scaledHolderNorm] using he

/-- Logarithm of a radius of order `√t` over a waist of order `t`. -/
theorem waist_log_bound {K t a x : ℝ} (ht : 0 < t) (ht1 : t < 1) (ha : 0 < a)
    (hta : t ≤ K*a) (hx : 0 < x) {c : ℝ} (hc : 0 < c) (hxc : x ≤ c*Real.sqrt t) :
    Real.log (x/a) ≤ |Real.log t|/2 + |Real.log (c*K)| := by
  have hK : 0 < K := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h ha.le]
  have hp := Real.sqrt_pos.mpr ht
  have h1 : x/a ≤ c*K/Real.sqrt t := by
    rw [div_le_div_iff₀ ha hp]
    calc x*Real.sqrt t ≤ c*Real.sqrt t*Real.sqrt t := mul_le_mul_of_nonneg_right hxc hp.le
      _ = c*t := by rw [mul_assoc,Real.mul_self_sqrt ht.le]
      _ ≤ c*(K*a) := mul_le_mul_of_nonneg_left hta hc.le
      _ = c*K*a := by ring
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_div (by positivity) hp.ne',Real.log_sqrt ht.le] at h2
  have h3 : |Real.log t| = -Real.log t := abs_of_neg (Real.log_neg ht ht1)
  rw [h3]
  linarith [le_abs_self (Real.log (c*K))]

/-- Heights of the points of the chart rectangle that lie on the sphere. -/
def StackHalfBridge.edgeHeights (D : StackHalfBridge) (ρ H : ℝ) : Prop :=
  ∀ X ∈ range (D.rectangle ρ), ‖X‖ = 1 → ∃ Y : ExteriorAmbient, sphereChart Y = X ∧
    Y.ofLp 0 = 0 ∧ |Y.ofLp 1| ≤ 4*ρ ∧ |Y.ofLp 2| ≤ H

/-- Heights of all points of the chart rectangle; the points of largest radius
lie on the two outer graphs. -/
def StackHalfBridge.patchHeights (D : StackHalfBridge) (ρ H : ℝ) : Prop :=
  ∀ X ∈ range (D.rectangle ρ), ∃ Y : ExteriorAmbient, sphereChart Y = X ∧ 0 ≤ Y.ofLp 0 ∧
    Y.ofLp 0 ^ 2 + Y.ofLp 1 ^ 2 ≤ (4*ρ)^2 ∧ |Y.ofLp 2| ≤ H ∧
    (Y.ofLp 0 ^ 2 + Y.ofLp 1 ^ 2 = (4*ρ)^2 → ∃ sign : ℝ, |sign| = 1 ∧
      Y.ofLp 2 = D.outer sign (Y.ofLp 0,Y.ofLp 1))

theorem StackHalfBridge.patchHeights.edge {D : StackHalfBridge} {ρ H : ℝ} (hρ : 0 < ρ)
    (hρ1 : 4*ρ < 1) (h : D.patchHeights ρ H) : D.edgeHeights ρ H := by
  intro X hX hX1
  obtain ⟨Y,rfl,y0,yr,y2,_⟩ := h X hX
  have h0 : |Y.ofLp 0| ≤ 4*ρ :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (Y.ofLp 1)]) (by positivity)
  have h1 : |Y.ofLp 1| ≤ 4*ρ :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (Y.ofLp 0)]) (by positivity)
  have hd : 0 < sphereChartDenom Y := by
    unfold sphereChartDenom
    have := (abs_le.mp h0).2
    have : 0 ≤ ‖Y‖^2/4 := by positivity
    linarith
  exact ⟨Y,rfl,(sphereChart_norm_eq_one_iff hd).mp hX1,h1,y2⟩

theorem eventually_patchHeights {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := Real.sqrt t
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a c α H : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (outer : ℝ → Plane → ℝ),
    0 < a → t ≤ K*a → a ≤ K*t → |c| ≤ K*a →
    MemScaledHolder (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) →
    scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 →
    (∀ x : Plane, physicalRadiusFlatDisplacement x ≤ 4*ρ → |Function.uncurry B x| ≤ K*t) →
    halfGapEstimate K t a c α v →
    (∀ sign : ℝ, |sign| = 1 → ∀ y ∈ halfAnnulus ρ, |outer sign y| ≤ H) →
    a*(|Real.log t|/2) + C*t ≤ H →
    range ((halfBridgeOf χ a c B v outer).rectangle ρ) =
      extendedPatch χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c ρ B (gapPlane v) outer →
    (halfBridgeOf χ a c B v outer).patchHeights ρ H := by
  let L := |Real.log (3*K)| + |Real.log 2| + |Real.log (8*K)| + 3
  have hL : 0 < L := by unfold L; positivity
  have hlim : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hlog : Tendsto (fun t => Real.log t * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  refine ⟨K + K*L,by positivity,?_⟩
  filter_upwards [eventually_core_data K hK,eventually_gap_lower hK,self_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).eventually_lt_const one_pos,
    hlim.eventually_lt_const (show 0 < 1/(160*K) by positivity),
    hlim.eventually_lt_const (show 0 < 1/(4*(3+K)) by positivity),
    hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/160),
    (hlog.pow 2).eventually (gt_mem_nhds (show (0:ℝ)^2 < 1/(4*K) by
      rw [zero_pow (by decide : 2 ≠ 0)]; positivity))]
    with t D G ht ht1 hK1 hK2 h160 h3
  change 0 < t at ht
  change t < 1 at ht1
  intro R ρ χ hc he hs hn hm a c α H B v outer ha hta hat hca hB hM hz hBt hv hout hH hrange
  have hp : 0 < ρ := Real.sqrt_pos.mpr ht
  have hR : R = 5/2*ρ := rfl
  have hR0 : 0 < R := by linarith
  have hsq : ρ^2 = t := Real.sq_sqrt ht.le
  change ρ < 1/(160*K) at hK1
  change ρ < 1/(4*(3+K)) at hK2
  change ρ < 1/160 at h160
  have hKρ : 160*(K*ρ) < 1 := by
    have := (lt_div_iff₀ (by positivity)).mp hK1
    linarith
  obtain ⟨_,hk,hb,hr,hsmall⟩ := D χ hc he hs hn hm a c α B ha hat hca hB hM hz
  let k := articleBridgeMiddleGraphTraceFreeCoefficient B
  have haK : a*L ≤ K*L*t := by
    calc a*L ≤ K*t*L := mul_le_mul_of_nonneg_right hat hL.le
      _ = K*L*t := by ring
  have hM' : scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ R/64 := by
    refine hM.trans ?_
    have : K*R ≤ 1/64 := by rw [hR]; linarith
    calc K*R^2 = K*R*R := by ring
      _ ≤ 1/64*R := mul_le_mul_of_nonneg_right this hR0.le
      _ = R/64 := by ring
  have hkR : |k| *R ≤ 3/64 := by
    refine (mul_le_mul_of_nonneg_right
      (articleBridgeMiddleGraphTraceFreeCoefficient_abs_le_scaledHolderNorm_of_order_six
        R α B hR0 hB) hR0.le).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hR0)]
    change 3 * scaledHolderNorm _ _ _ _ (Function.uncurry B) * R ≤ _
    linarith [mul_le_mul_of_nonneg_right hM' hR0.le]
  have hcR : |c| *R ≤ a/64 := by
    have h1 := mul_le_mul_of_nonneg_right hca hR0.le
    have : K*R ≤ 1/64 := by rw [hR]; linarith
    linarith [mul_le_mul_of_nonneg_left this ha.le]
  have hwaist : 2*a ≤ ρ := by nlinarith [Real.one_le_cosh 1]
  -- core and tail
  have inner {s φ : ℝ} (hφ : |φ| ≤ Real.pi/2) (hu : forcedFactor χ a k c s φ ≤ 2*ρ)
      (hu0 : 0 ≤ forcedFactor χ a k c s φ) :
      |forcedHalf χ a k c B s φ 2| ≤ H := by
    have hd := abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)
    have hw : a*Real.cosh s < R := by linarith
    have hsm : (10+|k|/4)*R + 2*|c| *Real.cosh s ≤ 1/4 := by
      have : |c| * Real.cosh s ≤ 1/64 := by
        apply le_of_mul_le_mul_left _ ha
        linarith [mul_le_mul_of_nonneg_left hw.le (abs_nonneg c)]
      linarith
    have hj : |forcedFactor χ a k c s φ| < R := by
      rw [abs_of_nonneg hu0]
      linarith
    have h := forced_height_error hc he hs hn hm ha hk hb B hR0 hB hM' hz hφ hw hsm hj
    have hray : physicalRadiusFlatDisplacement (ray φ (forcedFactor χ a k c s φ)) ≤ 4*ρ := by
      apply (sq_le_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (by positivity)).mp
      rw [physicalRadiusFlatDisplacement_sq]
      have e : (ray φ (forcedFactor χ a k c s φ)).1^2 + (ray φ (forcedFactor χ a k c s φ)).2^2 =
          (forcedFactor χ a k c s φ)^2 := by
        simp only [ray]
        linear_combination (forcedFactor χ a k c s φ)^2 * Real.cos_sq_add_sin_sq φ
      rw [e]
      exact pow_le_pow_left₀ hu0 (by linarith) 2
    have hf := hBt _ hray
    have hS : |s| ≤ |Real.log t|/2 + |Real.log (3*K)| + |Real.log 2| := by
      have h1 : Real.exp |s| ≤ 2*Real.cosh s := by
        rw [← Real.cosh_abs s,Real.cosh_eq]
        linarith [Real.exp_pos (-|s|)]
      have h2 : Real.cosh s ≤ 3*ρ/a := by
        rw [le_div_iff₀ ha]
        linarith
      have h3 := Real.log_le_log (Real.exp_pos _) (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two))
      rw [Real.log_exp,Real.log_mul two_ne_zero (by positivity)] at h3
      linarith [waist_log_bound ht ht1 ha hta (by positivity : 0 < 3*ρ) (by norm_num : (0:ℝ) < 3)
        le_rfl,le_abs_self (Real.log 2)]
    have hsa : |a*s| ≤ a*(|Real.log t|/2) + a*(|Real.log (3*K)| + |Real.log 2|) := by
      rw [abs_mul,abs_of_pos ha]
      linarith [mul_le_mul_of_nonneg_left hS ha.le]
    have hLL : a*(|Real.log (3*K)| + |Real.log 2|) + a/2 ≤ a*L := by
      have := mul_nonneg ha.le (abs_nonneg (Real.log (8*K)))
      unfold L
      linarith
    rw [abs_le] at h hf hsa ⊢
    constructor <;> linarith
  -- plateau
  have plate {sign : ℝ} (hsg : |sign| = 1) {x : Plane} (hx : x ∈ halfCollar ρ) :
      |articlePregluingPlateauGraph sign (Function.uncurry B) (gapPlane v) x| ≤ H := by
    let z : ℂ := ⟨x.1,x.2⟩
    have heq : ‖z‖^2 = articlePregluingRadiusSq x := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [z,articlePregluingRadiusSq,sq]
    have hu : ‖z‖ ≤ 4*ρ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (heq.trans_le hx.2.2)
    have hl : ρ ≤ ‖z‖ := (sq_le_sq₀ hp.le (norm_nonneg _)).mp (hx.2.1.trans_eq heq.symm)
    have hz0 : 0 < ‖z‖ := hp.trans_le hl
    have hlo : a ≤ v z := G a c α v ha hat hca hv z ⟨⟨hl,hu⟩,hx.1⟩
    have he' : physicalRadiusFlatDisplacement x = ‖z‖ :=
      (sq_eq_sq₀ (physicalRadiusFlatDisplacement_nonneg _) (norm_nonneg _)).mp
        ((physicalRadiusFlatDisplacement_sq x).trans heq.symm)
    have hf := hBt x (he'.trans_le hu)
    obtain ⟨r,hr',hrz⟩ : ∃ r ∈ Icc (Real.sqrt t) (2*Real.sqrt t),
        z ∈ complexHalfAnnulus r (2*r) := by
      change ∃ r ∈ Icc ρ (2*ρ), _
      rcases le_total ‖z‖ (2*ρ) with h | h
      · exact ⟨_,⟨le_rfl,by linarith⟩,⟨hl,h⟩,hx.1⟩
      · exact ⟨_,⟨by linarith,le_rfl⟩,⟨h,by linarith⟩,hx.1⟩
    have hQ := (sup_bound (hv r hr').1 hrz).trans (hv r hr').2
    have hbig : K*a*|Real.log t|^2*r^2 ≤ a := by
      have h4 := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp h3
      have h5 := pow_le_pow_left₀ (hp.le.trans hr'.1) hr'.2 2
      rw [sq_abs]
      linarith [mul_le_mul_of_nonneg_left h5
        (show 0 ≤ K*a*(Real.log t)^2 by positivity),mul_lt_mul_of_pos_left h4 ha]
    have hprin : articleHalfGapPrincipal a c z ≤
        a*(|Real.log t|/2 + |Real.log (8*K)|) + a := by
      have h1 : Real.log (2/a*‖z‖) ≤ |Real.log t|/2 + |Real.log (8*K)| := by
        rw [div_mul_eq_mul_div]
        exact waist_log_bound ht ht1 ha hta (by positivity) (by norm_num : (0:ℝ) < 8)
          (by change 2*‖z‖ ≤ 8*ρ; linarith)
      have hA := articleBridgeHalfA_abs_le_half_angle z.arg
        (Complex.abs_arg_le_pi_div_two_iff.mpr hx.1)
      have hlin : |c*z.im| ≤ K*a*‖z‖ := by
        rw [abs_mul]
        exact mul_le_mul hca (Complex.abs_im_le_norm z) (abs_nonneg _) (by positivity)
      have hsm : (3+K)*‖z‖ ≤ 1 := by
        linarith [(lt_div_iff₀ (by positivity : 0 < 4*(3+K))).mp hK2,
          mul_le_mul_of_nonneg_left hu (show 0 ≤ 3+K by positivity)]
      unfold articleHalfGapPrincipal articleCatenoidLogTail articleBridgeHalfTailCorrection
      linarith [mul_le_mul_of_nonneg_left (abs_le.mp hA).2 (show 0 ≤ a*‖z‖ by positivity),
        (abs_le.mp hlin).2,mul_le_mul_of_nonneg_left hsm ha.le,mul_le_mul_of_nonneg_left h1 ha.le]
    have hvu : v z ≤ a*(|Real.log t|/2) + a*L := by
      have h1 := (abs_le.mp (hQ.trans hbig)).2
      have := mul_nonneg ha.le (add_nonneg (abs_nonneg (Real.log (3*K))) (abs_nonneg (Real.log 2)))
      unfold L
      linarith
    refine (abs_add_le _ _).trans ?_
    change |Function.uncurry B x| + |sign*v z| ≤ _
    rw [abs_mul,hsg,one_mul,abs_of_pos (ha.trans_le hlo)]
    linarith
  have heights {sign : ℝ} (hsg : |sign| = 1) {x : Plane} (hx : x ∈ halfCollar ρ) :
      |interpolant χ a k c ρ B (gapPlane v) outer sign x| ≤ H := by
    have ho : |articlePregluingOuterInterpolation ρ
        (articlePregluingPlateauGraph sign (Function.uncurry B) (gapPlane v)) (outer sign) x| ≤ H := by
      rcases le_total (articlePregluingRadiusSq x) ((3*ρ)^2) with h|h
      · rw [articlePregluingOuterInterpolation_eq_plateau hp _ _ _ h]
        exact plate hsg hx
      · exact articlePregluingGraphBlend_abs_le_of_abs_le _ _ _ _ (plate hsg hx)
          (hout sign hsg x (halfCollar_outer hp hx h))
    unfold interpolant
    rcases le_total (articlePregluingRadiusSq x) ((2*ρ)^2) with h|h
    · apply articlePregluingGraphBlend_abs_le_of_abs_le _ _ _ _ _ ho
      have hu : ρ ≤ Real.sqrt (articlePregluingRadiusSq x) :=
        (Real.le_sqrt hp.le ((sq_nonneg _).trans hx.2.1)).mpr hx.2.1
      have hφ := half_angle_bound hx.1
      have ht' := (tailParam_spec hc he hs hn hm ha hk hb (hr.trans hu) hsg hφ).2.1
      exact inner hφ (ht'.trans_le (Real.sqrt_le_iff.mpr ⟨by positivity,h⟩))
        (ht'.symm ▸ Real.sqrt_nonneg _)
    · rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ h]
      exact ho
  have collar {sign : ℝ} (hsg : |sign| = 1) {X : ExteriorAmbient}
      (h : X ∈ collarImage ρ (interpolant χ a k c ρ B (gapPlane v) outer sign)) :
      ∃ Y : ExteriorAmbient, sphereChart Y = X ∧ 0 ≤ Y.ofLp 0 ∧
        Y.ofLp 0 ^ 2 + Y.ofLp 1 ^ 2 ≤ (4*ρ)^2 ∧ |Y.ofLp 2| ≤ H ∧
        (Y.ofLp 0 ^ 2 + Y.ofLp 1 ^ 2 = (4*ρ)^2 → ∃ sign : ℝ, |sign| = 1 ∧
          Y.ofLp 2 = outer sign (Y.ofLp 0,Y.ofLp 1)) := by
    obtain ⟨x,hx,rfl⟩ := h
    let Y := articlePregluingVerticalGraphPoint
      (interpolant χ a k c ρ B (gapPlane v) outer sign) x
    have e0 : Y.ofLp 0 = x.1 := by simp [Y,articlePregluingVerticalGraphPoint]
    have e1 : Y.ofLp 1 = x.2 := by simp [Y,articlePregluingVerticalGraphPoint]
    have e2 : Y.ofLp 2 = interpolant χ a k c ρ B (gapPlane v) outer sign x := by
      simp [Y,articlePregluingVerticalGraphPoint]
    refine ⟨Y,rfl,by rw [e0]; exact hx.1,by rw [e0,e1]; exact hx.2.2,
      by rw [e2]; exact heights hsg hx,fun e => ⟨sign,hsg,?_⟩⟩
    rw [e0,e1] at e ⊢
    rw [e2]
    have hr2 : articlePregluingRadiusSq x = (4*ρ)^2 := e
    unfold interpolant
    rw [articlePregluingThreeStageInterpolation_eq_outer hp _ _ _ _ (by rw [hr2]; nlinarith)]
    rw [articlePregluingOuterInterpolation_eq_outer hp _ _ _ hr2.ge]
  intro X hX
  rw [hrange] at hX
  rcases hX with (hX|hX)|hX
  · obtain ⟨s,φ,hφ,hu,rfl⟩ := hX
    have hd := abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)
    have hu0 : 0 ≤ forcedFactor χ a k c s φ := by
      linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
    have c0 := forced_first χ a k c B s φ
    have c1 : forcedHalf χ a k c B s φ 1 = Real.sin φ * forcedFactor χ a k c s φ := by
      simp [forcedHalf,forceVector,articleHalfBridgeRaw_coord1,forcedFactor,articleHalfBridgeXFactor]
      ring
    have rad : (forcedHalf χ a k c B s φ).ofLp 0 ^ 2 + (forcedHalf χ a k c B s φ).ofLp 1 ^ 2 ≤
        ρ^2 := by
      change forcedHalf χ a k c B s φ 0 ^ 2 + forcedHalf χ a k c B s φ 1 ^ 2 ≤ ρ^2
      rw [c0,c1,mul_pow,mul_pow,← add_mul,Real.cos_sq_add_sin_sq,one_mul]
      exact pow_le_pow_left₀ hu0 hu 2
    have h4 : ρ^2 < (4*ρ)^2 := by nlinarith
    refine ⟨_,rfl,?_,rad.trans h4.le,inner hφ (by linarith) hu0,fun e => ?_⟩
    · change 0 ≤ forcedHalf χ a k c B s φ 0
      rw [c0]
      exact mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨(abs_le.mp hφ).1,(abs_le.mp hφ).2⟩) hu0
    · linarith
  · exact collar abs_one hX
  · exact collar (by norm_num) hX

end SteklovLean.Realization.Finite.BridgeScale

module

public import SteklovLean.Realization.Finite.ArticleCollarBlend
public import SteklovLean.Realization.Finite.ArticleCollarExclusion
public import SteklovLean.Realization.Finite.ArticleHalfGapLower

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Attaching one forced half-bridge to the full retained sheet union. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
private abbrev Plane := ℝ × ℝ
variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V}

theorem small_half_chart {ρ : ℝ} (hr : 0 < ρ) (hs : 8*ρ < 1/4) (Y : ExteriorAmbient)
    (hx : 0 ≤ Y.ofLp 0) (hu : projectedSq Y ≤ (4*ρ)^2) (hv : |Y.ofLp 2| ≤ 6*ρ) :
    ‖sphereChart Y-sphereChartXAxis‖ ≤ 15*ρ := by
  have hY : ‖Y‖ ≤ 8*ρ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [sphereChart_norm_sq_coords]
    change Y.ofLp 0^2 + Y.ofLp 1^2 ≤ _ at hu
    nlinarith [sq_abs (Y.ofLp 2),abs_nonneg (Y.ofLp 2)]
  have h1 : ‖Y‖ < 1 := by linarith
  have hX := (sphereChart_norm_bounds Y (hY.trans_lt hs) hx).2
  have ha : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
  have hb : ‖sphereChart Y+sphereChartXAxis‖ ≤ 3 := by
    linarith [norm_add_le (sphereChart Y) sphereChartXAxis]
  have hn : sphereChart Y+sphereChartXAxis ≠ 0 := by
    have H := sphereChart_addXAxis_norm_sq_eq_four_div Y h1
    have hd := sphereChartDenom_pos_of_norm_lt_one Y h1
    intro e
    rw [e,norm_zero,zero_pow (by decide : 2 ≠ 0)] at H
    exact (by positivity : 0 < 4 / sphereChartDenom Y).ne H
  have H := sphereChartInverse_norm_sq_distance _ hn
  rw [sphereChartInverse_leftInverse _ h1,eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))] at H
  have hmul := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hY 2)
    (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _) (sq_nonneg _)
  nlinarith

def bridgeHeightBounds (χ : ℝ → ℝ) (a k b ρ : ℝ) (B : ℝ → ℝ → ℝ) (gap : Plane → ℝ)
    (outer : ℝ → Plane → ℝ) :=
  (∀ s φ, |φ| ≤ Real.pi/2 → forcedFactor χ a k b s φ ≤ ρ →
    |(forcedHalf χ a k b B s φ).ofLp 2| ≤ 6*ρ) ∧
  ∀ sign : ℝ, |sign| = 1 → ∀ x ∈ halfCollar ρ, |interpolant χ a k b ρ B gap outer sign x| ≤ 6*ρ

theorem half_patch_local {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b| ≤ 1/24) (hr : 0 < ρ) (hsmall : 8*ρ < 1/4)
    {B : ℝ → ℝ → ℝ} {gap : Plane → ℝ} {outer : ℝ → Plane → ℝ}
    (h : bridgeHeightBounds χ a k b ρ B gap outer) :
    extendedPatch χ a k b ρ B gap outer ⊆ {X | ‖X-sphereChartXAxis‖ ≤ 15*ρ} := by
  have hcol (s : ℝ) (hsg : |s| = 1) : collarImage ρ (interpolant χ a k b ρ B gap outer s) ⊆
      {X | ‖X-sphereChartXAxis‖ ≤ 15*ρ} := by
    rintro _ ⟨x,hx,rfl⟩
    apply small_half_chart hr hsmall
    · simpa using hx.1
    · rw [projectedSq,articlePregluingVerticalGraphProjection_point]
      exact hx.2.2
    · simpa using h.2 s hsg x hx
  refine union_subset (union_subset ?_ (hcol 1 abs_one)) (hcol (-1) (by norm_num))
  rintro _ ⟨s,φ,hφ,hu,rfl⟩
  have hp : 0 < forcedFactor χ a k b s φ := by
    linarith [(abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).1,
      mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  apply small_half_chart hr hsmall _ _ _ (h.1 s φ hφ hu)
  · rw [forced_first]
    exact mul_nonneg (Real.cos_nonneg_of_mem_Icc (abs_le.mp hφ)) hp.le
  · have e : articlePregluingVerticalGraphProjection (forcedHalf χ a k b B s φ) =
        ray φ (forcedFactor χ a k b s φ) :=
      Prod.ext (forced_horizontal true χ a k 0 b B s φ).1 (forced_horizontal true χ a k 0 b B s φ).2
    rw [projectedSq,e,ray_square]
    nlinarith

theorem collarAtlas.arc_retained (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hs : separateShells A τ) (j : V) (i : Fin 2) (φ : coreAngles) :
    h.arc i j φ ∈ retainedSheets A τ d := by
  have hr := Real.sqrt_pos.mpr ht
  have hy : collarRay (Real.sqrt τ) φ ∈ collarArc (Real.sqrt τ) := by
    rw [← collarRay_range hr]
    exact mem_range_self _
  exact mem_iUnion.mpr ⟨i,_,(h.source_retained ht hs i j (collarRay_mem hr φ)).mpr hy.2,rfl⟩

theorem collarAtlas.attach (h : collarAtlas A τ d r) (ht : 0 < τ)
    (hsep : separateShells A τ) (hex : halfExclusion A τ d) (j : V)
    {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k b : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |b| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ Real.sqrt τ)
    (hsmall : 8*Real.sqrt τ < 1/4)
    {B : ℝ → ℝ → ℝ} {gap : Plane → ℝ}
    (hh : bridgeHeightBounds χ a k b (Real.sqrt τ) B gap (h.outerData j))
    (hf : IsClosedEmbedding (extendedRectangle χ a k b (Real.sqrt τ) B gap (h.outerData j)))
    (hp : range (extendedRectangle χ a k b (Real.sqrt τ) B gap (h.outerData j)) =
      extendedPatch χ a k b (Real.sqrt τ) B gap (h.outerData j)) :
    realizesAttachment (retainedSheets A τ d) (range (h.rectangle j χ a k b B gap))
      (h.arc 0 j) (h.arc 1 j) (h.rectangle j χ a k b B gap) := by
  let T := articleAnnulusHalfCenterFrame c (Real.Angle.toReal (A.boundaryAngle j)) 0
  have hu := half_patch_local hc he hs hn hm ha hk hb (Real.sqrt_pos.mpr ht) hsmall hh
  have hedge (s : ℝ) (_ : |s| = 1) (φ : coreAngles) :
      T (outerArc (Real.sqrt τ) (h.outerData j s) φ) ∈ retainedSheets A τ d := by
    rw [collarAtlas.outerData,h.outerArc_eq ht]
    exact h.arc_retained ht hsep j _ φ
  have H := half_attach hc he hs hn hm ha hk hr (by linarith) B gap (h.outerData j) hex.1 T
    hb hf hp hu (hex.2 j) hedge
  have el : T ∘ outerArc (Real.sqrt τ) (h.outerData j (-1)) = h.arc 0 j := by
    norm_num [collarAtlas.outerData]
    exact funext (h.outerArc_eq ht 0 j)
  have er : T ∘ outerArc (Real.sqrt τ) (h.outerData j 1) = h.arc 1 j := by
    norm_num [collarAtlas.outerData]
    exact funext (h.outerArc_eq ht 1 j)
  rw [el,er,← hp,← range_comp] at H
  exact H

open ScaledHolder
theorem halfCollar_complex {t : ℝ} (ht : 0 < t) {x : Plane} (hx : x ∈ halfCollar (Real.sqrt t)) :
    (⟨x.1,x.2⟩ : ℂ) ∈ complexHalfAnnulus (Real.sqrt t) (4*Real.sqrt t) := by
  let ρ := Real.sqrt t
  have H : ‖(⟨x.1,x.2⟩ : ℂ)‖^2 = articlePregluingRadiusSq x := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [articlePregluingRadiusSq,sq]
  have hp : 0 ≤ ρ := (Real.sqrt_pos.mpr ht).le
  change ((ρ ≤ ‖(⟨x.1,x.2⟩ : ℂ)‖ ∧ ‖(⟨x.1,x.2⟩ : ℂ)‖ ≤ 4*ρ) ∧ 0 ≤ x.1)
  have hh : articlePregluingRadiusSq x ∈ Icc (ρ^2) ((4*ρ)^2) := hx.2
  refine ⟨⟨?_,?_⟩,hx.1⟩ <;> nlinarith [hh.1,hh.2,norm_nonneg (⟨x.1,x.2⟩ : ℂ)]

theorem eventually_ordered_disjoint (K : ℝ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := articleInitialErrorRho t
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a c α : ℝ) (B : ℝ → ℝ → ℝ) (gap : ℝ × ℝ → ℝ)
      (outer : ℝ → ℝ × ℝ → ℝ),
    0 < a → t ≤ K*a → a ≤ K*t → |c| ≤ K*a →
    ScaledHolder.MemScaledHolder (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) →
    ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 →
    (∀ x ∈ halfCollar ρ, a ≤ gap x) →
    (∀ x ∈ halfCollar ρ, (3*ρ)^2 ≤ articlePregluingRadiusSq x → outer (-1) x < outer 1 x) →
    let F := interpolant χ a
      (articleBridgeMiddleGraphTraceFreeCoefficient B) c ρ B gap outer
    Disjoint (collarImage ρ (F (-1))) (collarImage ρ (F 1)) := by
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
  have h3 := hlim.eventually (gt_mem_nhds (show 0 < 1/(K*(Real.cosh 1+1)) by positivity))
  filter_upwards [self_mem_nhdsWithin,h1,h2,h3] with t ht hRs hKR hw
  intro R ρ χ hc he hs hn hm a c α B gap outer ha _hlow haw hca hB hM hz hg ho
  change 0 < t at ht
  change R < 1/64 at hRs
  change R < 1/64/K at hKR
  change ρ < 1/(K*(Real.cosh 1+1)) at hw
  have hp : 0 < ρ := Real.sqrt_pos.mpr ht
  have hR : 0 < R := mul_pos (by norm_num : (0:ℝ) < 5/2) hp
  have hsq : ρ^2 = t := articleInitialErrorRho_sq ht.le
  have hKR' := (lt_div_iff₀ hK).mp hKR
  have ha' : a*(Real.cosh 1+1) ≤ ρ := by
    have h := (lt_div_iff₀ (by positivity : 0 < K*(Real.cosh 1+1))).mp hw
    rw [← hsq] at haw
    linarith [mul_le_mul_of_nonneg_right haw (show 0 ≤ Real.cosh 1+1 by positivity),
      mul_lt_mul_of_pos_left h hp]
  have hM' : ScaledHolder.scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) R) 6 α R
      (Function.uncurry B) ≤ R/64 := by linarith [mul_lt_mul_of_pos_left hKR' hR]
  have hca' : |c| * R ≤ a/64 := by
    linarith [mul_le_mul_of_nonneg_right hca hR.le,mul_lt_mul_of_pos_left hKR' ha]
  refine collar_disjoint hc he hs hn hm ha ha' B hRs.le hB hM' hz rfl rfl hca'
    gap outer (fun x hx => ha.trans_le (hg x hx)) ho

set_option maxHeartbeats 700000 in
theorem eventually_collar_attachment {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := Real.sqrt t
    ∀ {c d r : ℝ} {A : FiniteDoublingData c U V} (h : collarAtlas A t d r) (j : V),
    (∀ i, ContinuousOn (h.height i j) (halfAnnulus ρ)) →
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a b α : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
    0 < a → t ≤ K*a → a ≤ K*t → |b| ≤ K*a →
    MemScaledHolder (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) →
    scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 →
    halfGapEstimate K t a b α v →
    (∀ x ∈ halfAnnulus ρ, h.height 0 j x < h.height 1 j x) →
    Continuous (Function.uncurry B) → ContinuousOn (gapPlane v) (halfCollar ρ) →
    let k := articleBridgeMiddleGraphTraceFreeCoefficient B
    let T := articleAnnulusHalfCenterFrame c (Real.Angle.toReal (A.boundaryAngle j)) 0
    let F := h.rectangle j χ a k b B (gapPlane v)
    separateShells A t → halfExclusion A t d →
    bridgeHeightBounds χ a k b ρ B (gapPlane v) (h.outerData j) →
    IsClosedEmbedding F ∧
    range F = T '' extendedPatch χ a k b ρ B (gapPlane v) (h.outerData j) ∧
    startEdge F = h.arc 0 j ∧ endEdge F = h.arc 1 j ∧
    realizesAttachment (retainedSheets A t d) (range F) (h.arc 0 j) (h.arc 1 j) F := by
  have hlim : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [eventually_core_data K hK,eventually_ordered_disjoint K hK,eventually_gap_lower hK,
    self_mem_nhdsWithin,hlim.eventually_lt_const (by norm_num : (0:ℝ) < 1/32)] with t H D L ht hsm
  change 0 < t at ht
  intro R ρ c d r A h j hout χ hc he hs hn hm a b α B v ha hw haw hba hB hM hz hv ho hC hg k T F hsep hex hh
  obtain ⟨hcore,hk,hb,hr,hsmall⟩ := H χ hc he hs hn hm a b α B ha haw hba hB hM hz
  have hd := D χ hc he hs hn hm a b α B (gapPlane v) (h.outerData j) ha hw haw hba hB hM hz
    (fun x hx => L a b α v ha haw hba hv ⟨x.1,x.2⟩ (halfCollar_complex ht hx))
    (fun x hx hu => by
      rw [show h.outerData j (-1) = h.height 0 j by norm_num [collarAtlas.outerData],
        show h.outerData j 1 = h.height 1 j by norm_num [collarAtlas.outerData]]
      exact ho x (halfCollar_outer (Real.sqrt_pos.mpr ht) hx hu))
  have hcollar := h.interpolant_embedding ht hsmall j hout hc he hs hn hm ha hk hb hr B hC
    (gapPlane v) hg
  obtain ⟨emb,eq⟩ := extendedRectangle_geometry hc he hs hn hm ha hk hb hr B hsmall
    (gapPlane v) (h.outerData j) hcore hcollar hd
  obtain ⟨el,er⟩ := h.rectangle_ends ht j χ a k b B (gapPlane v)
  refine ⟨T.toHomeomorph.isClosedEmbedding.comp emb,?_,el,er,
    h.attach ht hsep hex j hc he hs hn hm ha hk hb hr (by linarith) hh emb eq⟩
  unfold F collarAtlas.rectangle
  rw [range_comp]
  exact congrArg (fun S => T '' S) eq

end SteklovLean.Realization.Finite.BridgeScale

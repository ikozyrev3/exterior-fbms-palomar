module

public import SteklovLean.Realization.Finite.ArticleHalfFamily
public import SteklovLean.Realization.Finite.ArticleMiddlePhysicalHolder
public import SteklovLean.Realization.Finite.ArticleVerticalCollarOrder
public import SteklovLean.Realization.Finite.GenusZeroMatchingHolder
public import SteklovLean.Realization.Finite.VerticalGapDoublingTransfer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Middle and gap fields in a single physical chart at each polygon mark. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField CompactComplementEnds
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
private abbrev Plane := ℝ × ℝ

def polygonFields {b : ℕ} [NeZero b] (d : ℝ) (B : ZMod b → ℝ → ℝ → ℝ)
    (v : ZMod b → ℂ → ℝ) :=
  let A := genusZeroNativeData b d
  let τ := genusZeroWaist b d
  let c := realizationCriticalParameter d
  (∀ j, smoothMiddle τ (B j)) ∧ ∀ j, ∀ x ∈ halfCollar (Real.sqrt τ),
    let θ := Real.Angle.toReal (A.boundaryAngle j)
    ContDiffAt ℝ 7 (Function.uncurry (B j)) x ∧ ∃ w : Plane, 0 ≤ w.1 ∧ ‖w‖ ≤ 4*‖x‖ ∧ nativeBoundaryHorizontal c θ w = x ∧
      nativeBoundaryChartHeight c θ w = Function.uncurry (B j) x ∧
      gapPlane (v j) x = heightGraphAreaDensity (fun z : ℂ => B j z.re z.im) ⟨x.1,x.2⟩ *
        finiteDoublingVerticalHalfGapPullback θ τ d A w

/-- The middle graphs of the polygon are the graphs of the critical annulus in the charts of the marks on the whole
matching disk, vanish at the mark and are bounded by `√τ` there. -/
def polygonMarks {b : ℕ} [NeZero b] (d : ℝ) (B : ZMod b → ℝ → ℝ → ℝ) : Prop :=
  let τ := genusZeroWaist b d
  let c := realizationCriticalParameter d
  ∀ j, Function.uncurry (B j) 0 = 0 ∧ (∀ x : Plane, ‖x‖ ≤ 4*Real.sqrt τ → ∃ w : Plane, ‖w‖ ≤ 4*‖x‖ ∧
    nativeBoundaryHorizontal c (Real.Angle.toReal ((genusZeroNativeData b d).boundaryAngle j)) w = x ∧
    nativeBoundaryChartHeight c (Real.Angle.toReal ((genusZeroNativeData b d).boundaryAngle j)) w =
      Function.uncurry (B j) x ∧ ContDiffAt ℝ ∞ (Function.uncurry (B j)) x) ∧
    ∀ x : Plane, physicalRadiusFlatDisplacement x ≤ 4*Real.sqrt τ → |Function.uncurry (B j) x| ≤ Real.sqrt τ

theorem genusZero_inputs (b : ℕ) [NeZero b] {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∃ B : ZMod b → ℝ → ℝ → ℝ, ∃ v : ZMod b → ℂ → ℝ, polygonFields d B v ∧ polygonMarks d B ∧
      ∀ K : ℝ, K₀ ≤ K → ∀ r : ℝ, ∀ h : collarAtlas A τ d r,
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) → tsupport χ ⊆ Ioo (-1) 1 →
      (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
      HalfInputs.valid ⟨χ,fun _ => τ,fun _ => 0,α,B,v⟩ h K := by
  obtain ⟨ε,M,he,hM,H⟩ := criticalBranch_middle_matching
  obtain ⟨η,hη,I⟩ := criticalBranch_native_horizontal_uniform_injective
  obtain ⟨R,δ,C,_,hδ,hC,G⟩ := genusZero_articleHalfGap_matching_window b ha ha1
  obtain ⟨t,D,htD,_,harea⟩ := doubling_halfGap_area_window ha ha1 hC
  let K₀ := max (max 1 M) (D*(4+2*Real.log (5/2)))
  have hk : 1 ≤ K₀ := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨σ,hσ,S⟩ := collar_signed_order (U := Fin 0) (V := ZMod b)
  refine ⟨K₀,zero_lt_one.trans_le hk,?_⟩
  filter_upwards [harea,genusZero_window_height b hσ one_pos,genusZero_rimIncidence b,
    genusZero_collarBound b (by norm_num : (0:ℝ)<1/4),
    baseAway_separated (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b),
    waist_eventually (genusZeroGamma_pos b) (eventually_gap_lower (zero_lt_one.trans_le hk)),
    G 1 one_pos (5/2) 1 (by norm_num) one_pos,
    waist_eventually_small (genusZeroGamma_pos b)
      (show 0 < min (ε/2) (min (η/32) (min (δ/4) (t/16))) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d area win rim cb sep low g hs hd hd1 A τ
  change 0 < d at hd
  let c := realizationCriticalParameter d
  let θ := fun j => Real.Angle.toReal (A.boundaryAngle j)
  let W := fun j (x : Plane) => invFunOn
    (fun w => w+(c⁻¹ • nativeBoundaryHorizontal c (θ j) w-w)) (ball 0 R) (c⁻¹ • x)
  let V := fun j (z : ℂ) => finiteDoublingVerticalHalfGapPullback (θ j) τ d A (W j (z.re,z.im))
  have ht := genusZeroWaist_pos b d
  have hρ : Real.sqrt τ ≤ min (ε/2) (min (η/32) (min (δ/4) (t/16))) := hs _ le_rfl
  obtain ⟨hρε2,hρη,hρδ,hρt⟩ := (show Real.sqrt τ ≤ ε/2 ∧ Real.sqrt τ ≤ η/32 ∧ Real.sqrt τ ≤ δ/4 ∧ Real.sqrt τ ≤ t/16 by
    simpa only [le_min_iff] using hρ)
  choose B hB using fun j => H d hd hd1.le (A.boundaryAngle j)
  have hρε : Real.sqrt τ ≤ ε := by linarith
  obtain ⟨_,_,hlog,_,hU,hhi,E⟩ := g
  obtain ⟨P,_,_,hgraph,hu⟩ := area
  let J := fun j (z : ℂ) => B j z.re z.im
  let v := fun j (z : ℂ) => heightGraphAreaDensity (J j) z * V j z
  have fields : polygonFields d B v := by
    refine ⟨fun j => smoothMiddle.of_norm ht fun x hx =>
      (((hB j).2.2.2 τ ht hρε).1 x hx).choose_spec.2.2.2,?_⟩
    intro j x hx θ'
    have hu : physicalRadiusFlatDisplacement x ≤ 4*Real.sqrt τ :=
      Real.sqrt_le_iff.mpr ⟨by positivity,hx.2.2⟩
    have hnorm := (physicalRadiusFlatDisplacement_norm_bounds x).1.trans hu
    obtain ⟨w,hw,hw',hwB,hreg⟩ := ((hB j).2.2.2 τ ht hρε).1 x hnorm
    have hxδ : x ∈ closedBall (0:Plane) δ := by rw [mem_closedBall,dist_zero_right]; linarith
    obtain ⟨hxW,hwW,hp⟩ := (E j).2.1 x hxδ hx.1
    have sub (u : Plane) (hu : ‖u‖ ≤ 4*‖x‖) : u ∈ ball (0:Plane) η := by
      rw [mem_ball,dist_zero_right]
      linarith
    have eq : W j x = w := I d hd hd1.le (A.boundaryAngle j) (sub _ hwW) (sub _ hw)
      (hxW.trans hw'.symm)
    exact ⟨hreg.of_le (by simp),W j x,hp,hwW,hxW,eq.symm ▸ hwB,rfl⟩
  refine ⟨B,v,fields,fun j => ⟨(hB j).2.1,((hB j).2.2.2 τ ht hρε).1,((hB j).2.2.2 τ ht hρε).2.2⟩,?_⟩
  have hf (q) (hq : q ∈ collarSet A (Real.sqrt τ)) : |finiteDoublingField τ d A q| ≤ Real.sqrt τ := by
    have ht' : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
      rw [realizationCriticalHeight]
      linarith [hq.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
    simpa only [one_mul] using win.2.2 q ht' (sep _ le_rfl A (fun k => Fin.elim0 k) q hq.1)
  intro K hK r h χ hc heven hsupp hn hm
  refine ⟨hc,heven,hsupp,hn,hm,?_⟩
  intro j
  obtain ⟨hcont,_,hz,hj⟩ := hB j
  obtain ⟨_,hreg,hbound⟩ := hj τ ht hρε
  have hτ := le_mul_of_one_le_left ht.le (hk.trans hK)
  have hMK : M ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have gap (L : ℝ) (hl : K₀ ≤ L) : halfGapEstimate L τ τ 0 α (v j) := by
    intro r hr Q
    have hr0 := (Real.sqrt_pos.mpr ht).trans_le hr.1
    have hr' : articleInitialErrorMatchingRadius τ/(5/2) ≤ r := by
      simpa [articleInitialErrorMatchingRadius,articleInitialErrorRho] using hr.1
    have hrU : r ≤ (|Real.log τ|^1)⁻¹/1 := by
      apply le_trans _ hU
      unfold articleInitialErrorMatchingRadius articleInitialErrorRho
      linarith only [hr.2,Real.sqrt_pos.mpr ht]
    have hr1 := hrU.trans (hhi.le.trans (min_le_right _ _))
    have hlog' : |Real.log (2/τ)| ≤ 4*|Real.log τ|+Real.log 8 := by
      have e := boundaryWaist_log_scale_bound ht (by norm_num : (1/4:ℝ) ≤ 1) (by norm_num)
      rw [mul_one] at e
      linarith only [e,abs_nonneg (Real.log τ)]
    have htr := hu τ τ 0 r (5/2) (V j) ht hlog ht hlog' (by rw [abs_zero]; positivity)
      (by norm_num) hr' hr0 hr1 (by linarith only [hr.2,hρt,htD])
    obtain ⟨hmem,hbound⟩ := (E j).2.2 r hr' hrU
    simp only [articleHalfGapPrincipal,← sub_sub,zero_mul,sub_zero] at htr
    obtain ⟨hm',hn'⟩ := htr hmem hbound
    have eq : EqOn (fun z => heightGraphAreaDensity P z * V j z - articleHalfGapPrincipal τ 0 z)
        Q (complexHalfAnnulus r (2*r)) := by
      intro ξ hξ
      have heq : J j =ᶠ[𝓝 ξ] P := by
        filter_upwards [(continuous_norm.continuousAt (x := ξ)).eventually_lt_const
          (show ‖ξ‖ < 8*Real.sqrt τ by linarith only [hξ.1.2,hr.2,hr0])] with z hz
        have hx : ‖(z.re,z.im)‖ ≤ ‖z‖ := by
          simpa [Prod.norm_def,Real.norm_eq_abs] using max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
        have hlarge := (hj ((2*Real.sqrt τ)^2) (by positivity)
          (by rw [Real.sqrt_sq (by positivity)]; linarith only [hρε2])).1
        obtain ⟨w,hw,ew,eh⟩ := hlarge (z.re,z.im) (by
          rw [Real.sqrt_sq (by positivity)]; linarith only [hx,hz])
        exact eh.1.symm.trans ((hgraph z (by linarith only [hz,hρt,htD])).2 (A.boundaryAngle j) w hw ew).symm
      change _ = heightGraphAreaDensity (J j) ξ * V j ξ - articleHalfGapPrincipal τ 0 ξ
      unfold heightGraphAreaDensity
      rw [heq.fderiv_eq]
    simp only [articleHalfGapPrincipal,← sub_sub,zero_mul,sub_zero] at eq
    refine ⟨hm'.congr eq,?_⟩
    unfold scaledHolderNorm
    rw [← eScaledHolderNorm_congr _ _ _ _ eq]
    apply hn'.trans
    have hDL : D*(4+2*Real.log (5/2)) ≤ L := (le_max_right _ _).trans hl
    linarith only [mul_le_mul_of_nonneg_right hDL (show 0 ≤ τ*|Real.log τ|^2*r^2 by positivity)]
  have ho (x) (hx : x ∈ halfAnnulus (Real.sqrt τ)) : h.height 0 j x < h.height 1 j x := by
    have hr := Real.sqrt_pos.mpr ht
    have hh : x ∈ halfCollar (Real.sqrt τ) := by
      have e : physicalRadiusFlatDisplacement x ^ 2 = articlePregluingRadiusSq x :=
        physicalRadiusFlatDisplacement_sq x
      refine ⟨hx.1,?_,?_⟩ <;> nlinarith [hx.2.1,hx.2.2]
    obtain ⟨_,w,hw,hw',ew,_,ev⟩ := fields.2 j x hh
    have hle := le_mul_of_one_le_left ht.le hk
    have hv := low _ le_rfl τ 0 α (v j) ht hle (by simpa using ht.le.trans hle)
      (gap K₀ le_rfl) ⟨x.1,x.2⟩ (halfCollar_complex ht hh)
    have pos : 0 < gapPlane (v j) x := ht.trans_le hv
    rw [ev] at pos
    have hp := pos_of_mul_pos_right pos (heightGraphAreaDensity_pos _ _).le
    have e := S hd hd1 ht win.1 A rim.1 cb hf h j x hx w hw hw' ew hp
    exact e.1.trans e.2
  exact ⟨ht,hτ,hτ,by simpa using ht.le.trans hτ,(hreg α ha ha1).1,
    (hreg α ha ha1).2.trans (mul_le_mul_of_nonneg_right hMK (sq_nonneg _)),hz,gap K hK,
    fun x _ _ hx => hbound x hx,ho,hcont⟩


end SteklovLean.Realization.Finite.BridgeScale

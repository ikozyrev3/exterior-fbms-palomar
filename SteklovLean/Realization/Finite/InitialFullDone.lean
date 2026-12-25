module

public import SteklovLean.Realization.Finite.InitialDoublingInner
public import SteklovLean.Realization.Finite.InitialFullAnnulus
public import SteklovLean.Realization.Finite.InitialFullHeight
public import SteklovLean.Realization.Finite.InitialFullSmooth
public import SteklovLean.Realization.Finite.InitialHalfDone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The outer matching annulus at the full centres of the doubling: assembly
-/

noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder ForceBallField MazetMendesHalfCylinder
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- The distance in space from the centre to a point of the graph. -/
theorem frame_distance {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p q : HalfCylinder (Real.artanh c))
    (x : EPlane) (b : ℝ) (h : AuxGraph.chart false (fullFrameAt hc hc1 p) (AuxGraph.emb x b) =
      annulusCylinderPosition c q) :
    ‖x‖ ≤ centreDistance p q ∧ centreDistance p q ≤ ‖x‖+|b| := by
  have e : centreDistance p q = ‖AuxGraph.emb x b‖ := by
    unfold centreDistance
    rw [← h,dist_comm]
    exact fullPlace_dist hc hc1 p _
  have sq : ‖AuxGraph.emb x b‖^2 = ‖x‖^2+b^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_two]
    simp [AuxGraph.emb,sphereChartHorizontalInclusion,sphereChartVertical]
  rw [e]
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [sq]; linarith [sq_nonneg b])
  · refine (norm_add_le _ _).trans ?_
    rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]

/-- **The outer matching annulus at the full centres of the doubling.** -/
theorem doubling_full_outer (γ b : ℕ) [NeZero γ] [NeZero b] {χ₀ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ₀) (he : ∀ x, χ₀ (-x) = χ₀ x)
    (hs : tsupport χ₀ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ₀ x) (hm : 0 < forceMass χ₀) {α K₀ : ℝ}
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let ρ := Real.sqrt τ
      ∀ (hu : 0 < u) (hu1 : u < 1) (h : fullGraphs A τ d) (i : ZMod γ) (B gap : Plane → ℝ),
        fullMatchedData A τ d α K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        ∃ g : ℂ → ℝ, BridgeTail.ringJet false ρ g ∧
          BridgeTail.RingBound false α ρ (C*(τ^2*|Real.log τ|^2))
            (fun x => ρ^2*BridgeTail.graphCurv false g x) ∧
          ∀ x ∈ BridgeTail.ringP false ρ, 2*ρ ≤ ‖x‖ → ∀ (χ : ℝ → ℝ) (a k b c : ℝ),
            fullInterpolant χ a k b c ρ (curry B) gap (h.outer hu hu1 i) sign (x.re,x.im) = g x := by
  obtain ⟨ε₀,r₀,K,hε₀,hr₀,hK,data⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  obtain ⟨δm,hδm,mark⟩ := full_endpoint
  obtain ⟨δs,hδs,source⟩ := full_source
  obtain ⟨C₁,δw,h₁,hδw,wide⟩ := wide_full_gap γ b ha ha1 hε₀ hr₀
  obtain ⟨Kr,hKr,ringB⟩ := middle_ring_norm_full (r₀ := r₀) ha ha1 hK
  obtain ⟨δo,Co,hδo,hCo,outerM⟩ := BridgeTail.outer_matching false ha ha1 hK.le hr₀ 3 4
  let N := max 2 (max K K₀)
  have n1 : 2 ≤ N := le_max_left _ _
  have n2 : K ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have n4 : K₀ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Ci,hCi,plateau⟩ := full_plateau hc he hs hn hm (by linarith : 1 ≤ N) hr₀ ha ha1
  obtain ⟨δh,hδh,height⟩ := full_outer_height
  obtain ⟨εg,hεg,gapeq⟩ := full_gap_eq
  obtain ⟨σ,hσ,_,seam⟩ := matched_seam_gap γ b
  let m := min (min (min ε₀ r₀) (min δm δs)) (min (min δw δo) (min δh (min εg σ)))
  have hm0 : 0 < m := by unfold m; positivity
  have hmm : m ≤ ε₀ ∧ m ≤ r₀ ∧ m ≤ δm ∧ m ≤ δs ∧ m ≤ δw ∧ m ≤ δo ∧ m ≤ δh ∧ m ≤ εg ∧ m ≤ σ := by
    have h := le_refl m
    simp only [m,le_min_iff] at h
    tauto
  obtain ⟨m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉⟩ := hmm
  let P := 1+C₁+Kr+K+Co*C₁
  have hCC : 0 ≤ Co*C₁ := mul_nonneg hCo h₁.le
  have hP : 1 ≤ P := by unfold P; linarith
  obtain ⟨κ,hκ,κ₁,κ₂,κP⟩ := annulus_scale (m := m/10) (by positivity) hP
  have p₁ := κP C₁ (by unfold P; linarith)
  have p₂ := κP Kr (by unfold P; linarith)
  have p₃ := κP K (by unfold P; linarith)
  have p₄ := κP (Co*C₁) (by unfold P; linarith)
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨Ci+Co*C₁^2,by positivity,?_⟩
  filter_upwards [data,win,wide,seam,reference_weights γ b,matched_centres γ b,high_centres one_pos,
    waist_eventually gp plateau,waist_eventually gp (root_log_small hκ),
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d data win wide seam wts hts high plateau small hd hd1 F hF z hz u A τ ρ hu hu1 h i B gap hdata sign hsg
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨hv,_,_,_,hp,_,_,_,_,_,_,hsep,ctrl,diff⟩ := win F hF z hz
  obtain ⟨t₁,t₂,t₃⟩ := small _ hv
  change ρ ≤ κ at t₁; change ρ*|Real.log τ| ≤ κ at t₂; change 1 ≤ |Real.log τ| at t₃
  let p := (A.fullPole i).val
  have hh := hts F hF z hz
  obtain ⟨up,_,Lp⟩ := high p.1 (hh i)
  have ρ1 : ρ ≤ 1/100 := t₁.trans κ₁
  have ρm : ρ ≤ m/1000 := by linarith only [t₁.trans κ₂]
  -- the middle graph and the wide gap
  obtain ⟨B',k,eB,mid,sv,native⟩ := data τ ht (by change ρ ≤ _; linarith) A hp hh hsep K₀ i B gap hdata
  obtain ⟨q,hq⟩ := source hu hu1 p up Lp (32*ρ) (by positivity) (by linarith)
  have mB := middle_linear mid hr₀
  have base : AuxGraph.BaseJets 6 K r₀ (fun x : EPlane => B' (x 0,x 1)) := middle_base mid hr₀
  have hq' (x : ℂ) (hx : ‖x‖ < 32*ρ) : physicalProjectedCoordinates p (q x) = (x.re,x.im) ∧
      ‖cylinderPoleCoordinates p (q x)‖ ≤ 128*ρ :=
    ⟨(hq x hx).1,(hq x hx).2.1.le.trans (by linarith only)⟩
  obtain ⟨mu,nu⟩ := wide F hF z hz i q (fun x hx => ⟨(hq' x hx).1,(hq' x hx).2.trans (by linarith)⟩)
    B' native
  have geq := gapeq d hd hd1 τ ht (by change ρ ≤ _; linarith) A α K₀ i B gap hdata (hp i) B' q eB hq'
  let uu : ℂ → ℝ := fun x => fullBaseDensity B' (x.re,x.im)*finiteDoublingField τ d A (q x)
  let ψ := complexPlaneIsometry
  let Bt : EPlane → ℝ := fun x => B' (x 0,x 1)
  let vt : EPlane → ℝ := fun x => sign*uu (ψ.symm x)
  have re0 (x : EPlane) : (ψ.symm x).re = x 0 := by simp [ψ,complexPlaneIsometry]
  have im0 (x : EPlane) : (ψ.symm x).im = x 1 := by simp [ψ,complexPlaneIsometry]
  let ε := C₁*(τ*|Real.log τ|)
  have hε : 0 < ε := by unfold ε; positivity
  have εeq : ε = C₁*(ρ*|Real.log τ|)*ρ := by unfold ε; rw [← ρ2]; ring
  have ε₁ : ε ≤ (m/10/100)*ρ ∧ ε ≤ (1/100)*ρ := by
    have : C₁*(ρ*|Real.log τ|) ≤ C₁*κ := mul_le_mul_of_nonneg_left t₂ h₁.le
    rw [εeq]
    exact ⟨mul_le_mul_of_nonneg_right (this.trans p₁.1) hρ.le,
      mul_le_mul_of_nonneg_right (this.trans p₁.2) hρ.le⟩
  have Kρ : K*ρ ≤ m/10/100 ∧ K*ρ ≤ 1/100 :=
    ⟨(mul_le_mul_of_nonneg_left t₁ hK.le).trans p₃.1,(mul_le_mul_of_nonneg_left t₁ hK.le).trans p₃.2⟩
  -- a point of the plane and its preimage
  have pt (x : EPlane) (hx : ‖x‖ < 32*ρ) :
      let Y := AuxGraph.emb x (Bt x)
      AuxGraph.chart false (fullFrameAt hu hu1 p) Y = annulusCylinderPosition u (q (ψ.symm x)) ∧
      AuxGraph.normal false (fullFrameAt hu hu1 p) Y (AuxGraph.grad Bt x) =
        articleAnnulusCylinderNormal u (q (ψ.symm x)) ∧
      ∀ s f : ℝ, AuxGraph.scalar false Y (AuxGraph.grad Bt x) (s*(fullBaseDensity B' (x 0,x 1)*f)) =
        s*f := by
    have nx : ‖ψ.symm x‖ < 32*ρ := by rw [ψ.symm.norm_map]; exact hx
    obtain ⟨a₁,a₂⟩ := hq' _ nx
    rw [re0,im0] at a₁
    exact mark hu hu1 p ε₀ r₀ B' mid.smooth native (q (ψ.symm x)) (by linarith) (by linarith) x a₁ (by
      rw [mem_ball_zero_iff]; exact (planeCoords_norm x).trans_lt (by linarith))
  have uD := AuxGraph.domain_unique false ρ
  have mvt : MemScaledHolder (AuxGraph.domain false ρ) 4 α ρ vt := mu.const_smul uD sign
  have nvt : scaledHolderNorm (AuxGraph.domain false ρ) 4 α ρ vt ≤ ε := by
    refine (scaledHolderNorm_smul _ uD mu sign).le.trans ?_
    rw [Real.norm_eq_abs,hsg,one_mul]; exact nu
  have svt : ∀ x ∈ AuxGraph.domain false ρ, (false = true → 0 < x.ofLp 0) → ContDiffAt ℝ ∞ vt x := by
    intro x hx _
    have hn : ‖ψ.symm x‖ = ‖x‖ := ψ.symm.norm_map x
    have hx1 := hx.1
    have hx2 := hx.2.1
    have sB : ContDiffAt ℝ ∞ B' ((ψ.symm x).re,(ψ.symm x).im) :=
      mid.smooth.contDiffAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff]; exact (sup_le _).trans_lt (by rw [hn]; linarith)))
    have hne (k) : q (ψ.symm x) ≠ seamPole A k := by
      intro e
      by_cases hk : Sum.inl i = k
      · subst hk
        have a₁ := (hq' (ψ.symm x) (by rw [hn]; linarith)).1
        have e' : q (ψ.symm x) = p := e
        rw [e'] at a₁
        unfold physicalProjectedCoordinates at a₁
        rw [cylinderPoleCoordinates_self] at a₁
        replace a₁ : (0 : Plane) = ((ψ.symm x).re,(ψ.symm x).im) := by
          rw [← a₁]
          exact ((congrArg (annulusRadius u p.1 • ·)
            (physicalRadiusNormalizedCoordinates_zero p.1)).trans (smul_zero _)).symm
        have r := congrArg Prod.fst a₁
        have j := congrArg Prod.snd a₁
        have : ψ.symm x = 0 := Complex.ext r.symm j.symm
        rw [this,norm_zero] at hn
        linarith
      · have R0 : 8*(32*ρ+32*(K*ρ)) < σ := by linarith [Kρ.1]
        have dj := gap_ambient_disjoint hd hd1 (seam F hF z hz).1 R0 hk
        have fd := (frame_distance hu hu1 p _ x _ (pt x (by linarith)).1).2
        have b := mB (x 0,x 1) (by
          rw [mem_ball_zero_iff]; exact (planeCoords_norm x).trans_lt (by linarith))
        have b' : |Bt x| ≤ K*(16*ρ) := b.trans
          (mul_le_mul_of_nonneg_left ((planeCoords_norm x).trans hx2.le) hK.le)
        have Kp : 0 ≤ K*ρ := by positivity
        have g₁ : centreDistance (seamPole A (Sum.inl i)) (q (ψ.symm x)) ≤ 32*ρ+32*(K*ρ) := by
          change centreDistance p (q (ψ.symm x)) ≤ _
          linarith
        have g₂ : centreDistance (seamPole A k) (q (ψ.symm x)) ≤ 32*ρ+32*(K*ρ) := by
          rw [e]
          unfold centreDistance
          rw [dist_self]
          positivity
        exact disjoint_left.mp dj g₁ g₂
    have := full_wide_smooth hd hd1 A hp τ p q B' (ψ.symm x)
      (hq _ (by rw [hn]; linarith)).2.2 hne sB
    exact contDiffAt_const.mul (this.comp x ψ.symm.contDiff.contDiffAt)
  let G : ℂ → ℝ := fun z => pull B' z+sign*uu z
  have eG : (fun z : ℂ => Bt (ψ z)+vt (ψ z)) = G := by
    ext z
    simp only [vt,G,LinearIsometryEquiv.symm_apply_apply]
    rfl
  -- the size of the plateau graph
  have eR : ψ ⁻¹' AuxGraph.ring false ρ = matchingRing false ρ := by
    ext z
    simp [AuxGraph.ring,matchingRing,closedAnnulus]
  have uR := AuxGraph.ring_unique false hρ
  have sub : AuxGraph.ring false ρ ⊆ AuxGraph.domain false ρ := fun x hx =>
    ⟨by linarith [hx.1],by linarith [hx.2.1],hx.2.2⟩
  have uM := matching_unique false hρ
  have mvr := (memScaledHolder_isometry_iff ψ _ uR vt 4 α ρ).mpr (memScaledHolder_subset uR uD sub mvt)
  have nvr := (scaledHolderNorm_isometry ψ _ uR vt 4 α ρ (memScaledHolder_subset uR uD sub mvt)).trans_le
    ((scaledHolderNorm_subset_le uR uD sub mvt).trans nvt)
  rw [eR] at mvr nvr
  obtain ⟨mBr,nBr⟩ := ringB k 0 0 B' mid ρ hρ (by linarith) (by linarith)
  have mG : MemScaledHolder (matchingRing false ρ) 4 α ρ G := by rw [← eG]; exact mBr.add mvr uM
  have nG : scaledHolderNorm (matchingRing false ρ) 4 α ρ G ≤ ρ/2 := by
    rw [← eG]
    refine (scaledHolderNorm_add_le uM mBr mvr).trans ((add_le_add nBr nvr).trans ?_)
    have h₀ : Kr*ρ ≤ 1/100 := (mul_le_mul_of_nonneg_left t₁ hKr).trans p₂.2
    have h₂ : Kr*ρ^2 ≤ 1/100*ρ := by
      rw [pow_two,← mul_assoc]; exact mul_le_mul_of_nonneg_right h₀ hρ.le
    linarith only [h₂,ε₁.2,hρ]
  -- its curvature
  obtain ⟨hp',haτ,hβ,_,_,_,_,_,_,hgap,_⟩ := hdata
  have hw := ((wts F hF z hz).1 i).1
  change 0 < τ*A.fullWeight i at hp'
  have hτa : τ ≤ N*(τ*A.fullWeight i) := by
    have h₁ := mul_le_mul_of_nonneg_left hw ht.le
    have h₂ := mul_le_mul_of_nonneg_right n1 hp'.le
    linarith only [h₁,h₂]
  have rb := plateau _ hv (τ*A.fullWeight i) _ _ k 0 0 B' gap hp' hτa
    (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
    (hβ.trans (mul_le_mul_of_nonneg_right n4 hp'.le)) (middleGraph_mono n2 mid) sv
    (fullGapEstimate_mono n4 hp' hgap) sign hsg
  have hopen := BridgeTail.ringP_open false hρ
  have rG : BridgeTail.RingBound false α ρ (Ci*(τ^2*|Real.log τ|^2))
      (fun x => ρ^2*BridgeTail.graphCurv false G x) := by
    rw [zero_mul,add_zero] at rb
    refine ringBound_congr_full (fun x hx => ?_) rb
    refine congrArg (ρ^2*·) (graphCurv_germ_full ?_)
    filter_upwards [hopen.mem_nhds hx] with y hy
    change pull B' y+sign*pull gap y = pull B' y+sign*uu y
    rw [geq y hy]
  have main := outerM (fullFrameAt hu hu1 p) (fullFrameAt_centre hu hu1 p) Bt base (fun h => by simp at h) vt
    ρ ε (Ci*(τ^2*|Real.log τ|^2)) hρ (by linarith) hε
    (ε₁.1.trans (mul_le_mul_of_nonneg_right (by linarith) hρ.le)) mvt nvt svt
  dsimp only at main
  rw [show (fun z : ℂ => Bt (complexPlaneIsometry z)+vt (complexPlaneIsometry z)) = G from eG] at main
  obtain ⟨w,sg,bg,_,pts⟩ := main mG nG rG
  have eH (y : ℂ) : Bt (ψ y)+vt (ψ y) = G y := congrFun eG y
  refine ⟨_,sg,BridgeTail.RingBound.weaken hρ (le_of_eq ?_) bg,?_⟩
  · unfold ε; ring
  intro x hx hx2 χ a k' b' c'
  have xr : ψ x ∈ AuxGraph.ring false ρ := by
    change x ∈ ψ ⁻¹' AuxGraph.ring false ρ
    rw [eR]; exact ⟨hx.1.le,hx.2.1.le⟩
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; unfold articlePregluingRadiusSq; ring
  have eplate : articlePregluingPlateauGraph sign (uncurry (curry B)) gap (x.re,x.im) = G x := by
    have : ((x.re,x.im) : Plane) ∈ closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx.2.1.le
    unfold articlePregluingPlateauGraph
    rw [uncurry_curry,eB this]
    change B' _+sign*pull gap x = pull B' x+sign*uu x
    rw [geq x hx]; rfl
  have three : fullInterpolant χ a k' b' c' ρ (curry B) gap (h.outer hu hu1 i) sign (x.re,x.im) =
      articlePregluingGraphBlend (3*ρ) (4*ρ)
        (articlePregluingPlateauGraph sign (uncurry (curry B)) gap) (h.outer hu hu1 i sign) (x.re,x.im) := by
    unfold fullInterpolant articlePregluingThreeStageInterpolation
    refine articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ ?_
    rw [esq]
    exact pow_le_pow_left₀ (by positivity) hx2 2
  rw [three,physicalPregluingBlend_eq]
  rcases le_or_gt ‖x‖ (3*ρ) with h3 | h3
  · have hsq : articlePregluingRadiusSq (x.re,x.im) ≤ (3*ρ)^2 := by
      rw [esq]; exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ hsq,
      articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ hsq,eplate]
  have eout : h.outer hu hu1 i sign (x.re,x.im) = G x+w (ψ x) := by
    obtain ⟨x₀,x₁,x₂,x₃,_,iff⟩ := pts (ψ x) xr
    have E := (iff x₀ x₂ x₃ fun h => by simp at h).mpr rfl
    have co : Co*ε ≤ 1/100 := by
      have h₂ : ε ≤ C₁*κ := by
        rw [εeq]
        refine (mul_le_of_le_one_right (by positivity) (by linarith)).trans
          (mul_le_mul_of_nonneg_left t₂ h₁.le)
      calc Co*ε ≤ Co*(C₁*κ) := mul_le_mul_of_nonneg_left h₂ hCo
        _ = Co*C₁*κ := by ring
        _ ≤ 1/100 := p₄.2
    obtain ⟨c₁,c₂,c₃⟩ := pt x₀ (by linarith)
    have ev : vt x₀ = sign*(fullBaseDensity B' (x₀ 0,x₀ 1)*
        finiteDoublingField τ d A (q (ψ.symm x₀))) := by
      simp only [vt,uu,re0,im0]
    have c₃' := c₃ sign (finiteDoublingField τ d A (q (ψ.symm x₀)))
    rw [← ev] at c₃'
    let i' : Fin 2 := if sign < 0 then 0 else 1
    have ei (q) : doublingSheets τ d A i' q = sign*finiteDoublingField τ d A q := by
      rcases (abs_eq (by norm_num)).mp hsg with s | s
      · simp [i',doublingSheets,s]
      · simp [i',doublingSheets,s]
    have hy : (((ψ x) 0,(ψ x) 1) : Plane) ∈ fullAnnulus ρ := ring_annulus hρ hx
    obtain ⟨f₁,f₂⟩ := frame_distance hu hu1 p _ x₀ _ c₁
    have bx : |Bt x₀| ≤ 5*ρ := by
      have b := base.zeroth (x := x₀) (by rw [mem_ball_zero_iff]; linarith)
      have n5 : ‖x₀‖ ≤ 5*ρ := by linarith
      calc |Bt x₀| ≤ K*‖x₀‖^2 := b
        _ ≤ K*(5*ρ)^2 := by gcongr
        _ = 25*(K*ρ)*ρ := by ring
        _ ≤ 5*ρ := mul_le_mul_of_nonneg_right (by linarith only [Kρ.2]) hρ.le
    have shell : q (ψ.symm x₀) ∈ fullShell p ρ := ⟨by linarith,by linarith⟩
    have res := height hu hu1 (critical_neck_lower hd hd1) ht (by change ρ ≤ _; linarith) ctrl diff h i' i
      (ψ x) hy _ shell (Bt (ψ x)+vt (ψ x)+w (ψ x)) (by
        rw [ei]
        rw [c₁,c₂,c₃'] at E
        exact E)
    rw [eH] at res
    exact res
  unfold articlePregluingGraphBlend
  rw [eplate,eout]
  change _ = articlePregluingRadialWeight (3*ρ) (4*ρ) (x.re,x.im)*G x+
    (1-articlePregluingRadialWeight (3*ρ) (4*ρ) (x.re,x.im))*(Bt (ψ x)+vt (ψ x)+w (ψ x))
  rw [eH]

end SteklovLean.Realization.Finite.InitialError

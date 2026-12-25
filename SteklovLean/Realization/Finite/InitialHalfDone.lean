module

public import SteklovLean.Realization.Finite.InitialHalfAnnulus
public import SteklovLean.Realization.Finite.InitialHalfOuter
public import SteklovLean.Realization.Finite.InitialHalfPlateau
public import SteklovLean.Realization.Finite.InitialHalfSmooth
public import SteklovLean.Realization.Finite.InitialHalfWide
public import SteklovLean.Realization.Finite.OuterMatching

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The outer matching annulus at the half centres of the doubling: assembly
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder ForceBallField
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- The numerical smallness used on the annulus: every constant times `κ` is below every threshold. -/
theorem annulus_scale {m P : ℝ} (hm : 0 < m) (hP : 1 ≤ P) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/100 ∧ κ ≤ m/100 ∧ ∀ X, X ≤ P → X*κ ≤ m/100 ∧ X*κ ≤ 1/100 := by
  have h0 : 0 < P := by linarith
  refine ⟨min m 1/(100*P),by positivity,?_,?_,fun X hX => ⟨?_,?_⟩⟩
  · rw [div_le_iff₀ (by positivity)]; linarith [min_le_right m 1]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [min_le_left m 1]
  · calc X*(min m 1/(100*P)) ≤ P*(min m 1/(100*P)) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = min m 1/100 := by field_simp
      _ ≤ m/100 := by linarith [min_le_left m 1]
  · calc X*(min m 1/(100*P)) ≤ P*(min m 1/(100*P)) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ = min m 1/100 := by field_simp
      _ ≤ 1/100 := by linarith [min_le_right m 1]

/-- Both `√τ` and `√τ |log τ|` are eventually small, and `|log τ| ≥ 1`. -/
theorem root_log_small {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.sqrt τ ≤ κ ∧ Real.sqrt τ*|Real.log τ| ≤ κ ∧ 1 ≤ |Real.log τ| := by
  have h₁ : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
      |>.tendsto
  have h₂ : Tendsto (fun t => Real.log t * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow] using tendsto_log_mul_rpow_nhdsGT_zero (r := 1/2) (by norm_num)
  filter_upwards [h₁.eventually_lt_const hκ,h₂.abs.eventually_lt_const (show |(0:ℝ)| < κ by simpa),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ a b c
  refine ⟨a.le,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg τ),mul_comm] at b; exact b.le
  · rw [abs_of_nonpos (by linarith)]; linarith

/-- **The outer matching annulus at a half centre**, for every configuration whose half gap has the size `C₁ τ |log τ|`
on the wide annulus. -/
theorem half_outer_core {U V : Type} [Fintype U] [Fintype V] {χ₀ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ₀) (he : ∀ x, χ₀ (-x) = χ₀ x)
    (hs : tsupport χ₀ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ₀ x) (hm : 0 < forceMass χ₀) {G α L r : ℝ}
    (hg : 0 < G) (hL : 0 < L) (ha : 0 < α) (ha1 : α < 1) (hr : 0 < r) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ C₁ : ℝ, 0 < C₁ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u₀ : ℝ, u₀ ≤ -G →
      let τ := finiteDoublingWaistScale u₀ d
      let ρ := Real.sqrt τ
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
        (∀ i, Real.artanh (realizationCriticalParameter d)+1 ≤ ((A.fullPole i).1.1 : ℝ)) → separateShells A τ →
        ∀ (h : collarAtlas A τ d r) (j : V) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
        forcedHalfData A τ d α L j B v → wideHalfGap A τ α r₀ C₁ j → ∀ sign : ℝ, |sign| = 1 →
        ∃ g : ℂ → ℝ, BridgeTail.ringJet true ρ g ∧
          BridgeTail.RingBound true α ρ (C*(τ^2*|Real.log τ|^2))
            (fun x => ρ^2*BridgeTail.graphCurv true g x) ∧
          ∀ x ∈ BridgeTail.ringP true ρ, 2*ρ ≤ ‖x‖ → ∀ (χ : ℝ → ℝ) (a k c : ℝ),
            interpolant χ a k c ρ B (gapPlane v) (h.outerData j) sign (x.re,x.im) = g x := by
  obtain ⟨ε₀,r₀,K,hε₀,hr₀,hK,data⟩ := doubling_half_data ha ha1
  refine ⟨r₀,hr₀,fun C₁ h₁ => ?_⟩
  obtain ⟨δe,hδe,her,edge⟩ := marked_edge hK.le hr₀
  obtain ⟨δm,hδm,_,mark⟩ := mark_endpoint hK.le hr₀
  obtain ⟨εs,hεs,smooth⟩ := wide_smooth
  obtain ⟨Kr,hKr,ringB⟩ := middle_ring_norm (r₀ := r₀) ha ha1 hK
  obtain ⟨δo,Co,hδo,hCo,outerM⟩ := BridgeTail.outer_matching true ha ha1 hK.le hδe 3 4
  let N := max 1 (max K L)
  have n1 : 1 ≤ N := le_max_left _ _
  have n2 : K ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have n4 : L ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Ci,hCi,plateau⟩ := half_plateau hc he hs hn hm n1 hr₀ ha ha1
  obtain ⟨δh,hδh,height⟩ := outer_height (U := U) (V := V) hr
  obtain ⟨εl,hεl,lin⟩ := mark_linear (m := 1/50) (by norm_num) (by norm_num)
  obtain ⟨εg,hεg,gapeq⟩ := half_gap_eq
  let m := min (min (min ε₀ r₀) (min δe δm)) (min (min εs δo) (min δh (min εl εg)))
  have hm0 : 0 < m := by unfold m; positivity
  have hmm : m ≤ ε₀ ∧ m ≤ r₀ ∧ m ≤ δe ∧ m ≤ δm ∧ m ≤ εs ∧ m ≤ δo ∧ m ≤ δh ∧ m ≤ εl ∧ m ≤ εg := by
    have h := le_refl m
    simp only [m,le_min_iff] at h
    tauto
  obtain ⟨m₁,m₂,m₃,m₄,m₅,m₆,m₇,m₈,m₉⟩ := hmm
  let P := 1+C₁+Kr+K+Co*C₁
  have hP : 1 ≤ P := by unfold P; nlinarith [mul_nonneg hCo h₁.le]
  have hCC : 0 ≤ Co*C₁ := mul_nonneg hCo h₁.le
  obtain ⟨κ,hκ,κ₁,κ₂,κP⟩ := annulus_scale hm0 hP
  have p₁ := κP C₁ (by unfold P; linarith)
  have p₂ := κP Kr (by unfold P; linarith)
  have p₃ := κP K (by unfold P; linarith)
  have p₄ := κP (Co*C₁) (by unfold P; linarith)
  refine ⟨Ci+Co*C₁^2,by positivity,?_⟩
  filter_upwards [waist_eventually hg plateau,waist_eventually hg (root_log_small hκ),
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d plateau small hd hd1 w₀ hv τ ρ A hp hsep h j B v hdata wide sign hsg
  change 0 < d at hd
  let c := realizationCriticalParameter d
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have hc0 : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  obtain ⟨t₁,t₂,t₃⟩ := small _ hv
  change ρ ≤ κ at t₁; change ρ*|Real.log τ| ≤ κ at t₂; change 1 ≤ |Real.log τ| at t₃
  let φ : Real.Angle := A.boundaryAngle j
  -- the middle graph and the wide gap
  obtain ⟨B',k,eB,mid,sv,native⟩ := data d hd hd1.le τ ht (by change ρ ≤ _; linarith) A hp L j B v hdata
  obtain ⟨W,hW,wideB⟩ := wide
  obtain ⟨mu,nu⟩ := wideB B' native
  have geq := gapeq d hd hd1.le τ ht (by change ρ ≤ _; linarith) A α L j B v hdata B' W eB hW
  let u : ℂ → ℝ := fun ξ => heightGraphAreaDensity (pull B') ξ*
    finiteDoublingVerticalHalfGapPullback φ.toReal τ d A (W (ξ.re,ξ.im))
  let ψ := complexPlaneIsometry
  let Bt : EPlane → ℝ := fun x => B' (x 0,x 1)
  let vt : EPlane → ℝ := fun x => sign*u (ψ.symm x)
  let ε := C₁*(τ*|Real.log τ|)
  have hε : 0 < ε := by unfold ε; positivity
  have εeq : ε = C₁*(ρ*|Real.log τ|)*ρ := by unfold ε; rw [← ρ2]; ring
  have ε₁ : ε ≤ (m/100)*ρ ∧ ε ≤ (1/100)*ρ := by
    have : C₁*(ρ*|Real.log τ|) ≤ C₁*κ := mul_le_mul_of_nonneg_left t₂ h₁.le
    rw [εeq]
    exact ⟨mul_le_mul_of_nonneg_right (this.trans p₁.1) hρ.le,
      mul_le_mul_of_nonneg_right (this.trans p₁.2) hρ.le⟩
  have ρ1 : ρ ≤ 1/100 := t₁.trans κ₁
  have ρm : ρ ≤ m/100 := t₁.trans κ₂
  have uD := AuxGraph.domain_unique true ρ
  have mvt : MemScaledHolder (AuxGraph.domain true ρ) 4 α ρ vt := mu.const_smul uD sign
  have nvt : scaledHolderNorm (AuxGraph.domain true ρ) 4 α ρ vt ≤ ε := by
    refine (scaledHolderNorm_smul _ uD mu sign).le.trans ?_
    rw [Real.norm_eq_abs,hsg,one_mul]; exact nu
  have base : AuxGraph.BaseJets 6 K δe Bt := baseJets_mono (middle_base mid hr₀) her
  have flat : AuxGraph.EdgeFlat δe Bt := edge d hd hd1.le φ B' mid.smooth (middle_linear mid hr₀) native
  have svt : ∀ x ∈ AuxGraph.domain true ρ, (true = true → 0 < x.ofLp 0) → ContDiffAt ℝ ∞ vt x := by
    intro x hx hx0
    have hn : ‖ψ.symm x‖ = ‖x‖ := ψ.symm.norm_map x
    have hre : (ψ.symm x).re = x 0 := by simp [ψ,complexPlaneIsometry]
    have hx2 := hx.2.1
    have sB : ContDiffAt ℝ ∞ B' ((ψ.symm x).re,(ψ.symm x).im) :=
      mid.smooth.contDiffAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff]; exact (sup_le _).trans_lt (by rw [hn]; linarith)))
    have := smooth d hd hd1.le A hp φ τ (32*ρ) B' W (by linarith) hW (ψ.symm x)
      (by rw [hn]; linarith) (by rw [hre]; exact hx0 rfl) sB
    exact contDiffAt_const.mul (this.comp x ψ.symm.contDiff.contDiffAt)
  let G : ℂ → ℝ := fun z => pull B' z+sign*u z
  have eG : (fun z : ℂ => Bt (ψ z)+vt (ψ z)) = G := by
    ext z
    simp only [vt,G,LinearIsometryEquiv.symm_apply_apply]
    rfl
  -- the size of the plateau graph
  have eR : ψ ⁻¹' AuxGraph.ring true ρ = matchingRing true ρ := by
    ext z
    have nψ : ‖ψ z‖ = ‖z‖ := ψ.norm_map z
    have f0 : (ψ z).ofLp 0 = z.re := rfl
    simp [AuxGraph.ring,matchingRing,complexHalfAnnulus,closedAnnulus,nψ,f0,and_assoc]
  have uR := AuxGraph.ring_unique true hρ
  have sub : AuxGraph.ring true ρ ⊆ AuxGraph.domain true ρ := fun x hx =>
    ⟨by linarith [hx.1],by linarith [hx.2.1],hx.2.2⟩
  have uM := matching_unique true hρ
  have mvr := (memScaledHolder_isometry_iff ψ _ uR vt 4 α ρ).mpr (memScaledHolder_subset uR uD sub mvt)
  have nvr := (scaledHolderNorm_isometry ψ _ uR vt 4 α ρ (memScaledHolder_subset uR uD sub mvt)).trans_le
    ((scaledHolderNorm_subset_le uR uD sub mvt).trans nvt)
  rw [eR] at mvr nvr
  obtain ⟨mBr,nBr⟩ := ringB k 0 0 B' mid ρ hρ (by linarith) (by linarith)
  have mG : MemScaledHolder (matchingRing true ρ) 4 α ρ G := by rw [← eG]; exact mBr.add mvr uM
  have nG : scaledHolderNorm (matchingRing true ρ) 4 α ρ G ≤ ρ/2 := by
    rw [← eG]
    refine (scaledHolderNorm_add_le uM mBr mvr).trans ((add_le_add nBr nvr).trans ?_)
    have h₀ : Kr*ρ ≤ 1/100 := (mul_le_mul_of_nonneg_left t₁ hKr).trans p₂.2
    have h₂ : Kr*ρ^2 ≤ 1/100*ρ := by
      rw [pow_two,← mul_assoc]; exact mul_le_mul_of_nonneg_right h₀ hρ.le
    linarith only [h₂,ε₁.2,hρ]
  -- its curvature
  obtain ⟨hp',hτa,haτ,hβ,_,_,_,_,_,hgap,_⟩ := hdata
  have rb := plateau _ hv (τ*A.boundaryWeight j) _ k 0 0 B' v hp'
    (hτa.trans (mul_le_mul_of_nonneg_right n4 hp'.le)) (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
    (hβ.trans (mul_le_mul_of_nonneg_right n4 hp'.le)) (middleGraph_mono n2 mid) sv
    (halfGapEstimate_mono n4 hp' hgap) sign hsg
  have hopen := BridgeTail.ringP_open true hρ
  have rG : BridgeTail.RingBound true α ρ (Ci*(τ^2*|Real.log τ|^2))
      (fun x => ρ^2*BridgeTail.graphCurv true G x) := by
    rw [zero_mul,add_zero] at rb
    refine ringBound_congr (fun x hx => ?_) rb
    refine congrArg (ρ^2*·) (graphCurv_germ ?_)
    filter_upwards [hopen.mem_nhds hx] with y hy
    change pull B' y+sign*v y = pull B' y+sign*u y
    rw [geq y hy]
  have main := outerM (markFrameAt c φ.toReal) (markFrameAt_centre c φ.toReal) Bt base (fun _ => flat) vt
    ρ ε (Ci*(τ^2*|Real.log τ|^2)) hρ (by linarith) hε
    (ε₁.1.trans (mul_le_mul_of_nonneg_right (by linarith) hρ.le)) mvt nvt svt
  dsimp only at main
  rw [show (fun z : ℂ => Bt (complexPlaneIsometry z)+vt (complexPlaneIsometry z)) = G from eG] at main
  obtain ⟨w,sg,bg,wb,pts⟩ := main mG nG rG
  have eH (y : ℂ) : Bt (ψ y)+vt (ψ y) = G y := congrFun eG y
  refine ⟨_,sg,BridgeTail.RingBound.weaken hρ (le_of_eq ?_) bg,?_⟩
  · unfold ε; ring
  intro x hx hx2 χ a k' c'
  have xr : ψ x ∈ AuxGraph.ring true ρ := by
    change x ∈ ψ ⁻¹' AuxGraph.ring true ρ
    rw [eR]; exact ⟨⟨hx.1.le,hx.2.1.le⟩,(hx.2.2 rfl).le⟩
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; unfold articlePregluingRadiusSq; ring
  have eplate : articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re,x.im) = G x := by
    have : ((x.re,x.im) : Plane) ∈ closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx.2.1.le
    unfold articlePregluingPlateauGraph
    rw [eB this]
    change B' _+sign*v x = pull B' x+sign*u x
    rw [geq x hx]; rfl
  have three : interpolant χ a k' c' ρ B (gapPlane v) (h.outerData j) sign (x.re,x.im) =
      articlePregluingGraphBlend (3*ρ) (4*ρ)
        (articlePregluingPlateauGraph sign (uncurry B) (gapPlane v)) (h.outerData j sign) (x.re,x.im) := by
    unfold interpolant articlePregluingThreeStageInterpolation
    refine articlePregluingGraphBlend_eq_outer hρ.le (by linarith) _ _ _ ?_
    rw [esq]
    exact pow_le_pow_left₀ (by positivity) hx2 2
  rw [three,physicalPregluingBlend_eq]
  rcases le_or_gt ‖x‖ (3*ρ) with h3 | h3
  · have hsq : articlePregluingRadiusSq (x.re,x.im) ≤ (3*ρ)^2 := by
      rw [esq]; exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    rw [articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ hsq,
      articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ hsq,eplate]
  have eout : h.outerData j sign (x.re,x.im) = G x+w (ψ x) := by
    obtain ⟨x₀,x₁,x₂,x₃,x₄,iff⟩ := pts (ψ x) xr
    have E := (iff x₀ x₂ x₃ fun _ => (x₄ (by trivial)).1).mpr rfl
    have co : Co*ε ≤ 1/100 := by
      have h₂ : ε ≤ C₁*κ := by
        rw [εeq]
        refine (mul_le_of_le_one_right (by positivity) (by linarith)).trans
          (mul_le_mul_of_nonneg_left t₂ h₁.le)
      calc Co*ε ≤ Co*(C₁*κ) := mul_le_mul_of_nonneg_left h₂ hCo
        _ = Co*C₁*κ := by ring
        _ ≤ 1/100 := p₄.2
    have dist0 : ‖x₀-ψ x‖ ≤ ρ/100 := x₁.trans ((mul_le_mul_of_nonneg_right co hρ.le).trans (by linarith only))
    have re0 : (ψ.symm x₀).re = x₀ 0 := by simp [ψ,complexPlaneIsometry]
    have im0 : (ψ.symm x₀).im = x₀ 1 := by simp [ψ,complexPlaneIsometry]
    have np0 : ‖((x₀ 0,x₀ 1) : Plane)‖ ≤ ‖x₀‖ := planeCoords_norm x₀
    let w₀ := W (x₀ 0,x₀ 1)
    obtain ⟨q₁,q₂,q₃⟩ := hW (x₀ 0,x₀ 1) (by linarith) (x₄ (by trivial)).1
    have nw : ‖w₀‖ ≤ 18*ρ := by change ‖W _‖ ≤ _; linarith
    obtain ⟨c₁,c₂,c₃⟩ := mark d hd hd1.le φ B' mid.smooth (middle_linear mid hr₀) native x₀
      (by linarith) w₀ q₂ q₁ q₃
    have ev : vt x₀ = sign*(heightGraphAreaDensity (pull B') (complexPlaneIsometry.symm x₀)*
        finiteDoublingVerticalHalfGapPullback φ.toReal τ d A w₀) := by
      simp only [vt,u,re0,im0]
      rfl
    have vb : |vt x₀| ≤ ε := by
      have hx₀ : x₀ ∈ AuxGraph.domain true ρ := ⟨by linarith,by linarith,fun _ => (x₄ (by trivial)).1⟩
      have h := (AuxGraph.holder_bounds mvt nvt).1 0 (Nat.zero_le _) x₀ hx₀
      rwa [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at h
    have c₃' := c₃ A τ sign
    rw [← ev] at c₃'
    have small₀ : |Bt x₀| ≤ 1/10 := by
      have h := middle_linear mid hr₀ (x₀ 0,x₀ 1) (by rw [mem_ball_zero_iff]; linarith)
      have h' : K*‖((x₀ 0,x₀ 1) : Plane)‖ ≤ K*(5*ρ) :=
        mul_le_mul_of_nonneg_left (by linarith) hK.le
      have : K*ρ ≤ 1/100 := (mul_le_mul_of_nonneg_left t₁ hK.le).trans p₃.2
      exact h.trans (by linarith)
    have hden := denom_quarter (Y := AuxGraph.emb x₀ (Bt x₀)) (by
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]
      linarith)
    have fb : |sign*finiteDoublingField τ d A (collarSource c φ (c • w₀))| ≤ δh := by
      rw [← c₃']
      unfold AuxGraph.scalar
      have hN : 1 ≤ Real.sqrt (1+‖AuxGraph.grad Bt x₀‖^2) := Real.one_le_sqrt.mpr (by
        linarith [sq_nonneg ‖AuxGraph.grad Bt x₀‖])
      have hD : 1/4 ≤ AuxGraph.den true (AuxGraph.emb x₀ (Bt x₀))*
          Real.sqrt (1+‖AuxGraph.grad Bt x₀‖^2) := by
        have := mul_le_mul hden hN zero_le_one (by linarith only [hden])
        rwa [mul_one] at this
      rw [abs_div,abs_of_pos (by linarith : 0 < _*Real.sqrt (1+‖AuxGraph.grad Bt x₀‖^2)),
        div_le_iff₀ (by linarith)]
      have : ε ≤ m/100 := ε₁.1.trans (mul_le_of_le_one_right (by positivity) (by linarith only [ρ1]))
      have h₂ := mul_le_mul_of_nonneg_left hD hδh.le
      linarith only [h₂,this,vb,m₇,hδh]
    let i : Fin 2 := if sign < 0 then 0 else 1
    have ei (q) : doublingSheets τ d A i q = sign*finiteDoublingField τ d A q := by
      rcases (abs_eq (by norm_num)).mp hsg with s | s
      · simp [i,doublingSheets,s]
      · simp [i,doublingSheets,s]
    have hy : (((ψ x) 0,(ψ x) 1) : Plane) ∈ halfAnnulus ρ := by
      have e : physicalRadiusFlatDisplacement ((ψ x) 0,(ψ x) 1) = ‖x‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl
      exact ⟨(hx.2.2 rfl).le,by rw [e]; exact h3.le,by rw [e]; exact hx.2.1.le⟩
    have hbox : c • w₀ ∈ halfBox ((ψ x) 0,(ψ x) 1) (ρ/2) := by
      refine ⟨mul_nonneg hc0.1.le q₃,?_⟩
      have l := lin d hd hd1.le φ w₀ (by rw [mem_ball_zero_iff]; linarith)
      rw [show nativeBoundaryHorizontal _ φ.toReal w₀ = _ from q₁,norm_sub_rev] at l
      have l₂ : ‖((x₀ 0,x₀ 1) : Plane)-((ψ x) 0,(ψ x) 1)‖ ≤ ‖x₀-ψ x‖ := planeCoords_norm (x₀-ψ x)
      have l₃ := norm_sub_le_norm_sub_add_norm_sub (c • w₀) ((x₀ 0,x₀ 1) : Plane) ((ψ x) 0,(ψ x) 1)
      change ‖c • w₀-(x₀ 0,x₀ 1)‖ ≤ _ at l
      linarith
    have hH : |Bt (ψ x)+vt (ψ x)+w (ψ x)| ≤ 1/2 := by
      have a₁ : |Bt (ψ x)| ≤ 1/10 := by
        have h := middle_linear mid hr₀ (x.re,x.im) (by
          rw [mem_ball_zero_iff]; exact (sup_le x).trans_lt (by linarith [hx.2.1]))
        have h' : K*‖((x.re,x.im) : Plane)‖ ≤ K*(4*ρ) :=
          mul_le_mul_of_nonneg_left ((sup_le x).trans hx.2.1.le) hK.le
        have : K*ρ ≤ 1/100 := (mul_le_mul_of_nonneg_left t₁ hK.le).trans p₃.2
        exact h.trans (by linarith)
      have a₂ : |vt (ψ x)| ≤ 1/100 := by
        have h := (AuxGraph.holder_bounds mvt nvt).1 0 (Nat.zero_le _) (ψ x) (sub xr)
        rw [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at h
        linarith [ε₁.2]
      have a₃ : |w (ψ x)| ≤ 1/100 := (wb _ xr).trans (by
        rw [pow_two,← mul_assoc]
        exact (mul_le_mul co (show ε ≤ 1 by linarith only [ε₁.2,ρ1]) hε.le (by norm_num)).trans (by norm_num))
      have := abs_add_three (Bt (ψ x)) (vt (ψ x)) (w (ψ x))
      linarith
    have res := height hd hd1.le ht (by change ρ ≤ _; linarith) A hsep h i j (ψ x) hy w₀ q₃ hbox
      (by rw [ei]; exact fb) (Bt (ψ x)+vt (ψ x)+w (ψ x)) hH (by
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

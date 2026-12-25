module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Embedding.CollarInner
public import SteklovLean.Realization.Embedding.OuterSize
public import SteklovLean.Realization.Finite.ArticleMatchedOriented
public import SteklovLean.Realization.Finite.InitialHalfDone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The outer collars of the actual half bridges of the doubling. The identification of the outer sheet with a vertical
graph follows `half_outer_core`; the conclusion keeps the size of the height. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ScaledHolder
open SteklovLean.Realization.Finite.ForceBallField
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- **The outer collar of an actual half bridge of the doubling.** On `2√τ ≤ |x| ≤ 4√τ` the interpolant has
two derivatives of scaled size `C τ |log τ|`, up to the edge. The hypotheses are those of `half_outer_core`. -/
theorem half_outer_size {U V : Type} [Fintype U] [Fintype V] {χ₀ : ℝ → ℝ}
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
        ∃ g : ℂ → ℝ, RingSize true ρ (C*(τ*|Real.log τ|)) g ∧
          (∀ x ∈ matchingRing true ρ, |g x-(B x.re x.im+sign*v x)| ≤ C*(τ*|Real.log τ|)^2) ∧
          ∀ x ∈ matchingRing true ρ, 2*ρ ≤ ‖x‖ → ∀ (χ : ℝ → ℝ) (a k c : ℝ),
            interpolant χ a k c ρ B (gapPlane v) (h.outerData j) sign (x.re,x.im) = g x := by
  obtain ⟨ε₀,r₀,K,hε₀,hr₀,hK,data⟩ := doubling_half_data ha ha1
  refine ⟨r₀,hr₀,fun C₁ h₁ => ?_⟩
  obtain ⟨δe,hδe,her,edge⟩ := marked_edge hK.le hr₀
  obtain ⟨δm,hδm,_,mark⟩ := mark_endpoint hK.le hr₀
  obtain ⟨Kr,hKr,ringB⟩ := middle_ring_norm (r₀ := r₀) ha ha1 hK
  obtain ⟨δo,Co,hδo,hCo,outerM⟩ := outer_matching_size_base true ha ha1 hK.le hδe 3 4
  let N := 1+K+28*L
  have n1 : 1 ≤ N := by unfold N; linarith
  have n2 : K ≤ N := by unfold N; linarith
  have n4 : L ≤ N := by unfold N; linarith
  have n5 : 28*L ≤ N := by unfold N; linarith
  obtain ⟨Ci,hCi,plateau⟩ := inner_blend_size hc he hs hn hm true n1 hr₀ ha ha1
  obtain ⟨δh,hδh,height⟩ := outer_height (U := U) (V := V) hr
  obtain ⟨εl,hεl,lin⟩ := mark_linear (m := 1/50) (by norm_num) (by norm_num)
  obtain ⟨εg,hεg,gapeq⟩ := half_gap_eq
  let m := min (min (min ε₀ r₀) (min δe δm)) (min δo (min δh (min εl εg)))
  have hm0 : 0 < m := by unfold m; positivity
  have hmm : m ≤ ε₀ ∧ m ≤ r₀ ∧ m ≤ δe ∧ m ≤ δm ∧ m ≤ δo ∧ m ≤ δh ∧ m ≤ εl ∧ m ≤ εg := by
    have h := le_refl m
    simp only [m,le_min_iff] at h
    tauto
  obtain ⟨m₁,m₂,m₃,m₄,m₆,m₇,m₈,m₉⟩ := hmm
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
  -- its size
  obtain ⟨hp',hτa,haτ,hβ,_,_,_,_,_,hgap,_⟩ := hdata
  obtain ⟨mQ,nQ⟩ := BridgeTail.half_gap_ring ht hL.le hp' ha ha1 hgap
  obtain ⟨_,_,⟨mv,nv⟩,_⟩ := plateau _ hv (τ*A.boundaryWeight j) 0 _ k 0 0 B' v hp'
    (hτa.trans (mul_le_mul_of_nonneg_right n4 hp'.le)) (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
    (by rw [abs_zero,zero_add]; exact hβ.trans (mul_le_mul_of_nonneg_right n4 hp'.le))
    (middleGraph_mono n2 mid) mQ (nQ.trans (mul_le_mul_of_nonneg_right n5 (by positivity))) sign hsg
  have eV : EqOn (fun x : ℂ => pull B' x+sign*v x) G (matchingRing true ρ) :=
    ring_eqOn hρ mv.2.2.2.1.continuousOn mG.2.2.2.1.continuousOn fun y hy => by
      change pull B' y+sign*v y = pull B' y+sign*u y
      rw [geq y hy]
  have rG : RingSize true ρ (Ci*(τ*|Real.log τ|)) G :=
    (RingSize.of_holder (by norm_num) hρ mv nv).congr eV.symm
  have main := outerM (markFrameAt c φ.toReal) (markFrameAt_centre c φ.toReal) Bt base (fun _ => flat) vt
    ρ ε (Ci*(τ*|Real.log τ|)) hρ (by linarith)
    (ε₁.1.trans (mul_le_mul_of_nonneg_right (by linarith) hρ.le)) mvt nvt
  dsimp only at main
  rw [show (fun z : ℂ => Bt (complexPlaneIsometry z)+vt (complexPlaneIsometry z)) = G from eG] at main
  obtain ⟨w,bg,wb,pts⟩ := main rG
  have eH (y : ℂ) : Bt (ψ y)+vt (ψ y) = G y := congrFun eG y
  have eplate (x : ℂ) (hx : x ∈ matchingRing true ρ) :
      articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re,x.im) = G x := by
    have : ((x.re,x.im) : Plane) ∈ closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx.1.2
    unfold articlePregluingPlateauGraph
    rw [eB this]
    exact eV hx
  refine ⟨_,bg.mono hρ ?_,fun x hx => ?_,?_⟩
  · have t0 : 0 ≤ τ*|Real.log τ| := by positivity
    have t4 : τ*|Real.log τ| ≤ 1 := by
      rw [show τ*|Real.log τ| = ρ*(ρ*|Real.log τ|) by rw [← mul_assoc,ρ2]]
      exact mul_le_one₀ (by linarith only [ρ1]) (by positivity) (by linarith only [t₂,κ₁])
    have t5 : (τ*|Real.log τ|)^2 ≤ τ*|Real.log τ| := by
      rw [sq]; exact mul_le_of_le_one_left t0 t4
    have := mul_le_mul_of_nonneg_left t5 (by positivity : 0 ≤ Co*C₁^2)
    unfold ε
    linarith only [this]
  · have xr : ψ x ∈ AuxGraph.ring true ρ := by
      change x ∈ ψ ⁻¹' AuxGraph.ring true ρ
      rw [eR]; exact hx
    have e₁ : B x.re x.im+sign*v x = G x := eplate x hx
    obtain ⟨h0,h1⟩ := articlePregluingRadialWeight_mem_Icc (r₀ := 3*ρ) (r₁ := 4*ρ) (x.re,x.im)
    have e₂ : physicalPregluingBlend (3*ρ) (4*ρ) G (fun z => Bt (complexPlaneIsometry z)+
        vt (complexPlaneIsometry z)+w (complexPlaneIsometry z)) x-G x =
        (1-articlePregluingRadialWeight (3*ρ) (4*ρ) (x.re,x.im))*w (ψ x) := by
      rw [physicalPregluingBlend_eq]
      change articlePregluingRadialWeight (3*ρ) (4*ρ) (x.re,x.im)*G x+
        (1-articlePregluingRadialWeight (3*ρ) (4*ρ) (x.re,x.im))*(Bt (ψ x)+vt (ψ x)+w (ψ x))-G x = _
      rw [eH]; ring
    rw [e₁,e₂,abs_mul,abs_of_nonneg (by linarith)]
    have b₁ := wb _ xr
    have b₂ : Co*ε^2 = Co*C₁^2*(τ*|Real.log τ|)^2 := by unfold ε; ring
    have b₃ := mul_le_of_le_one_left (abs_nonneg (w (ψ x)))
      (by linarith : 1-articlePregluingRadialWeight (3*ρ) (4*ρ) (x.re,x.im) ≤ 1)
    have b₄ : 0 ≤ Ci*(τ*|Real.log τ|)^2 := by positivity
    have b₅ : (Ci+Co*C₁^2)*(τ*|Real.log τ|)^2 = Ci*(τ*|Real.log τ|)^2+Co*C₁^2*(τ*|Real.log τ|)^2 := by ring
    rw [b₅]
    linarith only [b₁,b₂,b₃,b₄]
  intro x hx hx2 χ a k' c'
  have xr : ψ x ∈ AuxGraph.ring true ρ := by
    change x ∈ ψ ⁻¹' AuxGraph.ring true ρ
    rw [eR]; exact hx
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; unfold articlePregluingRadiusSq; ring
  have eplate := eplate x hx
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
      exact ⟨hx.2,by rw [e]; exact h3.le,by rw [e]; exact hx.1.2⟩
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
          rw [mem_ball_zero_iff]; exact (sup_le x).trans_lt (by linarith [hx.1.2]))
        have h' : K*‖((x.re,x.im) : Plane)‖ ≤ K*(4*ρ) :=
          mul_le_mul_of_nonneg_left ((sup_le x).trans hx.1.2) hK.le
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

/-- **The outer collars at the half centres of the reference doubling.** -/
theorem doubling_half_outer_size (γ b : ℕ) [NeZero γ] [NeZero b] {χ₀ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ₀) (he : ∀ x, χ₀ (-x) = χ₀ x)
    (hs : tsupport χ₀ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ₀ x) (hm : 0 < forceMass χ₀) {α L r : ℝ}
    (hL : 0 < L) (ha : 0 < α) (ha1 : α < 1) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let ρ := Real.sqrt τ
      ∀ (h : collarAtlas A τ d r) (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
        forcedHalfData A τ d α L j B v → ∀ sign : ℝ, |sign| = 1 →
        ∃ g : ℂ → ℝ, RingSize true ρ (C*(τ*|Real.log τ|)) g ∧
          (∀ x ∈ matchingRing true ρ, |g x-(B x.re x.im+sign*v x)| ≤ C*(τ*|Real.log τ|)^2) ∧
          ∀ x ∈ matchingRing true ρ, 2*ρ ≤ ‖x‖ → ∀ (χ : ℝ → ℝ) (a k c : ℝ),
            interpolant χ a k c ρ B (gapPlane v) (h.outerData j) sign (x.re,x.im) = g x := by
  obtain ⟨r₀,hr₀,core⟩ := half_outer_size (U := ZMod γ) (V := ZMod b) hc he hs hn hm
    (half_pos (doublingSourceGamma_pos γ b)) hL ha ha1 hr
  obtain ⟨C₁,h₁,wide⟩ := wide_half_gap γ b ha ha1 hr₀
  obtain ⟨C,hC,core⟩ := core C₁ h₁
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [core,wide,win] with d core wide win F hF z hz A τ ρ h j B v hdata
  obtain ⟨hv,_,_,_,hp,_,_,_,_,_,_,hsep,_⟩ := win F hF z hz
  exact core _ hv A hp hsep h j B v hdata (wide F hF z hz j)

/-- **The outer collars of the doubling without full bridges**, `γ = 0`. -/
theorem genusZero_half_outer_size (b : ℕ) [NeZero b] {χ₀ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ₀) (he : ∀ x, χ₀ (-x) = χ₀ x)
    (hs : tsupport χ₀ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ₀ x) (hm : 0 < forceMass χ₀) {α L r : ℝ}
    (hL : 0 < L) (ha : 0 < α) (ha1 : α < 1) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let ρ := Real.sqrt τ
      ∀ (h : collarAtlas A τ d r) (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ),
        forcedHalfData A τ d α L j B v → ∀ sign : ℝ, |sign| = 1 →
        ∃ g : ℂ → ℝ, RingSize true ρ (C*(τ*|Real.log τ|)) g ∧
          (∀ x ∈ matchingRing true ρ, |g x-(B x.re x.im+sign*v x)| ≤ C*(τ*|Real.log τ|)^2) ∧
          ∀ x ∈ matchingRing true ρ, 2*ρ ≤ ‖x‖ → ∀ (χ : ℝ → ℝ) (a k c : ℝ),
            interpolant χ a k c ρ B (gapPlane v) (h.outerData j) sign (x.re,x.im) = g x := by
  obtain ⟨r₀,hr₀,core⟩ := half_outer_size (U := Fin 0) (V := ZMod b) hc he hs hn hm
    (genusZeroGamma_pos b) hL ha ha1 hr
  obtain ⟨C₁,h₁,wide⟩ := genusZero_wide_gap b ha ha1 hr₀
  obtain ⟨C,hC,core⟩ := core C₁ h₁
  refine ⟨C,hC,?_⟩
  filter_upwards [core,wide,genusZero_rimIncidence b] with d core wide rim A τ ρ h j B v hdata
  exact core _ le_rfl A (fun k => Fin.elim0 k) rim.1 h j B v hdata (wide j)

end SteklovLean.Realization.Embedding

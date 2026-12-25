module

public import SteklovLean.Realization.Embedding.CollarInner
public import SteklovLean.Realization.Embedding.OuterSize
public import SteklovLean.Realization.Finite.InitialFullDone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The outer collars of the actual full bridges of the doubling. The identification of the outer sheet with a vertical
graph follows `doubling_full_outer`; the conclusion keeps the size of the height. -/
noncomputable section
open Set Filter Metric Function Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ScaledHolder
open SteklovLean.Realization.Finite.ForceBallField
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- **The outer collar of an actual full bridge of the doubling.** On `2√τ ≤ |x| ≤ 4√τ` the interpolant has
two derivatives of scaled size `C τ |log τ|`, and it differs from the plateau by at most `C (τ |log τ|)²`. The hypotheses are those of `doubling_full_outer`. -/
theorem doubling_full_outer_size (γ b : ℕ) [NeZero γ] [NeZero b] {χ₀ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ₀) (he : ∀ x, χ₀ (-x) = χ₀ x)
    (hs : tsupport χ₀ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ₀ x) (hm : 0 < forceMass χ₀) {α K₀ : ℝ}
    (hK₀ : 0 ≤ K₀) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let ρ := Real.sqrt τ
      ∀ (hu : 0 < u) (hu1 : u < 1) (h : fullGraphs A τ d) (i : ZMod γ) (B gap : Plane → ℝ),
        fullMatchedData A τ d α K₀ i B gap → ∀ sign : ℝ, |sign| = 1 →
        ∃ g : ℂ → ℝ, RingSize false ρ (C*(τ*|Real.log τ|)) g ∧
          (∀ x ∈ matchingRing false ρ,
            |g x-articlePregluingPlateauGraph sign B gap (x.re,x.im)| ≤ C*(τ*|Real.log τ|)^2) ∧
          ∀ x ∈ matchingRing false ρ, 2*ρ ≤ ‖x‖ → ∀ (χ : ℝ → ℝ) (a k b c : ℝ),
            fullInterpolant χ a k b c ρ (curry B) gap (h.outer hu hu1 i) sign (x.re,x.im) = g x := by
  obtain ⟨ε₀,r₀,K,hε₀,hr₀,hK,data⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  obtain ⟨δm,hδm,mark⟩ := full_endpoint
  obtain ⟨δs,hδs,source⟩ := full_source
  obtain ⟨C₁,δw,h₁,hδw,wide⟩ := wide_full_gap γ b ha ha1 hε₀ hr₀
  obtain ⟨Kr,hKr,ringB⟩ := middle_ring_norm_full (r₀ := r₀) ha ha1 hK
  obtain ⟨δo,Co,hδo,hCo,outerM⟩ := outer_matching_size_base false ha ha1 hK.le hr₀ 3 4
  let N := 2+K+196*K₀
  have n1 : 2 ≤ N := by unfold N; linarith
  have n2 : K ≤ N := by unfold N; linarith
  have n4 : K₀ ≤ N := by unfold N; linarith
  have n5 : 196*K₀ ≤ N := by unfold N; linarith
  obtain ⟨Ci,hCi,plateau⟩ := inner_blend_size hc he hs hn hm false (by linarith : 1 ≤ N) hr₀ ha ha1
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
  -- its size
  obtain ⟨hp',haτ,hβ,_,_,_,_,_,_,hgap,_⟩ := hdata
  have hw := ((wts F hF z hz).1 i).1
  change 0 < τ*A.fullWeight i at hp'
  have hτa : τ ≤ N*(τ*A.fullWeight i) := by
    have h₁ := mul_le_mul_of_nonneg_left hw ht.le
    have h₂ := mul_le_mul_of_nonneg_right n1 hp'.le
    linarith only [h₁,h₂]
  obtain ⟨mQ,nQ⟩ := BridgeTail.full_gap_ring ht hK₀ hp' ha ha1 hgap
  obtain ⟨_,_,⟨mv,nv⟩,_⟩ := plateau _ hv (τ*A.fullWeight i) _ _ k 0 0 B' (pull gap) hp' hτa
    (haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le))
    (hβ.trans (mul_le_mul_of_nonneg_right n4 hp'.le))
    (middleGraph_mono n2 mid) mQ (nQ.trans (mul_le_mul_of_nonneg_right n5 (by positivity))) sign hsg
  have eV : EqOn (fun x : ℂ => pull B' x+sign*pull gap x) G (matchingRing false ρ) :=
    ring_eqOn hρ mv.2.2.2.1.continuousOn mG.2.2.2.1.continuousOn fun y hy => by
      change pull B' y+sign*pull gap y = pull B' y+sign*uu y
      rw [geq y hy]
  have rG : RingSize false ρ (Ci*(τ*|Real.log τ|)) G :=
    (RingSize.of_holder (by norm_num) hρ mv nv).congr eV.symm
  have main := outerM (fullFrameAt hu hu1 p) (fullFrameAt_centre hu hu1 p) Bt base (fun h => by simp at h) vt
    ρ ε (Ci*(τ*|Real.log τ|)) hρ (by linarith)
    (ε₁.1.trans (mul_le_mul_of_nonneg_right (by linarith) hρ.le)) mvt nvt
  dsimp only at main
  rw [show (fun z : ℂ => Bt (complexPlaneIsometry z)+vt (complexPlaneIsometry z)) = G from eG] at main
  obtain ⟨w,bg,wb,pts⟩ := main rG
  have eH (y : ℂ) : Bt (ψ y)+vt (ψ y) = G y := congrFun eG y
  have eplate (x : ℂ) (hx : x ∈ matchingRing false ρ) :
      articlePregluingPlateauGraph sign (uncurry (curry B)) gap (x.re,x.im) = G x := by
    have : ((x.re,x.im) : Plane) ∈ closedBall (0:Plane) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx.2
    unfold articlePregluingPlateauGraph
    rw [uncurry_curry,eB this]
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
  · have xr : ψ x ∈ AuxGraph.ring false ρ := by
      change x ∈ ψ ⁻¹' AuxGraph.ring false ρ
      rw [eR]; exact hx
    have e₁ := eplate x hx
    rw [uncurry_curry] at e₁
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
  intro x hx hx2 χ a k' b' c'
  have eplate := eplate x hx
  have xr : ψ x ∈ AuxGraph.ring false ρ := by
    change x ∈ ψ ⁻¹' AuxGraph.ring false ρ
    rw [eR]; exact hx
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; unfold articlePregluingRadiusSq; ring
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
    have hy : (((ψ x) 0,(ψ x) 1) : Plane) ∈ fullAnnulus ρ := by
      have e : articlePregluingRadiusSq ((ψ x) 0,(ψ x) 1) = ‖x‖^2 := esq
      change articlePregluingRadiusSq _ ∈ Icc _ _
      rw [e]
      exact ⟨pow_le_pow_left₀ hρ.le hx.1 2,pow_le_pow_left₀ (norm_nonneg _) hx.2 2⟩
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

end SteklovLean.Realization.Embedding

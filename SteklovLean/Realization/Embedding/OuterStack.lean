module

public import SteklovLean.Realization.Embedding.CollarInner
public import SteklovLean.Realization.Embedding.OuterSize
public import SteklovLean.Realization.Finite.InitialStackOuter

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The outer collars of the actual half bridges of the stacking. The identification of the outer
sheets with vertical graphs follows `stacking_half_outer_at`; the conclusion keeps the
size of the height. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ScaledHolder
open SteklovLean.Realization.Finite.BridgeTail
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- The size of the interpolants of a half bridge on `2√τ ≤ |x| ≤ 4√τ`, up to the edge, and their distance
from the plateau graphs. -/
def halfOuterSize (C τ : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (O : ℝ → Plane → ℝ) : Prop :=
  let ρ := Real.sqrt τ
  ∀ sign : ℝ, |sign| = 1 → ∃ g : ℂ → ℝ, RingSize true ρ (C*(τ*|Real.log τ|)) g ∧
    (∀ x ∈ matchingRing true ρ, |g x-(B x.re x.im+sign*v x)| ≤ C*(τ*|Real.log τ|)^2) ∧
    ∀ x ∈ matchingRing true ρ, 2*ρ ≤ ‖x‖ → ∀ (χ : ℝ → ℝ) (a k c : ℝ),
      interpolant χ a k c ρ B (gapPlane v) O sign (x.re,x.im) = g x

/-- **The outer collars of the actual half bridges of the stacking**, at the marks of one interface. -/
theorem stacking_half_outer_size_at {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ)
    (i : Fin (m+1)) {χ₀ : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ χ₀) (he : ∀ x, χ₀ (-x) = χ₀ x)
    (hs : tsupport χ₀ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ₀ x) (hm : 0 < forceMass χ₀) {q C d α : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hC : 0 < C) (hd : 0 < d) (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A r₀ : ℝ, 0 < A → 0 < r₀ → ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (z : StackingNormalizedHeightInput n m),
        z.1 = 1/|Real.log τ| → ‖z.2.2‖ < C → stackingPhaseMetricSeparated n m v z.2.1 d →
        stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
        let β := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
          (stackingPhysicalHeightOffset n m v z) |Real.log τ|
        let a := stackingPhysicalAngle n m v z
        let s := stackingPhysicalWaist n m v q τ z
        let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s β
        let ρ := Real.sqrt τ
        (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
          stackingHeightResidual (m+2) (stackingHeightSourceCount n) a s β (i.val+1) j = 0) →
        ∀ j : Fin (n i.val+1),
        let k := i.val+1
        let gap := stackGap W (m+2) a s β k j
        ∀ (ψ : middlePoles (stackingHeightSourceCount n) k → ℝ) (X : Plane → Plane) (B : ℝ → ℝ → ℝ),
          middleLifts a k (m+2) (show AddCircle (2*Real.pi) from a k j) ψ →
          (∀ l, ψ l ∈ Icc (min d 3) (2*Real.pi - min d 3)) →
          (∀ y ∈ ball (0:Plane) r₀, ‖X y‖ < κ ∧
            middleSurface W (((stackMiddle a u k j,stackMiddleSlope a u k j),
              ((β k + β (k+1))/2,(middleWeight s k (m+2),ψ))),X y) = (y,uncurry B y)) →
          halfInnerData A r₀ τ (s k j) (stackGapSlope (m+2) a s β k j) α B gap →
          ∀ (O : ℝ → Plane → ℝ) (g₁ g₂ : Plane → stackCylinder),
            stackSheetGraph (a k j) (stackMiddle a u k j) (stackMiddleSlope a u k j) ρ (u k)
              (stackBase a (m+2) ρ k) g₁ (O (-1)) →
            stackSheetGraph (a k j) (stackMiddle a u k j) (stackMiddleSlope a u k j) ρ (u (k+1))
              (stackBase a (m+2) ρ (k+1)) g₂ (O 1) →
          halfOuterSize C' τ B gap O := by
  let J := middlePoles (stackingHeightSourceCount n) (i.val+1)
  have hd' : 0 < min d 3 := lt_min hd (by norm_num)
  have hu' : 2*Real.pi-min d 3 < 2*Real.pi := by linarith
  obtain ⟨rc,Kc,κc,Cc,hrc,hKc,hκc,hCc,cmp⟩ := stack_compare (J := J) hW hd' hu' ha ha1
  obtain ⟨E,hE,wide⟩ := wide_stack_gap hW n m hq hq1 hC hd ha ha1
  obtain ⟨tm,htm,mark⟩ := stacking_mark hW
  obtain ⟨κo,hκo,height⟩ := stack_outer_height n m hd
  obtain ⟨Kp,hKp,params⟩ := stack_params hW n m hd
  obtain ⟨rg,hrg,lift⟩ := stack_gap_lift hW hd
  obtain ⟨η,hη,loc⟩ := stack_local hW hd' hu'
  refine ⟨κc,hκc,fun A r₀ hA hr₀ => ?_⟩
  let N := 1+28*A
  have n1 : 1 ≤ N := by unfold N; linarith
  have n2 : A ≤ N := by unfold N; linarith
  have n5 : 28*A ≤ N := by unfold N; linarith
  obtain ⟨Kr,hKr,ringB⟩ := middle_ring_norm (r₀ := r₀) ha ha1 (zero_lt_one.trans_le n1)
  obtain ⟨Ci,hCi,plateau⟩ := inner_blend_size hc he hs hn hm true n1 hr₀ ha ha1
  let Cv := Cc+1
  have hCv : 1 ≤ Cv := by unfold Cv; linarith
  obtain ⟨δo,Co,hδo,hCo,outerM⟩ := outer_matching_size true (L := Cv) ha ha1 hKc hrc
    (by linarith) 3 4
  let e₁ := Kp+E
  have he₁ : 0 < e₁ := by unfold e₁; positivity
  let μ := min (min (min κc rc) (min δo tm)) (min (min rg η) (min (min r₀ δ) 1))
  have hμ : 0 < μ := lt_min (lt_min (lt_min hκc hrc) (lt_min hδo htm))
    (lt_min (lt_min hrg hη) (lt_min (lt_min hr₀ hW.pos) one_pos))
  have hμm : μ ≤ κc ∧ μ ≤ rc ∧ μ ≤ δo ∧ μ ≤ tm ∧ μ ≤ rg ∧ μ ≤ η ∧ μ ≤ r₀ ∧ μ ≤ δ ∧ μ ≤ 1 := by
    have h := le_refl μ
    simp only [μ,le_min_iff] at h
    tauto
  obtain ⟨μ₁,μ₂,μ₃,μ₄,μ₅,μ₆,μ₇,μ₈,μ₉⟩ := hμm
  let P := 1+Kc+Kr+(Kc+1)*(Cv*e₁)+Co*(Cv*e₁)
  have hP : 1 ≤ P := by
    unfold P
    have : 0 ≤ (Kc+1)*(Cv*e₁) := by positivity
    have : 0 ≤ Co*(Cv*e₁) := by positivity
    linarith
  refine ⟨Ci+Co*(Cv*e₁)^2,by positivity,?_⟩
  have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [wide,height,params (min κo tm) (lt_min hκo htm),plateau,
    root_small (P := P) (by linarith) (show 0 < μ/1000 by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(C+1)),self_mem_nhdsWithin,
    h0.eventually_lt_const one_pos]
    with τ wide height params plateau small hlog ht ht1
  change 0 < τ at ht
  intro v z hz1 hzC sep data β a s u ρ res j k gap ψ X B lifts hψ hX inner O g₁ g₂ S₁ S₂ sign hsg
  have logC : C+1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hzl : ‖z.2.2‖ < |Real.log τ| := by linarith
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have hi : 0 < k ∧ k < m+2 := ⟨by omega,by omega⟩
  obtain ⟨small₁,small₂⟩ := small
  change P*ρ ≤ _ at small₁; change P*(ρ*|Real.log τ|) ≤ _ at small₂
  have ρl : 0 ≤ ρ*|Real.log τ| := by positivity
  have sP (Q : ℝ) (h : Q ≤ P) : Q*ρ ≤ μ/1000 ∧ Q*(ρ*|Real.log τ|) ≤ μ/1000 :=
    ⟨(mul_le_mul_of_nonneg_right h hρ.le).trans small₁,(mul_le_mul_of_nonneg_right h ρl).trans small₂⟩
  have pos₁ : 0 ≤ (Kc+1)*(Cv*e₁) := by positivity
  have pos₂ : 0 ≤ Co*(Cv*e₁) := by positivity
  have p₁ := (sP 1 (by linarith)).1
  have p₂ := (sP Kr (by unfold P; linarith)).1
  have p₃ := (sP Kc (by unfold P; linarith)).1
  have p₄ := (sP ((Kc+1)*(Cv*e₁)) (by unfold P; linarith)).2
  have p₅ := (sP (Co*(Cv*e₁)) (by unfold P; linarith)).2
  rw [one_mul] at p₁
  -- the parameters
  obtain ⟨hM,ho,hp,jet⟩ := params v q z hq hq1.le hzl sep data k hi j
  have ho₁ := ho.trans (mul_le_mul_of_nonneg_right (min_le_left κo tm) hρ.le)
  have hp₁ := hp.trans (mul_le_mul_of_nonneg_right (min_le_left κo tm) hρ.le)
  have tρ : min κo tm*ρ < tm := by
    calc _ ≤ tm*ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le
      _ < tm := mul_lt_of_lt_one_right htm (by linarith)
  have hψ' (l) : ψ l ∈ Ioo (0:ℝ) (2*Real.pi) :=
    ⟨hd'.trans_le (hψ l).1,(hψ l).2.trans_lt (by linarith)⟩
  obtain ⟨m0,mx,my⟩ := jet ψ lifts hψ'
  let M₀ := max |(β k+β (k+1))/2| ‖middleWeight s k (m+2)‖
  have M0 : 0 ≤ M₀ := (abs_nonneg _).trans (le_max_left _ _)
  let ε₁ := e₁*(τ*|Real.log τ|)
  have tl : 0 < τ*|Real.log τ| := by
    have : 0 < |Real.log τ| := by linarith
    positivity
  have hε₁ : 0 < ε₁ := by unfold ε₁; positivity
  have ε₁eq : ε₁ = e₁*(ρ*|Real.log τ|)*ρ := by unfold ε₁; rw [← ρ2]; ring
  have Mε : M₀ ≤ ε₁ := hM.trans (mul_le_mul_of_nonneg_right (by unfold e₁; linarith) tl.le)
  have Eε : E*(τ*|Real.log τ|) ≤ ε₁ := mul_le_mul_of_nonneg_right (by unfold e₁; linarith) tl.le
  let ε := Cv*ε₁
  have hε : 0 < ε := by unfold ε; positivity
  have ε₁ε : ε₁ ≤ ε := le_mul_of_one_le_left hε₁.le hCv
  have Kε : (Kc+1)*ε ≤ μ/1000*ρ := by
    have : (Kc+1)*ε = (Kc+1)*(Cv*e₁)*(ρ*|Real.log τ|)*ρ := by unfold ε; rw [ε₁eq]; ring
    rw [this]; exact mul_le_mul_of_nonneg_right p₄ hρ.le
  have Kε0 : 0 ≤ Kc*ε := by positivity
  have ερ : ε ≤ μ/1000*ρ := by linarith
  have Kερ : Kc*M₀ ≤ μ/1000*ρ := by
    have := mul_le_mul_of_nonneg_left (Mε.trans ε₁ε) hKc
    linarith
  have ρμ : μ/1000*ρ ≤ μ/1000 := mul_le_of_le_one_right (by positivity) (by linarith)
  have Coε : Co*ε ≤ μ/1000 := by
    have : Co*ε = Co*(Cv*e₁)*(ρ*|Real.log τ|)*ρ := by unfold ε; rw [ε₁eq]; ring
    rw [this]
    exact (mul_le_mul_of_nonneg_right p₅ hρ.le).trans ρμ
  -- the two frames
  obtain ⟨X₀,B₀,graph,nj,ef,edges,reg,main⟩ := cmp ((β k+β (k+1))/2) (middleWeight s k (m+2)) ψ
    (stackMiddle a u k j) (stackMiddleSlope a u k j) hψ (by change M₀ < κc; linarith) m0 mx my
  let ψc := complexPlaneIsometry
  have symm_mk (y : EPlane) : ψc.symm y = (⟨(planeCoords y).1,(planeCoords y).2⟩ : ℂ) := by
    apply ψc.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext l; fin_cases l <;> simp [ψc,complexPlaneIsometry,planeCoords]
  let vP : Plane → ℝ := gapPlane gap
  have hv (R' : ℝ) (hR' : R' ∈ Icc (ρ/16) (8*ρ)) :
      MemScaledHolder (AuxGraph.domain true R') 4 α R' (fun y => vP (planeCoords y)) ∧
      scaledHolderNorm (AuxGraph.domain true R') 4 α R' (fun y => vP (planeCoords y)) ≤ ε₁ := by
    obtain ⟨w₁,w₂⟩ := wide v z hz1 hzC sep res i j R' hR'
    have e : (fun y : EPlane => vP (planeCoords y)) = fun y => gap (ψc.symm y) := by
      funext y; rw [symm_mk]; rfl
    rw [e]
    exact ⟨w₁,w₂.trans Eε⟩
  obtain ⟨⟨V₁,V₂⟩,V₃,V₄⟩ := main ρ ε₁ sign X (uncurry B) vP hρ (by linarith) hε₁ Mε
    (by
      have : μ/1000*ρ ≤ κc*ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      linarith) hsg
    (fun y hy => hX _ (by
      rw [mem_ball_zero_iff]; exact (planeCoords_norm y).trans_lt (by linarith [hy.2.1]))) hv
  let mH : Plane → ℝ := fun x => middleHeight W (((β k+β (k+1))/2,(middleWeight s k (m+2),ψ)),x)
  let Bt : EPlane → ℝ := fun y => B₀ (planeCoords y)
  let V : EPlane → ℝ := movedScalar W X₀ B₀ (fun x => mH x+sign*vP x)
  let G : EPlane → ℝ := fun y => uncurry B (planeCoords y)+sign*vP (planeCoords y)
  let g : ℂ → ℝ := fun z => pull (uncurry B) z+sign*gap z
  have pcψ (z : ℂ) : planeCoords (ψc z) = (z.re,z.im) := by
    simp [ψc,complexPlaneIsometry,planeCoords]
  have eG : (fun z : ℂ => G (ψc z)) = g := by
    funext z
    simp only [G,pcψ]
    rfl
  have eGx (z : ℂ) : G (ψc z) = g z := congrFun eG z
  -- the change of the horizontal coordinate is small
  have Cε : Cc*M₀ ≤ μ/1000*ρ := by
    have h₁ := mul_le_mul_of_nonneg_left Mε hCc
    have h₂ : Cc*ε₁ ≤ ε := mul_le_mul_of_nonneg_right (by unfold Cv; linarith) hε₁.le
    linarith
  have sz (x : Plane) (hx : ‖x‖ < 20*ρ) : x ∈ ball (0:Plane) rc ∧ ‖X₀ x-x‖ ≤ μ/1000*ρ ∧
      ‖X₀ x‖ ≤ ‖x‖+μ/1000*ρ := by
    have h : x ∈ ball (0:Plane) rc := by rw [mem_ball_zero_iff]; linarith
    have h₁ := (reg x h).2.2.1.trans Cε
    exact ⟨h,h₁,by linarith [norm_sub_norm_le (X₀ x) x]⟩
  -- smoothness inside the annulus
  have gsm (x : Plane) (x0 : 0 < x.1) (hx : ‖x‖ < rg) : ContDiffAt ℝ ∞ vP x := by
    obtain ⟨G',hG,eG'⟩ := lift n m v z s β sep k hi j x x0.le
      (fun h => x0.ne' (congrArg Prod.fst h)) hx
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [eG',continuous_fst.continuousAt.eventually_const_lt x0] with y h h'
    exact h h'.le
  obtain ⟨⟨k',t',mid⟩,ha',h1,h2,h3,hv',sv⟩ := inner
  have mid' := middleGraph_weaken n2 (mul_le_mul_of_nonneg_right n2 (sq_nonneg (τ*|Real.log τ|)))
    (mid α ha ha1)
  -- the plateau graph
  have uD := AuxGraph.domain_unique true ρ
  have eR : ψc ⁻¹' AuxGraph.ring true ρ = matchingRing true ρ := ring_preimage
  have sub : AuxGraph.ring true ρ ⊆ AuxGraph.domain true ρ := fun x hx =>
    ⟨by linarith [hx.1],by linarith [hx.2.1],hx.2.2⟩
  obtain ⟨mQ,nQ⟩ := BridgeTail.half_gap_ring ht hA.le ha' ha ha1 hv'
  obtain ⟨_,_,⟨mg,ng⟩,_⟩ := plateau (s k j) 0 (stackGapSlope (m+2) a s β k j) k' t'
    (N*(τ*|Real.log τ|)^2) (uncurry B) gap ha' (h1.trans (mul_le_mul_of_nonneg_right n2 ha'.le))
    (h2.trans (mul_le_mul_of_nonneg_right n2 ht.le))
    (by rw [abs_zero,zero_add]; exact h3.trans (mul_le_mul_of_nonneg_right n2 ha'.le)) mid' mQ
    (nQ.trans (mul_le_mul_of_nonneg_right n5 (by positivity))) sign hsg
  have rG : RingSize true ρ (Ci*(τ*|Real.log τ|)) g := RingSize.of_holder (by norm_num) hρ mg ng
  -- the interpolation with the normal graph
  have final := outerM (cutFrameAt (a k j) (stackMiddle a u k j) (stackMiddleSlope a u k j))
    (cutFrameAt_centre _ _ _) Bt (Kc*M₀) nj (fun _ => ef) V G ρ ε
    (Ci*(τ*|Real.log τ|)) hρ (by linarith)
    (Kερ.trans (mul_le_mul_of_nonneg_right (by linarith) hρ.le))
    (ερ.trans (mul_le_mul_of_nonneg_right (by linarith) hρ.le)) V₁
    (V₂.trans (mul_le_mul_of_nonneg_right (by unfold Cv; linarith) hε₁.le)) V₃
    (V₄.trans (mul_le_mul (by unfold Cv; linarith) (pow_le_pow_left₀ hε₁.le ε₁ε 2) (sq_nonneg _)
      (by linarith)))
  dsimp only at final
  rw [show (fun z : ℂ => G (complexPlaneIsometry z)) = g from eG] at final
  obtain ⟨w,bg,wb,pts⟩ := final rG
  refine ⟨_,bg.mono hρ ?_,?_,?_⟩
  · have t4 : τ*|Real.log τ| ≤ 1 := by
      have h₁ := (sP 1 (by linarith)).2
      rw [show τ*|Real.log τ| = ρ*(ρ*|Real.log τ|) by rw [← mul_assoc,ρ2]]
      exact mul_le_one₀ (by linarith only [p₁,μ₉]) ρl (by linarith only [h₁,μ₉])
    have t5 : (τ*|Real.log τ|)^2 ≤ τ*|Real.log τ| := by
      rw [sq]; exact mul_le_of_le_one_left tl.le t4
    have h₃ : Co*ε^2 = Co*(Cv*e₁)^2*(τ*|Real.log τ|)^2 := by unfold ε ε₁; ring
    have := mul_le_mul_of_nonneg_left t5 (by positivity : 0 ≤ Co*(Cv*e₁)^2)
    rw [h₃]
    linarith only [this]
  · intro x hx
    have xr : ψc x ∈ AuxGraph.ring true ρ := by
      change x ∈ ψc ⁻¹' AuxGraph.ring true ρ
      rw [eR]; exact hx
    have h₃ : Co*ε^2 = Co*(Cv*e₁)^2*(τ*|Real.log τ|)^2 := by unfold ε ε₁; ring
    have h₄ := wb _ xr
    rw [h₃] at h₄
    obtain ⟨q₀,q₁⟩ := articlePregluingRadialWeight_mem_Icc (r₀ := 3*ρ) (r₁ := 4*ρ) (x.re,x.im)
    have e : physicalPregluingBlend (3*ρ) (4*ρ) g (fun z => g z+w (ψc z)) x-(B x.re x.im+sign*gap x) =
        (1-articlePregluingRadialWeight (3*ρ) (4*ρ) (x.re,x.im))*w (ψc x) := by
      change g x+w (ψc x)+articlePregluingRadialWeight (3*ρ) (4*ρ) (x.re,x.im)*(g x-(g x+w (ψc x)))-g x = _
      ring
    change |physicalPregluingBlend (3*ρ) (4*ρ) g (fun z => g z+w (ψc z)) x-(B x.re x.im+sign*gap x)| ≤ _
    rw [e,abs_mul,abs_of_nonneg (by linarith)]
    have h₅ : 0 ≤ Ci*(τ*|Real.log τ|)^2 := by positivity
    have h₆ := mul_le_mul_of_nonneg_right (show 1-articlePregluingRadialWeight (3*ρ) (4*ρ) (x.re,x.im) ≤ 1 by linarith)
      (abs_nonneg (w (ψc x)))
    linarith only [h₄,h₅,h₆]
  intro x hx hx2 χ a₁ k₁ c₁
  have xr : ψc x ∈ AuxGraph.ring true ρ := by
    change x ∈ ψc ⁻¹' AuxGraph.ring true ρ
    rw [eR]; exact hx
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; unfold articlePregluingRadiusSq; ring
  have eplate : articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap) (x.re,x.im) = g x := rfl
  have three : interpolant χ a₁ k₁ c₁ ρ B (gapPlane gap) O sign (x.re,x.im) =
      articlePregluingGraphBlend (3*ρ) (4*ρ)
        (articlePregluingPlateauGraph sign (uncurry B) (gapPlane gap)) (O sign) (x.re,x.im) := by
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
  have eout : O sign (x.re,x.im) = g x+w (ψc x) := by
    obtain ⟨x₀,x₁,x₂,x₃,x₄,iff⟩ := pts (ψc x) xr
    have E := (iff x₀ x₂ x₃ fun _ => (x₄ (by trivial)).1).mpr rfl
    have dist0 : ‖x₀-ψc x‖ ≤ μ/1000*ρ := x₁.trans (mul_le_mul_of_nonneg_right Coε hρ.le)
    have np0 := planeCoords_norm x₀
    have n20 : ‖planeCoords x₀‖ < 20*ρ := by linarith
    obtain ⟨b₁,b₂,b₃⟩ := sz _ n20
    obtain ⟨r₁,r₂,_,r₄⟩ := reg _ b₁
    let y₀ := X₀ (planeCoords x₀)
    have y0 : 0 ≤ y₀.1 := (edges _ b₁).1 (x₄ (by trivial)).1
    have ny : ‖y₀‖ ≤ 5*ρ := by
      have : μ/1000*ρ ≤ 1/1000*ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      change ‖X₀ _‖ ≤ _; linarith
    obtain ⟨l₁,l₂,l₃⟩ := loc y₀ (by linarith)
    have nx₀ : x₀ ∈ ball (0:EPlane) rc := by rw [mem_ball_zero_iff]; linarith
    have small₀ (y : EPlane) (hy : ‖y‖ ≤ 5*ρ) : |Bt y| ≤ μ/100 := by
      have h := nj.zeroth (x := y) (by rw [mem_ball_zero_iff]; linarith)
      have h₁ : Kc*‖y‖^2 ≤ Kc*ρ*(25*ρ) := by
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hKc
        linarith
      have h₂ : Kc*ρ*(25*ρ) ≤ μ/1000*1 := mul_le_mul p₃ (by linarith) (by positivity) (by positivity)
      have h₃ : Kc*M₀*(1+‖y‖) ≤ μ/1000*2 :=
        mul_le_mul (Kερ.trans ρμ) (by linarith) (by positivity) (by positivity)
      linarith
    have sB₀ := small₀ x₀ (by linarith)
    have dY : 0 < sphereChartDenom (AuxGraph.emb x₀ (Bt x₀)) := by
      refine sphereChartDenom_pos_of_norm_lt_one _ ((norm_add_le _ _).trans_lt ?_)
      rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]
      linarith
    obtain ⟨c₁',c₂'⟩ := mark (stackMiddle a u k j) (stackMiddleSlope a u k j) (ho.trans_lt tρ)
      (hp.trans_lt tρ) (a k j) X₀ B₀ (20*ρ) (fun z hz => by
        have hz' := mem_ball_zero_iff.mp hz
        obtain ⟨q₁,_,q₃⟩ := sz z hz'
        have : μ/1000*ρ ≤ ρ := mul_le_of_le_one_left hρ.le (by linarith)
        exact ⟨by linarith,(graph z q₁).2⟩) x₀ (by linarith) (by linarith)
      (by change |Bt x₀| < tm; linarith) (r₁.of_le (by simp)) (r₂.of_le (by simp))
    have sc := stack_scalar hW (m+2) a s β k j lifts X₀ B₀ x₀ (by change ‖y₀‖ ≤ δ; linarith) y0
      (l₁.differentiableAt (by simp)) (r₂.differentiableAt (by simp)) dY r₄ (l₃ J ((β k+β (k+1))/2)
        (middleWeight s k (m+2)) ψ hψ).1 sign
    dsimp only at sc
    let w₀ := W y₀
    have w0 : 0 ≤ w₀.1 := (hW.inverse 0 y₀ (mem_closedBall_zero_iff.mpr (by linarith))).2.2.1.mpr y0
    have E' : AnnulusGraph.ExpEndpoint
        (annulusPosition (4/5) (Real.artanh (4/5)+w₀.1) ((a k j).toReal+w₀.2))
        (annulusNormal (Real.artanh (4/5)+w₀.1) ((a k j).toReal+w₀.2))
        ((u k (collarSource (4/5) (a k j) ((4/5:ℝ) • w₀))+u (k+1) (collarSource (4/5) (a k j) ((4/5:ℝ) • w₀)))/2+
          sign*((u (k+1) (collarSource (4/5) (a k j) ((4/5:ℝ) • w₀))-
            u k (collarSource (4/5) (a k j) ((4/5:ℝ) • w₀)))/2))
        (stackFrame (a k j) (stackMiddle a u k j) (stackMiddleSlope a u k j)
          (sphereChart (AuxGraph.emb (ψc x) (G (ψc x)+w (ψc x))))) := by
      have E₁ := E
      change AnnulusGraph.ExpEndpoint (AuxGraph.chart true _ (AuxGraph.emb x₀ (Bt x₀)))
        (AuxGraph.normal true _ (AuxGraph.emb x₀ (Bt x₀)) (AuxGraph.grad Bt x₀)) _ _ at E₁
      rw [c₁',c₂'] at E₁
      rw [← sc]
      exact E₁
    have hy : (((ψc x) 0,(ψc x) 1) : Plane) ∈ halfAnnulus ρ := by
      have e : physicalRadiusFlatDisplacement ((ψc x) 0,(ψc x) 1) = ‖x‖ := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; rfl
      exact ⟨hx.2,by rw [e]; exact h3.le,by rw [e]; exact hx.1.2⟩
    have hbox : (4/5:ℝ) • w₀ ∈ halfBox ((ψc x) 0,(ψc x) 1) (ρ/2) := by
      refine ⟨mul_nonneg (by norm_num) w0,?_⟩
      have l₄ : ‖planeCoords x₀-planeCoords (ψc x)‖ ≤ ‖x₀-ψc x‖ := by
        rw [← map_sub]; exact planeCoords_norm _
      have l₅ := norm_sub_le_norm_sub_add_norm_sub ((4/5:ℝ) • w₀) y₀ (planeCoords (ψc x))
      have l₆ := norm_sub_le_norm_sub_add_norm_sub y₀ (planeCoords x₀) (planeCoords (ψc x))
      have : μ/1000*ρ ≤ 1/1000*ρ := mul_le_mul_of_nonneg_right (by linarith) hρ.le
      change ‖(4/5:ℝ) • w₀-planeCoords (ψc x)‖ ≤ _
      change ‖y₀-planeCoords x₀‖ ≤ _ at b₂
      change ‖(4/5:ℝ) • w₀-y₀‖ ≤ _ at l₂
      linarith
    have hH : |G (ψc x)+w (ψc x)| ≤ 1/2 := by
      have nψ : ‖ψc x‖ = ‖x‖ := ψc.norm_map x
      have a₁ := small₀ (ψc x) (by rw [nψ]; linarith [hx.1.2])
      have a₂ : |V (ψc x)| ≤ 1/100 := by
        have h := (AuxGraph.holder_bounds V₁ V₂).1 0 (Nat.zero_le _) (ψc x) (sub xr)
        rw [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at h
        have h₂ : Cc*ε₁ ≤ ε := mul_le_mul_of_nonneg_right (by unfold Cv; linarith) hε₁.le
        change |V (ψc x)| ≤ _ at h
        linarith
      have a₃ : |Bt (ψc x)+V (ψc x)-G (ψc x)| ≤ 1/100 := by
        have h := (AuxGraph.holder_bounds V₃ V₄).1 0 (Nat.zero_le _) (ψc x) xr
        rw [pow_zero,one_mul,norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] at h
        change |Bt (ψc x)+V (ψc x)-G (ψc x)| ≤ _ at h
        have h₂ : Cc*ε₁ ≤ ε := mul_le_mul_of_nonneg_right (by unfold Cv; linarith) hε₁.le
        have h₃ : Cc*ε₁^2 ≤ ε*1 := by
          rw [pow_two,← mul_assoc]
          exact mul_le_mul h₂ (by linarith) hε₁.le hε.le
        linarith
      have a₄ : |w (ψc x)| ≤ 1/100 := by
        have h := wb _ xr
        have h₃ : Co*ε^2 ≤ μ/1000*1 := by
          rw [pow_two,← mul_assoc]
          exact mul_le_mul Coε (by linarith) hε.le (by positivity)
        linarith
      rw [abs_le] at a₁ a₂ a₃ a₄ ⊢
      constructor <;> linarith
    have k1 : k ∈ Finset.Icc 1 (m+2) := Finset.mem_Icc.mpr ⟨hi.1,hi.2.le⟩
    have k2 : k+1 ∈ Finset.Icc 1 (m+2) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    let J₁ : stackMarks (m+2) (stackingHeightSourceCount n) k := ⟨⟨⟨k,hi.2⟩,hi.1,Or.inr rfl⟩,j⟩
    let J₂ : stackMarks (m+2) (stackingHeightSourceCount n) (k+1) := ⟨⟨⟨k,hi.2⟩,hi.1,Or.inl rfl⟩,j⟩
    rw [← eGx]
    rcases (abs_eq (by norm_num)).mp hsg with s₁ | s₁
    · rw [s₁]
      refine height v q z hq hq1.le hzl sep data (k+1) k2 J₂ _ _ ho₁ hp₁ g₂ (O 1) S₂ (ψc x) hy w₀ w0
        hbox _ hH ?_
      convert E' using 1
      rw [s₁]; ring
    · rw [s₁]
      refine height v q z hq hq1.le hzl sep data k k1 J₁ _ _ ho₁ hp₁ g₁ (O (-1)) S₁ (ψc x) hy w₀ w0
        hbox _ hH ?_
      convert E' using 1
      rw [s₁]; ring
  unfold articlePregluingGraphBlend
  rw [eplate,eout]
  rfl

/-- **The outer collars at all half centres of the stacking.** The size `κ` of the base points
depends only on the family, not on the constants `A`, `r₀` of the middle graphs. -/
theorem stacking_half_outer_size {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ)
    {q C d α : ℝ} (hq : 0 < q) (hq1 : q < 1) (hC : 0 < C) (hd : 0 < d) (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A r₀ : ℝ, 0 < A → 0 < r₀ → ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (z : StackingNormalizedHeightInput n m),
        z.1 = 1/|Real.log τ| → ‖z.2.2‖ < C → stackingPhaseMetricSeparated n m v z.2.1 d →
        stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
        let β := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
          (stackingPhysicalHeightOffset n m v z) |Real.log τ|
        let a := stackingPhysicalAngle n m v z
        let s := stackingPhysicalWaist n m v q τ z
        let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s β
        let ρ := Real.sqrt τ
        (∀ (i : Fin (m+1)) (j : Fin (n i.val+1)),
          stackingHeightResidual (m+2) (stackingHeightSourceCount n) a s β (i.val+1) j = 0) →
        ∀ k, 0 < k ∧ k < m+2 → ∀ j : Fin (stackingHeightSourceCount n k),
        let gap := stackGap W (m+2) a s β k j
        ∀ (ψ : middlePoles (stackingHeightSourceCount n) k → ℝ) (X : Plane → Plane) (B : ℝ → ℝ → ℝ),
          middleLifts a k (m+2) (show AddCircle (2*Real.pi) from a k j) ψ →
          (∀ l, ψ l ∈ Icc (min d 3) (2*Real.pi - min d 3)) →
          (∀ y ∈ ball (0:Plane) r₀, ‖X y‖ < κ ∧
            middleSurface W (((stackMiddle a u k j,stackMiddleSlope a u k j),
              ((β k + β (k+1))/2,(middleWeight s k (m+2),ψ))),X y) = (y,uncurry B y)) →
          halfInnerData A r₀ τ (s k j) (stackGapSlope (m+2) a s β k j) α B gap →
          ∀ (O : ℝ → Plane → ℝ) (g₁ g₂ : Plane → stackCylinder),
            stackSheetGraph (a k j) (stackMiddle a u k j) (stackMiddleSlope a u k j) ρ (u k)
              (stackBase a (m+2) ρ k) g₁ (O (-1)) →
            stackSheetGraph (a k j) (stackMiddle a u k j) (stackMiddleSlope a u k j) ρ (u (k+1))
              (stackBase a (m+2) ρ (k+1)) g₂ (O 1) →
          halfOuterSize C' τ B gap O := by
  obtain ⟨χ₀,hc,he,hs,hn,hm⟩ := exists_force_cutoff
  choose κ hκ H using fun i : Fin (m+1) =>
    stacking_half_outer_size_at hW n m i hc he hs hn hm hq hq1 hC hd ha ha1
  let κ₀ := Finset.univ.inf' Finset.univ_nonempty κ
  refine ⟨κ₀,(Finset.lt_inf'_iff _).mpr fun i _ => hκ i,fun A r₀ hA hr₀ => ?_⟩
  choose C' hC' E using fun i => H i A r₀ hA hr₀
  have le (i : Fin (m+1)) : C' i ≤ ∑ i, C' i :=
    Finset.single_le_sum (fun l _ => (hC' l).le) (Finset.mem_univ i)
  refine ⟨∑ i, C' i,(hC' 0).trans_le (le 0),?_⟩
  filter_upwards [eventually_all.mpr E,self_mem_nhdsWithin] with τ E ht
  intro v z hz1 hzC sep data β a s u ρ res k hk j gap ψ X B li hψ hX inner O g₁ g₂ S₁ S₂ sign hsg
  obtain ⟨i,rfl⟩ : ∃ i', k = i'+1 := ⟨k-1,by omega⟩
  let I : Fin (m+1) := ⟨i,by omega⟩
  obtain ⟨g,bg,wg,eg⟩ := E I v z hz1 hzC sep data res j ψ X B li hψ
    (fun y hy => ⟨(hX y hy).1.trans_le (Finset.inf'_le _ (Finset.mem_univ I)),(hX y hy).2⟩)
    inner O g₁ g₂ S₁ S₂ sign hsg
  change 0 < τ at ht
  exact ⟨g,bg.mono (Real.sqrt_pos.mpr ht)
    (mul_le_mul_of_nonneg_right (le I) (by positivity)),
    fun x hx => (wg x hx).trans (mul_le_mul_of_nonneg_right (le I) (sq_nonneg _)),eg⟩

end SteklovLean.Realization.Embedding

module

public import SteklovLean.Realization.Embedding.SheetBands
public import SteklovLean.Realization.Finite.ArticleStackingPatchSeparation

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The height bands of the half bridges of the stacking (first half of `lem:bands`). -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ

theorem appendRect_range {A : Type} (F G : Icc (0:ℝ) 1 × A → ExteriorAmbient)
    (h : endEdge F = startEdge G) : range (appendRect F G) = range F ∪ range G := by
  ext X
  constructor
  · rintro ⟨p,rfl⟩
    unfold appendRect
    split
    · exact .inl (mem_range_self _)
    · exact .inr (mem_range_self _)
  · rintro (⟨⟨t,φ⟩,rfl⟩|⟨⟨t,φ⟩,rfl⟩)
    · have h0 := t.property.1
      have h1 := t.property.2
      refine ⟨(⟨t.val/2,by linarith,by linarith⟩,φ),?_⟩
      unfold appendRect
      rw [ite_eq_left (by change 2*(t.val/2) ≤ 1; linarith)]
      refine congrArg F (Prod.ext (Subtype.ext ?_) rfl)
      change min (2*(t.val/2)) 1 = t.val
      rw [min_eq_left (by linarith)]
      ring
    · have h0 := t.property.1
      have h1 := t.property.2
      rcases h0.eq_or_lt with e|e
      · have e' : t = ⟨0,by simp⟩ := Subtype.ext e.symm
        rw [e']
        have h2 : G (⟨0,by simp⟩,φ) = F (⟨1,by simp⟩,φ) := (congrFun h φ).symm
        rw [h2]
        refine ⟨(⟨1/2,by norm_num,by norm_num⟩,φ),?_⟩
        unfold appendRect
        rw [ite_eq_left (by norm_num)]
        refine congrArg F (Prod.ext (Subtype.ext ?_) rfl)
        change min (2*(1/2:ℝ)) 1 = 1
        norm_num
      · refine ⟨(⟨(1+t.val)/2,by linarith,by linarith⟩,φ),?_⟩
        unfold appendRect
        rw [ite_eq_right (by change ¬ 2*((1+t.val)/2) ≤ 1; linarith)]
        refine congrArg G (Prod.ext (Subtype.ext ?_) rfl)
        change max (2*((1+t.val)/2)-1) 0 = t.val
        rw [max_eq_left (by linarith)]
        ring

theorem collarRectangle_range {ρ : ℝ} (hρ : 0 < ρ) (rev : Bool) (f : ℝ × ℝ → ℝ) :
    range (collarRectangle ρ rev f) = collarImage ρ f := by
  unfold collarImage
  rw [← radial_range hρ rev,← range_comp]
  rfl

/-- The points of a valid half bridge: the core and the two collars. -/
theorem valid_range {χ : ℝ → ℝ} {a c ρ : ℝ} {B : ℝ → ℝ → ℝ} {v : ℂ → ℝ} {outer : ℝ → Plane → ℝ}
    (h : (halfBridgeOf χ a c B v outer).valid ρ) :
    range ((halfBridgeOf χ a c B v outer).rectangle ρ) =
      extendedPatch χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c ρ B (gapPlane v)
        outer := by
  obtain ⟨⟨hc,he,hs,hn,hm⟩,⟨ha,hk,hb,hr⟩,_,_⟩ := h
  change ContDiff ℝ ∞ χ at hc
  change 0 < a at ha
  change |c| ≤ 1/24 at hb
  change a*(Real.cosh 1 + 1) ≤ ρ at hr
  let k := articleBridgeMiddleGraphTraceFreeCoefficient B
  change a*(14+3*|k|/4) ≤ 1/4 at hk
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  let f := interpolant χ a k c ρ B (gapPlane v) outer
  let F := collarRectangle ρ true (f (-1))
  let G := rectangleMap χ a k c ρ B
  let H := collarRectangle ρ false (f 1)
  have hl : endEdge F = startEdge G := by
    funext φ
    have e := (rectangle_seam hc he hs hn hm ha hk hb hr B φ ⟨0,by simp⟩ (-1)
      (.inl ⟨rfl,rfl⟩) (gapPlane v) outer).2
    simpa [endEdge,startEdge,F,G,collarRectangle,radialPoint,f] using e.symm
  have hu : endEdge G = startEdge H := by
    funext φ
    have e := (rectangle_seam hc he hs hn hm ha hk hb hr B φ ⟨1,by simp⟩ 1
      (.inr ⟨rfl,rfl⟩) (gapPlane v) outer).2
    simpa [endEdge,startEdge,H,G,collarRectangle,radialPoint,f] using e
  have eG : range G = forcedPatch χ a k c ρ B := by
    have surj := (straighten_bijective hc he hs hn hm ha hk hb hr).2
    rw [← coreMap_range,← surj.range_comp]
    rfl
  change range (appendRect (appendRect F G) H) = _
  rw [appendRect_range _ _ ((append_edges F G).2.trans hu),appendRect_range _ _ hl,eG]
  unfold F H
  rw [collarRectangle_range hρ,collarRectangle_range hρ]
  unfold extendedPatch
  change _ = forcedPatch χ a k c ρ B ∪ collarImage ρ (f 1) ∪ collarImage ρ (f (-1))
  rw [union_comm (collarImage ρ (f (-1))),union_right_comm]

/-- The middle graph is quadratically small at the centre. -/
theorem middle_quadratic {half : Bool} {α K r k t η : ℝ} {B : Plane → ℝ}
    (h : BridgeTail.MiddleGraph half α K r k t η B) {x : Plane} {e : ℝ}
    (he : e ≤ r) (hx : x ∈ ball 0 e) : |B x| ≤ K*e*‖x‖ := by
  have hs : ball (0:Plane) e ⊆ ball 0 r := ball_subset_ball he
  have he0 : 0 < e := (dist_nonneg).trans_lt (mem_ball.mp hx)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (h.jets (j := 0) (by norm_num) (hs hx))
  have cd (w : Plane) (hw : w ∈ ball (0:Plane) e) : ContDiffAt ℝ ∞ B w :=
    h.smooth.contDiffAt (isOpen_ball.mem_nhds (hs hw))
  have d2 (w : Plane) (hw : w ∈ ball (0:Plane) e) : ‖fderiv ℝ (fderiv ℝ B) w‖ ≤ K := by
    have := h.jets (j := 2) (by norm_num) (hs hw)
    rwa [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at this
  have d1 (w : Plane) (hw : w ∈ ball (0:Plane) e) : ‖fderiv ℝ B w‖ ≤ K*e := by
    have := (convex_ball (0:Plane) e).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv => ((cd v hv).fderiv_right (m := 1) (by simp)).differentiableAt (by simp))
      d2 (mem_ball_self he0) hw
    rw [h.slope,sub_zero,sub_zero] at this
    have hw' : ‖w‖ ≤ e := by simpa using (mem_ball.mp hw).le
    exact this.trans (mul_le_mul_of_nonneg_left hw' hK0)
  have := (convex_ball (0:Plane) e).norm_image_sub_le_of_norm_fderiv_le
    (fun v hv => (cd v hv).differentiableAt (by simp)) d1 (mem_ball_self he0) hx
  rwa [h.value,sub_zero,sub_zero,Real.norm_eq_abs] at this

/-- Every point of a half bridge has height at most `a|log τ|/2 + O(τ)` in its own chart, as
soon as the outer graphs have. -/
theorem sharp_patchHeights {A r β : ℝ} (hA : 0 < A) (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (χ : ℝ → ℝ) (a c H : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ)
      (outer : ℝ → Plane → ℝ), halfInnerData A r τ a c β B v →
      (halfBridgeOf χ a c B v outer).valid (Real.sqrt τ) →
      (∀ sign : ℝ, |sign| = 1 → ∀ y ∈ halfAnnulus (Real.sqrt τ), |outer sign y| ≤ H) →
      a*(|Real.log τ|/2) + C*τ ≤ H →
      (halfBridgeOf χ a c B v outer).patchHeights (Real.sqrt τ) H := by
  let K := 25*A
  have hK : 0 < K := by unfold K; positivity
  have AK : A ≤ K := by unfold K; linarith
  obtain ⟨C,hC,edge⟩ := eventually_patchHeights hK
  refine ⟨C,hC,?_⟩
  have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h0.sqrt
  filter_upwards [edge,self_mem_nhdsWithin,hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/5),
    hrt.eventually_lt_const (by positivity : 0 < r/5)] with τ E ht hρ1 hρr
  change 0 < τ at ht
  intro χ a c H B v outer data val ho hH
  obtain ⟨⟨k,t,mg⟩,ha,h1,h2,h3,gap,_⟩ := data
  have m := mg β hβ hβ1
  have pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt τ^2 = τ := Real.sq_sqrt ht.le
  have eR : articleInitialErrorMatchingRadius τ = 5/2*Real.sqrt τ := rfl
  obtain ⟨mem,nm⟩ := m.ball_norm (R := articleInitialErrorMatchingRadius τ)
    (by rw [eR]; positivity) (by rw [eR]; linarith) (by rw [eR]; linarith)
  obtain ⟨hc,he,hs,hn,hm⟩ := val.1
  refine E χ hc he hs hn hm a c β H B v outer ha
    (h1.trans (mul_le_mul_of_nonneg_right AK ha.le)) (h2.trans (mul_le_mul_of_nonneg_right AK ht.le))
    (h3.trans (mul_le_mul_of_nonneg_right AK ha.le)) mem
    (nm.trans (mul_le_mul_of_nonneg_right (by unfold K; linarith) (sq_nonneg _))) m.slope ?_
    (fun r hr => ⟨(gap r hr).1,(gap r hr).2.trans (by gcongr)⟩) ho hH (valid_range val)
  intro x hx
  have hn : ‖x‖ ≤ 4*Real.sqrt τ := (physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx
  have h5 := middle_quadratic m (e := 5*Real.sqrt τ) (by linarith)
    (by rw [mem_ball,dist_zero_right]; linarith : x ∈ ball (0:Plane) (5*Real.sqrt τ))
  refine h5.trans ?_
  calc A*(5*Real.sqrt τ)*‖x‖ ≤ A*(5*Real.sqrt τ)*(5*Real.sqrt τ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = K*τ := by
        unfold K
        linear_combination 25*A*hsq

/-- **Band of a bridge in a common vertical chart.** The half bridge at a mark of interface `i`
lies within `15√τ` of its centre, and near an arbitrary boundary point `θ`, for every chart with
small offset and slope, its height above the base point lies in `[α_i + h_i/2, α_i + 3h_i/2]` up
to `O(τ)`. -/
theorem stacking_bridge_bands (n : ℕ → ℕ) (m : ℕ) {q C d L A r β : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hL : 0 < L) (hA : 0 < A) (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput n m), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated n m w z.2.1 d →
      stackingPhysicalNormalizedEndData n m w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m w z) |Real.log τ|
      let a := stackingPhysicalAngle n m w z
      let s := stackingPhysicalWaist n m w q τ z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ i, 0 < i ∧ i < m+2 → ∀ j, ∀ (χ : ℝ → ℝ) (c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ)
        (outer : ℝ → Plane → ℝ) (g₁ g₂ : Plane → stackCylinder),
      let D := halfBridgeOf χ (s i j) c B v outer
      halfInnerData A r τ (s i j) c β B v → D.valid ρ →
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (m+2) ρ i) g₁ (outer (-1)) →
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (m+2) ρ (i+1)) g₂
        (outer 1) →
      ∀ X ∈ D.patch ρ (a i j) (o i j) (p i j), ‖X - boundaryCentre (a i j)‖ ≤ 15*ρ ∧
        ∀ (θ : Real.Angle) (b' p' : ℝ), ‖X - boundaryCentre θ‖ ≤ L*ρ → |b'| ≤ L*ρ → |p'| ≤ L*ρ →
        let H := stackCutHeight θ b' p' X + b'
        α i + stackingHalfGapHeight α i/2 - K*τ ≤ H ∧
          H ≤ α i + 3/2*stackingHalfGapHeight α i + K*τ := by
  obtain ⟨C₁,hC₁,heights⟩ := sharp_patchHeights hA hr hβ hβ1
  obtain ⟨r₂,C₂,hr₂,hC₂,second⟩ := stackSheetGraph.height_second
  obtain ⟨κ,hκ,points⟩ := patchPoint_of_heights
  obtain ⟨ε,C₃,hε,hC₃,two⟩ := stackCutHeight_two_marks
  let κ' := min 1 κ
  have hκ' : 0 < κ' := by unfold κ'; positivity
  let E := 2*bandError n m C d + 1
  have M0 : 0 ≤ markError n m d := (rimError_nonneg n m d).trans rimError_le_markError
  have hE : 0 < E := by
    have h1 := bandError_ge (n := n) (m := m) (C := C) (d := d)
    unfold E
    linarith
  let T := C₁ + C₂ + E + markError n m d + 2*C
  have hT : 0 < T := by unfold T; positivity
  let L' := L+16
  refine ⟨T + markError n m d + C₃*L'^2,by positivity,?_⟩
  have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h0.sqrt
  filter_upwards [heights,sheet_value_bands n m (L := 384) hq hq1 hC hd (by norm_num),
    stack_gaps_large n m (T := T) (e := 1) hq hq1 hC hT one_pos,
    stackFactor_small n m hκ',stack_middle_slope n m hd hκ',stack_collar_height n m one_pos,
    self_mem_nhdsWithin,h0.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(10*C+1)),
    h0.eventually_lt_const (by positivity : 0 < d/3),
    hrt.eventually_lt_const hr₂,hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/40),
    hrt.eventually_lt_const (by positivity : 0 < ε/L')]
    with τ hpat bands gaps small slope uh ht ht1 hlog hτd hρr hρ1 hρε
  change 0 < τ at ht
  intro w z hz sep data α a s u o p ρ i hi j χ c B v outer g₁ g₂ D inner val S₁ S₂ X hX
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hsq : ρ^2 = τ := Real.sq_sqrt ht.le
  have hs : 10*C+1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hzs : ‖z.2.2‖ < |Real.log τ| := by linarith
  have κ1 : κ'*ρ ≤ ρ := mul_le_of_le_one_left pos.le (min_le_left _ _)
  have κ2 : κ'*ρ ≤ κ*ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) pos.le
  have ho : |o i j| ≤ κ'*ρ :=
    (stack_middle_bound hq hq1 ht ht1 hzs sep (by linarith : 3*τ ≤ d) data i hi j).1.trans small
  have hp : |p i j| ≤ κ'*ρ := (slope w q z hq hq1 hzs sep data i hi j).2
  let h := stackingHalfGapHeight α i
  have hhalf : h = (α (i+1) - α i)/2 := rfl
  have mean := abs_le.mp
    (stack_mark_levels hq hq1 ht hd hz (by linarith : 10*C < |Real.log τ|) sep data i hi j).1
  change -(markError n m d*τ) ≤ o i j - (α i + α (i+1))/2 ∧
    o i j - (α i + α (i+1))/2 ≤ markError n m d*τ at mean
  have gap : T*τ < h ∧ h + T*τ ≤ 1*ρ := by
    obtain ⟨t,rfl⟩ : ∃ t, i = t+1 := ⟨i-1,by omega⟩
    exact gaps w z hz data ⟨t,by omega⟩
  have hTτ : 0 < T*τ := by positivity
  have eT : T*τ = C₁*τ + C₂*τ + E*τ + markError n m d*τ + 2*C*τ := by unfold T; ring
  have Mτ : 0 ≤ markError n m d*τ := mul_nonneg M0 ht.le
  have P1 : 0 < C₁*τ := by positivity
  have P2 : 0 < C₂*τ := by positivity
  have P3 : 0 < C*τ := by positivity
  have P4 : 0 < E*τ := by positivity
  obtain ⟨val₁,val₂⟩ := bands w z hz sep data
  have eb : bandHalf α (m+2) i = h/2 := by
    unfold bandHalf
    exact ite_eq_left hi
  -- the outer graphs
  have level {k : ℕ} (hk : k ∈ Finset.Icc 1 (m+2)) {g : Plane → stackCylinder} {f : Plane → ℝ}
      (S : stackSheetGraph (a i j) (o i j) (p i j) ρ (u k) (stackBase a (m+2) ρ k) g f)
      {y : Plane} (hy : y ∈ halfAnnulus ρ) :
      |f y - (u k (g y) - o i j)| ≤ C₂*τ ∧ ‖collarLift (a i j) (g y)‖ ≤ 384*ρ ∧
        α k - bandHalf α (m+2) (k-1) - E*τ ≤ u k (g y) ∧
        u k (g y) ≤ α k + bandHalf α (m+2) k + E*τ := by
    have hb := S.base y hy
    have hu := uh w q z hq hq1 hzs data k hk (g y) hb.1 (a i j)
      (by change _ ≤ 16*ρ; linarith [hb.2])
    rw [one_mul] at hu
    have h1 := collarLift_le_distance stack_neck (a i j) (g y)
    have h2 : ‖collarLift (a i j) (g y)‖ ≤ 384*ρ := by linarith [hb.2]
    refine ⟨by rw [← hsq]; exact second pos hρr (ho.trans κ1) (hp.trans κ1) S y hy hu,h2,?_⟩
    exact val₁ k hk (g y) hb.1 ((le_abs_self _).trans
      ((norm_fst_le (collarLift (a i j) (g y))).trans h2))
  have outH (sign : ℝ) (hsg : |sign| = 1) (y : Plane) (hy : y ∈ halfAnnulus ρ) :
      |outer sign y| ≤ h/2 + T*τ := by
    rcases (abs_eq zero_le_one).mp hsg with rfl|rfl
    · obtain ⟨m1,m2,m3,_⟩ := level (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) S₂ hy
      have m4 := (val₂ i hi j (g₂ y) m2).2 (S₂.base y hy).1
      rw [Nat.add_sub_cancel,eb] at m3
      change u (i+1) (g₂ y) ≤ α (i+1) - h/2 + E*τ at m4
      have m1' := abs_le.mp m1
      rw [abs_le]
      constructor <;> linarith [m1'.1,m1'.2,mean.1,mean.2]
    · obtain ⟨m1,m2,_,m3⟩ := level (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) S₁ hy
      have m4 := (val₂ i hi j (g₁ y) m2).1 (S₁.base y hy).1
      rw [eb] at m3
      change α i + h/2 - E*τ ≤ u i (g₁ y) at m4
      have m1' := abs_le.mp m1
      rw [abs_le]
      constructor <;> linarith [m1'.1,m1'.2,mean.1,mean.2]
  have waist : s i j*(|Real.log τ|/2) + C₁*τ ≤ h/2 + T*τ := by
    obtain ⟨t,rfl⟩ : ∃ t, i = t+1 := ⟨i-1,by omega⟩
    have h1 := (waist_window hq ht hz (by linarith : 10*C < |Real.log τ|) data ⟨t,by omega⟩ j).2
    have h2 := (stack_half_height hq ht hz data ⟨t,by omega⟩).1
    change s (t+1) j ≤ τ*q^t*(1+2*(C/|Real.log τ|)) at h1
    change τ*q^t*(|Real.log τ|-C) ≤ h at h2
    have hs0 : 0 < |Real.log τ| := by linarith
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |Real.log τ|/2)
    have h4 : τ*q^t*(1+2*(C/|Real.log τ|))*(|Real.log τ|/2) =
        τ*q^t*(|Real.log τ|-C)/2 + 3/2*(τ*q^t*C) := by
      field_simp
      ring
    have h5 : τ*q^t*C ≤ τ*C := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right ht.le (pow_le_one₀ hq.le hq1)) hC.le
    linarith
  have ph := hpat χ (s i j) c (h/2+T*τ) B v outer inner val outH waist
  obtain ⟨hn,hh,_⟩ := points pos hρ1.le (by linarith : h/2+T*τ ≤ ρ) (ho.trans κ2) (hp.trans κ2)
    ph (a i j) X hX
  refine ⟨hn,fun θ b' p' hθ hb' hp' => ?_⟩
  intro H
  have hLp : 0 < L*ρ := by positivity
  have eL : L'*ρ = L*ρ + 16*ρ := by unfold L'; ring
  have cmp := abs_le.mp (two (a i j) θ (o i j) (p i j) b' p' (L'*ρ) X (by positivity)
    (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hρε) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith))
  rw [show C₃*(L'*ρ)^2 = C₃*L'^2*τ by rw [mul_pow,hsq]; ring] at cmp
  have hh' := abs_le.mp hh
  have eK : (T + markError n m d + C₃*L'^2)*τ = T*τ + markError n m d*τ + C₃*L'^2*τ := by ring
  rw [eK]
  change α i + h/2 - _ ≤ stackCutHeight θ b' p' X + b' ∧
    stackCutHeight θ b' p' X + b' ≤ α i + 3/2*h + _
  constructor <;> linarith [cmp.1,cmp.2,hh'.1,hh'.2,mean.1,mean.2]

end SteklovLean.Realization.Embedding

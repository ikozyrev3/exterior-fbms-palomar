module

public import SteklovLean.Realization.Finite.ArticleStackingMiddlePhysical
public import SteklovLean.Realization.Finite.NearTailCurvature
public import SteklovLean.Realization.Finite.StackMiddleTransfer

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The middle graph at the half centres of the stacking

The recentred midpoint graph of two adjacent sheets has all properties required of the middle graph
in the bridge curvature lemma. Its mean curvature defect is at most `K (τ |log τ|)²`, uniformly on
the ball of admissible data.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

variable {W : Plane → Plane} {δ : ℝ}

/-- On the physical side the height of the midpoint field is the vertical midpoint of the sheets. -/
theorem middleHeight_half (h : marksInverse W δ) {ell : ℕ} {n : ℕ → ℕ}
    (a : (i : ℕ) → Fin (n i) → Real.Angle) (w : (i : ℕ) → Fin (n i) → ℝ) (α : ℕ → ℝ)
    (i : ℕ) (j : Fin (n i)) {ψ : middlePoles n i → ℝ}
    (hψ : middleLifts a i ell (show AddCircle (2*Real.pi) from a i j) ψ)
    (hI : ∀ l, ψ l ∈ Ioo (0:ℝ) (2*Real.pi)) {e : stackBaseChart}
    (he : (stackTime,(a i j).toReal) ∈ e.source)
    (hg : ∀ y ∈ e.target, articleAnnulusVerticalParam (4/5) (a i j).toReal (e.symm y) =
      (y,stackBaseHeight (a i j).toReal e y)) :
    let u := stackingSheetField ell n a w α
    ∀ᶠ y in 𝓝 (0:Plane), 0 ≤ y.1 →
      stackBaseHeight (a i j).toReal e y = markBase W y ∧
      stackVerticalMiddle (a i j).toReal e u i y =
        middleHeight W (((α i + α (i+1))/2,(middleWeight w i ell,ψ)),y) := by
  intro u
  let θ := (a i j).toReal
  have chart := marksInverse_chart h he hg
  have hW : Tendsto (fun y => (W y).2) (𝓝 0) (𝓝 0) := by
    have := h.smooth.continuousAt.snd.tendsto
    rwa [h.zero] at this
  have hang : ∀ᶠ y in 𝓝 (0:Plane), ∀ l, ψ l + (W y).2 ∈ Ioo (0:ℝ) (2*Real.pi) := by
    refine eventually_all.mpr fun l => ?_
    have := (tendsto_const_nhds (x := ψ l)).add hW
    rw [add_zero] at this
    exact this.eventually (isOpen_Ioo.mem_nhds (hI l))
  filter_upwards [chart,eventually_eventually_nhds.mpr chart,hang,
    closedBall_mem_nhds (0:Plane) h.pos] with y hc hc' ha hb h1
  refine ⟨hc.2,?_⟩
  have hw : 0 ≤ (W y).1 := (h.inverse 0 y hb).2.2.1.mpr h1
  have hB : stackBaseHeight θ e =ᶠ[𝓝 y] markBase W := hc'.mono fun _ hz => hz.2
  have eA : stackGraphArea (stackBaseHeight θ e) y = stackGraphArea (markBase W) y := by
    unfold stackGraphArea
    rw [hB.fderiv_eq]
  have eD : stackGraphDenom (stackBaseHeight θ e) y = stackGraphDenom (markBase W) y := by
    unfold stackGraphDenom
    rw [hB.self_of_nhds]
  have eP : stackChartPoint e y = (⟨stackTime + (W y).1,le_add_of_nonneg_right hw⟩,
      (show AddCircle (2*Real.pi) from a i j) + ((W y).2 : AddCircle (2*Real.pi))) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change max stackTime (e.symm y).1 = stackTime + (W y).1
      rw [hc.1]
      exact max_eq_right (le_add_of_nonneg_right hw)
    change ((e.symm y).2 : AddCircle (2*Real.pi)) = _
    rw [hc.1,AddCircle.coe_add]
    congr 1
    exact Real.Angle.coe_toReal _
  have eM := middleField_eq a w α i hψ (W y) hw ha
  change stackGraphDenom (stackBaseHeight θ e) y * stackGraphArea (stackBaseHeight θ e) y *
    ((u (i+1) (stackChartPoint e y) + u i (stackChartPoint e y))/2) =
    stackGraphDenom (markBase W) y * stackGraphArea (markBase W) y *
      middleField (((α i + α (i+1))/2,(middleWeight w i ell,ψ)),W y)
  rw [eA,eD,eP,eM]
  ring

/-- Two graphs which agree on the physical side have the same Neumann data on the edge. -/
theorem neumann_of_half {B G : Plane → ℝ} (hB : ContDiffAt ℝ ∞ B 0)
    (e : ∀ᶠ y in 𝓝 (0:Plane), 0 ≤ y.1 → B y = G y)
    (hG : ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => G (x,y)) 0 0) :
    ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => B (x,y)) 0 0 := by
  have line : Tendsto (fun y : ℝ => ((0,y) : Plane)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [hG,line.eventually (eventually_eventually_nhds.mpr e),
    line.eventually ((hB.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num))]
    with y h1 h2 h3
  have lx : Tendsto (fun x : ℝ => ((x,y) : Plane)) (𝓝 0) (𝓝 (0,y)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have dx : HasDerivAt (fun x : ℝ => ((x,y) : Plane)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d := h3.differentiableAt_one.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x,y)) 0 dx
  have w : HasDerivWithinAt (fun x : ℝ => B (x,y)) 0 (Ici 0) 0 := by
    refine h1.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici
    filter_upwards [(lx.eventually h2).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with x hx h0 using hx h0
  exact d.congr_deriv ((uniqueDiffWithinAt_Ici (0:ℝ)).eq_deriv _ d.hasDerivWithinAt w)

/-- With zero first jet and the Neumann condition the Hessian is diagonal. -/
theorem hessian_of_neumann {B : Plane → ℝ} (hB : ContDiffAt ℝ ∞ B 0) (h0 : B 0 = 0)
    (h1 : fderiv ℝ B 0 = 0) (hn : ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => B (x,y)) 0 0) :
    ∃ k t : ℝ, fderiv ℝ (fderiv ℝ B) 0 = BridgeCurvature.middleHessian k t := by
  obtain ⟨xy,yx,_⟩ := stack_middle_taylor B hB h0 h1 hn (α := 1/2) (by norm_num) (by norm_num)
  let A := fderiv ℝ (fderiv ℝ B) 0
  refine ⟨(A (1,0) (1,0)-A (0,1) (0,1))/2,A (1,0) (1,0)+A (0,1) (0,1),?_⟩
  ext <;> simp [BridgeCurvature.middleHessian,xy,yx,A] <;> ring

/-- A Lipschitz bound for the curvature gives the scaled Hölder bound of the middle graph. -/
theorem ring_defect {f : ℂ → ℝ} {α C r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hC : 0 ≤ C)
    (hr1 : r₀ ≤ 1)
    (h : ∀ z : ℂ, (z.re,z.im) ∈ ball (0:Plane) r₀ → 0 ≤ z.re → |f z| ≤ C ∧
      ∀ z' : ℂ, (z'.re,z'.im) ∈ ball (0:Plane) r₀ → 0 ≤ z'.re → |f z-f z'| ≤ C*dist z z') :
    ∀ R, 0 < R → 16*R ≤ r₀ →
      BridgeTail.RingBound true α R (8*C*R^2) (fun x => R^2*f x) := by
  intro R hR hRr
  have mem (x : ℂ) (hx : x ∈ BridgeTail.ringP true R) :
      (x.re,x.im) ∈ ball (0:Plane) r₀ ∧ 0 ≤ x.re := by
    refine ⟨?_,(hx.2.2 rfl).le⟩
    rw [mem_ball_zero_iff]
    have : ‖((x.re,x.im) : Plane)‖ ≤ ‖x‖ :=
      max_le (Complex.abs_re_le_norm x) (Complex.abs_im_le_norm x)
    linarith [hx.2.1]
  have R2 : 0 < R^2 := by positivity
  intro x hx
  obtain ⟨mx,px⟩ := mem x hx
  obtain ⟨b1,b2⟩ := h x mx px
  refine ⟨?_,fun y hy => ?_⟩
  · dsimp only
    rw [abs_mul,abs_of_pos R2]
    nlinarith [mul_le_mul_of_nonneg_left b1 R2.le,mul_nonneg hC R2.le]
  · dsimp only
    obtain ⟨my,py⟩ := mem y hy
    rw [← mul_sub,abs_mul,abs_of_pos R2]
    let s := dist x y/R
    have s0 : 0 ≤ s := by positivity
    have ds : dist x y = R*s := by simp only [s]; field_simp
    have s8 : s ≤ 8 := by
      rw [div_le_iff₀ hR,dist_eq_norm]
      linarith [norm_sub_le x y,hx.2.1,hy.2.1]
    have pw : s ≤ 8*s^α := by
      rcases s0.eq_or_lt with z | pos
      · rw [← z,Real.zero_rpow ha.ne',mul_zero]
      · have e : s = s^(1-α)*s^α := by
          rw [← Real.rpow_add pos]; simp
        have u : s^(1-α) ≤ 8 := by
          refine (Real.rpow_le_rpow s0 s8 (by linarith)).trans ?_
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans
            (Real.rpow_one 8).le
        calc s = s^(1-α)*s^α := e
          _ ≤ 8*s^α := mul_le_mul_of_nonneg_right u (by positivity)
    have d8 : dist x y ≤ 8*s^α := by
      rw [ds]
      have : R*s ≤ 1*s := mul_le_mul_of_nonneg_right (by linarith) s0
      linarith
    have k := (b2 y my py).trans (mul_le_mul_of_nonneg_left d8 hC)
    calc R^2*|f x-f y| ≤ R^2*(C*(8*s^α)) := mul_le_mul_of_nonneg_left k R2.le
      _ = 8*C*R^2*s^α := by ring

/-- **The middle graph at a half centre of the stacking.** The constants are uniform in `τ` and in
the admissible data, and the defect is at most `K (τ |log τ|)²`. -/
theorem stacking_half_middle (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ r₀ K : ℝ, 0 < r₀ ∧ 0 < K ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a s α
      let ρ := Real.sqrt τ
      ∀ i, 0 < i ∧ i < M+2 → ∀ j,
      ∃ (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Plane → Plane)
        (B : Plane → ℝ) (k t : ℝ),
        middleLifts a i (M+2) (show AddCircle (2*Real.pi) from a i j) ψ ∧
        (∀ l, ψ l ∈ Icc (min d 3) (2*Real.pi - min d 3)) ∧
        Continuous B ∧
        (∀ y ∈ ball (0:Plane) r₀, (‖X y‖ < δ ∧ ‖X y‖ < κ) ∧
          middleSurface W (((stackMiddle a u i j,stackMiddleSlope a u i j),
            ((α i + α (i+1))/2,(middleWeight s i (M+2),ψ))),X y) = (y,B y)) ∧
        (∀ x : Plane, physicalRadiusFlatDisplacement x ≤ 4*ρ → |B x| ≤ ρ ∧ |B x| ≤ K*τ) ∧
        (∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => B (x,y)) 0 0) ∧
        ∀ e : ℝ, 0 < e → e < 1 →
          BridgeTail.MiddleGraph true e K r₀ k t (K*(τ*|Real.log τ|)^2) B := by
  let n := stackingHeightSourceCount N
  have d3 : 0 < min d 3 := lt_min hd (by norm_num)
  have mc (i : Fin (M+2)) := middle_curvature (J := middlePoles n i.val) hW d3
    (show 2*Real.pi - min d 3 < 2*Real.pi by linarith)
  choose ε C hε hC H using mc
  let ε₀ := min (min (Finset.univ.inf' Finset.univ_nonempty ε) 1) κ
  have hε₀ : 0 < ε₀ := lt_min (lt_min ((Finset.lt_inf'_iff _).mpr fun i _ => hε i) one_pos) hκ
  have leε (i : Fin (M+2)) : ε₀ ≤ ε i :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (Finset.inf'_le _ (Finset.mem_univ i))
  let C₀ := ∑ i, C i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun i _ => hC i
  have leC (i : Fin (M+2)) : C i ≤ C₀ := Finset.single_le_sum (fun l _ => hC l) (Finset.mem_univ i)
  obtain ⟨K,r,hK,hr,G⟩ := stack_middle_graph_small hW N M hd hε₀
  let r₀ := min (min r 1) (ε₀/(2*(K+1)))
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have r1 : r₀ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : r₀*(2*(K+1)) ≤ ε₀ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let K' := (r₀⁻¹)^(6+1)*(K*r₀^2)+K+8*(C₀*K^2)
  have p1 : 0 ≤ (r₀⁻¹)^(6+1)*(K*r₀^2) := by positivity
  have p2 : 0 ≤ C₀*K^2 := by positivity
  refine ⟨r₀,K',hr₀,by unfold K'; linarith,?_⟩
  have lim : Tendsto (fun τ : ℝ => K*(τ*|Real.log τ|)) (𝓝[>] 0) (𝓝 0) := by
    have t := (((Real.continuous_mul_log.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).abs).const_mul K
    rw [zero_mul,abs_zero,mul_zero] at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ ht
    rw [abs_mul,abs_of_pos (show (0:ℝ) < τ from ht)]
  filter_upwards [G,lim.eventually_lt_const hε₀,stack_neumann_graph N M hd,self_mem_nhdsWithin]
    with τ hτ small neu ht w q z hq hq1 hs sep data α a s u ρ i hi j
  have ht' : 0 < τ := ht
  obtain ⟨ψ,X,B',h1,h2,h3,h4,h5,h6,h7,⟨⟨c1,c2,c3,c4⟩,⟨X0,cX⟩,c5⟩,_,h8,h9⟩ :=
    hτ w q z hq hq1 hs sep data i hi j
  let B := Function.uncurry B'
  let I : Fin (M+2) := ⟨i,hi.2⟩
  let μ := K*(τ*|Real.log τ|)
  have μ0 : 0 ≤ μ := by positivity
  have sub : ball (0:Plane) r₀ ⊆ ball 0 r := ball_subset_ball r1
  have wn : ‖middleWeight s i (M+2)‖ ≤ μ := (pi_norm_le_iff_of_nonneg μ0).mpr c4
  have hψ (l) : ψ l ∈ Ioo (0:ℝ) (2*Real.pi) :=
    ⟨d3.trans_le (h2 l).1,(h2 l).2.trans_lt (by linarith)⟩
  -- the scaled bound on the smaller ball
  obtain ⟨m,nB⟩ := h8 r₀ hr₀ r1 (1/2) (by norm_num) (by norm_num)
  have jet (l : ℕ) (hl : l ≤ 6) {x : Plane} (hx : x ∈ ball (0:Plane) r₀) :
      r₀^l*‖iteratedFDeriv ℝ l B x‖ ≤ K*r₀^2 := by
    have t := ENNReal.toReal_mono m.2.2.2.2.ne
      (weighted_jet_sup_le_eScaledHolderNorm (ball 0 r₀) 6 l (1/2) r₀ B hl)
    have i := ENNReal.toReal_mono (m.jet_sup_lt_top hl).ne (ofReal_norm_le_eSupNormOn _
      (iteratedFDerivWithin ℝ l B (ball 0 r₀)) x hx)
    rw [ENNReal.toReal_ofReal (norm_nonneg _),
      iteratedFDerivWithin_of_isOpen l isOpen_ball hx] at i
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at t
    exact (mul_le_mul_of_nonneg_left i (by positivity)).trans (t.trans nB)
  have Kr : K*r₀ < ε₀ := by nlinarith
  have low (y : Plane) (hy : y ∈ ball (0:Plane) r₀) :
      ContDiffAt ℝ ∞ B y ∧ ‖y‖ < ε I ∧ |B y| < ε I ∧ ‖fderiv ℝ B y‖ < ε I := by
    have j0 := jet 0 (by norm_num) hy
    have j1 := jet 1 (by norm_num) hy
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,Real.norm_eq_abs] at j0
    rw [norm_iteratedFDeriv_one,pow_one] at j1
    have j1' : ‖fderiv ℝ B y‖ ≤ K*r₀ := by
      refine le_of_mul_le_mul_left (j1.trans (le_of_eq ?_)) hr₀
      ring
    have s1 : K*r₀^2 ≤ K*r₀ := by nlinarith [mul_nonneg hK.le hr₀.le]
    refine ⟨h7 y (sub hy),?_,(j0.trans s1).trans_lt (Kr.trans_le (leε I)),
      j1'.trans_lt (Kr.trans_le (leε I))⟩
    rw [mem_ball_zero_iff] at hy
    exact hy.trans_le ((show r₀ ≤ ε₀ by nlinarith).trans (leε I))
  -- the curvature defect
  have curv := H I (stackMiddle a u i j) (stackMiddleSlope a u i j) ((α i + α (i+1))/2)
    (middleWeight s i (M+2)) ψ (c1.trans_le (leε I)) (c2.trans_le (leε I))
    ((c3.trans_lt small).trans_le (leε I)) ((wn.trans_lt small).trans_le (leε I)) h2 B X r₀
    (fun y hy => ⟨(c5 y (sub hy)).trans_le (leε I),(h6 y (sub hy)).2⟩) low
  have size : C I*(max |(α i + α (i+1))/2| ‖middleWeight s i (M+2)‖)^2 ≤ C₀*μ^2 :=
    mul_le_mul (leC I) (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le c3 wn) 2)
      (sq_nonneg _) hC₀
  have bound (z : ℂ) (hz : (z.re,z.im) ∈ ball (0:Plane) r₀) (hr' : 0 ≤ z.re) :
      |BridgeTail.graphCurv true (pull B) z| ≤ C₀*μ^2 ∧
      ∀ z' : ℂ, (z'.re,z'.im) ∈ ball (0:Plane) r₀ → 0 ≤ z'.re →
        |BridgeTail.graphCurv true (pull B) z-BridgeTail.graphCurv true (pull B) z'| ≤
          C₀*μ^2*dist z z' := by
    obtain ⟨b1,b2⟩ := curv z hz hr'
    exact ⟨b1.trans size,fun z' hz' hr'' =>
      (b2 z' hz' hr'').trans (mul_le_mul_of_nonneg_right size dist_nonneg)⟩
  have η8 : 8*(C₀*μ^2) ≤ K'*(τ*|Real.log τ|)^2 := by
    have : 8*(C₀*μ^2) = 8*(C₀*K^2)*(τ*|Real.log τ|)^2 := by unfold μ; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by unfold K'; linarith) (sq_nonneg _)
  -- the Neumann condition
  have b0 : (0:Plane) ∈ ball (0:Plane) r₀ := mem_ball_self hr₀
  have sB : ContDiffAt ℝ ∞ B 0 := (low 0 b0).1
  have neuB : ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => B (x,y)) 0 0 := by
    obtain ⟨c,rc,G',hc,ct,c0,hg,src,tgt,inv,_,_,_,gn,⟨H',sc,agree,hBs,hv,_,sH,hb,_,_,ge⟩,_⟩ :=
      neu w q z hq hq1 hs sep data i hi j
    refine neumann_of_half sB ?_ gn
    have half := middleHeight_half hW a s α i j h1 hψ hc hg
    have base := stack_base_side ct c0 hg
    let f := (((α i + α (i+1))/2,(middleWeight s i (M+2),ψ)) : MiddleParam (middlePoles n i))
    have mS : ContDiffAt ℝ ∞ (fun y => middleHeight W (f,y)) 0 :=
      ContDiffAt.comp (g := middleHeight W) (f := fun y : Plane => (f,y)) 0
        (middleHeight_smooth hW _ _ _ hψ) (by fun_prop)
    obtain ⟨sW,vW,_⟩ := markBase_jet hW
    have mb : middleHeight W (f,0) = stackMiddle a u i j := by
      rw [← hb,agree.self_of_nhds (by rw [c0])]
      exact (half.self_of_nhds le_rfl).2.symm
    have move := stack_moved_side (stackMiddle a u i j) (stackMiddleSlope a u i j)
      (markBase W) (fun y => middleHeight W (f,y)) sW.continuousAt mS.continuousAt vW mb
    have lX : Tendsto X (𝓝 0) (𝓝 0) := by
      have := cX.tendsto
      rwa [X0] at this
    filter_upwards [ball_mem_nhds (0:Plane) hr₀,lX.eventually half,lX.eventually base,
      lX.eventually move,lX.eventually agree,lX.eventually (rc.open_source.mem_nhds src)]
      with y hy e1 e2 e3 e4 e5 y0
    have g1 : stackMoved (stackMiddle a u i j) (stackMiddleSlope a u i j) (markBase W)
        (fun y => middleHeight W (f,y)) (X y) = (y,B y) := (h6 y (sub hy)).2
    rw [g1] at e3
    have x0 : 0 ≤ (X y).1 := e3.1.mp y0
    obtain ⟨v1,v2⟩ := e1 x0
    have g2 : stackMoved (stackMiddle a u i j) (stackMiddleSlope a u i j)
        (stackBaseHeight (a i j).toReal c) H' (X y) = (y,B y) := by
      rw [← g1]
      unfold stackMoved articleHalfRecenteringProductSurface articleVerticalGraphLift
      dsimp only
      rw [e4 (e2.mpr x0),v1,v2]
    have g3 := ge (rc (X y)) (rc.map_source e5)
    rw [rc.left_inv e5,g2] at g3
    have g4 : y = rc (X y) := congrArg Prod.fst g3
    have g5 : B y = G' (rc (X y)) := congrArg Prod.snd g3
    rw [g5,← g4]
  obtain ⟨k,t,hess⟩ := hessian_of_neumann sB h4 h5 neuB
  refine ⟨ψ,X,B,k,t,h1,h2,h3,
    fun y hy => ⟨⟨(h6 y (sub hy)).1,(c5 y (sub hy)).trans_le (min_le_right _ _)⟩,(h6 y (sub hy)).2⟩,
    fun x hx => ⟨(h9 x hx).1,?_⟩,neuB,?_⟩
  · exact (h9 x hx).2.trans (mul_le_mul_of_nonneg_right (by unfold K'; linarith) ht'.le)
  intro e he he1
  obtain ⟨m,nB⟩ := h8 r₀ hr₀ r1 e he he1
  refine ⟨fun y hy => (low y hy).1.contDiffWithinAt,m.change_radius one_pos,?_,h4,h5,hess,?_,?_⟩
  · refine (scaledHolderNorm_radius_le m one_pos (Λ := r₀⁻¹) ((one_le_inv₀ hr₀).mpr r2)
      (inv_mul_cancel₀ hr₀.ne').ge).trans ?_
    refine (mul_le_mul_of_nonneg_left nB (by positivity)).trans ?_
    unfold K'
    linarith
  · have p3 : 0 ≤ C₀*μ^2 := by positivity
    exact ((bound 0 (by simpa using hr₀) le_rfl).1.trans (by linarith)).trans η8
  · intro R hR hRr
    have D := ring_defect he he1 (by positivity : 0 ≤ C₀*μ^2) r2 bound R hR hRr
    have mono : 8*(C₀*μ^2)*R^2 ≤ K'*(τ*|Real.log τ|)^2*R^2 :=
      mul_le_mul_of_nonneg_right η8 (sq_nonneg R)
    intro x hx
    obtain ⟨u1,u2⟩ := D x hx
    exact ⟨u1.trans mono,fun y hy => (u2 y hy).trans
      (mul_le_mul_of_nonneg_right mono (by have := hR; positivity))⟩

theorem middleGraph_weaken {half : Bool} {α K K' r₀ k t η η' : ℝ} {B : Plane → ℝ} (h : K ≤ K')
    (h' : η ≤ η') (m : BridgeTail.MiddleGraph half α K r₀ k t η B) :
    BridgeTail.MiddleGraph half α K' r₀ k t η' B :=
  ⟨m.smooth,m.mem,m.norm.trans h,m.value,m.slope,m.hessian,m.center.trans h',fun R hR hr =>
    (m.defect R hR hr).weaken hR (mul_le_mul_of_nonneg_right h' (sq_nonneg R))⟩

/-- The base points `X y` are smaller than any prescribed `κ`, on a ball which depends on `κ`.
The middle graphs of the stacking with the scaled bounds on the matching disks used in the
construction of the half bridges. -/
theorem stacking_middle_graph (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a s α
      let R := articleInitialErrorMatchingRadius τ
      let ρ := Real.sqrt τ
      ∀ i, 0 < i ∧ i < M+2 → ∀ j,
      ∃ (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Plane → Plane)
        (B : ℝ → ℝ → ℝ),
        (middleLifts a i (M+2) (show AddCircle (2*Real.pi) from a i j) ψ ∧
          ∀ l, ψ l ∈ Icc (min d 3) (2*Real.pi - min d 3)) ∧
        Continuous (Function.uncurry B) ∧ Function.uncurry B 0 = 0 ∧
        fderiv ℝ (Function.uncurry B) 0 = 0 ∧
        (∀ y ∈ ball (0:Plane) r, (‖X y‖ < δ ∧ ‖X y‖ < κ) ∧
          middleSurface W (((stackMiddle a u i j,stackMiddleSlope a u i j),
            ((α i + α (i+1))/2,(middleWeight s i (M+2),ψ))),X y) = (y,Function.uncurry B y)) ∧
        (∀ y ∈ ball (0:Plane) r, ContDiffAt ℝ ∞ (Function.uncurry B) y) ∧
        (∀ e : ℝ, 0 < e → e < 1 →
          MemScaledHolder (ball (0 : Plane) R) 6 e R (Function.uncurry B) ∧
          scaledHolderNorm (ball (0 : Plane) R) 6 e R (Function.uncurry B) ≤ K*R^2) ∧
        (∀ x : Plane, physicalRadiusFlatDisplacement x ≤ 4*ρ →
          |Function.uncurry B x| ≤ ρ ∧ |Function.uncurry B x| ≤ K*τ) ∧
        ∃ k t : ℝ, ∀ e : ℝ, 0 < e → e < 1 →
          BridgeTail.MiddleGraph true e K r k t (K*(τ*|Real.log τ|)^2) (Function.uncurry B) := by
  obtain ⟨r,K,hr,hK,H⟩ := stacking_half_middle hW N M hd hκ
  refine ⟨8*K,r,by positivity,hr,?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using h0.sqrt
  filter_upwards [H,self_mem_nhdsWithin,hrt.eventually_lt_const (show 0 < min 1 r/5 by positivity)]
    with τ hτ ht hs' w q z hq hq1 hs sep data α a s u R ρ i hi j
  obtain ⟨ψ,X,B,k,t,h1,h2,h3,h6,h9,_,mg⟩ := hτ w q z hq hq1 hs sep data i hi j
  have ht' : 0 < τ := ht
  have pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht'
  have eR : R = 5/2*Real.sqrt τ := rfl
  have R0 : 0 < R := by rw [eR]; positivity
  have m := mg (1/2) (by norm_num) (by norm_num)
  have b1 := min_le_left 1 r
  have b2 := min_le_right 1 r
  refine ⟨ψ,X,Function.curry B,⟨h1,h2⟩,h3,m.value,m.slope,h6,
    fun y hy => m.smooth.contDiffAt (isOpen_ball.mem_nhds hy),?_,?_,k,t,?_⟩
  · intro e he he1
    exact (mg e he he1).ball_norm R0 (by rw [eR]; linarith) (by rw [eR]; linarith)
  · intro x hx
    exact ⟨(h9 x hx).1,(h9 x hx).2.trans (mul_le_mul_of_nonneg_right (by linarith) ht'.le)⟩
  · intro e he he1
    exact middleGraph_weaken (by linarith)
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (mg e he he1)

end SteklovLean.Realization.Finite.InitialError

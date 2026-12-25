module

public import SteklovLean.Realization.Finite.ArticleMiddlePhysicalHolder
public import SteklovLean.Realization.Finite.ArticleStackingMiddleSmooth

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Middle graphs of the physical stacking, with the order-six bound at the
matching radius uniform in the waist scale. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

private abbrev Plane := ℝ × ℝ

/-- Extend a graph continuously from a ball, keeping its scaled bounds. -/
theorem graph_extension_holder {G : Plane → ℝ} {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (h : ∀ x ∈ ball (0:Plane) ε, ContDiffAt ℝ 7 G x ∧ ∀ j ≤ 7, ‖iteratedFDeriv ℝ j G x‖ ≤ C)
    (hz : G 0 = 0) (hd : fderiv ℝ G 0 = 0) :
    ∃ B : Plane → ℝ, Continuous B ∧ B 0 = 0 ∧ fderiv ℝ B 0 = 0 ∧
      EqOn B G (ball 0 (min (ε/2) 1)) ∧
      ∀ R : ℝ, 0 < R → R ≤ min (ε/2) 1 → ∀ α : ℝ, 0 < α → α < 1 →
        MemScaledHolder (ball (0 : Plane) R) 6 α R B ∧
        scaledHolderNorm (ball (0 : Plane) R) 6 α R B ≤ 9*C*R^2 ∧
        ∀ x ∈ ball (0 : Plane) R, |B x| ≤ C*‖x‖^2 := by
  let r := min (ε/2) 1
  have hr : 0 < r := by unfold r; positivity
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  let g : Plane → Plane := fun x => (r / max r ‖x‖) • x
  have hg : Continuous g := (continuous_const.div (continuous_const.max continuous_norm)
    (fun x => (hr.trans_le (le_max_left r ‖x‖)).ne')).smul continuous_id
  have hm : MapsTo g univ (ball (0 : Plane) ε) := by
    intro x _
    rw [mem_ball,dist_zero_right]
    have hp := hr.trans_le (le_max_left r ‖x‖)
    dsimp [g]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hp),div_mul_eq_mul_div]
    exact ((div_le_iff₀ hp).mpr
      (mul_le_mul_of_nonneg_left (le_max_right r ‖x‖) hr.le)).trans_lt hrε
  let B := G ∘ g
  have hB : Continuous B := continuousOn_univ.mp
    ((show ContinuousOn G (ball (0:Plane) ε) from fun x hx =>
      (h x hx).1.continuousAt.continuousWithinAt).comp hg.continuousOn hm)
  have eq : EqOn B G (ball 0 r) := by
    intro x hx
    have hx' : ‖x‖ < r := by simpa [mem_ball] using hx
    simp [B,g,max_eq_left hx'.le,hr.ne']
  have near (x) (hx : x ∈ ball (0:Plane) r) : B =ᶠ[𝓝 x] G :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) (fun _ hy => eq hy)
  have hzB := (eq (mem_ball_self hr)).trans hz
  have hdB : fderiv ℝ B 0 = 0 := (near 0 (mem_ball_self hr)).fderiv_eq.trans hd
  refine ⟨B,hB,hzB,hdB,eq,?_⟩
  intro R hR hRr α ha ha1
  refine middle_ball_holder hC hR (hRr.trans (min_le_right _ _)) ha ha1 hzB hdB fun x hx => ?_
  have hx' := ball_subset_ball hRr hx
  have hG := h x (ball_subset_ball hrε.le hx')
  refine ⟨hG.1.congr_of_eventuallyEq (near x hx'),fun j hj => ?_⟩
  rw [((near x hx').iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact hG.2 j hj

theorem stackSeparated_mono {n : ℕ → ℕ} {m : ℕ} {v : (i : ℕ) → Fin (n i+1) → Real.Angle}
    {x : StackingFinitePhases n m} {d e : ℝ} (h : stackingPhaseMetricSeparated n m v x d)
    (he : e ≤ d) : stackingPhaseMetricSeparated n m v x e :=
  ⟨fun i j k hjk => he.trans_lt (h.1 i j k hjk),fun i j k => he.trans_lt (h.2 i j k)⟩

/-- Every half centre of the physical stacking has a middle graph `B`: the
midpoint of the two adjacent sheets, lifted vertically over the annulus and
recentred. The order-six constant does not depend on `τ`. The frame, the coefficients and the base points
are as small as desired, the coefficients with the rate `τ |log τ|`, and the mark is the base point
of the mark. -/
theorem stack_middle_graph_small {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ)
    (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) {κ : ℝ} (hκ : 0 < κ) :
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
        middleLifts a i (M+2) (show AddCircle (2*Real.pi) from a i j) ψ ∧
        (∀ l, ψ l ∈ Icc (min d 3) (2*Real.pi - min d 3)) ∧
        Continuous (Function.uncurry B) ∧ Function.uncurry B 0 = 0 ∧
        fderiv ℝ (Function.uncurry B) 0 = 0 ∧
        (∀ y ∈ ball (0:Plane) r, ‖X y‖ < δ ∧
          middleSurface W (((stackMiddle a u i j,stackMiddleSlope a u i j),
            ((α i + α (i+1))/2,(middleWeight s i (M+2),ψ))),X y) = (y,Function.uncurry B y)) ∧
        (∀ y ∈ ball (0:Plane) r, ContDiffAt ℝ ∞ (Function.uncurry B) y) ∧
        ((|stackMiddle a u i j| < κ ∧ |stackMiddleSlope a u i j| < κ ∧
          |(α i + α (i+1))/2| ≤ K*(τ*|Real.log τ|) ∧
          ∀ l, |middleWeight s i (M+2) l| ≤ K*(τ*|Real.log τ|)) ∧
          (X 0 = 0 ∧ ContinuousAt X 0) ∧ ∀ y ∈ ball (0:Plane) r, ‖X y‖ < κ) ∧
        R ≤ r ∧
        (∀ R' : ℝ, 0 < R' → R' ≤ r → ∀ e : ℝ, 0 < e → e < 1 →
          MemScaledHolder (ball (0 : Plane) R') 6 e R' (Function.uncurry B) ∧
          scaledHolderNorm (ball (0 : Plane) R') 6 e R' (Function.uncurry B) ≤ K*R'^2) ∧
        ∀ x : Plane, physicalRadiusFlatDisplacement x ≤ 4*ρ →
          |Function.uncurry B x| ≤ ρ ∧ |Function.uncurry B x| ≤ K*τ := by
  let d' := min d 3
  have hd' : 0 < d' := lt_min hd (by norm_num)
  have hdπ : d' ≤ Real.pi := (min_le_right _ _).trans Real.pi_gt_three.le
  let n := stackingHeightSourceCount N
  have smo (i : Fin (M+2)) := middleSurface_uniform_smooth (J := middlePoles n i.val) hW hd'
    (show 2*Real.pi - d' < 2*Real.pi by linarith)
  choose η hη smooth using smo
  have fam (i : Fin (M+2)) := middleGraph_uniform (J := middlePoles n i.val) hW hd'
    (show 2*Real.pi - d' < 2*Real.pi by linarith) 7 (lt_min hκ (lt_min hW.pos (hη i)))
  choose ε C hε hC H using fam
  let ε₀ := Finset.univ.inf' Finset.univ_nonempty fun i => min κ (min (ε i) (η i))
  have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun i _ => lt_min hκ (lt_min (hε i) (hη i))
  let r := min (ε₀/2) 1
  have hr : 0 < r := by unfold r; positivity
  let C₀ := ∑ i, C i
  have hC₀ : 0 < C₀ := Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty
  have hN := stackSize_pos N M
  let K₀ := 16*C₀+(8*((M+2 : ℕ) : ℝ)+stackSize N M*Real.exp 1)
  have hK₀ : 16*C₀ ≤ K₀ := by unfold K₀; linarith [show 0 ≤ 8*((M+2 : ℕ) : ℝ)+stackSize N M*Real.exp 1 by positivity]
  refine ⟨K₀,r,by positivity,hr,?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stackFactor_small N M hε₀,stack_middle_slope N M hd hε₀,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-1)),h.eventually_lt_const (by positivity : 0 < d/3),
    h.eventually_lt_const (by positivity : 0 < ε₀/(stackSize N M * Real.exp 1)),
    hrt.eventually_lt_const (by positivity : 0 < r/8),
    hrt.eventually_lt_const (by positivity : 0 < 1/(16*C₀)),
    hrt.eventually_lt_const (one_pos : (0:ℝ) < 1)]
    with τ small slope ht ht1 hτe hτd hτw hρr hρC hρ1
  change 0 < τ at ht
  intro w q z hq hq1 hs sep data α a s u R ρ i hi j
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < r/8 at hρr
  change ρ < 1/(16*C₀) at hρC
  change ρ < 1 at hρ1
  have hερ : ε₀*ρ < ε₀ := mul_lt_of_lt_one_right hε₀ hρ1
  obtain ⟨mass,growth⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  obtain ⟨dslope,bslope⟩ := slope w q z hq hq1 hs sep data i hi j
  have boff : |stackMiddle a u i j| < ε₀ :=
    ((stack_middle_bound hq hq1 ht ht1 hs sep (by linarith : 3*τ ≤ d) data i hi j).1.trans
      small).trans_lt hερ
  have hpole : 0 ≤ 2 * (stackSize N M * (τ * Real.exp 1)) * stackPoleBound τ :=
    mul_nonneg (by positivity) (stackPoleBound_nonneg τ)
  have bβ : |(α i + α (i+1))/2| < ε₀ := by
    have g1 := growth i (Finset.mem_Icc.mpr ⟨hi.1,hi.2.le⟩)
    have g2 := growth (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    change |α i| ≤ _ at g1
    change |α (i+1)| ≤ _ at g2
    rw [abs_div,abs_two]
    have hg : 0 ≤ 4 * ((M+2 : ℕ) : ℝ) * (τ * (2*|Real.log τ|)) := by positivity
    unfold stackFactor at small
    linarith [abs_add_le (α i) (α (i+1))]
  have log1 : 1 ≤ |Real.log τ| := by
    have := (Real.log_lt_log ht hτe).le
    rw [Real.log_exp] at this
    rw [le_abs']
    exact Or.inl this
  have t0 : 0 ≤ τ*|Real.log τ| := by positivity
  have βK : |(α i + α (i+1))/2| ≤ K₀*(τ*|Real.log τ|) := by
    have g1 := growth i (Finset.mem_Icc.mpr ⟨hi.1,hi.2.le⟩)
    have g2 := growth (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    change |α i| ≤ _ at g1
    change |α (i+1)| ≤ _ at g2
    rw [abs_div,abs_two]
    have k : 8*((M+2 : ℕ) : ℝ) ≤ K₀ := by
      unfold K₀
      linarith [show 0 ≤ 16*C₀ by positivity,show 0 ≤ stackSize N M*Real.exp 1 by positivity]
    have := mul_le_mul_of_nonneg_right k t0
    linarith [abs_add_le (α i) (α (i+1))]
  have wK (l) : |middleWeight s i (M+2) l| ≤ K₀*(τ*|Real.log τ|) := by
    have k : stackSize N M*Real.exp 1 ≤ K₀ := by
      unfold K₀
      linarith [show 0 ≤ 16*C₀ by positivity,show 0 ≤ 8*((M+2 : ℕ) : ℝ) by positivity]
    have top : stackSize N M * (τ * Real.exp 1) ≤ K₀*(τ*|Real.log τ|) := by
      calc _ = stackSize N M*Real.exp 1*(τ*1) := by ring
        _ ≤ stackSize N M*Real.exp 1*(τ*|Real.log τ|) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right k t0
    have one {k : ℕ} (hk : 0 < k ∧ k < M+2) (l : Fin (n k)) : |s k l/2| ≤ K₀*(τ*|Real.log τ|) := by
      have h1 := (Finset.single_le_sum (f := fun j => |s k j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans (mass k hk)
      rw [abs_div,abs_two]
      linarith [abs_nonneg (s k l)]
    have z0 : (0:ℝ) ≤ K₀*(τ*|Real.log τ|) := by positivity
    rcases l with l|l
    · by_cases hk : 0 < i-1 ∧ i-1 < M+2
      · rw [middleWeight,ite_eq_left hk]
        exact one hk l
      · rw [middleWeight,ite_eq_right hk,abs_zero]
        exact z0
    · by_cases hk : 0 < i+1 ∧ i+1 < M+2
      · rw [middleWeight,ite_eq_left hk,abs_neg]
        exact one hk l
      · rw [middleWeight,ite_eq_right hk,abs_zero]
        exact z0
  have hL : stackSize N M * (τ * Real.exp 1) < ε₀ := by
    have := (lt_div_iff₀ (by positivity)).mp hτw
    linarith
  have bw (l) : |middleWeight s i (M+2) l| < ε₀ := by
    have one {k : ℕ} (hk : 0 < k ∧ k < M+2) (l : Fin (n k)) : |s k l/2| < ε₀ := by
      have h1 := (Finset.single_le_sum (f := fun j => |s k j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans (mass k hk)
      rw [abs_div,abs_two]
      linarith [abs_nonneg (s k l)]
    rcases l with l|l
    · by_cases hk : 0 < i-1 ∧ i-1 < M+2
      · rw [middleWeight,ite_eq_left hk]
        exact one hk l
      · rw [middleWeight,ite_eq_right hk,abs_zero]
        exact hε₀
    · by_cases hk : 0 < i+1 ∧ i+1 < M+2
      · rw [middleWeight,ite_eq_left hk,abs_neg]
        exact one hk l
      · rw [middleWeight,ite_eq_right hk,abs_zero]
        exact hε₀
  obtain ⟨ψ,lifts,hψ⟩ := exists_middleLifts hd' hdπ (stackSeparated_mono sep (min_le_left d 3)) i hi j
  let I : Fin (M+2) := ⟨i,hi.2⟩
  have leκ' : ε₀ ≤ min κ (min (ε I) (η I)) := Finset.inf'_le _ (Finset.mem_univ I)
  have le₀ : ε₀ ≤ min (ε I) (η I) := leκ'.trans (min_le_right _ _)
  have leκ : ε₀ ≤ κ := leκ'.trans (min_le_left _ _)
  have le : ε₀ ≤ ε I := le₀.trans (min_le_left _ _)
  have leη : ε₀ ≤ η I := le₀.trans (min_le_right _ _)
  have leC : C I ≤ C₀ := Finset.single_le_sum (fun l _ => (hC l).le) (Finset.mem_univ I)
  obtain ⟨X,G,g⟩ := H I (stackMiddle a u i j) (stackMiddleSlope a u i j) ((α i + α (i+1))/2)
    (middleWeight s i (M+2)) ψ (boff.trans_le le) ((bslope.trans_lt hερ).trans_le le)
    (bβ.trans_le le) (fun l => (bw l).trans_le le) hψ
  have g' := g.mono le leC
  obtain ⟨am,ap⟩ := stack_mark_away sep (by linarith : 3*(d/3) ≤ d) i hi j
  obtain ⟨sH,h0,hx,hy⟩ := middleHeight_jet hW a s α i j lifts
    (fun l => ⟨hd'.trans_le (hψ l).1,(hψ l).2.trans_lt (by linarith)⟩) dslope
    (stack_middle_robin s α (by positivity) (a i j) am ap)
  obtain ⟨G0,dG⟩ := middleGraph_jet hW hε₀ g' sH h0 hx hy
  obtain ⟨P,cP,P0,dP,eP,hP⟩ := graph_extension_holder hε₀ hC₀
    (fun x hx => ⟨g'.smooth x hx,g'.jets x hx⟩) G0 dG
  have hrε : r ≤ ε₀ := (min_le_left _ _).trans (by linarith)
  have S0 : middleSurface W (((stackMiddle a u i j,stackMiddleSlope a u i j),
      ((α i + α (i+1))/2,(middleWeight s i (M+2),ψ))),(0:Plane)) = 0 := by
    have f0 : (fun x => markBase W x + middleHeight W
        (((α i + α (i+1))/2,(middleWeight s i (M+2),ψ)),x)) (0,0) = stackMiddle a u i j := by
      change markBase W 0 + _ = _
      rw [(markBase_jet hW).2.1,zero_add]
      exact h0
    change stackMoved _ _ (markBase W) (fun y => middleHeight W (_,y)) (0,0) = 0
    unfold stackMoved articleHalfRecenteringProductSurface
    rw [articleVerticalGraphLift_center_value _ _ f0,articleHalfRecenteringMap_markedPoint]
    rfl
  have m0 : (0:Plane) ∈ ball (0:Plane) ε₀ := mem_ball_self hε₀
  have X0 : X 0 = 0 := by
    have := g'.inverse 0 m0
    rwa [S0] at this
  refine ⟨ψ,X,Function.curry P,lifts,hψ,cP,P0,dP,?_,?_,⟨⟨boff.trans_le leκ,(bslope.trans_lt hερ).trans_le leκ,βK,wK⟩,
    ⟨X0,(g'.smooth_base 0 m0).continuousAt⟩,fun y hy => (g'.base y (ball_subset_ball hrε hy)).trans_le (min_le_left _ _)⟩,?_,?_,?_⟩
  · intro y hy
    have hy' := ball_subset_ball hrε hy
    exact ⟨(g'.base y hy').trans_le ((min_le_right _ _).trans (min_le_left _ _)),(g'.graph y hy').trans (Prod.ext rfl (eP hy).symm)⟩
  · intro y hy
    have h1 : P =ᶠ[𝓝 y] G := eP.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
    have hy' := ball_subset_ball hrε hy
    exact (g'.smooth_top (by norm_num) hy' (smooth I _ _ _ _ ψ (boff.trans_le leη)
      ((bslope.trans_lt hερ).trans_le leη) (bβ.trans_le leη) (fun l => (bw l).trans_le leη) hψ _
      ((g'.base y hy').trans_le ((min_le_right _ _).trans (min_le_right _ _))))).congr_of_eventuallyEq h1
  · have hR : R = 5/2*ρ := rfl
    linarith
  · intro R' hR' hRr' e he he1
    have Q := hP R' hR' hRr' e he he1
    exact ⟨Q.1,Q.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  intro x hx
  have hn := (physicalRadiusFlatDisplacement_norm_bounds x).1.trans hx
  have hb := (hP r hr le_rfl (1/2) (by norm_num) (by norm_num)).2.2 x (by
    rw [mem_ball,dist_zero_right]
    linarith)
  have hk : ρ*(16*C₀) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp hρC).le
  have hsq : ρ^2 = τ := Real.sq_sqrt ht.le
  have hb' := hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hC₀.le)
  constructor
  · exact hb'.trans (by nlinarith [mul_le_mul_of_nonneg_right hk pos.le])
  · rw [← hsq]
    exact hb'.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hK₀ (sq_nonneg ρ)))


end SteklovLean.Realization.Finite.BridgeScale

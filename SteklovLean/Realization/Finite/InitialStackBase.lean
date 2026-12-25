module

public import SteklovLean.Realization.Finite.ArticleStackingMiddleSmooth
public import SteklovLean.Realization.Finite.InitialHalfBase
public import SteklovLean.Realization.Finite.RecenterRing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The critical annulus in the recentered frame

At a half centre of the stacking the frame is recentered at the midpoint of the two sheets. The
critical annulus itself is a smooth graph in the recentered frame. Its value and slope at the centre
are bounded by a constant times the displacement and the slope of the recentering.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- **The centre of a graph in a smooth family.** If the graph for the parameter `π₀` is the graph of
`B` with `B(0)=0`, `DB(0)=0`, then value and slope at the centre of the graph for the parameter `π`
are at most `L ‖π-π₀‖`. -/
theorem family_centre {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : P × Plane → Plane × ℝ}
    {π₀ : P} {B : Plane → ℝ} (hS : ContDiffAt ℝ ∞ S (π₀,0))
    (h0 : ∀ᶠ x in 𝓝 (0:Plane), S (π₀,x) = (x,B x)) (b0 : B 0 = 0) (b1 : HasFDerivAt B (0 : Plane →L[ℝ] ℝ) 0)
    {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ (π : P) (δ ε : ℝ) (X : Plane → Plane) (G : Plane → ℝ), 0 < ε →
      ‖X 0‖ < η → ‖X 0‖ < ε → ‖π-π₀‖ < η → graphData S n δ ε C π X G →
        |G 0| ≤ L*‖π-π₀‖ ∧ ‖fderiv ℝ G 0‖ ≤ L*‖π-π₀‖ := by
  obtain ⟨K,t,ht,hK⟩ := (hS.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨K',t',ht',hK'⟩ := ((hS.fderiv_right (m := 1) (by simp))).exists_lipschitzOnWith
  have sm := (hS.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  obtain ⟨η₁,hη₁,s₁⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem ht ht') sm)
  obtain ⟨η₂,hη₂,s₂⟩ := Metric.mem_nhds_iff.mp h0
  let η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  let L := (K:ℝ)+K*K+(C+1)*(K'*(1+K))+1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨η,L,hη,hL,?_⟩
  intro π δ ε X G hε hx hxε hπ g
  let d := ‖π-π₀‖
  have hd : 0 ≤ d := norm_nonneg _
  let x := X 0
  have o : (0:Plane) ∈ ball (0:Plane) ε := mem_ball_self hε
  have gx : S (π,x) = (0,G 0) := g.graph 0 o
  have mem {q : P} {y : Plane} (h₁ : ‖q-π₀‖ < η) (h₂ : ‖y‖ < η) : (q,y) ∈ ball ((π₀,0) : P × Plane) η₁ := by
    rw [mem_ball,Prod.dist_eq,dist_eq_norm,dist_zero_right]
    exact (max_lt h₁ h₂).trans_le (min_le_left _ _)
  have near (y : Plane) (h : ‖y‖ < η) : S (π₀,y) = (y,B y) :=
    s₂ (by rw [mem_ball_zero_iff]; exact h.trans_le (min_le_right _ _))
  have z0 : ‖π₀-π₀‖ < η := by simpa using hη
  have m₁ := s₁ (mem hπ hx)
  have m₂ := s₁ (mem z0 hx)
  have m₃ := s₁ (mem z0 (y := 0) (by simpa using hη))
  -- the value
  have v₁ : dist (S (π,x)) (S (π₀,x)) ≤ K*d := by
    refine (hK.dist_le_mul _ m₁.1.1 _ m₂.1.1).trans (mul_le_mul_of_nonneg_left ?_ K.2)
    rw [Prod.dist_eq,dist_self,dist_eq_norm]; exact max_le le_rfl hd
  rw [gx,near x hx,Prod.dist_eq] at v₁
  have x1 : ‖x‖ ≤ K*d := by
    have := (le_max_left _ _).trans v₁
    rwa [dist_zero_left] at this
  have v₂ : |G 0-B x| ≤ K*d := (le_max_right _ _).trans v₁
  have v₃ : |B x| ≤ K*(K*d) := by
    have h := hK.dist_le_mul _ m₂.1.1 _ m₃.1.1
    have e : dist ((π₀,x) : P × Plane) (π₀,0) = ‖x‖ := by
      rw [Prod.dist_eq,dist_self,dist_zero_right]; exact max_eq_right (norm_nonneg x)
    rw [near x hx,near 0 (by simpa using hη),e] at h
    have h₁ : dist (B x) (B 0) ≤ K*‖x‖ := (le_max_right _ _).trans h
    rw [b0,dist_zero_right] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_left x1 K.2)
  have KK : 0 ≤ (K:ℝ) := K.2
  have KK' : 0 ≤ (K':ℝ) := K'.2
  refine ⟨?_,?_⟩
  · have t := abs_add_le (G 0-B x) (B x)
    rw [sub_add_cancel] at t
    have : 0 ≤ (C+1)*(K'*(1+K))*d := by positivity
    unfold L; nlinarith
  -- the slope
  let J : Plane →L[ℝ] P × Plane := ContinuousLinearMap.inr ℝ P Plane
  let D (q : P) (y : Plane) : Plane →L[ℝ] Plane × ℝ := (fderiv ℝ S (q,y)).comp J
  have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P Plane
  have dS {q : P} {y : Plane} (h : ContDiffAt ℝ 1 S (q,y)) :
      HasFDerivAt (fun y => S (q,y)) (D q y) y :=
    HasFDerivAt.comp (g := S) y (h.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right q y)
  have D0 : D π₀ 0 = (ContinuousLinearMap.id ℝ Plane).prod 0 :=
    (dS m₃.2).unique (((hasFDerivAt_id (𝕜 := ℝ) (0:Plane)).prodMk b1).congr_of_eventuallyEq h0)
  have close : ‖D π x-(ContinuousLinearMap.id ℝ Plane).prod 0‖ ≤ K'*(1+K)*d := by
    rw [← D0]
    have e : D π x-D π₀ 0 = (fderiv ℝ S (π,x)-fderiv ℝ S (π₀,0)).comp J := by
      simp only [D,ContinuousLinearMap.sub_comp]
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hJ).trans ?_)
    have h := hK'.dist_le_mul _ m₁.1.2 _ m₃.1.2
    rw [dist_eq_norm] at h
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ KK'
    rw [Prod.dist_eq,dist_eq_norm,dist_zero_right]
    refine max_le ?_ (x1.trans ?_)
    · change d ≤ _; nlinarith [mul_nonneg KK hd]
    · nlinarith
  let T := D π x-(ContinuousLinearMap.id ℝ Plane).prod 0
  let H : Plane → Plane := fun y => (S (π,y)).1
  have dx := dS m₁.2
  have dH : HasFDerivAt H ((ContinuousLinearMap.fst ℝ Plane ℝ).comp (D π x)) x :=
    (ContinuousLinearMap.fst ℝ Plane ℝ).hasFDerivAt.comp x dx
  have dV : HasFDerivAt (fun y => (S (π,y)).2) ((ContinuousLinearMap.snd ℝ Plane ℝ).comp (D π x)) x :=
    (ContinuousLinearMap.snd ℝ Plane ℝ).hasFDerivAt.comp x dx
  have Hx : H x = 0 := congrArg Prod.fst gx
  have dG : HasFDerivAt G (fderiv ℝ G 0) (H x) := by
    rw [Hx]
    exact ((g.smooth 0 o).differentiableAt (by exact_mod_cast (show n ≠ 0 by omega))).hasFDerivAt
  have ev : (fun y => (S (π,y)).2) =ᶠ[𝓝 x] G ∘ H := by
    have h₁ : ∀ᶠ y in 𝓝 x, H y ∈ ball (0:Plane) ε :=
      dH.continuousAt.eventually (by rw [Hx]; exact isOpen_ball.mem_nhds o)
    have h₂ : ∀ᶠ y in 𝓝 x, y ∈ ball (0:Plane) ε :=
      isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact hxε)
    filter_upwards [h₁,h₂] with y k₁ k₂
    have := g.graph (H y) k₁
    rw [g.inverse y k₂] at this
    exact congrArg Prod.snd this
  have eq := dV.unique ((dG.comp x dH).congr_of_eventuallyEq ev)
  have e : fderiv ℝ G 0 = (ContinuousLinearMap.snd ℝ Plane ℝ).comp T-
      (fderiv ℝ G 0).comp ((ContinuousLinearMap.fst ℝ Plane ℝ).comp T) := by
    ext
    · have := congrArg (fun A : Plane →L[ℝ] ℝ => A (1,0)) eq
      simp [T] at this ⊢
      linarith
    · have := congrArg (fun A : Plane →L[ℝ] ℝ => A (0,1)) eq
      simp [T] at this ⊢
      linarith
  have jet : ‖fderiv ℝ G 0‖ ≤ C := by
    have := g.jets 0 o 1 hn
    rwa [norm_iteratedFDeriv_one] at this
  have T0 := norm_nonneg T
  have n₁ : ‖(ContinuousLinearMap.snd ℝ Plane ℝ).comp T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left T0 (ContinuousLinearMap.norm_snd_le ℝ Plane ℝ))
  have n₂ : ‖(ContinuousLinearMap.fst ℝ Plane ℝ).comp T‖ ≤ ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left T0 (ContinuousLinearMap.norm_fst_le ℝ Plane ℝ))
  have n₃ : ‖(fderiv ℝ G 0).comp ((ContinuousLinearMap.fst ℝ Plane ℝ).comp T)‖ ≤ C*‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul jet n₂ (norm_nonneg _) hC)
  have := (norm_sub_le ((ContinuousLinearMap.snd ℝ Plane ℝ).comp T)
    ((fderiv ℝ G 0).comp ((ContinuousLinearMap.fst ℝ Plane ℝ).comp T))).trans (add_le_add n₁ n₃)
  rw [← e] at this
  refine this.trans ?_
  have c' : ‖T‖+C*‖T‖ ≤ (C+1)*(K'*(1+K)*d) := by
    calc _ = (C+1)*‖T‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left close (by positivity)
  refine c'.trans ?_
  have : 0 ≤ (K:ℝ)*d := by positivity
  have : 0 ≤ (K:ℝ)*K*d := by positivity
  unfold L; nlinarith

/-- The base graph read on the Euclidean plane: jets, value and slope. -/
theorem near_jets {K r σ : ℝ} {n : ℕ} {B : Plane → ℝ} (hr : 0 < r)
    (s : ∀ y ∈ ball (0:Plane) r, ContDiffAt ℝ ∞ B y)
    (j : ∀ y ∈ ball (0:Plane) r, ∀ l ≤ n, ‖iteratedFDeriv ℝ l B y‖ ≤ K)
    (h0 : |B 0| ≤ σ) (h1 : ‖fderiv ℝ B 0‖ ≤ σ) :
    AuxGraph.NearJets n K r σ fun x : EPlane => B (x 0,x 1) := by
  have hp (x : EPlane) (hx : x ∈ ball (0:EPlane) r) : planeCoords x ∈ ball (0:Plane) r := by
    rw [mem_ball_zero_iff] at hx ⊢; exact (planeCoords_norm x).trans_lt hx
  have hn : ‖planeCoords‖ ≤ 1 := planeCoords.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]; exact planeCoords_norm x
  have sB : ContDiffOn ℝ ∞ B (ball 0 r) := fun y hy => (s y hy).contDiffWithinAt
  refine ⟨fun x hx => (ContDiffAt.comp (g := B) (f := planeCoords) x (s _ (hp x hx))
    planeCoords.contDiff.contDiffAt).contDiffWithinAt,fun l hl x hx => ?_,h0,?_⟩
  · have hU : IsOpen (planeCoords ⁻¹' ball (0:Plane) r) := isOpen_ball.preimage planeCoords.continuous
    have e := planeCoords.iteratedFDerivWithin_comp_right (f := B) (s := ball (0:Plane) r) (n := ∞)
      sB isOpen_ball.uniqueDiffOn hU.uniqueDiffOn (hp x hx) (i := l) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen l hU (hp x hx),
      iteratedFDerivWithin_of_isOpen l isOpen_ball (hp x hx)] at e
    change ‖iteratedFDeriv ℝ l (B ∘ planeCoords) x‖ ≤ K
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (j _ (hp x hx) l hl))
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) hn
  · have d : HasFDerivAt B (fderiv ℝ B 0) (planeCoords 0) := by
      rw [map_zero]
      exact ((s 0 (mem_ball_self hr)).differentiableAt (by simp)).hasFDerivAt
    have := (HasFDerivAt.comp (g := B) (f := planeCoords) 0 d planeCoords.hasFDerivAt).fderiv
    change ‖fderiv ℝ (B ∘ planeCoords) 0‖ ≤ σ
    rw [this]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hn)).trans h1

/-- Neumann condition of the critical annulus over its horizontal chart at a mark. -/
theorem markBase_neumann {W : Plane → Plane} {δ : ℝ} (h : marksInverse W δ) :
    ∀ᶠ y : ℝ in 𝓝 0, HasDerivAt (fun x : ℝ => markBase W (x,y)) 0 0 := by
  obtain ⟨e,he,hm,h0,hs,hB,hv,hj,hg⟩ :=
    articleActualAnnulus_verticalGraph_height_zero_jet (θ := 0) (by norm_num : (0:ℝ)<4/5) (by norm_num)
  have n := stack_edge_base_neumann he hm h0 hs hg hB
  have line : Tendsto (fun y : ℝ => ((0,y) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [n,line.eventually (eventually_eventually_nhds.mpr (marksInverse_chart h he hg)),
    line.eventually ((hB.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by norm_num))] with y a b c
  have dx : HasDerivAt (fun x : ℝ => (x,y)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d := c.differentiableAt_one.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x,y)) 0 dx
  have d : HasDerivAt (fun x : ℝ => stackBaseHeight 0 e (x,y)) 0 0 := d.congr_deriv a
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [dx.continuousAt.eventually b] with x hx
  exact hx.2.symm

/-- The base points of a graph in a smooth family are smooth to all orders. -/
theorem graphData_base_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : P × Plane → Plane × ℝ} {n : ℕ} (hn : 1 ≤ n) {δ ε C : ℝ} {π : P} {X : Plane → Plane}
    {G : Plane → ℝ} (g : graphData S n δ ε C π X G) {y : Plane} (hy : y ∈ ball (0 : Plane) ε)
    (hS : ContDiffAt ℝ ∞ S (π,X y)) : ContDiffAt ℝ ∞ X y := by
  have hs : ContDiffAt ℝ ∞ (fun x => S (π,x)) (X y) :=
    ContDiffAt.comp (g := S) (f := fun x : Plane => (π,x)) (X y) hS (by fun_prop)
  refine right_inverse_smooth (H := fun x => (S (π,x)).1) hs.fst
    ((g.smooth_base y hy).of_le (by exact_mod_cast hn)) ?_
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact congrArg Prod.fst (g.graph z hz)

/-- **The critical annulus in the recentered frame.** For small displacement `b` and slope `p` of the
recentering, the annulus of parameter `4/5` near a mark is a smooth graph over a fixed disc in the
recentered frame. Its jets are bounded, value and slope at the centre are at most
`K max(|b|,|p|)`, and it meets the edge orthogonally. -/
theorem stacking_base {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) {δ' : ℝ} (hδ' : 0 < δ') :
    ∃ r K ε : ℝ, 0 < r ∧ 0 < K ∧ 0 < ε ∧ ∀ b p : ℝ, |b| < ε → |p| < ε →
      ∃ (X : Plane → Plane) (B : Plane → ℝ),
        (∀ y ∈ ball (0:Plane) r, ‖X y‖ < δ' ∧ stackMoved b p (markBase W) (fun _ => 0) (X y) = (y,B y)) ∧
        AuxGraph.NearJets 6 K r (K*max |b| |p|) (fun x : EPlane => B (x 0,x 1)) ∧
        AuxGraph.EdgeFlat r (fun x : EPlane => B (x 0,x 1)) ∧
        ∀ y ∈ ball (0:Plane) r, ContDiffAt ℝ ∞ X y ∧ ContDiffAt ℝ ∞ B y := by
  let S := middleSurface (J := Fin 0) W
  let π (b p : ℝ) : MiddleFrame (Fin 0) := ((b,p),(0,(0,0)))
  have eS (b p : ℝ) (x : Plane) : S (π b p,x) = stackMoved b p (markBase W) (fun _ => 0) x := by
    change stackMoved b p (markBase W) (fun y => middleHeight W ((0,(0,0)),y)) x = _
    congr 1
    funext y
    exact middleHeight_trivial 0 y
  obtain ⟨sB,B0,B1⟩ := markBase_jet hW
  obtain ⟨η,hη,sm⟩ := middleSurface_uniform_smooth (J := Fin 0) hW one_pos
    (show (1:ℝ) < 2*Real.pi by linarith [Real.pi_gt_three])
  have hS : ContDiffAt ℝ ∞ S (π 0 0,0) :=
    sm 0 0 0 0 0 (by simpa) (by simpa) (by simpa) (fun j => j.elim0) (fun j => j.elim0) 0 (by simpa)
  have dB : HasFDerivAt (markBase W) (0 : Plane →L[ℝ] ℝ) 0 := by
    rw [← B1]; exact (sB.differentiableAt (by simp)).hasFDerivAt
  -- uniform neighbourhoods
  have eN : ∀ᶠ x : Plane in 𝓝 0, HasDerivAt (fun t : ℝ => markBase W (t,x.2)) 0 0 :=
    (continuous_snd.tendsto (0:Plane)).eventually (markBase_neumann hW)
  have eV : ∀ᶠ x : Plane in 𝓝 0, ‖articleVerticalProductCLM (x,markBase W x)‖ < 1/2 := by
    have c : ContinuousAt (fun x : Plane => ‖articleVerticalProductCLM (x,markBase W x)‖) 0 :=
      (articleVerticalProductCLM.continuous.continuousAt.comp
        (continuousAt_id.prodMk sB.continuousAt)).norm
    refine c.eventually_lt_const ?_
    change ‖articleVerticalProductCLM ((0:Plane),markBase W 0)‖ < 1/2
    rw [B0,show ((0:Plane),(0:ℝ)) = 0 from rfl,map_zero,norm_zero]; norm_num
  obtain ⟨κ,hκ,hN⟩ := Metric.eventually_nhds_iff_ball.mp (eN.and eV)
  obtain ⟨δ₁,hδ₁,side⟩ := Recenter.recenter_side
  obtain ⟨δ₂,hδ₂,reg⟩ := Recenter.recenter_smooth true
  -- the family of graphs
  have pick : ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ ≤ δ' ∧ d₀ ≤ η ∧ d₀ ≤ κ :=
    ⟨min δ' (min η κ),lt_min hδ' (lt_min hη hκ),min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨d₀,hd₀,d1,d2,d3⟩ := pick
  obtain ⟨ε₁,C,hε₁,hC,gr⟩ := middleGraph_uniform (J := Fin 0) hW one_pos
    (show (1:ℝ) < 2*Real.pi by linarith [Real.pi_gt_three]) 6 hd₀
  obtain ⟨ζ,L,hζ,hL,cen⟩ := family_centre hS (middleSurface_trivial hW 0) B0 dB (n := 6) (by norm_num) hC.le
  -- a second family with small base points; it is the first one on a smaller disc
  obtain ⟨ε₂,C₂,hε₂,_,gr₂⟩ := middleGraph_uniform (J := Fin 0) hW one_pos
    (show (1:ℝ) < 2*Real.pi by linarith [Real.pi_gt_three]) 6 (lt_min hζ hε₁)
  let r := min ε₁ ε₂
  have hr : 0 < r := lt_min hε₁ hε₂
  let ε := min (min ε₁ ε₂) (min (min ζ η) (min δ₁ δ₂))
  have hε : 0 < ε := lt_min hr (lt_min (lt_min hζ hη) (lt_min hδ₁ hδ₂))
  have l1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : ε ≤ ζ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have l4 : ε ≤ η := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have l5 : ε ≤ δ₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l6 : ε ≤ δ₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨r,C+L,ε,hr,by positivity,hε,fun b p hb hp => ?_⟩
  obtain ⟨X,B,g⟩ := gr b p 0 0 0 (hb.trans_le l1) (hp.trans_le l1) (by simpa) (fun j => j.elim0)
    (fun j => j.elim0)
  obtain ⟨X₂,B₂,g₂⟩ := gr₂ b p 0 0 0 (hb.trans_le l2) (hp.trans_le l2) (by simpa) (fun j => j.elim0)
    (fun j => j.elim0)
  have g : graphData S 6 d₀ ε₁ C (π b p) X B := g
  have small (y : Plane) (hy : y ∈ ball (0:Plane) r) : ‖X y‖ < min ζ ε₁ := by
    have hy₂ : y ∈ ball (0:Plane) ε₂ := ball_subset_ball (min_le_right _ _) hy
    have b₂ := g₂.base y hy₂
    have i := g.inverse (X₂ y) (by rw [mem_ball_zero_iff]; exact b₂.trans_le (min_le_right _ _))
    have q : S (π b p,X₂ y) = (y,B₂ y) := g₂.graph y hy₂
    rw [q] at i
    change X y = X₂ y at i
    rwa [i]
  have o : (0:Plane) ∈ ball (0:Plane) r := mem_ball_self hr
  have sub : ball (0:Plane) r ⊆ ball 0 ε₁ := ball_subset_ball (min_le_left _ _)
  have top (y : Plane) (hy : y ∈ ball (0:Plane) r) : ContDiffAt ℝ ∞ B y :=
    g.smooth_top (by norm_num) (sub hy) (sm b p 0 0 0 (hb.trans_le l4) (hp.trans_le l4) (by simpa)
      (fun j => j.elim0) (fun j => j.elim0) (X y) ((g.base y (sub hy)).trans_le d2))
  have np : ‖π b p-π 0 0‖ = max |b| |p| := by
    simp only [π,Prod.mk_sub_mk,sub_zero,Prod.norm_def,norm_zero,Real.norm_eq_abs]
    simp
  have mp : 0 ≤ max |b| |p| := (abs_nonneg b).trans (le_max_left _ _)
  obtain ⟨c1,c2⟩ := cen (π b p) d₀ ε₁ X B hε₁ ((small 0 o).trans_le (min_le_left _ _))
    ((small 0 o).trans_le (min_le_right _ _)) (by rw [np]; exact (max_lt hb hp).trans_le l3) g
  rw [np] at c1 c2
  have up : L*max |b| |p| ≤ (C+L)*max |b| |p| := mul_le_mul_of_nonneg_right (by linarith) mp
  refine ⟨X,B,fun y hy => ⟨(g.base y (sub hy)).trans_le d1,(eS b p (X y)).symm.trans (g.graph y (sub hy))⟩,
    near_jets hr top (fun y hy l hl => (g.jets y (sub hy) l hl).trans (by linarith))
      (c1.trans up) (c2.trans up),?_,fun y hy => ⟨graphData_base_smooth (by norm_num) g (sub hy)
        (sm b p 0 0 0 (hb.trans_le l4) (hp.trans_le l4) (by simpa) (fun j => j.elim0)
          (fun j => j.elim0) (X y) ((g.base y (sub hy)).trans_le d2)),top y hy⟩⟩
  -- the edge
  intro z hz z0
  let y : Plane := (z 0,z 1)
  have hy : y ∈ ball (0:Plane) r := by
    rw [mem_ball_zero_iff] at hz ⊢; exact (planeCoords_norm z).trans_lt hz
  let x := X y
  let Y : Plane → ExteriorAmbient := fun x => articleVerticalProductCLM (x,markBase W x)
  let T := articleHalfRecenteringMap b p
  have eq (x : Plane) : S (π b p,x) = ((T (Y x) 0,T (Y x) 1),T (Y x) 2) := by
    rw [eS]
    simp only [stackMoved,articleHalfRecenteringProductSurface,articleVerticalGraphLift,add_zero]
    rfl
  have gx : S (π b p,x) = (y,B y) := g.graph y (sub hy)
  obtain ⟨hn,hv⟩ := hN x (by rw [mem_ball_zero_iff]; exact (g.base y (sub hy)).trans_le d3)
  let q : Recenter.Shift := (b,WithLp.toLp 2 ![0,p])
  have q1 : q.2.ofLp 1 = p := rfl
  have qn : ‖q‖ < ε := by
    rw [Prod.norm_def]
    refine max_lt hb ?_
    change ‖WithLp.toLp 2 ![(0:ℝ),p]‖ < ε
    rw [EuclideanSpace.norm_eq]
    simpa [Fin.sum_univ_two,Real.sqrt_sq_eq_abs] using hp
  have rT : Recenter.recenter true q = T := rfl
  have T0 : (T (Y x)).ofLp 0 = 0 := by
    have : T (Y x) 0 = y.1 := by rw [eq] at gx; exact congrArg (fun a => a.1.1) gx
    exact this.trans z0
  have Y0 : (Y x).ofLp 0 = 0 := (side q (qn.trans_le l5) (Y x) hv.le).2.mp T0
  have x0 : x.1 = 0 := Y0
  obtain ⟨r1,r2⟩ := reg q (qn.trans_le l6) (Y x) hv.le
  obtain ⟨c,hc,dc⟩ := articleHalfRecenteringMap_fderiv_preserves_edge_normal b p (Y x) Y0 (r2 rfl)
  have dT : DifferentiableAt ℝ T (Y x) := by
    have := ContDiffAt.comp (g := fun z : Recenter.Shift × ExteriorAmbient => Recenter.recenter true z.1 z.2)
      (f := fun X : ExteriorAmbient => (q,X)) (Y x) r1 (contDiffAt_const.prodMk contDiffAt_id)
    exact this.differentiableAt (by simp)
  let γ : ℝ → Plane := fun t => (t,x.2)
  have γ0 : γ 0 = x := Prod.ext x0.symm rfl
  have dγ : HasDerivAt γ (1,0) 0 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have dY : HasDerivAt (Y ∘ γ) (EuclideanSpace.single 0 1) 0 := by
    apply (articleVerticalProductCLM.hasFDerivAt.comp_hasDerivAt 0 (dγ.prodMk hn)).congr_deriv
    ext i
    fin_cases i <;> simp [articleVerticalProductCLM,EuclideanSpace.single]
  have dTY : HasDerivAt (T ∘ Y ∘ γ) (c • EuclideanSpace.single 0 1) 0 := by
    rw [← dc]
    refine HasFDerivAt.comp_hasDerivAt (l := T) 0 ?_ dY
    rw [Function.comp_apply,γ0]
    exact dT.hasFDerivAt
  have co (i : Fin 3) := HasFDerivAt.comp_hasDerivAt (l := fun X : ExteriorAmbient => X i) 0
    (EuclideanSpace.proj (𝕜 := ℝ) i : ExteriorAmbient →L[ℝ] ℝ).hasFDerivAt dTY
  have dH : HasDerivAt (fun t => (S (π b p,γ t)).1) (c,0) 0 := by
    refine (((co 0).prodMk (co 1)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    · simp
    · change (S (π b p,γ t)).1 = _
      rw [eq]; rfl
  have dV : HasDerivAt (fun t => (S (π b p,γ t)).2) 0 0 := by
    refine ((co 2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    · simp
    · change (S (π b p,γ t)).2 = _
      rw [eq]; rfl
  have H0 : (S (π b p,γ 0)).1 = y := by rw [γ0,gx]
  have dB' : HasFDerivAt B (fderiv ℝ B y) (S (π b p,γ 0)).1 := by
    rw [H0]; exact ((top y hy).differentiableAt (by simp)).hasFDerivAt
  have dG := dB'.comp_hasDerivAt (f := fun t => (S (π b p,γ t)).1) 0 dH
  have ev : (fun t => (S (π b p,γ t)).2) =ᶠ[𝓝 0] B ∘ fun t => (S (π b p,γ t)).1 := by
    have e₁ : ∀ᶠ t in 𝓝 (0:ℝ), (S (π b p,γ t)).1 ∈ ball (0:Plane) ε₁ :=
      dH.continuousAt.eventually (by beta_reduce; rw [H0]; exact isOpen_ball.mem_nhds (sub hy))
    have e₂ : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ ball (0:Plane) ε₁ :=
      dγ.continuousAt.eventually (by
        rw [γ0]
        exact isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact (small y hy).trans_le (min_le_right _ _)))
    filter_upwards [e₁,e₂] with t k₁ k₂
    have := g.graph _ k₁
    rw [g.inverse _ k₂] at this
    exact congrArg Prod.snd this
  have zero : fderiv ℝ B y (c,0) = 0 := (dG.congr_of_eventuallyEq ev).unique dV
  have zero' : fderiv ℝ B y (1,0) = 0 := by
    have e : ((c,0):Plane) = c • (1,0) := by simp
    rw [e,map_smul,smul_eq_mul] at zero
    exact (mul_eq_zero.mp zero).resolve_left hc
  have dz : HasFDerivAt (fun x : EPlane => B (x 0,x 1)) ((fderiv ℝ B y).comp planeCoords) z :=
    HasFDerivAt.comp (g := B) (f := planeCoords) z
      ((top y hy).differentiableAt (by simp)).hasFDerivAt planeCoords.hasFDerivAt
  have gs := congrArg (fun A : EPlane →L[ℝ] ℝ => A (EuclideanSpace.single 0 1))
    (AuxGraph.grad_spec (fun x : EPlane => B (x 0,x 1)) z)
  rw [dz.fderiv] at gs
  have pc : planeCoords (EuclideanSpace.single 0 1) = (1,0) := by
    change ((EuclideanSpace.single (0:Fin 2) (1:ℝ)) 0,(EuclideanSpace.single (0:Fin 2) (1:ℝ)) 1) = _
    simp
  simp only [ContinuousLinearMap.comp_apply,pc,zero',innerSL_apply_apply] at gs
  rw [EuclideanSpace.inner_single_right] at gs
  simpa using gs.symm

end SteklovLean.Realization.Finite.InitialError

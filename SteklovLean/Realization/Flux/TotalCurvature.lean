module

public import SteklovLean.Realization.Flux.EndMinimal
public import SteklovLean.Realization.Flux.SmoothBridges

@[expose] public section

/-!
# Finite total curvature

`finiteCurvature M Ψ`: the surface parametrized by `Ψ` over `M` has finite total curvature `∫ |A|² dA`: finitely many immersed pieces
`Φ i '' K i` cover `M`, and on each of them the density `|A|² dA` of `Ψ ∘ Φ i` is integrable. `curvature_near`: near every point at which
`M` has a chart of class `C³` the graph of a small height is an immersed surface of class `C²` with bounded density.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- `Φ` on `K` is an immersed piece of `M` on which `Ψ ∘ Φ` is almost everywhere an immersion of class `C²` with an integrable density
`|A|² dA`. -/
def curvaturePiece (M : Set E3) (Ψ : E3 → E3) (Φ : Plane → E3) (K : Set Plane) : Prop :=
  NullMeasurableSet K ∧ MapsTo Φ K M ∧ (∀ y ∈ K, ContDiffAt ℝ 2 Φ y ∧ Injective (fderiv ℝ Φ y)) ∧
    (∀ᵐ y ∂volume.restrict K, ContDiffAt ℝ 2 (Ψ ∘ Φ) y ∧ Injective (fderiv ℝ (Ψ ∘ Φ) y)) ∧
    IntegrableOn (curvatureDensity (Ψ ∘ Φ)) K

/-- **Finite total curvature** of the surface `Ψ` over `M`. -/
def finiteCurvature (M : Set E3) (Ψ : E3 → E3) : Prop :=
  ∃ (n : ℕ) (Φ : Fin n → Plane → E3) (K : Fin n → Set Plane), M ⊆ ⋃ i, Φ i '' K i ∧ ∀ i, curvaturePiece M Ψ (Φ i) (K i)

/-! ### The density as a function of the jets -/

/-- The density `|A|² dA` for the first derivative `D` and the second derivative `B`. -/
def jetDensity (D : Plane →L[ℝ] E3) (B : Plane →L[ℝ] Plane →L[ℝ] E3) : ℝ :=
  let N := unitCross D
  let g := ⟪D (1,0),D (1,0)⟫*⟪D (0,1),D (0,1)⟫-⟪D (1,0),D (0,1)⟫^2
  (AnnulusGraph.traceForm ⟪D (1,0),D (1,0)⟫ ⟪D (1,0),D (0,1)⟫ ⟪D (0,1),D (0,1)⟫ ⟪N,B (1,0) (1,0)⟫ ⟪N,B (0,1) (0,1)⟫ ⟪N,B (1,0) (0,1)⟫^2-
    2*((⟪N,B (1,0) (1,0)⟫*⟪N,B (0,1) (0,1)⟫-⟪N,B (1,0) (0,1)⟫^2)/g))*Real.sqrt g

theorem density_eq (Ψ : Plane → E3) (y : Plane) : curvatureDensity Ψ y = jetDensity (fderiv ℝ Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y) := rfl

theorem jetDensity_continuousAt {X : Type} [TopologicalSpace X] {s : Set X} {x : X} {D : X → Plane →L[ℝ] E3}
    {B : X → Plane →L[ℝ] Plane →L[ℝ] E3} (hD : ContinuousWithinAt D s x) (hB : ContinuousWithinAt B s x) (inj : Injective (D x)) :
    ContinuousWithinAt (fun z => jetDensity (D z) (B z)) s x := by
  have d (v : Plane) : ContinuousWithinAt (fun z => D z v) s x := hD.clm_apply continuousWithinAt_const
  have b (v w : Plane) : ContinuousWithinAt (fun z => B z v w) s x := (hB.clm_apply continuousWithinAt_const).clm_apply continuousWithinAt_const
  have c : ContinuousWithinAt (fun z => crossOf (D z)) s x := crossOf_continuous.continuousAt.comp_continuousWithinAt hD
  have n : ContinuousWithinAt (fun z => unitCross (D z)) s x := (c.norm.inv₀ (norm_ne_zero_iff.mpr (crossOf_ne_zero inj))).smul c
  have g0 := gram_ne_zero inj
  have g := (((d (1,0)).inner (𝕜 := ℝ) (d (1,0))).mul ((d (0,1)).inner (𝕜 := ℝ) (d (0,1)))).sub (((d (1,0)).inner (𝕜 := ℝ) (d (0,1))).pow 2)
  have l₁ := n.inner (𝕜 := ℝ) (b (1,0) (1,0))
  have l₂ := n.inner (𝕜 := ℝ) (b (0,1) (0,1))
  have l₃ := n.inner (𝕜 := ℝ) (b (1,0) (0,1))
  unfold jetDensity AnnulusGraph.traceForm
  exact ((((((((d (0,1)).inner (𝕜 := ℝ) (d (0,1))).mul l₁).add (((d (1,0)).inner (𝕜 := ℝ) (d (1,0))).mul l₂)).sub
    ((continuousWithinAt_const.mul ((d (1,0)).inner (𝕜 := ℝ) (d (0,1)))).mul l₃)).div g g0).pow 2).sub
      (continuousWithinAt_const.mul (((l₁.mul l₂).sub (l₃.pow 2)).div g g0))).mul (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt g)

/-- **Bounded density near a point** of a convex domain at which `Γ` is of class `C²` up to the boundary and immersed. -/
theorem density_near {Γ : Plane → E3} {D : Set Plane} {y : Plane} (cv : Convex ℝ D) (ft : (interior D).Nonempty) (hy : y ∈ D)
    (h : ContDiffWithinAt ℝ 2 Γ D y) (inj : Injective (fderivWithin ℝ Γ D y)) :
    ∃ r : ℝ, 0 < r ∧ (∀ z ∈ interior D ∩ ball y r, ContDiffAt ℝ 2 Γ z ∧ Injective (fderiv ℝ Γ z)) ∧
      IntegrableOn (curvatureDensity Γ) (interior D ∩ ball y r) := by
  have uD : UniqueDiffOn ℝ D := uniqueDiffOn_convex cv ft
  have d₁ : ContDiffWithinAt ℝ 1 (fderivWithin ℝ Γ D) D y := h.fderivWithin_right uD (by norm_num) hy
  have d₂ : ContinuousWithinAt (fderivWithin ℝ (fderivWithin ℝ Γ D) D) D y :=
    (d₁.fderivWithin_right (m := 0) uD (by norm_num) hy).continuousWithinAt
  have dens := jetDensity_continuousAt d₁.continuousWithinAt d₂ inj
  obtain ⟨u,hu,-,cu⟩ := h.contDiffOn (m := 2) le_rfl (by simp)
  rw [insert_eq_of_mem hy] at hu
  have i := d₁.continuousWithinAt.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds inj)
  have bd := dens.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hu (inter_mem i bd))
  have key (z : Plane) (hz : z ∈ interior D ∩ ball y r) : ContDiffAt ℝ 2 Γ z ∧ Injective (fderiv ℝ Γ z) ∧
      ‖curvatureDensity Γ z‖ ≤ ‖jetDensity (fderivWithin ℝ Γ D y) (fderivWithin ℝ (fderivWithin ℝ Γ D) D y)‖+1 := by
    obtain ⟨-,h₂,h₃⟩ := sub ⟨hz.2,interior_subset hz.1⟩
    have op : interior D ∩ ball y r ∈ 𝓝 z := (isOpen_interior.inter isOpen_ball).mem_nhds hz
    have e : fderivWithin ℝ Γ D =ᶠ[𝓝 z] fderiv ℝ Γ := by
      filter_upwards [isOpen_interior.mem_nhds hz.1] with x hx using fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
    have e₂ : fderivWithin ℝ (fderivWithin ℝ Γ D) D z = fderiv ℝ (fderiv ℝ Γ) z := by
      rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hz.1),e.fderiv_eq]
    refine ⟨cu.contDiffAt (mem_of_superset op fun x hx => (sub ⟨hx.2,interior_subset hx.1⟩).1),?_,?_⟩
    · rw [← e.self_of_nhds]; exact h₂
    · rw [density_eq,← e.self_of_nhds,← e₂]; exact (show ‖_‖ < _ from h₃).le
  refine ⟨r,hr,fun z hz => ⟨(key z hz).1,(key z hz).2.1⟩,?_⟩
  have op : IsOpen (interior D ∩ ball y r) := isOpen_interior.inter isOpen_ball
  have co : ContinuousOn (curvatureDensity Γ) (interior D ∩ ball y r) := fun z hz => by
    have c := (key z hz).1
    have c₁ : ContDiffAt ℝ 1 (fderiv ℝ Γ) z := c.fderiv_right (by norm_num)
    have c₂ : ContinuousAt (fderiv ℝ (fderiv ℝ Γ)) z := (c₁.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact jetDensity_continuousAt c₁.continuousAt.continuousWithinAt c₂.continuousWithinAt (key z hz).2.1
  refine IntegrableOn.of_bound ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top) (co.aestronglyMeasurable op.measurableSet)
    _ ((ae_restrict_iff' op.measurableSet).mpr (ae_of_all _ fun z hz => (key z hz).2.2))

/-! ### Changing the chart -/

/-- Two charts at one point differ by a change of parameters. -/
theorem chart_change {M : Set E3} {Φ Φ' : Plane → E3} {D D' : Set Plane} {y y' : Plane} (h : surfaceChart M Φ D y)
    (h' : surfaceChart M Φ' D' y') (e : Φ y = Φ' y') :
    ∃ J : Plane → Plane, ContDiffAt ℝ 2 J y ∧ J y = y' ∧ Tendsto J (𝓝[D] y) (𝓝[D'] y') ∧ Φ =ᶠ[𝓝[D] y] Φ' ∘ J ∧
      fderiv ℝ Φ y = (fderiv ℝ Φ' y').comp (fderiv ℝ J y) := by
  obtain ⟨Y,cY,hY⟩ := immersion_local_parameters (n := 2) (by norm_num) h'.smooth h'.inj
  have y₀ : Y (Φ' y') = y' := hY.self_of_nhds
  have ev : ∀ᶠ X in 𝓝[M] (Φ' y'), Φ' (Y X) = X ∧ Y X ∈ D' := by
    rw [← h'.nhds]
    change ∀ᶠ z in 𝓝[D'] y', Φ' (Y (Φ' z)) = Φ' z ∧ Y (Φ' z) ∈ D'
    filter_upwards [hY.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h₁ h₂
    rw [h₁]
    exact ⟨rfl,h₂⟩
  have t : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ' y')) := by rw [← e]; exact h.nhds.le
  have cJ : ContDiffAt ℝ 2 (Y ∘ Φ) y := (show ContDiffAt ℝ 2 Y (Φ y) by rw [e]; exact cY).comp y h.smooth
  have J₀ : (Y ∘ Φ) y = y' := by simp only [comp_apply]; rw [e,y₀]
  have eq : Φ =ᶠ[𝓝[D] y] Φ' ∘ Y ∘ Φ := (t.eventually ev).mono fun z hz => hz.1.symm
  refine ⟨Y ∘ Φ,cJ,J₀,tendsto_nhdsWithin_iff.mpr ⟨?_,(t.eventually ev).mono fun z hz => hz.2⟩,eq,?_⟩
  · have := cJ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := D))
    rwa [J₀] at this
  · have uD := uniqueDiffOn_convex h.convex h.fat y h.mem
    have d₁ := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (s := D)
    have d₂ : HasFDerivAt Φ' (fderiv ℝ Φ' y') ((Y ∘ Φ) y) := by rw [J₀]; exact (h'.smooth.differentiableAt (by norm_num)).hasFDerivAt
    have d₃ := (d₂.comp y (cJ.differentiableAt (by norm_num)).hasFDerivAt).hasFDerivWithinAt (s := D)
    exact uD.eq d₁ (d₃.congr_of_eventuallyEq eq (eq.self_of_nhdsWithin h.mem))

/-- The normal field in a chart, near a point: one sign. -/
theorem sign_near {M : Set E3} {ν : E3 → E3} (hν : unitNormalOn M ν) {Φ : Plane → E3} {D : Set Plane} {y : Plane}
    (h : surfaceChart M Φ D y) : ∃ s : ℝ, |s| = 1 ∧ ∀ᶠ z in 𝓝[D] y, ν (Φ z) = s • unitCross (fderiv ℝ Φ z) := by
  obtain ⟨u,hu,cu⟩ := (h.smooth.fderiv_right (m := 1) (by norm_num)).contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨u',hu',cu'⟩ := h.smooth.contDiffOn (m := 2) le_rfl (by simp)
  have ev : ∀ᶠ z in 𝓝[D] y, z ∈ u ∩ u' ∧ surfaceChart M Φ D z := Filter.Eventually.and (nhdsWithin_le_nhds (inter_mem hu hu')) h.nearby
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp ev
  have pre : IsPreconnected (ball y r ∩ D) := ((convex_ball y r).inter h.convex).isPreconnected
  obtain ⟨s,hs,eq⟩ := sign_const hν (Φ := Φ) (G := fderiv ℝ Φ) pre ⟨y,mem_ball_self hr,h.mem⟩
    (cu'.continuousOn.mono fun z hz => (sub hz).1.2) (cu.continuousOn.mono fun z hz => (sub hz).1.1) (fun z hz => chart_point (sub hz).2)
    (fun z hz => (sub hz).2.inj) fun z hz => (sub hz).2.orthogonal (hν.2 _ (chart_point (sub hz).2)).2
  refine ⟨s,hs,?_⟩
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds y hr),self_mem_nhdsWithin] with z h₁ h₂ using eq z ⟨h₁,h₂⟩

/-! ### Graphs of small heights -/

/-- **The graph of a small height near a point** with a chart of class `C³`: a piece of finite total curvature, which is a neighbourhood. -/
theorem curvature_near {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧
    ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {M : Set E3} {R : E3 → ℝ} {τ : ℝ}, 0 < τ → τ ≤ 1 → (∀ X ∈ M, 1 ≤ ‖X‖) → scaledCharts M R C → (∀ X ∈ M, τ/4 ≤ R X) →
    ∀ {ν : E3 → E3}, unitNormalOn M ν → normalPhases M V → ∀ {μ : ℝ} {w : E3 → ℝ}, heightOn M R μ w → μ < η → μ ≤ c*τ →
    ∀ X ∈ M, smoothAt M X → ∃ Φ K, curvaturePiece M (graphOver β ν w) Φ K ∧ Φ '' K ∈ 𝓝[M] X := by
  obtain ⟨c,hc,main⟩ := scaled_graph_immersion hC
  refine ⟨c/4,by positivity,?_⟩
  intro η V β fl sm M R τ ht ht1 ext charts low ν hν hV μ w hw hη hμ X hX smX
  obtain ⟨Φ,D,y,h,eX,c₃⟩ := smX
  obtain ⟨Φ',D',y',h',eX',imm⟩ := main fl sm ht ht1 ext charts low X hX
  have R0 : 0 < R X := by linarith [low X hX]
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hw.bound X hX)
  have uD := uniqueDiffOn_convex h.convex h.fat
  -- the height in the second chart
  obtain ⟨J',cJ',J₀',tJ',eJ',dJ'⟩ := chart_change h' h (eX'.trans eX.symm)
  have dw := ((hw.smooth Φ D y h c₃).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have dJ := (cJ'.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (s := D')
  have du : HasFDerivWithinAt (w ∘ Φ') ((fderivWithin ℝ (w ∘ Φ) D y).comp (fderiv ℝ J' y')) D' y' := by
    have d : HasFDerivWithinAt ((w ∘ Φ) ∘ J') ((fderivWithin ℝ (w ∘ Φ) D y).comp (fderiv ℝ J' y')) D' y' := by
      have m : D' ∩ J' ⁻¹' D ∈ 𝓝[D'] y' := inter_mem self_mem_nhdsWithin (tJ' self_mem_nhdsWithin)
      have dw' : HasFDerivWithinAt (w ∘ Φ) (fderivWithin ℝ (w ∘ Φ) D y) D (J' y') := by rw [J₀']; exact dw
      exact (dw'.comp y' (dJ.mono inter_subset_left) fun z hz => hz.2).mono_of_mem_nhdsWithin m
    have e : w ∘ Φ' =ᶠ[𝓝[D'] y'] (w ∘ Φ) ∘ J' := eJ'.fun_comp w
    exact d.congr_of_eventuallyEq e (e.self_of_nhdsWithin h'.mem)
  obtain ⟨s',hs',sg'⟩ := sign_near hν h'
  have bw : |w X| ≤ μ := hw.bound X hX
  obtain ⟨G',dG,inj,-⟩ := imm hs' du (by rw [← eX']; exact chart_phase hV h' hs') (fun v => by
      have g := hw.grad Φ D y h c₃ (fderiv ℝ J' y' v)
      rw [eX] at g
      rw [dJ']
      refine g.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [div_le_iff₀ R0]
      nlinarith [low X hX]) (by simp only [comp_apply]; rw [eX']; exact bw.trans_lt hη)
    (by simp only [comp_apply]; rw [eX']; refine bw.trans (hμ.trans ?_); nlinarith [mul_pos hc ht])
  have dG' : HasFDerivWithinAt (graphOver β ν w ∘ Φ') G' D' y' := by
    have e : graphOver β ν w ∘ Φ' =ᶠ[𝓝[D'] y'] auxiliaryChartGraph β Φ' (fun z => s' • unitCross (fderiv ℝ Φ' z)) (w ∘ Φ') := by
      filter_upwards [sg'] with z hz
      simp only [comp_apply,graphOver,auxiliaryChartGraph,hz]
    exact dG.congr_of_eventuallyEq e (e.self_of_nhdsWithin h'.mem)
  -- the graph in the chart of class C³
  obtain ⟨J,cJ,J₀,tJ,eJ,dJ₁⟩ := chart_change h h' (eX.trans eX'.symm)
  have dΓ : HasFDerivWithinAt (graphOver β ν w ∘ Φ) (G'.comp (fderiv ℝ J y)) D y := by
    have d : HasFDerivWithinAt ((graphOver β ν w ∘ Φ') ∘ J) (G'.comp (fderiv ℝ J y)) D y := by
      have m : D ∩ J ⁻¹' D' ∈ 𝓝[D] y := inter_mem self_mem_nhdsWithin (tJ self_mem_nhdsWithin)
      have dG'' : HasFDerivWithinAt (graphOver β ν w ∘ Φ') G' D' (J y) := by rw [J₀]; exact dG'
      exact (dG''.comp y ((cJ.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (s := D ∩ J ⁻¹' D')) fun z hz => hz.2).mono_of_mem_nhdsWithin m
    have e : graphOver β ν w ∘ Φ =ᶠ[𝓝[D] y] (graphOver β ν w ∘ Φ') ∘ J := eJ.fun_comp _
    exact d.congr_of_eventuallyEq e (e.self_of_nhdsWithin h.mem)
  have injJ : Injective (fderiv ℝ J y) := by
    have := h.inj
    rw [dJ₁] at this
    exact Injective.of_comp (f := fderiv ℝ Φ' y') this
  obtain ⟨s,hs,sg⟩ := sign_near hν h
  have cΓ : ContDiffWithinAt ℝ 2 (graphOver β ν w ∘ Φ) D y := by
    have e : graphOver β ν w ∘ Φ =ᶠ[𝓝[D] y] auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) (w ∘ Φ) := by
      filter_upwards [sg] with z hz
      simp only [comp_apply,graphOver,auxiliaryChartGraph,hz]
    exact (graph_regular fl sm c₃ h.inj (hw.smooth Φ D y h c₃) (chart_phase hV h hs)
      (by simp only [comp_apply]; rw [eX]; exact bw.trans_lt hη)).congr_of_eventuallyEq e (e.self_of_nhdsWithin h.mem)
  obtain ⟨r,hr,reg,int⟩ := density_near h.convex h.fat h.mem cΓ (by rw [dΓ.fderivWithin (uD y h.mem)]; exact inj.comp injJ)
  -- the piece
  obtain ⟨r',hr',near⟩ := Metric.mem_nhdsWithin_iff.mp h.nearby
  let ϱ := min r r'
  have hϱ : 0 < ϱ := lt_min hr hr'
  let K := D ∩ ball y ϱ
  have nm : NullMeasurableSet D := h.convex.nullMeasurableSet (μ := (volume : Measure Plane))
  have ae : (K : Set Plane) ≤ᵐ[volume] (interior D ∩ ball y r : Set Plane) := by
    have f : ∀ᵐ z ∂(volume : Measure Plane), z ∉ frontier D := measure_eq_zero_iff_ae_notMem.mp (Convex.addHaar_frontier (μ := (volume : Measure Plane)) h.convex)
    filter_upwards [f] with z hz hK
    refine ⟨?_,ball_subset_ball (min_le_left _ _) hK.2⟩
    by_contra n
    exact hz ⟨subset_closure hK.1,n⟩
  have nK : NullMeasurableSet K := nm.inter measurableSet_ball.nullMeasurableSet
  have ch (z : Plane) (hz : z ∈ K) : surfaceChart M Φ D z := near ⟨ball_subset_ball (min_le_right _ _) hz.2,hz.1⟩
  refine ⟨Φ,K,⟨nK,fun z hz => chart_point (ch z hz),fun z hz => ⟨(ch z hz).smooth,(ch z hz).inj⟩,?_,int.mono_set_ae ae⟩,?_⟩
  · refine (ae_restrict_iff'₀ nK).mpr ?_
    filter_upwards [ae] with z hz hK using reg z (hz hK)
  · rw [← eX,← h.nhds]
    exact image_mem_map (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds y hϱ)))

/-- **Assembly**: a compact part with local pieces, and finitely many further pieces. -/
theorem finiteCurvature_of {M C : Set E3} {Ψ : E3 → E3} (hC : IsCompact C) (sub : C ⊆ M)
    (near : ∀ X ∈ M, ∃ Φ K, curvaturePiece M Ψ Φ K ∧ Φ '' K ∈ 𝓝[M] X) {ι : Type} [Finite ι] {E : ι → Set E3}
    (ends : ∀ i, ∃ Φ K, curvaturePiece M Ψ Φ K ∧ E i ⊆ Φ '' K) (cover : M ⊆ C ∪ ⋃ i, E i) : finiteCurvature M Ψ := by
  classical
  choose! Φ K P nb using near
  choose Φ' K' P' sub' using ends
  obtain ⟨t,ht,cov⟩ := hC.elim_nhdsWithin_subcover (fun X => Φ X '' K X) fun X hX => nhdsWithin_mono X sub (nb X (sub hX))
  have := Fintype.ofFinite ι
  let e := (Fintype.equivFin (↥t ⊕ ι)).symm
  refine ⟨_,fun j => Sum.elim (fun X : ↥t => Φ X) Φ' (e j),fun j => Sum.elim (fun X : ↥t => K X) K' (e j),fun X hX => ?_,fun j => ?_⟩
  · rcases cover hX with h | h
    · obtain ⟨Z,hZ,h⟩ := mem_iUnion₂.mp (cov h)
      exact mem_iUnion.mpr ⟨e.symm (.inl ⟨Z,hZ⟩),by simpa using h⟩
    · obtain ⟨i,h⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨e.symm (.inr i),by simpa using sub' i h⟩
  · dsimp only
    rcases e j with X | i
    · exact P X (sub (ht X X.2))
    · exact P' i

end SteklovLean.Realization.Flux.EndDecay

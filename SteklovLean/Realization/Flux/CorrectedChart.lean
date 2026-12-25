module

public import SteklovLean.Realization.Finite.DoublingAngle
public import SteklovLean.Realization.Flux.CapForce
public import SteklovLean.Realization.Flux.TotalCurvature

@[expose] public section

/-!
# The corrected surface in an arbitrary chart

`corrected_chart`: in every chart of class `C³` of `M` the graph of a small height is of class `C²` and immersed, and at a point of the
sphere it stays on the sphere and meets it orthogonally. `chartedAt`: a map that agrees near a point, within its domain, with such a
chart. For these maps the flux form of a Killing field is continuous up to the edge, closed where the source vanishes, and vanishes
along the edge on the sphere for a field tangent to the sphere.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The data of a small height on a surface with free boundary. -/
structure smallGraph (M : Set E3) (β : Phase × ℝ → Phase) (ν : E3 → E3) (R w : E3 → ℝ) : Prop where
  normal : unitNormalOn M ν
  height : ∃ μ, heightOn M R μ w
  chart : ∀ Φ D y, surfaceChart M Φ D y → ContDiffAt ℝ 3 Φ y → ContDiffWithinAt ℝ 2 (graphOver β ν w ∘ Φ) D y ∧
    Injective (fderivWithin ℝ (graphOver β ν w ∘ Φ) D y) ∧
    (‖Φ y‖ = 1 → ‖graphOver β ν w (Φ y)‖ = 1 ∧ ∃ v, fderivWithin ℝ (graphOver β ν w ∘ Φ) D y v = graphOver β ν w (Φ y))

theorem corrected_chart {M : Set E3} {τ c κ : ℝ} (aux : auxiliaryGraphs M τ c) (hτ : 0 < τ) (hc : 0 < c) (hκ : 0 < κ) {R : E3 → ℝ}
    (low : ∀ X ∈ M, κ*τ ≤ R X) {ν : E3 → E3} (hν : unitNormalOn M ν) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}
    (hV : normalPhases M V) (fl : auxiliaryFlow η V β) (sm : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {μ : ℝ} {w : E3 → ℝ}
    (hw : heightOn M R μ w) (hη : μ < η) (h₁ : μ ≤ c*τ) (h₂ : μ ≤ c*(κ*τ)) : smallGraph M β ν R w := by
  refine ⟨hν,⟨μ,hw⟩,fun Φ D y h c₃ => ?_⟩
  have hX := chart_point h
  obtain ⟨Φ',D',y',h',eX',imm⟩ := aux fl sm (Φ y) hX
  have R0 : 0 < R (Φ y) := lt_of_lt_of_le (by positivity) (low _ hX)
  have μ0 : 0 ≤ μ := (abs_nonneg _).trans (hw.bound _ hX)
  have uD := uniqueDiffOn_convex h.convex h.fat
  obtain ⟨J',cJ',J₀',tJ',eJ',dJ'⟩ := EndDecay.chart_change h' h eX'
  have dw := ((hw.smooth Φ D y h c₃).differentiableWithinAt (by norm_num)).hasFDerivWithinAt
  have dJ := (cJ'.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (s := D')
  have du : HasFDerivWithinAt (w ∘ Φ') ((fderivWithin ℝ (w ∘ Φ) D y).comp (fderiv ℝ J' y')) D' y' := by
    have d : HasFDerivWithinAt ((w ∘ Φ) ∘ J') ((fderivWithin ℝ (w ∘ Φ) D y).comp (fderiv ℝ J' y')) D' y' := by
      have m : D' ∩ J' ⁻¹' D ∈ 𝓝[D'] y' := inter_mem self_mem_nhdsWithin (tJ' self_mem_nhdsWithin)
      have dw' : HasFDerivWithinAt (w ∘ Φ) (fderivWithin ℝ (w ∘ Φ) D y) D (J' y') := by rw [J₀']; exact dw
      exact (dw'.comp y' (dJ.mono inter_subset_left) fun z hz => hz.2).mono_of_mem_nhdsWithin m
    have e : w ∘ Φ' =ᶠ[𝓝[D'] y'] (w ∘ Φ) ∘ J' := eJ'.fun_comp w
    exact d.congr_of_eventuallyEq e (e.self_of_nhdsWithin h'.mem)
  obtain ⟨s',hs',sg'⟩ := EndDecay.sign_near hν h'
  have bw : |w (Φ y)| ≤ μ := hw.bound _ hX
  obtain ⟨G',dG,inj,-,-,edge⟩ := imm hs' du (by rw [← eX']; exact chart_phase hV h' hs') (fun v => by
      have g := hw.grad Φ D y h c₃ (fderiv ℝ J' y' v)
      rw [dJ']
      refine g.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [div_le_iff₀ R0]
      exact h₂.trans (mul_le_mul_of_nonneg_left (low _ hX) hc.le)) (by simp only [comp_apply]; rw [eX']; exact bw.trans_lt hη)
    (by simp only [comp_apply]; rw [eX']; exact bw.trans h₁)
  have e₁ : graphOver β ν w ∘ Φ' =ᶠ[𝓝[D'] y'] auxiliaryChartGraph β Φ' (fun z => s' • unitCross (fderiv ℝ Φ' z)) (w ∘ Φ') := by
    filter_upwards [sg'] with z hz
    simp only [comp_apply,graphOver,auxiliaryChartGraph,hz]
  have v₁ : graphOver β ν w (Φ y) = auxiliaryChartGraph β Φ' (fun z => s' • unitCross (fderiv ℝ Φ' z)) (w ∘ Φ') y' := by
    rw [← eX']; exact e₁.self_of_nhdsWithin h'.mem
  have dG' : HasFDerivWithinAt (graphOver β ν w ∘ Φ') G' D' y' := dG.congr_of_eventuallyEq e₁ (e₁.self_of_nhdsWithin h'.mem)
  obtain ⟨J,cJ,J₀,tJ,eJ,dJ₁⟩ := EndDecay.chart_change h h' eX'.symm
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
  have eD : fderivWithin ℝ (graphOver β ν w ∘ Φ) D y = G'.comp (fderiv ℝ J y) := dΓ.fderivWithin (uD y h.mem)
  obtain ⟨s,hs,sg⟩ := EndDecay.sign_near hν h
  refine ⟨?_,by rw [eD]; exact inj.comp injJ,fun n => ?_⟩
  · have e : graphOver β ν w ∘ Φ =ᶠ[𝓝[D] y] auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) (w ∘ Φ) := by
      filter_upwards [sg] with z hz
      simp only [comp_apply,graphOver,auxiliaryChartGraph,hz]
    exact (graph_regular fl sm c₃ h.inj (hw.smooth Φ D y h c₃) (chart_phase hV h hs)
      (by simp only [comp_apply]; exact bw.trans_lt hη)).congr_of_eventuallyEq e (e.self_of_nhdsWithin h.mem)
  · obtain ⟨n₁,om,hom,out⟩ := edge n
    -- the conormal in the two charts
    have sur : Surjective (fderiv ℝ J y) := LinearMap.injective_iff_surjective.mp injJ
    obtain ⟨om',hom'⟩ := sur om
    have z : ((fderivWithin ℝ (w ∘ Φ) D y).comp (fderiv ℝ J' y')) om = 0 := by
      refine hw.neumann Φ D y h c₃ n (fderiv ℝ J' y' om) ?_
      rw [← hom,dJ']; rfl
    obtain ⟨l,hl,e⟩ := out z
    rw [v₁]
    refine ⟨n₁,-(1-l)⁻¹ • om',?_⟩
    have l0 : 1-l ≠ 0 := by have := (abs_le.mp hl).2; intro h; linarith
    rw [eD,map_smul,ContinuousLinearMap.comp_apply,hom',e,smul_smul,smul_neg,neg_mul,inv_mul_cancel₀ l0,neg_smul,one_smul,neg_neg]

/-- The map `S` is a chart of `M` of class `C³` near `x`, within `D`. -/
def chartedAt (M : Set E3) (S : Plane → E3) (D : Set Plane) (x : Plane) : Prop :=
  ∃ Ψ : Plane → E3, ContDiffAt ℝ 3 Ψ x ∧ S =ᶠ[𝓝[D] x] Ψ ∧ surfaceChart M Ψ D x


variable {M : Set E3} {β : Phase × ℝ → Phase} {ν : E3 → E3} {R w : E3 → ℝ}

theorem smallGraph.at (g : smallGraph M β ν R w) {S : Plane → E3} {D : Set Plane} {x : Plane} (h : chartedAt M S D x) :
    ContDiffWithinAt ℝ 2 (graphOver β ν w ∘ S) D x ∧ Injective (fderivWithin ℝ (graphOver β ν w ∘ S) D x) ∧
      (‖S x‖ = 1 → ‖graphOver β ν w (S x)‖ = 1 ∧
        ∃ v, fderivWithin ℝ (graphOver β ν w ∘ S) D x v = graphOver β ν w (S x)) := by
  obtain ⟨Ψ,a,b,c⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := g.chart Ψ D x c a
  have b₀ := b.self_of_nhdsWithin c.mem
  have e : graphOver β ν w ∘ S =ᶠ[𝓝[D] x] graphOver β ν w ∘ Ψ := b.fun_comp _
  have e₀ := e.self_of_nhdsWithin c.mem
  rw [e.fderivWithin_eq e₀,b₀]
  exact ⟨h₁.congr_of_eventuallyEq e e₀,h₂,h₃⟩

/-- The graph is minimal at the inner points where the source vanishes. -/
theorem smallGraph.minimal (g : smallGraph M β ν R w) (hR : ∀ X ∈ M, 0 < R X) {q : E3 → ℝ} (eq : sourceEq M β ν R w q)
    {S : Plane → E3} {D : Set Plane} {x : Plane} (h : chartedAt M S D x) (hx : x ∈ interior D) (q0 : q (S x) = 0) :
    secondTrace (unitCross (fderiv ℝ (graphOver β ν w ∘ S) x)) (graphOver β ν w ∘ S) x = 0 := by
  obtain ⟨Ψ,c₃,e,c₂⟩ := h
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)] at e
  have e' : graphOver β ν w ∘ S =ᶠ[𝓝 x] graphOver β ν w ∘ Ψ := e.fun_comp _
  obtain ⟨s,hs,sg⟩ := EndDecay.sign_near g.normal c₂
  have key := eq _ _ x c₂ c₃ hx s hs (sg.self_of_nhdsWithin c₂.mem)
  rw [← e'.fderiv_eq,← trace_germ e',trace_smul,← e.self_of_nhds,q0] at key
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have p₁ : 0 < Ω (S x)*R (S x)^2 := by
    refine mul_pos (articleSectionTwoAuxiliaryAmbientOmega_pos _) (pow_pos (hR _ ?_) 2)
    rw [e.self_of_nhds]; exact chart_point c₂
  exact (mul_eq_zero.mp ((mul_eq_zero.mp key).resolve_right p₁.ne')).resolve_left s0

/-- The flux form of `K` in the direction `e`, up to the edge of `D`. -/
def edgeForm (K : E3 → E3) (Γ : Plane → E3) (D : Set Plane) (e : Plane) : Plane → ℝ := coreForm K Γ (fderivWithin ℝ Γ D) e

theorem edgeForm_continuous {K : E3 → E3} (hK : killing K) {Γ : Plane → E3} {D : Set Plane} (uD : UniqueDiffOn ℝ D) {x : Plane}
    (hx : x ∈ D) (h : ContDiffWithinAt ℝ 2 Γ D x) (inj : Injective (fderivWithin ℝ Γ D x)) (e : Plane) :
    ContinuousWithinAt (edgeForm K Γ D e) D x := by
  have d : ContinuousWithinAt (fderivWithin ℝ Γ D) D x := (h.fderivWithin_right (m := 1) uD (by norm_num) hx).continuousWithinAt
  have c : ContinuousWithinAt (fun y => crossOf (fderivWithin ℝ Γ D y)) D x := crossOf_continuous.continuousAt.comp_continuousWithinAt d
  have u : ContinuousWithinAt (fun y => unitCross (fderivWithin ℝ Γ D y)) D x :=
    (c.norm.inv₀ (norm_ne_zero_iff.mpr (crossOf_ne_zero inj))).smul c
  exact ((killing_continuous hK).continuousAt.comp_continuousWithinAt h.continuousWithinAt).inner
    (cross_contDiff.continuous.continuousAt.comp_continuousWithinAt ((d.clm_apply continuousWithinAt_const).prodMk u))

/-- **The flux form is closed** on the rectangles of inner points on which the source vanishes. -/
theorem smallGraph.rectangle (g : smallGraph M β ν R w) (hR : ∀ X ∈ M, 0 < R X) {q : E3 → ℝ} (eq : sourceEq M β ν R w q)
    {K : E3 → E3} (hK : killing K) {S : Plane → E3} {D : Set Plane} (uD : UniqueDiffOn ℝ D) {a₁ a₂ b₁ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (sub : Icc a₁ b₁ ×ˢ Icc a₂ b₂ ⊆ D) (ch : ∀ x ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, chartedAt M S D x ∧ q (S x) = 0) :
    rectFlux (edgeForm K (graphOver β ν w ∘ S) D (0,1)) (edgeForm K (graphOver β ν w ∘ S) D (1,0)) a₁ a₂ b₁ b₂ = 0 := by
  let Γ := graphOver β ν w ∘ S
  have io : (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂ : Set Plane) ⊆ interior D :=
    interior_maximal ((Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans sub) (isOpen_Ioo.prod isOpen_Ioo)
  have nD {x : Plane} (hx : x ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) : D ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (io hx)
  have cl {x : Plane} (hx : x ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) := Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hx
  have dE {x : Plane} (hx : x ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) : fderivWithin ℝ Γ D x = fderiv ℝ Γ x := fderivWithin_of_mem_nhds (nD hx)
  have cont (e : Plane) : ContinuousOn (edgeForm K Γ D e) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := fun x hx => by
    obtain ⟨r,i,-⟩ := g.at (ch x hx).1
    exact (edgeForm_continuous hK uD (sub hx) r i e).mono sub
  have F : fluxOn K Γ (edgeForm K Γ D (0,1)) (edgeForm K Γ D (1,0)) a₁ a₂ b₁ b₂ := by
    refine ⟨h₁,h₂,fun x hx => ?_,cont _,cont _,fun x hx => ?_,fun x hx => ?_⟩
    · obtain ⟨r,i,-⟩ := g.at (ch x (cl hx)).1
      exact ⟨r.contDiffAt (nD hx),by rw [← dE hx]; exact i⟩
    · unfold edgeForm coreForm fluxForm; rw [dE hx]
    · unfold edgeForm coreForm fluxForm; rw [dE hx]
  have := killing_rectangle_set hK F (D := fun _ => 0) continuousOn_const fun x hx => by
    unfold killingDensity
    rw [g.minimal hR eq (ch x (cl hx)).1 (io hx) (ch x (cl hx)).2,zero_mul,zero_mul]
  rw [this]; simp

/-- A vector product with both factors orthogonal to the unit vector `Y` is parallel to `Y`. -/
theorem triple_zero {k Y u v : E3} (hY : ‖Y‖ = 1) (hk : ⟪k,Y⟫ = 0) (hu : ⟪u,Y⟫ = 0) (hv : ⟪v,Y⟫ = 0) : ⟪k,cross u v⟫ = 0 := by
  have hY' : Y.ofLp 0*Y.ofLp 0+Y.ofLp 1*Y.ofLp 1+Y.ofLp 2*Y.ofLp 2 = 1 := by
    rw [← inner_eq,real_inner_self_eq_norm_sq,hY,one_pow]
  rw [inner_eq] at hk hu hv
  rw [inner_eq,cross_eq]
  simp only [vec3_0,vec3_1,vec3_2]
  have e (x : ℝ) (h₀ : x*Y.ofLp 0 = 0) (h₁ : x*Y.ofLp 1 = 0) (h₂ : x*Y.ofLp 2 = 0) : x = 0 := by
    linear_combination -x*hY'+Y.ofLp 0*h₀+Y.ofLp 1*h₁+Y.ofLp 2*h₂
  refine e _ ?_ ?_ ?_
  · linear_combination (u.ofLp 1*v.ofLp 2-u.ofLp 2*v.ofLp 1)*hk-(k.ofLp 1*v.ofLp 2-k.ofLp 2*v.ofLp 1)*hu+(k.ofLp 1*u.ofLp 2-k.ofLp 2*u.ofLp 1)*hv
  · linear_combination (u.ofLp 2*v.ofLp 0-u.ofLp 0*v.ofLp 2)*hk-(k.ofLp 2*v.ofLp 0-k.ofLp 0*v.ofLp 2)*hu+(k.ofLp 2*u.ofLp 0-k.ofLp 0*u.ofLp 2)*hv
  · linear_combination (u.ofLp 0*v.ofLp 1-u.ofLp 1*v.ofLp 0)*hk-(k.ofLp 0*v.ofLp 1-k.ofLp 1*v.ofLp 0)*hu+(k.ofLp 0*u.ofLp 1-k.ofLp 1*u.ofLp 0)*hv

/-- The graph stays on the sphere along the edge: the derivative in the direction `e` of the edge is orthogonal to the position. -/
theorem smallGraph.edge_line (g : smallGraph M β ν R w) {S : Plane → E3} {D : Set Plane}
    {x : Plane} (h : chartedAt M S D x) {e : Plane} (line : ∀ᶠ t : ℝ in 𝓝 0, x+t • e ∈ D ∧ chartedAt M S D (x+t • e) ∧ ‖S (x+t • e)‖ = 1) :
    ⟪fderivWithin ℝ (graphOver β ν w ∘ S) D x e,(graphOver β ν w ∘ S) x⟫ = 0 := by
  let Γ := graphOver β ν w ∘ S
  obtain ⟨r,i,ed⟩ := g.at h
  have x0 := line.self_of_nhds
  simp only [zero_smul,add_zero] at x0
  have nD : ∀ᶠ t : ℝ in 𝓝 0, x+t • e ∈ D := line.mono fun t ht => ht.1
  have dl : HasDerivAt (fun t : ℝ => x+t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have dΓ : HasDerivAt (fun t : ℝ => Γ (x+t • e)) (fderivWithin ℝ Γ D x e) 0 := by
    have d : HasFDerivWithinAt Γ (fderivWithin ℝ Γ D x) D (x+(0:ℝ) • e) := by
      simpa using (r.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    exact (d.comp_hasDerivWithinAt (0:ℝ) (s := {t : ℝ | x+t • e ∈ D}) dl.hasDerivWithinAt fun t ht => ht).hasDerivAt nD
  have d := dΓ.inner ℝ dΓ
  have c : (fun t : ℝ => ⟪Γ (x+t • e),Γ (x+t • e)⟫) =ᶠ[𝓝 0] fun _ => (1:ℝ) := by
    filter_upwards [line] with t ht
    have n : ‖Γ (x+t • e)‖ = 1 := ((g.at ht.2.1).2.2 ht.2.2).1
    rw [real_inner_self_eq_norm_sq,n,one_pow]
  have := d.unique (c.hasDerivAt_iff.mpr (hasDerivAt_const _ _))
  simp only [zero_smul,add_zero] at this
  rw [real_inner_comm (fderivWithin ℝ Γ D x e)] at this
  change ⟪fderivWithin ℝ Γ D x e,Γ x⟫ = 0
  linarith

/-- **The form vanishes along the edge** in the direction `e` of the edge. -/
theorem smallGraph.edge (g : smallGraph M β ν R w) {K : E3 → E3} (tan : ∀ X, ⟪K X,X⟫ = 0) {S : Plane → E3} {D : Set Plane}
    {x : Plane} (h : chartedAt M S D x) {e : Plane} (line : ∀ᶠ t : ℝ in 𝓝 0, x+t • e ∈ D ∧ chartedAt M S D (x+t • e) ∧ ‖S (x+t • e)‖ = 1) :
    edgeForm K (graphOver β ν w ∘ S) D e x = 0 := by
  have x0 := line.self_of_nhds
  simp only [zero_smul,add_zero] at x0
  obtain ⟨n₁,v,hv⟩ := (g.at h).2.2 x0.2.2
  refine triple_zero (Y := (graphOver β ν w ∘ S) x) n₁ (tan _) (g.edge_line h line) ?_
  rw [← show fderivWithin ℝ (graphOver β ν w ∘ S) D x v = (graphOver β ν w ∘ S) x from hv]
  unfold unitCross
  rw [real_inner_smul_left,real_inner_comm,crossOf_orthogonal,mul_zero]

end SteklovLean.Realization.Flux

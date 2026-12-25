module

public import SteklovLean.Realization.Flux.CapForce
public import SteklovLean.Realization.Nonlinear.CurvatureReading
public import SteklovLean.Realization.Nonlinear.GraphTransverse
public import SteklovLean.Realization.Nonlinear.LocalHeight

@[expose] public section

/-! **Reading a height of a surface in a chart**: the graph is `C²` in every `C²` chart if the surface has a `C³` chart at the point; vanishing mean curvature does not depend on the chart, holds at limits, and may be read with the normal of the chart. -/
noncomputable section
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The parametrized surface `Γ` has mean curvature zero at `x` (or is singular there). -/
def FlatAt (Γ : Pl → ExteriorAmbient) (x : Pl) : Prop := secondTrace (unitCross (fderiv ℝ Γ x)) Γ x = 0

theorem unitCross_singular {A : Pl →L[ℝ] ExteriorAmbient} (h : ¬Injective A) : unitCross A = 0 := by
  have c0 : crossOf A = 0 := by_contra fun k => h (injective_of_cross k)
  rw [unitCross, c0, smul_zero]

theorem flat_singular {Γ : Pl → ExteriorAmbient} {x : Pl} (h : ¬Injective (fderiv ℝ Γ x)) : FlatAt Γ x := by
  rw [FlatAt, unitCross_singular h]; simp [secondTrace, traceForm]

theorem FlatAt.comp {Γ Γ' : Pl → ExteriorAmbient} {J : Pl → Pl} {x y : Pl} (h : FlatAt Γ x) (hΓ : ContDiffAt ℝ 2 Γ x) (hJ : ContDiffAt ℝ 2 J y) (iJ : Injective (fderiv ℝ J y)) (J0 : J y = x) (e : Γ' =ᶠ[𝓝 y] Γ ∘ J) : FlatAt Γ' y := by
  subst J0
  have dG : fderiv ℝ Γ' y = (fderiv ℝ Γ (J y)).comp (fderiv ℝ J y) := by
    rw [Filter.EventuallyEq.fderiv_eq e, fderiv_comp y (hΓ.differentiableAt (by norm_num)) (hJ.differentiableAt (by norm_num))]
  by_cases inj : Injective (fderiv ℝ Γ (J y))
  · have i1 : Injective (fderiv ℝ (Γ ∘ J) y) := by rw [← Filter.EventuallyEq.fderiv_eq e, dG]; exact inj.comp iJ
    have i3 (v : Pl) : ⟪unitCross (fderiv ℝ Γ (J y)), fderiv ℝ Γ (J y) v⟫ = 0 := by rw [real_inner_comm]; exact unitCross_orthogonal _ v
    have k : secondTrace (unitCross (fderiv ℝ Γ (J y))) Γ (J y) = 0 := h
    rw [FlatAt, trace_germ e, dG, unitCross_comp, trace_smul, secondTrace_comp hΓ hJ i1 inj i3, k, mul_zero]
  · refine flat_singular fun k => inj ?_
    rw [dG] at k
    have sJ := (LinearMap.injective_iff_surjective (f := (fderiv ℝ J y : Pl →ₗ[ℝ] Pl))).mp iJ
    intro a b hab
    obtain ⟨a', rfl⟩ := sJ a
    obtain ⟨b', rfl⟩ := sJ b
    exact congrArg _ (k hab)

/-- **Mean curvature zero holds at limits.** -/
theorem flat_limit {Γ : Pl → ExteriorAmbient} {x : Pl} (hΓ : ContDiffAt ℝ 2 Γ x) (h : ∃ᶠ z in 𝓝 x, FlatAt Γ z) : FlatAt Γ x := by
  by_cases inj : Injective (fderiv ℝ Γ x)
  swap; · exact flat_singular inj
  have c1 : ContinuousAt (fderiv ℝ Γ) x := (hΓ.fderiv_right (m := 1) (by norm_num)).continuousAt
  have c2 : ContinuousAt (fderiv ℝ (fderiv ℝ Γ)) x := ((hΓ.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have cx : ContinuousAt (fun z => crossOf (fderiv ℝ Γ z)) x := by
    have c3 := hΓ.fderiv_right (m := 1) (by norm_num)
    obtain ⟨O, hO, cO⟩ := c3.contDiffOn (m := 1) le_rfl (by simp)
    have k := crossOf_continuousOn cO.continuousOn
    exact k.continuousAt (by simpa using hO)
  have cn : ContinuousAt (fun z => unitCross (fderiv ℝ Γ z)) x := (cx.norm.inv₀ (norm_ne_zero_iff.mpr (crossOf_ne_zero inj))).smul cx
  have a1 (v : Pl) : ContinuousAt (fun z => fderiv ℝ Γ z v) x := c1.clm_apply continuousAt_const
  have a2 (v v' : Pl) : ContinuousAt (fun z => fderiv ℝ (fderiv ℝ Γ) z v v') x := (c2.clm_apply continuousAt_const).clm_apply continuousAt_const
  have c : ContinuousAt (fun z => secondTrace (unitCross (fderiv ℝ Γ z)) Γ z) x := by
    unfold secondTrace traceForm
    refine ContinuousAt.div ?_ ?_ (gram_ne_zero inj)
    · exact ((((a1 _).inner (a1 _)).mul (cn.inner (a2 _ _))).add (((a1 _).inner (a1 _)).mul (cn.inner (a2 _ _)))).sub ((continuousAt_const.mul ((a1 _).inner (a1 _))).mul (cn.inner (a2 _ _)))
    · exact (((a1 _).inner (a1 _)).mul ((a1 _).inner (a1 _))).sub (((a1 _).inner (a1 _)).pow 2)
  by_contra ne
  exact h ((c.eventually_ne ne).mono fun z hz => hz)

variable {M : Set ExteriorAmbient} {r : ExteriorAmbient → ℝ} {μ : ℝ} {ν : ExteriorAmbient → ExteriorAmbient} {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} {w : ExteriorAmbient → ℝ}

/-- **The unit normal of a surface with `C³` charts is `C²` in every `C²` chart.** -/
theorem normal_contDiffAt (hν : unitNormalOn M ν) {E : Pl → ExteriorAmbient} {D : Set Pl} {x : Pl} (h : surfaceChart M E D x) (hx : x ∈ interior D) (sm : smoothAt M (E x)) : ContDiffAt ℝ 2 (ν ∘ E) x := by
  obtain ⟨Ψ, D', y, h', e, c3⟩ := sm
  obtain ⟨J, cJ, J0, tJ, eq, -⟩ := chart_change h h' e.symm
  obtain ⟨s, -, hs⟩ := sign_near hν h'
  have nh : 𝓝[D] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)
  rw [nh] at eq tJ
  have k : ContDiffAt ℝ 2 (fun z => s • chartNormal Ψ (J z)) x := by
    have k1 : ContDiffAt ℝ 2 (chartNormal Ψ) (J x) := by rw [J0]; exact chartNormal_contDiffAt c3 h'.inj
    exact (k1.comp x cJ).const_smul s
  refine k.congr_of_eventuallyEq ?_
  filter_upwards [eq, tJ.eventually hs] with z h1 h2
  change ν (E z) = _
  rw [h1]; exact h2

theorem graph_contDiffAt (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (ext : ∀ X ∈ M, 1 ≤ ‖X‖)
    (hν : unitNormalOn M ν) {E : Pl → ExteriorAmbient} {D : Set Pl} {x : Pl} (h : surfaceChart M E D x) (hx : x ∈ interior D) (sm : smoothAt M (E x)) (cw : ContDiffAt ℝ 2 (w ∘ E) x) (hw : |w (E x)| < η) : ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x := by
  have mE := chart_point h
  have x1 := ext _ mE
  have n0 : E x ≠ 0 := fun z => by rw [z, norm_zero] at x1; linarith
  have cO : ContDiffAt ℝ 2 (fun z => (Ω (E z))⁻¹) x := (inverse_multiplier_smooth.contDiffAt.of_le (by simp)).comp x h.smooth
  have m : ((E x, (Ω (E x))⁻¹ • ν (E x)), w (E x)) ∈ V ×ˢ ball (0 : ℝ) η := ⟨hV _ _ x1 (hν.2 _ mE).1, by simpa using hw⟩
  have cB : ContDiffAt ℝ 2 β ((E x, (Ω (E x))⁻¹ • ν (E x)), w (E x)) := (hβ.contDiffAt ((fl.2.1.prod isOpen_ball).mem_nhds m)).of_le (by simp)
  exact contDiffAt_fst.comp x (cB.comp x ((h.smooth.prodMk (cO.smul (normal_contDiffAt hν h hx sm))).prodMk cw))

/-- The graph in the normal of the chart is the graph in the normal of the surface. -/
theorem graph_reading (fl : auxiliaryFlow η V β) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (ext : ∀ X ∈ M, 1 ≤ ‖X‖) (hν : unitNormalOn M ν) {E : Pl → ExteriorAmbient} {D : Set Pl} {x : Pl} (h : surfaceChart M E D x) {u : Pl → ℝ}
    (cu : ContinuousWithinAt u D x) (hu : |u x| < η) (rd : ∀ᶠ z in 𝓝[D] x, w (E z) = ⟪ν (E z), chartNormal E z⟫ * u z) :
    ∃ s : ℝ, |s| = 1 ∧ (∀ᶠ z in 𝓝[D] x, w (E z) = s * u z) ∧ ∀ᶠ z in 𝓝[D] x, graphOver β ν w (E z) = auxiliaryChartGraph β E (chartNormal E) u z := by
  obtain ⟨s, hs, ev⟩ := sign_near hν h
  have wu : ∀ᶠ z in 𝓝[D] x, w (E z) = s * u z := by
    filter_upwards [rd, ev, h.nearby] with z h1 h2 h3
    rw [h1, h2, real_inner_smul_left]
    change s * ⟪unitCross (fderiv ℝ E z), unitCross (fderiv ℝ E z)⟫ * _ = _
    rw [real_inner_self_eq_norm_sq, unitCross_norm h3.inj, one_pow, mul_one]
  refine ⟨s, hs, wu, ?_⟩
  filter_upwards [wu, ev, h.nearby, cu.abs.eventually (gt_mem_nhds hu)] with z h1 h2 h3 h4
  have x1 := ext _ (chart_point h3)
  have n1 := unitCross_norm h3.inj
  rcases (abs_eq zero_le_one).mp hs with rfl | rfl
  · rw [graphOver, h1, h2, one_mul, one_smul]; rfl
  · have k := flow_reverse fl (hV (E z) (unitCross (fderiv ℝ E z)) x1 n1) (by rw [rev_apply, ← smul_neg]; exact hV _ _ x1 (by rw [norm_neg, n1])) (t := -u z) (by rwa [abs_neg])
    rw [rev_apply, neg_neg, ← smul_neg] at k
    rw [graphOver, h1, h2, neg_one_mul, neg_one_smul]
    have k2 := congrArg (fun q : Phase => q.1) k
    exact k2

/-- **The local properties of a height from the height `u` in the normal of a chart.** -/
theorem isHeightAt_of_chart (hη0 : ∀ X ∈ M, |w X| < η) (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (ext : ∀ X ∈ M, 1 ≤ ‖X‖)
    (hν : unitNormalOn M ν) (sm : ∀ X ∈ M, smoothAt M X) {E : Pl → ExteriorAmbient} {D : Set Pl} {x : Pl} (h : surfaceChart M E D x) {u : Pl → ℝ} (cu : ContDiffWithinAt ℝ 2 u D x) (hu : |u x| < η)
    (rd : ∀ᶠ z in 𝓝[D] x, w (E z) = ⟪ν (E z), chartNormal E z⟫ * u z) (gu : ∀ v, |fderivWithin ℝ u D x v| ≤ μ / r (E x) * ‖fderiv ℝ E x v‖)
    (alt : (x ∈ interior D ∧ ((ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x → FlatAt (graphOver β ν w ∘ E) x) ∨ (ContDiffAt ℝ 2 (auxiliaryChartGraph β E (chartNormal E) u) x → FlatAt (auxiliaryChartGraph β E (chartNormal E) u) x))) ∨ ‖E x‖ = 1 ∧ ∃ v, fderiv ℝ E x v = -E x ∧ fderivWithin ℝ u D x v = 0) : IsHeightAt M r μ ν β w (E x) := by
  obtain ⟨s, hs, wu, gr⟩ := graph_reading fl hV ext hν h cu.continuousWithinAt hu rd
  have uD := uniqueDiffOn_convex h.convex h.fat x h.mem
  have cw : ContDiffWithinAt ℝ 2 (w ∘ E) D x := (contDiffWithinAt_const.mul cu).congr_of_eventuallyEq wu (wu.self_of_nhdsWithin h.mem)
  have dw : fderivWithin ℝ (w ∘ E) D x = s • fderivWithin ℝ u D x := by
    have k : HasFDerivWithinAt (fun z => s * u z) (s • fderivWithin ℝ u D x) D x := (cu.differentiableWithinAt (by norm_num)).hasFDerivWithinAt.const_mul s
    exact (k.congr_of_eventuallyEq wu (wu.self_of_nhdsWithin h.mem)).fderivWithin uD
  refine ⟨E, D, x, h, rfl, cw, fun v => ?_, ?_⟩
  · rw [dw]
    change |s * _| ≤ _
    rw [abs_mul, hs, one_mul]; exact gu v
  · rcases alt with ⟨i, alt⟩ | ⟨n, v, h1, h2⟩
    · have nh : 𝓝[D] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp i)
      have cG : ContDiffAt ℝ 2 (graphOver β ν w ∘ E) x := graph_contDiffAt fl hβ hV ext hν h i (sm _ (chart_point h)) (cw.contDiffAt (mem_interior_iff_mem_nhds.mp i)) (hη0 _ (chart_point h))
      refine .inl ⟨i, cG, fun t _ _ => ?_⟩
      rw [trace_smul]
      have fz : FlatAt (graphOver β ν w ∘ E) x := by
        rcases alt with a | a
        · exact a cG
        · rw [nh] at gr
          have e : graphOver β ν w ∘ E =ᶠ[𝓝 x] auxiliaryChartGraph β E (chartNormal E) u := gr
          rw [FlatAt, trace_germ e, Filter.EventuallyEq.fderiv_eq e]; exact a (cG.congr_of_eventuallyEq e.symm)
      exact mul_eq_zero_of_right _ fz
    · refine .inr ⟨n, v, h1, ?_⟩
      rw [dw]
      exact mul_eq_zero_of_right s h2

/-- A chart graph with vanishing mean curvature function is flat. -/
theorem flat_of_mean {Γ : Pl → ExteriorAmbient} {x : Pl} (hΓ : ContDiffAt ℝ 2 Γ x) (h : mean (surfaceEntries Γ x) = 0) : FlatAt Γ x := by
  by_cases inj : Injective (fderiv ℝ Γ x)
  · exact (mean_eq_secondTrace hΓ inj).symm.trans h
  · exact flat_singular inj


end Steklov.Realization.Nonlinear

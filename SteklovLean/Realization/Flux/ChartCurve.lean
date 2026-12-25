module

public import SteklovLean.Realization.Flux.ClosedForm
public import SteklovLean.Realization.Flux.CorrectedChart

@[expose] public section

/-!
# The flux through a curve, read in a second chart

`S₁` and `S₂` are charts of the surface. A curve `c` in the domain of `S₁` is lifted to a curve `γ` in the domain of `S₂` with
`S₁ ∘ c = S₂ ∘ γ`. The flux through `c` is the difference of the primitive of the flux form of `S₂` at the end points of `γ`. The
orientation is controlled by a map `π` of space with `π ∘ S₁ = id` for which `π ∘ S₂` is close to a dilation.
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

theorem edgeForm_linear (K : E3 → E3) (Γ : Plane → E3) (D : Set Plane) (e x : Plane) :
    edgeForm K Γ D e x = e.1*edgeForm K Γ D (1,0) x+e.2*edgeForm K Γ D (0,1) x := by
  unfold edgeForm coreForm
  have : e = e.1 • ((1,0) : Plane)+e.2 • ((0,1) : Plane) := by ext <;> simp
  conv_lhs => rw [this]
  simp only [map_add,map_smul,← crossL_apply,add_apply,smul_apply,inner_add_right,
    real_inner_smul_right]

/-- A linear map whose inverse is close to a dilation preserves the orientation. -/
theorem det_pos_of_near {A : Plane →L[ℝ] Plane} (h : ∀ v, ‖v-(4/5:ℝ) • A v‖ ≤ 1/40*‖A v‖) : 0 < planeDet A := by
  have key (v : Plane) (hv : ‖v‖ ≤ 1) : ‖v-(4/5:ℝ) • A v‖ ≤ 1/20 := by
    have a := h v
    have b := norm_sub_norm_le ((4/5:ℝ) • A v) v
    rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4/5)] at b
    linarith
  have k₁ := key (1,0) (by simp [Prod.norm_def])
  have k₂ := key (0,1) (by simp [Prod.norm_def])
  have a₁ := abs_le.mp ((norm_fst_le _).trans k₁)
  have a₂ := abs_le.mp ((norm_snd_le _).trans k₁)
  have b₁ := abs_le.mp ((norm_fst_le _).trans k₂)
  have b₂ := abs_le.mp ((norm_snd_le _).trans k₂)
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at a₁ a₂ b₁ b₂
  unfold planeDet
  have x₁ : 1 ≤ (A (1,0)).1 := by linarith
  have x₂ : 1 ≤ (A (0,1)).2 := by linarith
  have x₃ : |(A (1,0)).2| ≤ 1/10 := abs_le.mpr ⟨by linarith,by linarith⟩
  have x₄ : |(A (0,1)).1| ≤ 1/10 := abs_le.mpr ⟨by linarith,by linarith⟩
  have p : 1 ≤ (A (1,0)).1*(A (0,1)).2 := one_le_mul_of_one_le_of_one_le x₁ x₂
  have q := mul_le_mul x₃ x₄ (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at q
  have := (abs_le.mp q).2
  nlinarith

variable {M : Set E3} {β : Phase × ℝ → Phase} {ν : E3 → E3} {R w : E3 → ℝ}

/-- **The change of the chart**, for the maps and for the flux forms of the corrected surface. -/
theorem smallGraph.transition (g : smallGraph M β ν R w) {S₁ S₂ : Plane → E3} {D₁ D₂ : Set Plane} {y x : Plane}
    (h₁ : chartedAt M S₁ D₁ y) (h₂ : chartedAt M S₂ D₂ x) (e : S₁ y = S₂ x) :
    ∃ J : Plane → Plane, ContDiffAt ℝ 2 J y ∧ J y = x ∧ Tendsto J (𝓝[D₁] y) (𝓝[D₂] x) ∧ S₁ =ᶠ[𝓝[D₁] y] S₂ ∘ J ∧
      (∃ U ∈ 𝓝[D₂] x, InjOn S₂ U) ∧
      (0 < planeDet (fderiv ℝ J y) → ∀ (K : E3 → E3) (v : Plane), edgeForm K (graphOver β ν w ∘ S₁) D₁ v y =
        edgeForm K (graphOver β ν w ∘ S₂) D₂ (fderiv ℝ J y v) x) := by
  have h₂' := h₂
  have h₁' := h₁
  obtain ⟨Ψ₁,a₁,b₁,c₁⟩ := h₁
  obtain ⟨Ψ₂,a₂,b₂,c₂⟩ := h₂
  have v₁ := b₁.self_of_nhdsWithin c₁.mem
  have v₂ := b₂.self_of_nhdsWithin c₂.mem
  obtain ⟨J,cJ,J₀,tJ,eJ,-⟩ := EndDecay.chart_change c₁ c₂ (by rw [← v₁,← v₂,e])
  have eS : S₁ =ᶠ[𝓝[D₁] y] S₂ ∘ J := by
    filter_upwards [b₁,eJ,tJ.eventually b₂] with z x₁ x₂ x₃
    rw [x₁,x₂,comp_apply,comp_apply,x₃]
  refine ⟨J,cJ,J₀,tJ,eS,?_,fun det K v => ?_⟩
  · obtain ⟨Y,-,hY⟩ := immersion_local_parameters (n := 2) (by norm_num) c₂.smooth c₂.inj
    refine ⟨{z | Y (Ψ₂ z) = z ∧ S₂ z = Ψ₂ z},inter_mem (nhdsWithin_le_nhds hY) b₂,fun z hz z' hz' h => ?_⟩
    rw [← hz.1,← hz'.1,← hz.2,← hz'.2,h]
  · obtain ⟨r₂,i₂,-⟩ := g.at h₂'
    have uD := uniqueDiffOn_convex c₁.convex c₁.fat y c₁.mem
    have m : D₁ ∩ J ⁻¹' D₂ ∈ 𝓝[D₁] y := inter_mem self_mem_nhdsWithin (tJ self_mem_nhdsWithin)
    have d₂ : HasFDerivWithinAt (graphOver β ν w ∘ S₂) (fderivWithin ℝ (graphOver β ν w ∘ S₂) D₂ x) D₂ (J y) := by
      rw [J₀]; exact (r₂.differentiableWithinAt (by norm_num)).hasFDerivWithinAt
    have d := (d₂.comp y ((cJ.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (s := D₁ ∩ J ⁻¹' D₂))
      fun z hz => hz.2).mono_of_mem_nhdsWithin m
    have eΓ : graphOver β ν w ∘ S₁ =ᶠ[𝓝[D₁] y] (graphOver β ν w ∘ S₂) ∘ J := eS.fun_comp _
    have D : fderivWithin ℝ (graphOver β ν w ∘ S₁) D₁ y = (fderivWithin ℝ (graphOver β ν w ∘ S₂) D₂ x).comp (fderiv ℝ J y) :=
      (d.congr_of_eventuallyEq eΓ (eΓ.self_of_nhdsWithin c₁.mem)).fderivWithin uD
    unfold edgeForm coreForm
    rw [D,unitCross_comp _ (d := 1) (by simp) (by simpa using det),one_smul]
    simp only [comp_apply,ContinuousLinearMap.comp_apply]
    rw [e]

/-- **The flux through a curve is the difference of the primitive** at the end points of the lifted curve. -/
theorem smallGraph.curve_flux (g : smallGraph M β ν R w) {K : E3 → E3} (hK : killing K) {S₁ S₂ : Plane → E3} {D₁ : Set Plane} {t₀ T : ℝ}
    (uD : UniqueDiffOn ℝ D₁) {E : Set Plane}
    (cl : closedForm E (edgeForm K (graphOver β ν w ∘ S₂) (upperHalf t₀) (0,1)) (edgeForm K (graphOver β ν w ∘ S₂) (upperHalf t₀) (1,0)) T)
    (level : ∀ θ, ((T,θ) : Plane) ∈ E) {a b : ℝ} (hab : a ≤ b) {c c' γ : ℝ → Plane}
    (dc : ∀ φ, HasDerivAt c (c' φ) φ) (cc : Continuous c') (mem : ∀ φ ∈ Icc a b, c φ ∈ D₁) (inner : ∀ φ ∈ Ioo a b, c φ ∈ interior D₁)
    (h₁ : ∀ φ ∈ Icc a b, chartedAt M S₁ D₁ (c φ)) (h₂ : ∀ φ ∈ Icc a b, chartedAt M S₂ (upperHalf t₀) (γ φ))
    (eq : ∀ φ ∈ Icc a b, S₁ (c φ) = S₂ (γ φ)) (cont : ContinuousOn γ (Icc a b))
    (good : ∀ φ ∈ Icc a b, t₀ ≤ (γ φ).1 ∧ (γ φ).1 < T ∧ E ∈ 𝓝[upperHalf t₀] (γ φ)) {π : E3 → Plane}
    (inv : ∀ φ ∈ Ioo a b, ∀ᶠ y in 𝓝 (c φ), π (S₁ y) = y)
    (near : ∀ φ ∈ Ioo a b, ∀ᶠ x in 𝓝[upperHalf t₀] (γ φ), ‖π (S₂ x)-π (S₂ (γ φ))-(4/5:ℝ) • (x-γ φ)‖ ≤ 1/40*‖x-γ φ‖) :
    ∫ φ in a..b, edgeForm K (graphOver β ν w ∘ S₁) D₁ (c' φ) (c φ) =
      primitive (edgeForm K (graphOver β ν w ∘ S₂) (upperHalf t₀) (0,1)) (edgeForm K (graphOver β ν w ∘ S₂) (upperHalf t₀) (1,0)) T (γ b)-
      primitive (edgeForm K (graphOver β ν w ∘ S₂) (upperHalf t₀) (0,1)) (edgeForm K (graphOver β ν w ∘ S₂) (upperHalf t₀) (1,0)) T (γ a) := by
  have loc (φ : ℝ) (hφ : φ ∈ Ioo a b) : ∃ γ' : Plane, HasDerivAt γ γ' φ ∧ edgeForm K (graphOver β ν w ∘ S₁) D₁ (c' φ) (c φ) =
      edgeForm K (graphOver β ν w ∘ S₂) (upperHalf t₀) γ' (γ φ) := by
    have hφ' := Ioo_subset_Icc_self hφ
    obtain ⟨J,cJ,J₀,tJ,eJ,⟨U,hU,injU⟩,form⟩ := g.transition (h₁ φ hφ') (h₂ φ hφ') (eq φ hφ')
    have nI : Icc a b ∈ 𝓝 φ := Icc_mem_nhds hφ.1 hφ.2
    have nD : 𝓝[D₁] (c φ) = 𝓝 (c φ) := nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (inner φ hφ))
    rw [nD] at eJ tJ
    have dJ := (cJ.differentiableAt (by norm_num)).hasFDerivAt
    -- the lift is locally `J ∘ c`
    have tγ : Tendsto γ (𝓝 φ) (𝓝[upperHalf t₀] (γ φ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨cont.continuousAt nI,by filter_upwards [nI] with ψ hψ using (good ψ hψ).1⟩
    have eγ : γ =ᶠ[𝓝 φ] J ∘ c := by
      filter_upwards [nI,tγ.eventually hU,(tJ.comp (dc φ).continuousAt.tendsto).eventually hU,(dc φ).continuousAt.eventually eJ]
        with ψ i₁ i₂ i₃ i₄
      refine injU i₂ i₃ ?_
      rw [← eq ψ i₁,i₄]; rfl
    refine ⟨fderiv ℝ J (c φ) (c' φ),(dJ.comp_hasDerivAt φ (dc φ)).congr_of_eventuallyEq eγ,form ?_ K _⟩
    refine det_pos_of_near fun v => ?_
    have pt : HasDerivAt (fun t : ℝ => c φ+t • v) v 0 := by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (c φ)
    have t0 : Tendsto (fun t : ℝ => c φ+t • v) (𝓝 0) (𝓝 (c φ)) := by simpa using pt.continuousAt.tendsto
    have dJt : HasDerivAt (fun t : ℝ => J (c φ+t • v)) (fderiv ℝ J (c φ) v) 0 := by
      have : HasFDerivAt J (fderiv ℝ J (c φ)) (c φ+(0:ℝ) • v) := by simpa using dJ
      exact this.comp_hasDerivAt 0 pt
    have s₁ := (hasDerivAt_iff_tendsto_slope_zero.mp dJt)
    simp only [zero_add,zero_smul,add_zero,J₀] at s₁
    have s₂ : Tendsto (fun t : ℝ => v-(4/5:ℝ) • t⁻¹ • (J (c φ+t • v)-γ φ)) (𝓝[≠] 0) (𝓝 (v-(4/5:ℝ) • fderiv ℝ J (c φ) v)) :=
      tendsto_const_nhds.sub (s₁.const_smul _)
    refine le_of_tendsto_of_tendsto s₂.norm (s₁.norm.const_mul (1/40)) ?_
    have ev := (t0.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).eventually
      ((inv φ hφ).and (eJ.and (tJ.eventually (near φ hφ))))
    have p₀ : π (S₂ (γ φ)) = c φ := by rw [← eq φ hφ']; exact (inv φ hφ).self_of_nhds
    filter_upwards [ev,self_mem_nhdsWithin] with t ⟨i₁,i₂,i₃⟩ (ht : t ≠ 0)
    rw [p₀,show S₂ (J (c φ+t • v)) = S₁ (c φ+t • v) from i₂.symm,i₁,add_sub_cancel_left] at i₃
    have e₁ : v-(4/5:ℝ) • t⁻¹ • (J (c φ+t • v)-γ φ) = t⁻¹ • (t • v-(4/5:ℝ) • (J (c φ+t • v)-γ φ)) := by
      rw [smul_sub t⁻¹ (t • v),inv_smul_smul₀ ht,smul_comm t⁻¹ (4/5:ℝ)]
    change ‖_‖ ≤ 1/40*‖_‖
    rw [e₁,norm_smul,norm_smul]
    calc _ ≤ ‖t⁻¹‖*(1/40*‖J (c φ+t • v)-γ φ‖) := mul_le_mul_of_nonneg_left i₃ (norm_nonneg _)
      _ = _ := by ring
  choose! γ' dγ fγ using loc
  let P := edgeForm K (graphOver β ν w ∘ S₂) (upperHalf t₀) (0,1)
  let Q := edgeForm K (graphOver β ν w ∘ S₂) (upperHalf t₀) (1,0)
  have e₁ : EqOn (fun φ => edgeForm K (graphOver β ν w ∘ S₁) D₁ (c' φ) (c φ)) (fun φ => Q (γ φ)*(γ' φ).1+P (γ φ)*(γ' φ).2) (Ioo a b) :=
    fun φ hφ => by
      change edgeForm _ _ _ _ _ = _
      rw [fγ φ hφ,edgeForm_linear]; ring
  have cS (e : Plane) : ContinuousOn (fun φ => edgeForm K (graphOver β ν w ∘ S₁) D₁ e (c φ)) (Icc a b) := fun φ hφ => by
    obtain ⟨r,i,-⟩ := g.at (h₁ φ hφ)
    exact (edgeForm_continuous hK uD (mem φ hφ) r i e).comp (dc φ).continuousAt.continuousWithinAt mem
  have cI : ContinuousOn (fun φ => edgeForm K (graphOver β ν w ∘ S₁) D₁ (c' φ) (c φ)) (Icc a b) := by
    refine ContinuousOn.congr (f := fun φ => (c' φ).1*edgeForm K (graphOver β ν w ∘ S₁) D₁ (1,0) (c φ)+
      (c' φ).2*edgeForm K (graphOver β ν w ∘ S₁) D₁ (0,1) (c φ)) ?_ fun φ _ => edgeForm_linear _ _ _ _ _
    exact (cc.fst.continuousOn.mul (cS _)).add (cc.snd.continuousOn.mul (cS _))
  have ii : IntervalIntegrable (fun φ => edgeForm K (graphOver β ν w ∘ S₁) D₁ (c' φ) (c φ)) volume a b :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  have ae : ∀ᵐ φ ∂(volume : Measure ℝ), φ ∈ uIoc a b → edgeForm K (graphOver β ν w ∘ S₁) D₁ (c' φ) (c φ) =
      Q (γ φ)*(γ' φ).1+P (γ φ)*(γ' φ).2 := by
    have : ∀ᵐ φ ∂(volume : Measure ℝ), φ ≠ b := by simp [ae_iff]
    filter_upwards [this] with φ hb hφ
    rw [uIoc_of_le hab] at hφ
    exact e₁ ⟨hφ.1,lt_of_le_of_ne hφ.2 hb⟩
  rw [intervalIntegral.integral_congr_ae ae]
  refine cl.curve level hab good cont dγ (ii.congr_ae ?_)
  exact (ae_restrict_iff' measurableSet_uIoc).mpr ae

end SteklovLean.Realization.Flux

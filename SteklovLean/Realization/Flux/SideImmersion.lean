module

public import SteklovLean.Realization.Finite.BoundaryAngle
public import SteklovLean.Realization.Flux.CoreAssembly

@[expose] public section

/-!
# The corrected graphs between the core and the cuts

* `side_immersion`: over a chart of bounded geometry at the scale `R` the auxiliary graph of a height `u` with
  `|Du| ≤ c`, `|u| ≤ cR` is immersed;
* `side_regular`: the regularity and the immersion required in `full_cap_carry` (`D = univ`) and `half_cap_carry` (`D` the half
  plane) follow from charts of bounded geometry and small heights;
* `side_edge`: the right angle at the sphere on the edge, from the Neumann condition of the height.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

theorem side_immersion {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {Φ : Plane → E3} {D : Set Plane} {y : Plane} {R s : ℝ} {u : Plane → ℝ} {u' : Plane →L[ℝ] ℝ}, 0 < R → R ≤ 1 →
      ContDiffAt ℝ 2 Φ y → graphScale Φ y R C → 1 ≤ ‖Φ y‖ → |s| = 1 → HasFDerivWithinAt u u' D y →
      (Φ y,(Ω (Φ y))⁻¹ • s • unitCross (fderiv ℝ Φ y)) ∈ V → (∀ v, |u' v| ≤ c*‖v‖) → |u y| < η → |u y| ≤ c*R →
      Injective (fderiv ℝ Φ y) ∧ ∃ G' : Plane →L[ℝ] E3,
        HasFDerivWithinAt (auxiliaryChartGraph β Φ (fun z => s • unitCross (fderiv ℝ Φ z)) u) G' D y ∧ Injective G' := by
  obtain ⟨c,hc,main⟩ := chart_graph_immersion
  refine ⟨min (c/C) (c/(1+C^3)),by positivity,?_⟩
  intro η V β fl smooth Φ D y R s u u' hR hR1 hΦ sc ext hs du hp bu hη hle
  obtain ⟨-,j₁,j₂⟩ := rescaled_jet R hΦ
  have low (v : Plane) : 1/C*‖v‖ ≤ ‖fderiv ℝ Φ y v‖ := by
    have h := sc.lower v
    rw [j₁,norm_smul,Real.norm_eq_abs,abs_of_pos hR,div_mul_eq_mul_div,mul_div_assoc] at h
    rw [div_mul_eq_mul_div,one_mul]
    exact le_of_mul_le_mul_left h hR
  have up (v w : Plane) : ‖fderiv ℝ (fderiv ℝ Φ) y v w‖ ≤ C/R*(‖v‖*‖w‖) := by
    have h := sc.second v w
    rw [j₂,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hR] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hR]
    refine le_of_mul_le_mul_left ?_ hR
    linarith
  have inj : Injective (fderiv ℝ Φ y) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h := low v
    rw [hv,norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (by positivity))
  obtain ⟨n₁,n₂,n₃⟩ := chart_normal hΦ inj
  have K : C/R/(1/C)^2 = C^3/R := by field_simp
  refine ⟨inj,?_⟩
  obtain ⟨G',g₁,g₂,-⟩ := main fl smooth (n := fun z => s • unitCross (fderiv ℝ Φ z)) (m := 1/C) (B := C/R) (by positivity)
    (by positivity) hΦ low up ((n₁.differentiableAt one_ne_zero).hasFDerivAt.const_smul s)
    (n₂.mono fun z hz => by rw [norm_smul,Real.norm_eq_abs,hs,hz,one_mul])
    (n₃.mono fun z hz v => by rw [real_inner_smul_left,hz v,mul_zero]) du ext hp
    (fun v => by
      have h₁ := (bu v).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v))
      have h₂ := mul_le_mul_of_nonneg_left (low v) hc.le
      calc |u' v| ≤ c/C*‖v‖ := h₁
        _ = c*(1/C*‖v‖) := by ring
        _ ≤ _ := h₂) hη (by
      rw [K]
      have h₁ : |u y| ≤ c/(1+C^3)*R := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
      have h₂ : 1+C^3/R ≤ (1+C^3)/R := by
        rw [add_div]
        have := (one_le_div hR).mpr hR1
        linarith
      calc |u y| * (1+C^3/R) ≤ c/(1+C^3)*R*((1+C^3)/R) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
        _ = c := by field_simp)
  exact ⟨G',g₁,g₂⟩

/-- The data of the two heights of a corrected cap on the ring `r₀ < |x| < R'`; `C` bounds the geometry, `c` the heights. -/
structure sideHeights (Φ : ℝ → Plane → E3) (D W : Set Plane) (C c η : ℝ) (V : Set Phase) (s : ℝ) (v : ℝ → Plane → ℝ) : Prop where
  chart : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ W, ∃ Ψ : Plane → E3, ContDiffAt ℝ 3 Ψ x ∧ Φ d =ᶠ[𝓝[D] x] Ψ ∧ graphScale Ψ x (flatRadius x) C ∧
    1 ≤ ‖Ψ x‖ ∧ (Ψ x,(Ω (Ψ x))⁻¹ • (s*d) • unitCross (fderiv ℝ Ψ x)) ∈ V
  height : ∀ d, d = 1 ∨ d = -1 → ContDiffOn ℝ 2 (v d) W
  small : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ W, |v d x| < η ∧ |v d x| ≤ c*flatRadius x ∧ ∀ w, |fderivWithin ℝ (v d) D x w| ≤ c*‖w‖

/-- **Regularity and immersion of the corrected graphs**, up to the edge of `D`; `W` is relatively open in `D`. -/
theorem side_regular {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {Φ : ℝ → Plane → E3} {D O : Set Plane} {s : ℝ} {v : ℝ → Plane → ℝ}, UniqueDiffOn ℝ D → IsOpen O → |s| = 1 →
      (∀ x ∈ O, 0 < flatRadius x ∧ flatRadius x ≤ 1) → sideHeights Φ D (D ∩ O) C c η V s v → ∀ d, d = 1 ∨ d = -1 →
      let Γ := auxiliaryChartGraph β (Φ d) (fun z => (s*d) • unitCross (fderivWithin ℝ (Φ d) D z)) (v d)
      (∀ x ∈ D ∩ O, DifferentiableWithinAt ℝ (Φ d) D x) ∧ ContDiffOn ℝ 2 Γ (D ∩ O) ∧
        ∀ x ∈ D ∩ O, Injective (fderivWithin ℝ Γ D x) := by
  obtain ⟨c,hc,main⟩ := side_immersion hC
  refine ⟨c,hc,?_⟩
  intro η V β fl smooth Φ D O s v uD oO hs rad h d hd Γ
  have hsd : |s*d| = 1 := by rw [abs_mul,hs,one_mul]; rcases hd with rfl | rfl <;> simp
  have nbh {x : Plane} (hx : x ∈ D ∩ O) : 𝓝[D ∩ O] x = 𝓝[D] x := nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (oO.mem_nhds hx.2))
  have germ {x : Plane} (hx : x ∈ D ∩ O) {Ψ : Plane → E3} (cΨ : ContDiffAt ℝ 3 Ψ x) (e : Φ d =ᶠ[𝓝[D] x] Ψ) :
      Γ =ᶠ[𝓝[D] x] auxiliaryChartGraph β Ψ (fun z => (s*d) • unitCross (fderiv ℝ Ψ z)) (v d) := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr e,self_mem_nhdsWithin,
      (cΨ.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with z hz hzD cz
    have hz' : Φ d =ᶠ[𝓝[D] z] Ψ := hz
    have e₁ : Φ d z = Ψ z := hz'.self_of_nhdsWithin hzD
    have e₂ : fderivWithin ℝ (Φ d) D z = fderiv ℝ Ψ z := by
      rw [hz'.fderivWithin_eq e₁]
      exact (cz.differentiableAt (by norm_num)).fderivWithin (uD z hzD)
    simp only [Γ,auxiliaryChartGraph,e₁,e₂]
  have pt (x : Plane) (hx : x ∈ D ∩ O) : DifferentiableWithinAt ℝ (Φ d) D x ∧ ContDiffWithinAt ℝ 2 Γ (D ∩ O) x ∧
      Injective (fderivWithin ℝ Γ D x) := by
    obtain ⟨Ψ,cΨ,e,sc,ext,ph⟩ := h.chart d hd x hx
    obtain ⟨s₁,s₂,s₃⟩ := h.small d hd x hx
    have e₀ := e.self_of_nhdsWithin hx.1
    have g := germ hx cΨ e
    have hv := h.height d hd x hx
    have dv : HasFDerivWithinAt (v d) (fderivWithin ℝ (v d) D x) D x := by
      have := hv.differentiableWithinAt (by norm_num)
      exact (this.mono_of_mem_nhdsWithin (by rw [← nbh hx]; exact self_mem_nhdsWithin)).hasFDerivWithinAt
    obtain ⟨inj,G',g₁,g₂⟩ := main fl smooth (rad x hx.2).1 (rad x hx.2).2 (cΨ.of_le (by norm_num)) sc ext hsd dv ph s₃ s₁ s₂
    refine ⟨((cΨ.differentiableAt (by norm_num)).differentiableWithinAt).congr_of_eventuallyEq e e₀,?_,?_⟩
    · exact (graph_regular fl smooth cΨ inj hv ph s₁).congr_of_eventuallyEq (by rw [nbh hx]; exact g) (g.self_of_nhdsWithin hx.1)
    · rw [(g₁.congr_of_eventuallyEq g (g.self_of_nhdsWithin hx.1)).fderivWithin (uD x hx.1)]
      exact g₂
  exact ⟨fun x hx => (pt x hx).1,fun x hx => (pt x hx).2.1,fun x hx => (pt x hx).2.2⟩

/-- **The corrected graph meets the sphere orthogonally** at an edge point `x` of `D`. The surface `M` with the chart `Ψ` has a free
boundary, and the derivative of the height in the direction of the position vector vanishes. -/
theorem side_edge : ∃ c : ℝ, 0 < c ∧ ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase},
    auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {Φ Ψ : Plane → E3} {M : Set E3} {D : Set Plane} {x : Plane} {s : ℝ} {v : Plane → ℝ}, UniqueDiffOn ℝ D → |s| = 1 →
      ContDiffAt ℝ 3 Ψ x → Φ =ᶠ[𝓝[D] x] Ψ → surfaceChart M Ψ D x → freeBoundary M → sphereCurve M (Ψ x) → ‖Ψ x‖ = 1 →
      (Ψ x,(Ω (Ψ x))⁻¹ • s • unitCross (fderiv ℝ Ψ x)) ∈ V → DifferentiableWithinAt ℝ v D x → |v x| < η → |v x| ≤ c →
      (∀ ν, fderiv ℝ Ψ x ν = -Ψ x → fderivWithin ℝ v D x ν = 0) →
      let Γ := auxiliaryChartGraph β Φ (fun z => s • unitCross (fderivWithin ℝ Φ D z)) v
      DifferentiableWithinAt ℝ Γ D x → Injective (fderivWithin ℝ Γ D x) →
        ‖Γ x‖ = 1 ∧ ∃ w, fderivWithin ℝ Γ D x w = Γ x := by
  obtain ⟨c,hc,side⟩ := uniform_point_exterior
  refine ⟨c,hc,?_⟩
  intro η V β fl smooth Φ Ψ M D x s v uD hs cΨ e ch free curve r ph dv hη hle neu Γ dΓ injΓ
  let n := fun z => s • unitCross (fderiv ℝ Ψ z)
  let Γ' := auxiliaryChartGraph β Ψ n v
  have g : Γ =ᶠ[𝓝[D] x] Γ' := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr e,self_mem_nhdsWithin,
      (cΨ.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with z hz hzD cz
    have hz' : Φ =ᶠ[𝓝[D] z] Ψ := hz
    have e₁ : Φ z = Ψ z := hz'.self_of_nhdsWithin hzD
    have e₂ : fderivWithin ℝ Φ D z = fderiv ℝ Ψ z := by
      rw [hz'.fderivWithin_eq e₁]
      exact (cz.differentiableAt (by norm_num)).fderivWithin (uD z hzD)
    simp only [Γ,Γ',n,auxiliaryChartGraph,e₁,e₂]
  have g₀ : Γ x = Γ' x := g.self_of_nhdsWithin ch.mem
  obtain ⟨n₁,n₂,n₃⟩ := chart_normal ch.smooth ch.inj
  have unit : ∀ᶠ z in 𝓝 x, ‖n z‖ = 1 := by
    filter_upwards [n₂] with z hz
    rw [norm_smul,Real.norm_eq_abs,hs,hz,one_mul]
  have orth : ∀ᶠ z in 𝓝 x, ∀ w, ⟪n z,fderiv ℝ Ψ z w⟫ = 0 := by
    filter_upwards [n₃] with z hz w
    rw [real_inner_smul_left,hz w,mul_zero]
  have dn : HasFDerivAt n (s • fderiv ℝ (fun z => unitCross (fderiv ℝ Ψ z)) x) x :=
    (n₁.differentiableAt one_ne_zero).hasFDerivAt.const_smul s
  have mM : Ψ x ∈ M := by
    have h : M ∈ 𝓝[M] (Ψ x) := self_mem_nhdsWithin
    rw [← ch.nhds] at h
    exact mem_of_mem_nhdsWithin (s := D) (t := Ψ ⁻¹' M) ch.mem h
  have o : ⟪Ψ x,n x⟫ = 0 := free _ mM r _ (ch.normal orth.self_of_nhds)
  have norm1 : ‖Γ x‖ = 1 := by
    rw [g₀]
    exact (side fl (Ψ x) (n x) (v x) r.ge unit.self_of_nhds ph hη hle).1 r o
  refine ⟨norm1,?_⟩
  obtain ⟨ν,hν⟩ := tangent_of_orthogonal ch.inj unit.self_of_nhds orth.self_of_nhds
    (show ⟪n x,-Ψ x⟫ = 0 by rw [inner_neg_right,real_inner_comm,o,neg_zero])
  have pr := sphere_curve_principal ch free curve r dn unit orth hν
  have dG : HasFDerivWithinAt Γ' (fderivWithin ℝ Γ D x) D x := dΓ.hasFDerivWithinAt.congr_of_eventuallyEq g.symm g₀.symm
  have key := chart_boundary_angle fl smooth (n := n) (cΨ.differentiableAt (by norm_num)) (uD x ch.mem) r dn o
    dv.hasFDerivWithinAt ph hη hν pr (neu ν hν) dG
  change fderivWithin ℝ Γ D x ν = _ • -Γ' x at key
  rw [← g₀] at key
  set q := 1-⟪(s • fderiv ℝ (fun z => unitCross (fderiv ℝ Ψ z)) x) ν,Ψ x⟫*v x with hq
  have q0 : q ≠ 0 := by
    intro h
    rw [h,zero_smul] at key
    have ν0 : ν = 0 := injΓ (key.trans (map_zero _).symm)
    rw [ν0,map_zero] at hν
    rw [← norm_neg,← hν,norm_zero] at r
    exact zero_ne_one r
  refine ⟨(-q⁻¹) • ν,?_⟩
  rw [map_smul,key,smul_smul,smul_neg,neg_mul,inv_mul_cancel₀ q0,neg_one_smul,neg_neg]

end SteklovLean.Realization.Flux

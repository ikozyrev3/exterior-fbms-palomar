module

public import SteklovLean.Realization.Flux.HalfCapCarry
public import SteklovLean.Realization.Flux.SideImmersion

@[expose] public section

/-!
# The flux through the cuts for small heights

`full_cut_eq_core`, `half_cut_eq_core`: the statements `full_cap_carry`, `half_cap_carry` for small heights over charts of bounded
geometry. Regularity, immersion and the right angle at the sphere are conclusions here. What remains assumed on the corrected
graphs is their minimality between the core and the cuts, that is `H_F(u) = Ψ z` outside the support of `Ψ`.
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory intervalIntegral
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

/-- **Full centres.** -/
theorem full_cut_eq_core {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧
    ∀ {T : FullBridge} {ρ s S R R' r₀ : ℝ}, T.valid ρ → T.tailed ρ → 1 < S → T.a*(Real.cosh 1+1) ≤ r₀ →
      r₀ < T.a*(Real.cosh S-1/2) → T.a*(Real.cosh S+1/2) < ρ → ρ ≤ R → R < R' → R' ≤ 1 → |s| = 1 →
    ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {K : E3 → E3}, killing K → ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {u : Plane → ℝ} {v : ℝ → Plane → ℝ},
      sideHeights (fun d y => p+L (flatGraph (T.f d) y)) univ (ring r₀ R') C c η V s v →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ ring r₀ R',
        secondTrace (unitCross (fderiv ℝ (sideGraph T p L β s v d) x)) (sideGraph T p L β s v d) x = 0) →
      (∀ d, d = 1 ∨ d = -1 → ∀ y ∈ coreStrip false S, 1 < d*y.1 → r₀ < fullRad T y → u y = v d (polarMap (fullRad T) y)) →
      cutFlux K (sideGraph T p L β s v 1) univ R (-Real.pi) Real.pi+cutFlux K (sideGraph T p L β s v (-1)) univ R (-Real.pi) Real.pi =
        endFlux K (correctedMap T.core p L β s u) (fderivWithin ℝ (correctedMap T.core p L β s u) (coreStrip false S))
          (-S) S Real.pi := by
  obtain ⟨c,hc,main⟩ := side_regular hC
  refine ⟨c,hc,?_⟩
  intro T ρ s S R R' r₀ hv ht hS S₀ S₁ S₂ hR hR' hR1 hs η V β fl smooth K hK p L u v h min0 link
  have r0 : 0 < r₀ := lt_of_lt_of_le (mul_pos hv.2.1.1 (by positivity)) S₀
  have key (d : ℝ) (hd : d = 1 ∨ d = -1) := main fl smooth (Φ := fun d y => p+L (flatGraph (T.f d) y)) (D := univ)
    (O := ring r₀ R') uniqueDiffOn_univ (ring_open _ _) hs (fun x hx => ⟨r0.trans hx.1,hx.2.le.trans hR1⟩)
    (by rw [univ_inter]; exact h) d hd
  simp only [univ_inter,fderivWithin_univ,differentiableWithinAt_univ] at key
  refine full_cap_carry hv ht hS S₀ S₁ S₂ hR hR' hK (fun d hd x hx => ?_) (fun d hd => (key d hd).2.1)
    (fun d hd => (key d hd).2.2) min0 link
  have h₁ := (key d hd).1 x hx
  have h₂ : DifferentiableAt ℝ (fun y => (L.symm ((p+L (flatGraph (T.f d) y))-p)).ofLp 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp x
      (L.symm.toContinuousLinearEquiv.differentiableAt.comp x (h₁.sub_const p))
  refine h₂.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [add_sub_cancel_left,L.symm_apply_apply]
  exact (articlePregluingVerticalGraphPoint_coord2 _ _).symm

/-- The data at the edge of a half centre: a surface with free boundary, whose charts are the graphs. -/
structure edgeData (Φ : ℝ → Plane → E3) (M : Set E3) (W : Set Plane) (V : Set Phase) (s : ℝ) (v : ℝ → Plane → ℝ) : Prop where
  free : freeBoundary M
  chart : ∀ d, d = 1 ∨ d = -1 → ∀ x ∈ W, x.1 = 0 → ∃ Ψ : Plane → E3, ContDiffAt ℝ 3 Ψ x ∧ Φ d =ᶠ[𝓝[halfPlane] x] Ψ ∧
    surfaceChart M Ψ halfPlane x ∧ sphereCurve M (Ψ x) ∧ ‖Ψ x‖ = 1 ∧
      (Ψ x,(Ω (Ψ x))⁻¹ • (s*d) • unitCross (fderiv ℝ Ψ x)) ∈ V ∧
      ∀ ν, fderiv ℝ Ψ x ν = -Ψ x → fderivWithin ℝ (v d) halfPlane x ν = 0

/-- **Half centres.** -/
theorem half_cut_eq_core {C : ℝ} (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧
    ∀ {T : StackHalfBridge} {ρ s S R R' r₀ : ℝ}, T.valid ρ → 1 < S → T.a*(Real.cosh 1+1) ≤ r₀ →
      r₀ < T.a*(Real.cosh S-1/2) → T.a*(Real.cosh S+1/2) < ρ → ρ ≤ R → R < R' → R' ≤ 1 → |s| = 1 →
    ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    ∀ {K : E3 → E3}, killing K → (∀ X, ⟪K X,X⟫ = 0) → ∀ {p : E3} {L : E3 ≃ₗᵢ[ℝ] E3} {M : Set E3} {u : Plane → ℝ} {v : ℝ → Plane → ℝ},
      (∀ y ∈ coreStrip true S, DifferentiableAt ℝ (coreChart T) y) →
      sideHeights (fun d y => p+L (collarGraph T ρ d y)) halfPlane (halfRingOpen r₀ R') C c η V s v →
      edgeData (fun d y => p+L (collarGraph T ρ d y)) M (halfRingOpen r₀ R') V s v →
      (∀ d, d = 1 ∨ d = -1 → ∀ x ∈ interior (halfRingOpen r₀ R'),
        secondTrace (unitCross (fderiv ℝ (halfSideGraph T ρ p L β s v d) x)) (halfSideGraph T ρ p L β s v d) x = 0) →
      (∀ d, d = 1 ∨ d = -1 → ∀ y ∈ coreStrip true S, 1 < d*y.1 → r₀ < halfRad T y → u y = v d (polarMap (halfRad T) y)) →
      cutFlux K (halfSideGraph T ρ p L β s v 1) halfPlane R (-(Real.pi/2)) (Real.pi/2)+
          cutFlux K (halfSideGraph T ρ p L β s v (-1)) halfPlane R (-(Real.pi/2)) (Real.pi/2) =
        endFlux K (correctedMap (coreChart T) p L β s u) (fderivWithin ℝ (correctedMap (coreChart T) p L β s u) (coreStrip true S))
          (-S) S (Real.pi/2) := by
  obtain ⟨c₁,hc₁,main⟩ := side_regular hC
  obtain ⟨c₂,hc₂,edge⟩ := side_edge
  refine ⟨min c₁ c₂,by positivity,?_⟩
  intro T ρ s S R R' r₀ hv hS S₀ S₁ S₂ hR hR' hR1 hs η V β fl smooth K hK tan p L M u v core h he min0 link
  have r0 : 0 < r₀ := lt_of_lt_of_le (mul_pos hv.2.1.1 (by positivity)) S₀
  have h' : sideHeights (fun d y => p+L (collarGraph T ρ d y)) halfPlane (halfPlane ∩ ring r₀ R') C c₁ η V s v :=
    ⟨h.chart,h.height,fun d hd x hx => by
      obtain ⟨a₁,a₂,a₃⟩ := h.small d hd x hx
      have : 0 ≤ flatRadius x := Real.sqrt_nonneg _
      exact ⟨a₁,a₂.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) this),
        fun w => (a₃ w).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))⟩⟩
  have key (d : ℝ) (hd : d = 1 ∨ d = -1) := main fl smooth halfPlane_unique (ring_open r₀ R') hs
    (fun x hx => ⟨r0.trans hx.1,hx.2.le.trans hR1⟩) h' d hd
  have wide {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F} {x : Plane} (hx : x ∈ halfRingOpen r₀ R')
      (hf : DifferentiableWithinAt ℝ f (halfRingOpen r₀ R') x) : DifferentiableWithinAt ℝ f halfPlane x :=
    (differentiableWithinAt_inter ((ring_open _ _).mem_nhds hx.2)).mp hf
  refine half_cap_carry hv hS S₀ S₁ S₂ hR hR' hK tan core (fun d hd x hx => ?_) (fun d hd => (key d hd).2.1)
    (fun d hd => (key d hd).2.2) min0 (fun d hd x hx hx0 => ?_) link
  · have h₁ := (key d hd).1 x hx
    refine (L.symm.toContinuousLinearEquiv.differentiableAt.comp_differentiableWithinAt x (h₁.sub_const p)).congr
      (fun y _ => ?_) ?_ <;>
    · change _ = L.symm (p+L (collarGraph T ρ d _)-p)
      rw [add_sub_cancel_left,L.symm_apply_apply]
  · obtain ⟨Ψ,e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := he.chart d hd x hx hx0
    obtain ⟨a₁,a₂,-⟩ := h.small d hd x hx
    have hsd : |s*d| = 1 := by rw [abs_mul,hs,one_mul]; rcases hd with rfl | rfl <;> simp
    have b : |v d x| ≤ c₂ := by
      have r1 : flatRadius x ≤ 1 := hx.2.2.le.trans hR1
      have m0 : 0 ≤ min c₁ c₂ := by positivity
      exact (a₂.trans (mul_le_of_le_one_right m0 r1)).trans (min_le_right _ _)
    exact edge fl smooth halfPlane_unique hsd e₁ e₂ e₃ he.free e₄ e₅ e₆
      (wide hx ((h.height d hd).differentiableOn (by norm_num) x hx)) a₁ b e₇
      (wide hx (((key d hd).2.1).differentiableOn (by norm_num) x hx)) ((key d hd).2.2 x hx)

end SteklovLean.Realization.Flux

module

public import SteklovLean.Realization.Finite.StackBridgeCore

@[expose] public section

/-!
# Full bridges in the model frame, and the source on their cores

`FullBridge` collects the parameters of a full bridge together with the two graphs over the interpolation annulus. Below
the radius `ρ` the parameter map is a chart of the patch, on open sets of the plane (`FullBridge.core_nhds`), and the
source is bounded by `catenoid_patch_source` (`full_core_source`).
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph BridgeScale InitialError BridgeCurvature
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The parameters of a full bridge and its two graphs `f (±1)`. -/
structure FullBridge where
  χ : ℝ → ℝ
  a : ℝ
  k : ℝ
  b : ℝ
  c : ℝ
  B : ℝ → ℝ → ℝ
  f : ℝ → ℝ × ℝ → ℝ

namespace FullBridge

/-- The core with the two graphs. -/
def patch (T : FullBridge) (ρ : ℝ) : Set ExteriorAmbient := fullModelPatch T.χ T.a T.k T.b T.c ρ T.B T.f

/-- The parametrization of the core on the plane. -/
def core (T : FullBridge) (x : Plane) : ExteriorAmbient := fullLift T.χ T.a T.k T.b T.c T.B x

/-- Smallness, embeddedness of the core, and the position of the two graphs. -/
def valid (T : FullBridge) (ρ : ℝ) : Prop :=
  (ContDiff ℝ ∞ T.χ ∧ (∀ x, T.χ (-x) = T.χ x) ∧ tsupport T.χ ⊆ Ioo (-1) 1 ∧ (∀ x, 0 ≤ T.χ x) ∧ 0 < forceMass T.χ) ∧
  (0 < T.a ∧ T.a*(14+3*|T.k|/4) ≤ 1/4 ∧ |T.b|+|T.c| ≤ 1/24 ∧ T.a*(Real.cosh 1+1) ≤ ρ) ∧
  Continuous (Function.uncurry T.B) ∧ IsClosedEmbedding (fullCoreMap T.χ T.a T.k T.b T.c ρ T.B) ∧
  (∀ d : ℝ, |d| = 1 → ContinuousOn (T.f d) (fullAnnulus ρ)) ∧
  (∀ d : ℝ, |d| = 1 → ∀ φ : Real.Angle, flatGraph (T.f d) (fullRay ρ φ) =
    fullPoint T.χ T.a T.k T.b T.c T.B (fullCut T.χ T.a T.k T.b T.c d ρ φ,φ)) ∧
  ∀ x ∈ fullAnnulus ρ, T.f (-1) x < T.f 1 x

variable {T : FullBridge} {ρ : ℝ}

theorem core_eq (T : FullBridge) :
    T.core = forcedBridge false T.χ T.a T.k T.b T.c (Function.uncurry T.B) := by
  funext x
  exact fullLift_eq T.χ T.a T.k T.b T.c x.1 x.2 T.B

/-- The angle map is open and continuous, so the plane covers the cylinder. -/
theorem lift_nhds (y : Plane) :
    map (fun y : Plane => ((y.1,(y.2 : Real.Angle)) : ℝ × Real.Angle)) (𝓝 y) = 𝓝 (y.1,(y.2 : Real.Angle)) := by
  have o : IsOpenMap (fun t : ℝ => (t : Real.Angle)) := QuotientAddGroup.isOpenMap_coe
  exact (IsOpenMap.id.prodMap o).map_nhds_eq (f := Prod.map id fun t : ℝ => (t : Real.Angle))
    (continuous_id.prodMap Real.Angle.continuous_coe).continuousAt

/-- Below the radius `ρ` the patch consists of core points only. -/
theorem patch_inner {X : ExteriorAmbient} (hX : X ∈ T.patch ρ)
    (h : flatRadius (articlePregluingVerticalGraphProjection X) < ρ) :
    X ∈ range (fullCoreMap T.χ T.a T.k T.b T.c ρ T.B) := by
  have out {e : ℝ} (hX : X ∈ flatGraph (T.f e) '' fullAnnulus ρ) : False := by
    obtain ⟨x,hx,rfl⟩ := hX
    have pr : articlePregluingVerticalGraphProjection (flatGraph (T.f e) x) = x :=
      articlePregluingVerticalGraphProjection_point _ _
    rw [pr] at h
    exact (flatRadius_annulus hx).not_gt h
  rcases hX with (hX | hX) | hX
  · exact hX
  · exact (out hX).elim
  · exact (out hX).elim

/-- **The parameter map is a chart of the patch** at the points of radius less than `ρ`. -/
theorem core_nhds (hv : T.valid ρ) {y : Plane}
    (hr : fullRadius T.χ T.a T.k T.b T.c (y.1,(y.2 : Real.Angle)) < ρ) :
    map T.core (𝓝 y) = 𝓝[T.patch ρ] (T.core y) := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,emb,_⟩ := hv
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  let p : ℝ × Real.Angle := (y.1,(y.2 : Real.Angle))
  let q : fullDomain T.χ T.a T.k T.b T.c ρ := ⟨p,hr.le⟩
  have fc := fullRadius_continuous c1 T.a T.k T.b T.c
  have h₁ : map (Subtype.val : fullDomain T.χ T.a T.k T.b T.c ρ → ℝ × Real.Angle) (𝓝 q) = 𝓝 p :=
    map_nhds_subtype_coe_eq_nhds (p := fun z => z ∈ fullDomain T.χ T.a T.k T.b T.c ρ) (x := p) hr.le
      ((fc.continuousAt.eventually_lt_const hr).mono fun z hz => hz.le)
  have h₂ : map (fullPoint T.χ T.a T.k T.b T.c T.B) (𝓝 p) =
      𝓝[range (fullCoreMap T.χ T.a T.k T.b T.c ρ T.B)] (T.core y) := by
    rw [← h₁,map_map]
    exact emb.isEmbedding.isInducing.map_nhds_eq q
  have pr : Continuous articlePregluingVerticalGraphProjection := by
    unfold articlePregluingVerticalGraphProjection
    fun_prop
  have fr : Continuous flatRadius := by
    unfold flatRadius articlePregluingRadiusSq
    fun_prop
  have rad : flatRadius (articlePregluingVerticalGraphProjection (T.core y)) < ρ := by
    have h0 := (cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 y.1 (y.2 : Real.Angle)).1
    rw [show articlePregluingVerticalGraphProjection (T.core y) = _ from full_projection _ _ _ _ _ _ p]
    unfold flatRadius
    rwa [fullRay_square,Real.sqrt_sq h0.le]
  have h₃ : 𝓝[T.patch ρ] (T.core y) = 𝓝[range (fullCoreMap T.χ T.a T.k T.b T.c ρ T.B)] (T.core y) := by
    refine le_antisymm (nhdsWithin_le_iff.mpr ?_) (nhdsWithin_mono _ fun X hX => .inl (.inl hX))
    filter_upwards [self_mem_nhdsWithin,((fr.comp pr).continuousAt.eventually_lt_const rad).filter_mono
      nhdsWithin_le_nhds] with X hX h using patch_inner hX h
  rw [h₃,← h₂,← lift_nhds y,map_map]
  rfl

end FullBridge

/-- **The source on the core of a full bridge.** -/
theorem full_core_source {α S : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ {T : FullBridge} {ρ τ ε E : ℝ} {p : ExteriorAmbient}
      {L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} {M : Set ExteriorAmbient}
      {ν : ExteriorAmbient → ExteriorAmbient} {H R : ExteriorAmbient → ℝ},
      T.valid ρ → 4*ρ < 1 → 4*(T.a*Real.cosh (S+1)) ≤ ρ → 0 ≤ E →
      bridgeError false T.χ T.a T.k T.b T.c α τ S ε E (Function.uncurry T.B) →
      (∀ y : Plane, |y.1| ≤ S+1 → (fun X => p+L X) '' T.patch ρ ∈ 𝓝[M] (p+L (T.core y))) →
      (fun X => p+L X) '' T.patch ρ ⊆ M →
      (∀ y : Plane, |y.1| ≤ S+1 → R (p+L (T.core y)) = T.a*Real.cosh y.1) →
      unitNormalOn M ν → (∀ X ∈ M, curvatureAt M (ν X) X (H X)) →
      ∀ x : Plane, |x.1| ≤ S → |x.2| ≤ 4 →
        sourceBoundAt M (T.a*Real.cosh x.1) α κ (C*E) (fun X => Ω X*R X^2*H X) (p+L (T.core x)) := by
  obtain ⟨κ,C,hκ,hC,main⟩ := catenoid_patch_source (S := S) ha ha1
  refine ⟨κ,C,hκ,hC,?_⟩
  intro T ρ τ ε E p L M ν H R hv hρ hS hE err near sub hR hν hH x hxS hx2
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := id hv
  obtain ⟨cat,e₁,e₂⟩ := err.1 x hxS hx2
  have S0 : 0 ≤ S := (abs_nonneg _).trans hxS
  rw [← T.core_eq] at cat
  have mt : meanTrace (forcedBridge false T.χ T.a T.k T.b T.c (Function.uncurry T.B)) = meanTrace T.core := by
    rw [T.core_eq]
  refine main (Y := T.core) isClosed_univ convex_univ (by rw [interior_univ]; exact univ_nonempty) d1 (by linarith) hE x
    (mem_univ x) hxS cat (by rw [T.core_eq]; exact e₁) (by rw [T.core_eq]; exact e₂) (fun y hy => ?_) hν hH
  have hyS : |y.1| ≤ S+1 := by
    have h₁ : |y.1-x.1| ≤ dist y x := by rw [← Real.dist_eq]; exact le_max_left _ _
    linarith [abs_sub_abs_le_abs_sub y.1 x.1,mem_closedBall.mp hy.2]
  refine ⟨?_,hR y hyS⟩
  have factor : fullRadius T.χ T.a T.k T.b T.c (y.1,(y.2 : Real.Angle)) < ρ := by
    obtain ⟨h₀,h₁,h₂⟩ := cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 y.1 (y.2 : Real.Angle)
    have h₃ : T.a*Real.cosh y.1 ≤ T.a*Real.cosh (S+1) := by
      refine mul_le_mul_of_nonneg_left ?_ d1.le
      rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; exact hyS
    have h₄ : 0 < T.a*Real.cosh y.1 := mul_pos d1 (Real.cosh_pos _)
    linarith
  let P : ExteriorAmbient ≃ₜ ExteriorAmbient := L.toHomeomorph.trans (Homeomorph.addLeft p)
  have h₂ : 𝓝[M] (P (T.core y)) = 𝓝[P '' T.patch ρ] (P (T.core y)) :=
    le_antisymm (nhdsWithin_le_iff.mpr (near y hyS)) (nhdsWithin_mono _ sub)
  rw [nhdsWithin_univ]
  change map (P ∘ T.core) (𝓝 y) = 𝓝[M] (P (T.core y))
  rw [h₂,← map_map,T.core_nhds hv factor]
  exact P.isEmbedding.map_nhdsWithin_eq _ _

end SteklovLean.Realization.Finite.StackOuter

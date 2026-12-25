module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.SurfaceCurvature

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Flux.EndDecay
end SteklovLean.Realization.Flux.EndDecay

@[expose] public section

/-! # Smooth patches of a surface with boundary on the sphere

A smooth patch of a set `M` is a pair of inverse smooth maps between an open set of the plane and an open set of the space, which
identify `M` with the half plane `0 ≤ x 0` and the points of `M` on the sphere with the line `x 0 = 0`. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The inverse function theorem on an open set, for smooth maps. -/
theorem smooth_local_inverse {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {H : V → W} {U : Set V} (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ H U) {y : V} (hy : y ∈ U) {L : V ≃L[ℝ] W}
    (hL : fderiv ℝ H y = L) : ∃ S : W → V, S (H y) = y ∧ (∀ᶠ z in 𝓝 y, S (H z) = z) ∧ (∀ᶠ x in 𝓝 (H y), H (S x) = x) ∧
      ∀ᶠ x in 𝓝 (H y), ContDiffAt ℝ ∞ S x := by
  have c : ContDiffAt ℝ ∞ H y := hH.contDiffAt (hU.mem_nhds hy)
  have d : HasFDerivAt H (L : V →L[ℝ] W) y := by rw [← hL]; exact (c.differentiableAt (by simp)).hasFDerivAt
  let e := c.toOpenPartialHomeomorph H d (by simp)
  have eH : (e : V → W) = H := c.toOpenPartialHomeomorph_coe d (by simp)
  have ys : y ∈ e.source := c.mem_toOpenPartialHomeomorph_source d (by simp)
  have ty : H y ∈ e.target := by rw [← eH]; exact e.map_source ys
  have sy : e.symm (H y) = y := by rw [← eH]; exact e.left_inv ys
  refine ⟨e.symm,sy,?_,?_,?_⟩
  · filter_upwards [e.open_source.mem_nhds ys] with z hz
    rw [← eH]
    exact e.left_inv hz
  · filter_upwards [e.open_target.mem_nhds ty] with x hx
    rw [← eH]
    exact e.right_inv hx
  · have inv : ∀ᶠ z in 𝓝 y, z ∈ U ∧ fderiv ℝ H z ∈ range ((↑) : (V ≃L[ℝ] W) → V →L[ℝ] W) := by
      refine Eventually.and (hU.mem_nhds hy) ?_
      have f : ContinuousAt (fderiv ℝ H) y := (c.fderiv_right (m := 0) (by simp)).continuousAt
      exact f.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L,hL.symm⟩)
    have t : Tendsto e.symm (𝓝 (H y)) (𝓝 y) := by
      have := (e.continuousAt_symm ty).tendsto
      rwa [sy] at this
    filter_upwards [e.open_target.mem_nhds ty,t.eventually inv] with x hx hz
    obtain ⟨zU,L',hL'⟩ := hz
    have c' := hH.contDiffAt (hU.mem_nhds zU)
    refine e.contDiffAt_symm (f₀' := L') hx ?_ ?_
    · rw [eH,hL']
      exact (c'.differentiableAt (by simp)).hasFDerivAt
    · rw [eH]
      exact c'

/-- A smooth patch of `M` around the point `X`. -/
structure SmoothPatch (M : Set E3) (X : E3) where
  F : E2 → E3
  G : E3 → E2
  O : Set E2
  W : Set E3
  openO : IsOpen O
  openW : IsOpen W
  smoothF : ContDiffOn ℝ ∞ F O
  smoothG : ContDiffOn ℝ ∞ G W
  left : ∀ x ∈ O, G (F x) = x
  maps : ∀ x ∈ O, 0 ≤ x 0 → F x ∈ M ∩ W
  back : ∀ Z ∈ M ∩ W, G Z ∈ O ∧ 0 ≤ G Z 0 ∧ F (G Z) = Z
  rim : ∀ x ∈ O, 0 ≤ x 0 → (x 0 = 0 ↔ ‖F x‖ = 1)
  mem : X ∈ W

/-- A chart of class `C^∞`: the parametrization is smooth in a neighbourhood of the point. -/
def smoothChart (M : Set E3) (Φ : Plane → E3) (D : Set Plane) (y : Plane) : Prop :=
  surfaceChart M Φ D y ∧ ∃ U, IsOpen U ∧ y ∈ U ∧ ContDiffOn ℝ ∞ Φ U

/-- A smooth immersion has a smooth left inverse on a neighbourhood in the space. -/
theorem smooth_parameters {Φ : Plane → E3} {U : Set Plane} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) {y : Plane} (hy : y ∈ U)
    (inj : Injective (fderiv ℝ Φ y)) : ∃ Y : E3 → Plane, Y (Φ y) = y ∧ (∀ᶠ z in 𝓝 y, Y (Φ z) = z) ∧
      ∀ᶠ Z in 𝓝 (Φ y), ContDiffAt ℝ ∞ Y Z := by
  obtain ⟨l,hl⟩ := (fderiv ℝ Φ y).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let K := LinearMap.toContinuousLinearMap l
  have d : HasFDerivAt Φ (fderiv ℝ Φ y) y := ((hΦ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have dK : fderiv ℝ (K ∘ Φ) y = (ContinuousLinearEquiv.refl ℝ Plane : Plane →L[ℝ] Plane) := by
    rw [(K.hasFDerivAt.comp y d).fderiv]
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hl v
  obtain ⟨S,s₀,s₁,-,s₃⟩ := smooth_local_inverse hU (K.contDiff.comp_contDiffOn hΦ) hy dK
  refine ⟨S ∘ K,s₀,s₁,?_⟩
  filter_upwards [K.continuous.continuousAt.eventually s₃] with Z hZ
  exact hZ.comp Z K.contDiff.contDiffAt

/-- **A patch from a chart and half-plane coordinates of its domain.** -/
theorem patch_of_coordinates {M : Set E3} {Φ : Plane → E3} {D : Set Plane} {y : Plane} (h : smoothChart M Φ D y)
    {T : Plane → E2} {U : Set Plane} (hU : IsOpen U) (hy : y ∈ U) (hT : ContDiffOn ℝ ∞ T U) {L : Plane ≃L[ℝ] E2}
    (hL : fderiv ℝ T y = L) (dom : ∀ᶠ z in 𝓝 y, z ∈ D ↔ 0 ≤ T z 0) (rim : ∀ᶠ z in 𝓝 y, z ∈ D → (T z 0 = 0 ↔ ‖Φ z‖ = 1)) :
    Nonempty (SmoothPatch M (Φ y)) := by
  obtain ⟨hc,U',oU',yU',cΦ⟩ := h
  obtain ⟨S,s₀,s₁,s₂,s₃⟩ := smooth_local_inverse hU hT hy hL
  obtain ⟨Y,y₀,y₁,y₂⟩ := smooth_parameters oU' cΦ yU' hc.inj
  have tS : Tendsto S (𝓝 (T y)) (𝓝 y) := by
    have := s₃.self_of_nhds.continuousAt.tendsto
    rwa [s₀] at this
  have tY : Tendsto Y (𝓝 (Φ y)) (𝓝 y) := by
    have := y₂.self_of_nhds.continuousAt.tendsto
    rwa [y₀] at this
  have mM : ∀ᶠ z in 𝓝 y, z ∈ D → Φ z ∈ M :=
    eventually_nhdsWithin_iff.mp ((show Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) from hc.nhds.le).eventually self_mem_nhdsWithin)
  have mD : ∀ᶠ Z in 𝓝 (Φ y), Z ∈ M → Φ (Y Z) = Z ∧ Y Z ∈ D := by
    refine eventually_nhdsWithin_iff.mp ?_
    rw [← hc.nhds]
    change ∀ᶠ z in 𝓝[D] y, Φ (Y (Φ z)) = Φ z ∧ Y (Φ z) ∈ D
    filter_upwards [y₁.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h₁ h₂
    rw [h₁]
    exact ⟨rfl,h₂⟩
  obtain ⟨O₀,hO₀,oO₀,mO₀⟩ := _root_.eventually_nhds_iff.mp ((s₂.and s₃).and
    (tS.eventually ((y₁.and (oU'.mem_nhds yU')).and (dom.and (rim.and mM)))))
  obtain ⟨W₀,hW₀,oW₀,mW₀⟩ := _root_.eventually_nhds_iff.mp ((y₂.and mD).and
    (tY.eventually ((s₁.and (hU.mem_nhds hy)).and dom)))
  have cF : ContDiffOn ℝ ∞ (Φ ∘ S) O₀ := fun x hx =>
    ((cΦ.contDiffAt (oU'.mem_nhds (hO₀ x hx).2.1.2)).comp x (hO₀ x hx).1.2).contDiffWithinAt
  have cG : ContDiffOn ℝ ∞ (T ∘ Y) W₀ := fun Z hZ =>
    ((hT.contDiffAt (hU.mem_nhds (hW₀ Z hZ).2.1.2)).comp Z (hW₀ Z hZ).1.1).contDiffWithinAt
  let O := O₀ ∩ (Φ ∘ S) ⁻¹' W₀
  have oO : IsOpen O := cF.continuousOn.isOpen_inter_preimage oO₀ oW₀
  have l (x) (hx : x ∈ O) : (T ∘ Y) ((Φ ∘ S) x) = x := by
    have a := hO₀ x hx.1
    simp only [comp_apply]
    rw [a.2.1.1,a.1.1]
  refine ⟨⟨Φ ∘ S,T ∘ Y,O,W₀ ∩ (T ∘ Y) ⁻¹' O,oO,cG.continuousOn.isOpen_inter_preimage oW₀ oO,
    cF.mono inter_subset_left,cG.mono inter_subset_left,l,?_,?_,?_,?_⟩⟩
  · intro x hx p
    have a := hO₀ x hx.1
    have q : S x ∈ D := a.2.2.1.mpr (by rwa [a.1.1])
    exact ⟨a.2.2.2.2 q,hx.2,by change (T ∘ Y) ((Φ ∘ S) x) ∈ O; rw [l x hx]; exact hx⟩
  · intro Z hZ
    have a := hW₀ Z hZ.2.1
    have m := a.1.2 hZ.1
    refine ⟨hZ.2.2,a.2.2.mp m.2,?_⟩
    simp only [comp_apply]
    rw [a.2.1.1,m.1]
  · intro x hx p
    have a := hO₀ x hx.1
    have q : S x ∈ D := a.2.2.1.mpr (by rwa [a.1.1])
    have := a.2.2.2.1 q
    rwa [a.1.1] at this
  · refine ⟨mW₀,?_⟩
    change T (Y (Φ y)) ∈ O₀ ∩ (Φ ∘ S) ⁻¹' W₀
    rw [y₀]
    refine ⟨mO₀,?_⟩
    change Φ (S (T y)) ∈ W₀
    rw [s₀]
    exact mW₀


end SteklovLean.Realization.Assembly

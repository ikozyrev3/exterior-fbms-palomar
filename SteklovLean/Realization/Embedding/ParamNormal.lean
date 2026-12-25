module

public import SteklovLean.Realization.Embedding.TubeGluing

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The normal of a surface read in a parametrization. The parametrized piece need not be open in the
surface, and no embedding is assumed; the normal is determined up to its sign. -/
noncomputable section
open Set Filter Topology Asymptotics
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient

/-- A normal of `M` is orthogonal to the derivative of every map into `M`. -/
theorem normalAt.param {M : Set E} {f : Plane → E} {D : Plane →L[ℝ] E} {S : Set Plane} {x : Plane} {v : E}
    (h : normalAt M (f x) v) (hD : HasFDerivWithinAt f D S x) (un : UniqueDiffWithinAt ℝ S x)
    (sub : ∀ᶠ y in 𝓝[S] x, f y ∈ M) (w : Plane) : ⟪D w,v⟫ = 0 := by
  have lim : Tendsto f (𝓝[S] x) (𝓝[M] (f x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hD.continuousWithinAt,sub⟩
  have o : (fun y => ⟪f y-f x,v⟫) =o[𝓝[S] x] fun y => y-x :=
    (IsLittleO.comp_tendsto h lim).trans_isBigO hD.isBigO_sub
  have d₀ : HasFDerivWithinAt (fun y => ⟪v,f y⟫) (0 : Plane →L[ℝ] ℝ) S x := by
    refine HasFDerivWithinAt.of_isLittleO (o.congr_left fun y => ?_)
    rw [real_inner_comm,inner_sub_right]; simp
  have d₁ := (innerSL ℝ v).hasFDerivAt.comp_hasFDerivWithinAt x hD
  have e := un.eq d₁ d₀
  have := congrArg (fun l : Plane →L[ℝ] ℝ => l w) e
  rw [real_inner_comm]
  simpa using this

/-- A unit normal of the surface is the normalized cross product up to the sign. -/
theorem unit_normal_sign {D : Plane →L[ℝ] E} (inj : Function.Injective D) {v : E} (hv : ‖v‖ = 1)
    (h : ∀ w, ⟪D w,v⟫ = 0) : v = unitCross D ∨ v = -unitCross D :=
  unit_normals_eq_or_neg inj hv (unitCross_norm inj) h (unitCross_orthogonal D)

/-- The tube condition of a parametrized piece, read with the unit normal of the surface. The two points may
belong to different parametrizations. -/
theorem unitNormalOn.pair {M : Set E} {ν : E → E} (hν : unitNormalOn M ν) {f g : Plane → E}
    {D D' : Plane →L[ℝ] E} {S S' : Set Plane} {x y : Plane} {κ : ℝ}
    (hx : f x ∈ M) (hy : g y ∈ M) (dx : HasFDerivWithinAt f D S x) (dy : HasFDerivWithinAt g D' S' y)
    (ux : UniqueDiffWithinAt ℝ S x) (uy : UniqueDiffWithinAt ℝ S' y) (ix : Function.Injective D)
    (iy : Function.Injective D') (sx : ∀ᶠ z in 𝓝[S] x, f z ∈ M) (sy : ∀ᶠ z in 𝓝[S'] y, g z ∈ M)
    (h : tubeCondition κ (f x) (g y) (unitCross D) (unitCross D')) : tubePair κ (f x) (g y) (ν (f x)) (ν (g y)) :=
  h.pair.congr
    (unit_normal_sign ix (hν.2 _ hx).1 (normalAt.param (hν.2 _ hx).2 dx ux sx))
    (unit_normal_sign iy (hν.2 _ hy).1 (normalAt.param (hν.2 _ hy).2 dy uy sy))

end SteklovLean.Realization.Embedding

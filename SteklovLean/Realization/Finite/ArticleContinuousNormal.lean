module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

/-! Orientability of a surface in space by a continuous unit normal field.

The surface is a subset of space; `normalAt M x v` says that `v` is orthogonal to
the tangent directions of `M` at `x`. Pieces with a common normal on overlaps
glue, and on a parametrized piece the condition is orthogonality to the
derivative. -/
noncomputable section
open Set Filter Topology Asymptotics
open scoped InnerProductSpace
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

/-- `v` is orthogonal to `M` at `x` to first order. -/
def normalAt (M : Set ExteriorAmbient) (x v : ExteriorAmbient) : Prop :=
  (fun y => ⟪y-x,v⟫_ℝ) =o[𝓝[M] x] fun y => y-x

/-- A continuous unit normal field along `M`. -/
def unitNormalOn (M : Set ExteriorAmbient) (ν : ExteriorAmbient → ExteriorAmbient) : Prop :=
  ContinuousOn ν M ∧ ∀ x ∈ M, ‖ν x‖ = 1 ∧ normalAt M x (ν x)


theorem normalAt.mono {M P : Set ExteriorAmbient} {x v : ExteriorAmbient} (h : normalAt M x v)
    (s : P ⊆ M) : normalAt P x v := by
  unfold normalAt at h ⊢
  exact h.mono (nhdsWithin_mono x s)

theorem normalAt.neg {M : Set ExteriorAmbient} {x v : ExteriorAmbient} (h : normalAt M x v) :
    normalAt M x (-v) := by
  simpa only [normalAt,inner_neg_right] using h.neg_left

theorem unitNormalOn.neg {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    (h : unitNormalOn M ν) : unitNormalOn M fun x => -ν x :=
  ⟨h.1.neg,fun x hx => ⟨by rw [norm_neg]; exact (h.2 x hx).1,(h.2 x hx).2.neg⟩⟩

theorem normalAt_iUnion {J : Type} [Finite J] {P : J → Set ExteriorAmbient}
    (hP : ∀ j, IsClosed (P j)) {x v : ExteriorAmbient}
    (h : ∀ j, x ∈ P j → normalAt (P j) x v) : normalAt (⋃ j, P j) x v := by
  unfold normalAt
  rw [nhdsWithin_iUnion,isLittleO_iff]
  intro c hc
  rw [eventually_iSup]
  intro j
  refine IsLittleO.def ?_ hc
  by_cases hx : x ∈ P j
  · exact h j hx
  · have : 𝓝[P j] x = ⊥ := by
      rw [← notMem_closure_iff_nhdsWithin_eq_bot,(hP j).closure_eq]
      exact hx
    rw [this]
    simp [isLittleO_iff]

/-- Unit normals of finitely many closed pieces which agree on the overlaps. -/
theorem unitNormalOn_glue {J : Type} [Finite J] {P : J → Set ExteriorAmbient}
    (hP : ∀ j, IsClosed (P j)) (ν : J → ExteriorAmbient → ExteriorAmbient)
    (h : ∀ j, unitNormalOn (P j) (ν j)) (eq : ∀ i j, ∀ x ∈ P i, x ∈ P j → ν i x = ν j x) :
    ∃ μ, unitNormalOn (⋃ j, P j) μ ∧ ∀ j, ∀ x ∈ P j, μ x = ν j x := by
  classical
  let μ := fun x => if hx : ∃ j, x ∈ P j then ν hx.choose x else 0
  have val (j) (x) (hx : x ∈ P j) : μ x = ν j x := by
    have h' : ∃ j, x ∈ P j := ⟨j,hx⟩
    simp only [μ,dite_eq_left h']
    exact eq _ _ x h'.choose_spec hx
  refine ⟨μ,⟨?_,fun x hx => ?_⟩,val⟩
  · refine (locallyFinite_of_finite P).continuousOn_iUnion hP fun {j} => ?_
    exact (h j).1.congr (val j)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine ⟨by rw [val i x hi]; exact ((h i).2 x hi).1,normalAt_iUnion hP fun j hj => ?_⟩
    rw [val j x hj]
    exact ((h j).2 x hj).2

section Parametrized
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : Set V} {f : V → ExteriorAmbient}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem embedding_nhds (hf : IsEmbedding (K.domRestrict f)) {p : V} (hp : p ∈ K) :
    𝓝[f '' K] (f p) = map f (𝓝[K] p) := by
  have h := hf.map_nhds_eq ⟨p,hp⟩
  rw [range_domRestrict] at h
  change _ = 𝓝[f '' K] (f p) at h
  rw [← h,nhdsWithin_eq_map_subtype_coe hp,map_map]
  rfl

/-- On an embedded parametrized piece, normal means orthogonal to the derivative. -/
theorem normalAt_image (hf : IsEmbedding (K.domRestrict f)) {p : V} (hp : p ∈ K)
    {D : V →L[ℝ] ExteriorAmbient} (hD : HasFDerivWithinAt f D K p)
    (inj : Function.Injective D) {v : ExteriorAmbient} (hv : ∀ w, ⟪D w,v⟫_ℝ = 0) :
    normalAt (f '' K) (f p) v := by
  unfold normalAt
  rw [embedding_nhds hf hp,isLittleO_map]
  obtain ⟨C,_,anti⟩ := D.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  have small : (fun q => f q - f p - D (q-p)) =o[𝓝[K] p] fun q => q-p := hD.isLittleO
  have lin : (fun q => q-p) =O[𝓝[K] p] fun q => D (q-p) := by
    refine IsBigO.of_bound C (Eventually.of_forall fun q => ?_)
    have h := anti.le_mul_dist q p
    rw [dist_eq_norm,dist_eq_norm] at h
    rw [map_sub]
    exact h
  have big : (fun q => q-p) =O[𝓝[K] p] fun q => f q - f p := by
    refine lin.trans ((small.trans_isBigO lin).right_isBigO_add.congr_right fun q => ?_)
    exact sub_add_cancel _ _
  have h : (fun q => ⟪f q - f p,v⟫_ℝ) =O[𝓝[K] p] fun q => f q - f p - D (q-p) := by
    refine IsBigO.of_bound ‖v‖ (Eventually.of_forall fun q => ?_)
    have : ⟪f q - f p,v⟫_ℝ = ⟪f q - f p - D (q-p),v⟫_ℝ := by
      rw [inner_sub_left _ (D (q-p)),hv,sub_zero]
    rw [this,mul_comm]
    exact norm_inner_le_norm _ _
  exact (h.trans_isLittleO small).trans_isBigO big


end Parametrized

/-- Two unit normals at a point where the surface is an embedded piece with injective
derivative of a plane domain are equal up to sign. -/
theorem unit_normals_eq_or_neg {D : ℝ × ℝ →L[ℝ] ExteriorAmbient} (inj : Function.Injective D)
    {v w : ExteriorAmbient} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h1 : ∀ z, ⟪D z,v⟫_ℝ = 0)
    (h2 : ∀ z, ⟪D z,w⟫_ℝ = 0) : v = w ∨ v = -w := by
  let S := LinearMap.range D.toLinearMap
  have hS : Module.finrank ℝ S = 2 := by
    rw [LinearMap.finrank_range_of_inj inj]
    simp
  have hO : Module.finrank ℝ Sᗮ = 1 := by
    have := S.finrank_add_finrank_orthogonal
    rw [hS,finrank_euclideanSpace_fin] at this
    omega
  have mem {u : ExteriorAmbient} (h : ∀ z, ⟪D z,u⟫_ℝ = 0) : u ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨z,rfl⟩
    exact h z
  have hw0 : (⟨w,mem h2⟩ : Sᗮ) ≠ 0 := by
    intro h
    have : w = 0 := congrArg Subtype.val h
    rw [this,norm_zero] at hw
    exact zero_ne_one hw
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hw0).mp hO ⟨v,mem h1⟩
  have hc' : c • w = v := congrArg Subtype.val hc
  have : |c| = 1 := by
    rw [← hc',norm_smul,hw,mul_one] at hv
    exact hv
  rcases (abs_eq zero_le_one).mp this with rfl|rfl
  · exact Or.inl (by rw [← hc',one_smul])
  · exact Or.inr (by rw [← hc',neg_smul,one_smul])

end SteklovLean.Realization.Finite.BridgeScale

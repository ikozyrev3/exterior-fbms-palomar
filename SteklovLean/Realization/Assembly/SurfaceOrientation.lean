module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.IntrinsicOrientationTransfer
public import SteklovLean.Realization.Finite.IntrinsicOrientedNormal

@[expose] public section

/-! # The orientation given by a continuous unit normal

An immersed surface in the space with a continuous unit normal has a smooth orientation of its tangent bundle: a basis is positive if
it forms, together with the normal, a positive basis of the space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter Metric Function Manifold Bundle
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric

local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The volume form of the space. -/
def spaceVolume : E3 [⋀^Fin 3]→ₗ[ℝ] ℝ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det

theorem spaceVolume_ne_zero {v : Fin 3 → E3} (h : LinearIndependent ℝ v) : spaceVolume v ≠ 0 := by
  have e : ⇑(basisOfLinearIndependentOfCardEqFinrank h (by simp)) = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det (basisOfLinearIndependentOfCardEqFinrank h (by simp))
  rw [e] at this
  exact this.ne_zero

theorem spaceVolume_continuous : Continuous (spaceVolume : (Fin 3 → E3) → ℝ) := by
  have e : (spaceVolume : (Fin 3 → E3) → ℝ) = fun v => Matrix.det (Matrix.of fun i j => v j i) := by
    funext v
    rw [spaceVolume,Module.Basis.det_apply]
    congr 1
  rw [e]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_apply j)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The area form of an immersed surface with the normal `N`. -/
def normalArea (F : C2Immersion 3 (M := M) (𝓡∂ 2)) (N : M → E3) (p : M) : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (spaceVolume.curryLeft (N p)).compLinearMap (ambientDifferential F p).toLinearMap

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem normalArea_apply (F : C2Immersion 3 (M := M) (𝓡∂ 2)) (N : M → E3) (p : M) (v : Fin 2 → E2) :
    normalArea F N p v = spaceVolume (Matrix.vecCons (N p) fun i => ambientDifferential F p (v i)) := rfl

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem normalArea_ne_zero (F : C2Immersion 3 (M := M) (𝓡∂ 2)) {N : M → E3} {p : M} (n₁ : ‖N p‖ = 1)
    (n₂ : ∀ v : E2, ⟪N p,ambientDifferential F p v⟫ = 0) (inj : Injective (ambientDifferential F p)) (b : Module.Basis (Fin 2) ℝ E2) :
    normalArea F N p b ≠ 0 := by
  rw [normalArea_apply]
  refine spaceVolume_ne_zero ?_
  refine linearIndependent_finCons.mpr ⟨b.linearIndependent.map' (ambientDifferential F p).toLinearMap (LinearMap.ker_eq_bot.mpr inj),?_⟩
  intro m
  have : N p ∈ (ℝ ∙ N p)ᗮ := by
    refine (Submodule.span_le.mpr ?_) m
    rintro _ ⟨i,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (n₂ _)
  have z := Submodule.mem_orthogonal_singleton_iff_inner_right.mp this
  rw [real_inner_self_eq_norm_sq,n₁] at z
  norm_num at z

/-- **The orientation of a surface with a continuous unit normal.** -/
theorem exists_tangentOrientation (F : C2Immersion 3 (M := M) (𝓡∂ 2)) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ,E3) ∞ F.toFun) {N : M → E3}
    (cN : Continuous N) (n₁ : ∀ p, ‖N p‖ = 1) (n₂ : ∀ p, ∀ v : E2, ⟪N p,ambientDifferential F p v⟫ = 0)
    (inj : ∀ p, Injective (ambientDifferential F p)) : Nonempty (SmoothTangentOrientation M) := by
  classical
  let B : Module.Basis (Fin 2) ℝ E2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let o : M → Orientation ℝ E2 (Fin 2) := fun p => if 0 < normalArea F N p B then B.orientation else -B.orientation
  have key (p : M) (b : Module.Basis (Fin 2) ℝ E2) : b.orientation = o p ↔ 0 < normalArea F N p b := by
    have e : normalArea F N p b = normalArea F N p B*B.det b := by
      have := congrArg (fun f : E2 [⋀^Fin 2]→ₗ[ℝ] ℝ => f b) ((normalArea F N p).eq_smul_basis_det B)
      simpa using this
    have nB := normalArea_ne_zero F (n₁ p) (n₂ p) (inj p) B
    have nb := normalArea_ne_zero F (n₁ p) (n₂ p) (inj p) b
    have dn : B.det b ≠ 0 := by intro h; rw [h,mul_zero] at e; exact nb e
    have or₁ : B.orientation = b.orientation ↔ 0 < B.det b := B.orientation_eq_iff_det_pos b
    have ne : B.orientation ≠ -B.orientation := Module.Ray.ne_neg_self _
    rw [e]
    by_cases h : 0 < normalArea F N p B
    · simp only [o,ite_eq_left h]
      rw [eq_comm,or₁,mul_pos_iff_of_pos_left h]
    · have h' : normalArea F N p B < 0 := lt_of_le_of_ne (not_lt.mp h) nB
      simp only [o,ite_eq_right h]
      constructor
      · intro k
        have : ¬ 0 < B.det b := fun q => ne ((or₁.mpr q).trans k)
        exact mul_pos_of_neg_of_neg h' (lt_of_le_of_ne (not_lt.mp this) dn)
      · intro k
        have q : B.det b < 0 := by
          by_contra q
          exact absurd k (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h'.le (not_lt.mp q)))
        exact ((B.orientation_eq_or_eq_neg b.orientation).resolve_left fun k => absurd (or₁.mp k.symm) (not_lt.mpr q.le))
  refine ⟨⟨o,fun p => ?_⟩⟩
  let t := trivializationAt E2 (TangentSpace (𝓡∂ 2)) p
  have pt : p ∈ t.baseSet := mem_baseSet_trivializationAt _ _ _
  obtain ⟨b,h₁,h₂⟩ := IntrinsicOrientationTransfer.exists_source_frame p
    (Orientation.map (Fin 2) (t.continuousLinearEquivAt ℝ p pt).toLinearEquiv (o p))
  have bp : (b p).orientation = o p :=
    (Orientation.map (Fin 2) (t.continuousLinearEquivAt ℝ p pt).toLinearEquiv).injective (h₁ p pt)
  have pos : 0 < normalArea F N p (b p) := (key p (b p)).mp bp
  have cont : ContinuousOn (fun q => normalArea F N q (b q)) t.baseSet := by
    have c (k : Fin 2) : ContinuousOn (fun q => ambientDifferential F q (b q k)) t.baseSet :=
      (article_pushforward_contMDiffOn F hF (fun q => b q k) t.baseSet (h₂ k)).continuousOn
    have v : ContinuousOn (fun q => (Matrix.vecCons (N q) fun i => ambientDifferential F q (b q i) : Fin 3 → E3)) t.baseSet := by
      refine continuousOn_pi.mpr fun i => ?_
      refine Fin.cases ?_ (fun k => ?_) i
      · exact cN.continuousOn
      · exact c k
    exact spaceVolume_continuous.comp_continuousOn v
  have ev : ∀ᶠ q in 𝓝 p, q ∈ t.baseSet ∧ 0 < normalArea F N q (b q) :=
    Eventually.and (t.open_baseSet.mem_nhds pt)
      ((cont.continuousAt (t.open_baseSet.mem_nhds pt)).eventually (lt_mem_nhds pos))
  obtain ⟨U,hU,oU,pU⟩ := _root_.eventually_nhds_iff.mp ev
  exact ⟨U,oU,pU,b,fun q hq => (key q (b q)).mpr (hU q hq).2,(h₂ 0).mono fun q hq => (hU q hq).1,(h₂ 1).mono fun q hq => (hU q hq).1⟩


end SteklovLean.Realization.Assembly

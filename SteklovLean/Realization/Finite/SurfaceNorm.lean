module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ExteriorTarget

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale

@[expose] public section

/-!
# The scaled Hölder norm of a source on a surface

The patch of size `r` of `M` at `X` is the connected component of `X` in the part of `M` at distance at
most `r` from `X`. Two sheets which are close to each other in space are therefore in different patches.
A function has norm at most `B` at the scale `R` if on every patch of size `κ R` it is bounded by `B` and
is Hölder with constant `B/R^α`. `patch_bound` reduces this to an estimate in one chart per point.
-/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale
set_option autoImplicit false
local notation "Plane" => ℝ × ℝ

/-- The patch of size `r` of the surface `M` at `X`. -/
def surfacePatch (M : Set ExteriorAmbient) (X : ExteriorAmbient) (r : ℝ) : Set ExteriorAmbient :=
  connectedComponentIn (M ∩ closedBall X r) X

/-- The scaled `C^{0,α}` bound of `q` at the point `X` of `M`, on the patch of size `κ R`. -/
def sourceBoundAt (M : Set ExteriorAmbient) (R α κ B : ℝ) (q : ExteriorAmbient → ℝ)
    (X : ExteriorAmbient) : Prop :=
  |q X| ≤ B ∧ ∀ Y ∈ surfacePatch M X (κ*R), |q X-q Y| ≤ B*(‖X-Y‖/R)^α

theorem sourceBoundAt.mono {M : Set ExteriorAmbient} {R α κ κ' B B' : ℝ} {q : ExteriorAmbient → ℝ}
    {X : ExteriorAmbient} (h : sourceBoundAt M R α κ B q X) (hR : 0 < R) (hκ : κ' ≤ κ) (hB : B ≤ B') :
    sourceBoundAt M R α κ' B' q X := by
  refine ⟨h.1.trans hB,fun Y hY => (h.2 Y ?_).trans
    (mul_le_mul_of_nonneg_right hB (by positivity))⟩
  exact connectedComponentIn_mono X (inter_subset_inter_right M
    (closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hκ hR.le))) hY

/-- A small patch lies in the image of a chart. -/
theorem surfacePatch_subset {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {D : Set Plane}
    {x : Plane} {r m s : ℝ} (hD : IsClosed D) (hx : x ∈ D) (hr : 0 < r) (hm : 0 < m) (hs : s < m*r)
    (hc : ContinuousOn Φ (D ∩ closedBall x r))
    (low : ∀ y ∈ D ∩ closedBall x r, m*dist x y ≤ ‖Φ x-Φ y‖)
    (nh : ∀ y ∈ D ∩ ball x r, 𝓝[M] (Φ y) ≤ map Φ (𝓝[D] y)) :
    surfacePatch M (Φ x) s ⊆ Φ '' {y | y ∈ D ∧ dist x y ≤ r ∧ m*dist x y ≤ s} := by
  let K := Φ '' (D ∩ closedBall x r)
  let C := surfacePatch M (Φ x) s
  have hK : IsClosed K := (((isCompact_closedBall x r).inter_left hD).image_of_continuousOn hc).isClosed
  have sub : C ⊆ M ∩ closedBall (Φ x) s := connectedComponentIn_subset _ _
  have small {y : Plane} (hy : y ∈ D ∩ closedBall x r) (h : Φ y ∈ C) : m*dist x y ≤ s := by
    have h₁ := mem_closedBall'.mp (sub h).2
    rw [dist_eq_norm] at h₁
    exact (low y hy).trans h₁
  have loc : ∀ p ∈ C ∩ K, ∃ O : Set ExteriorAmbient, IsOpen O ∧ p ∈ O ∧ O ∩ M ⊆ K := by
    rintro _ ⟨hp,y,hy,rfl⟩
    have hb : y ∈ ball x r := by
      rw [mem_ball']
      exact lt_of_mul_lt_mul_left ((small hy hp).trans_lt hs) hm.le
    have h : K ∈ 𝓝[M] (Φ y) := by
      apply nh y ⟨hy.1,hb⟩
      rw [mem_map]
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hb)]
        with z h₁ h₂
      exact mem_image_of_mem Φ ⟨h₁,ball_subset_closedBall h₂⟩
    obtain ⟨O,h₁,h₂,h₃⟩ := mem_nhdsWithin.mp h
    exact ⟨O,h₁,h₂,h₃⟩
  let O := ⋃₀ {O : Set ExteriorAmbient | IsOpen O ∧ O ∩ M ⊆ K}
  have hO : IsOpen O := isOpen_sUnion fun _ h => h.1
  have OK : O ∩ M ⊆ K := by
    rintro p ⟨⟨V,hV,hp⟩,hM⟩
    exact hV.2 ⟨hp,hM⟩
  have CK : C ⊆ K := by
    by_contra h
    obtain ⟨p,hp,hpK⟩ := not_subset.mp h
    have hC : IsPreconnected C := isPreconnected_connectedComponentIn
    have h0 : Φ x ∈ C := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨p,hp⟩)
    obtain ⟨V,h₁,h₂,h₃⟩ := loc (Φ x) ⟨h0,mem_image_of_mem Φ ⟨hx,mem_closedBall_self hr.le⟩⟩
    obtain ⟨z,hz,hzO,hzK⟩ := hC O Kᶜ hO hK.isOpen_compl (fun z hz => by
      by_cases k : z ∈ K
      · obtain ⟨V,h₁,h₂,h₃⟩ := loc z ⟨hz,k⟩
        exact .inl ⟨V,⟨h₁,h₃⟩,h₂⟩
      · exact .inr k) ⟨Φ x,h0,V,⟨h₁,h₃⟩,h₂⟩ ⟨p,hp,hpK⟩
    exact hzK (OK ⟨hzO,(sub hz).1⟩)
  intro p hp
  obtain ⟨y,hy,rfl⟩ := CK hp
  exact ⟨y,⟨hy.1,mem_closedBall'.mp hy.2,small hy hp⟩,rfl⟩

/-- **From charts to the surface.** Let `Φ` be a chart of `M` on `D ∩ B(x,r)` with
`m |y-z| ≤ |Φ y-Φ z|`, `R ≤ L m r`. If `q ∘ Φ` is bounded by `B` and Hölder with constant `B/r^α`, then `q`
has norm at most `L B` at `Φ x`, at the scale `R`. -/
theorem patch_bound {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {D : Set Plane}
    {x : Plane} {r m R L α κ B : ℝ} {q : ExteriorAmbient → ℝ} (hD : IsClosed D) (hx : x ∈ D)
    (hr : 0 < r) (hm : 0 < m) (hR : 0 < R) (hL : 1 ≤ L) (hRL : R ≤ L*(m*r)) (hκ : κ*L < 1) (hκ0 : 0 ≤ κ)
    (ha : 0 < α) (ha1 : α < 1) (hB : 0 ≤ B)
    (hc : ContinuousOn Φ (D ∩ closedBall x r))
    (low : ∀ y ∈ D ∩ closedBall x r, m*dist x y ≤ ‖Φ x-Φ y‖)
    (nh : ∀ y ∈ D ∩ ball x r, 𝓝[M] (Φ y) ≤ map Φ (𝓝[D] y))
    (h₀ : |q (Φ x)| ≤ B)
    (h₁ : ∀ y ∈ D ∩ closedBall x r, |q (Φ x)-q (Φ y)| ≤ B*(dist x y/r)^α) :
    sourceBoundAt M R α κ (L*B) q (Φ x) := by
  have mr : 0 < m*r := by positivity
  refine ⟨h₀.trans (le_mul_of_one_le_left hB hL),fun Y hY => ?_⟩
  have hs : κ*R < m*r := by
    calc κ*R ≤ κ*(L*(m*r)) := mul_le_mul_of_nonneg_left hRL hκ0
      _ = (κ*L)*(m*r) := by ring
      _ < 1*(m*r) := mul_lt_mul_of_pos_right hκ mr
      _ = _ := one_mul _
  obtain ⟨y,⟨hy,hyr,_⟩,rfl⟩ := surfacePatch_subset hD hx hr hm hs hc low nh hY
  have hy' : y ∈ D ∩ closedBall x r := ⟨hy,mem_closedBall'.mpr hyr⟩
  refine (h₁ y hy').trans ?_
  have h₂ : dist x y/r ≤ L*(‖Φ x-Φ y‖/R) := by
    rw [div_le_iff₀ hr,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hR]
    calc dist x y*R ≤ dist x y*(L*(m*r)) := mul_le_mul_of_nonneg_left hRL dist_nonneg
      _ = L*(m*dist x y)*r := by ring
      _ ≤ L*‖Φ x-Φ y‖*r := by gcongr; exact low y hy'
  have h₃ : (dist x y/r)^α ≤ L*(‖Φ x-Φ y‖/R)^α := by
    have t : 0 ≤ ‖Φ x-Φ y‖/R := by positivity
    calc (dist x y/r)^α ≤ (L*(‖Φ x-Φ y‖/R))^α := Real.rpow_le_rpow (by positivity) h₂ ha.le
      _ = L^α*(‖Φ x-Φ y‖/R)^α := Real.mul_rpow (by linarith) t
      _ ≤ L*(‖Φ x-Φ y‖/R)^α := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc L^α ≤ L^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hL ha1.le
            _ = L := Real.rpow_one L
  calc B*(dist x y/r)^α ≤ B*(L*(‖Φ x-Φ y‖/R)^α) := mul_le_mul_of_nonneg_left h₃ hB
    _ = _ := by ring

end SteklovLean.Realization.Finite.InitialError

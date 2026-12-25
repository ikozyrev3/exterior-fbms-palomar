module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.Realization.Finite.ScaledHolderNorm

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

@[expose] public section

noncomputable section
open Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff Pointwise
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Translation is a true bijection between the original domain and its
literal preimage, retaining every original boundary point. -/
theorem translation_image_preimage (s : Set E) (p : E) :
    p +ᵥ ((fun x : E => p+x) ⁻¹' s) = s := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hz
    refine ⟨z-p,?_,?_⟩
    · change p+(z-p) ∈ s
      have he : p+(z-p)=z := by abel
      simpa only [he] using hz
    · change p+(z-p)=z
      abel

/-- ALL true within-domain jets commute EXACTLY with a translated chart.
This is derived, not supplied as derivative compatibility. -/
theorem iteratedFDerivWithin_translation (s : Set E) (u : E → F) (p : E) (j : ℕ) :
    iteratedFDerivWithin ℝ j (fun x => u (p+x)) ((fun x : E => p+x) ⁻¹' s) =
      fun x => iteratedFDerivWithin ℝ j u s (p+x) := by
  funext x
  have h := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := u)
    (s := (fun x : E => p+x) ⁻¹' s) j p x
  rw [translation_image_preimage] at h
  exact h

theorem eSupNormOn_translation (s : Set E) (u : E → F) (p : E) :
    eSupNormOn ((fun x : E => p+x) ⁻¹' s) (fun x => u (p+x)) = eSupNormOn s u := by
  have hinv (x : E) : p+(x-p)=x := by abel
  apply le_antisymm
  · apply iSup_le
    intro x
    exact le_iSup_of_le (⟨p+x,x.property⟩ : s) le_rfl
  · apply iSup_le
    intro y
    have hx : p+((y : E)-p) ∈ s := by rw [hinv]; exact y.property
    have h : ENNReal.ofReal ‖u (p+((y : E)-p))‖ ≤
        eSupNormOn ((fun x : E => p+x) ⁻¹' s) (fun x => u (p+x)) :=
      le_iSup_of_le (⟨(y : E)-p,hx⟩ : (fun x : E => p+x) ⁻¹' s) le_rfl
    simpa only [hinv] using h

/-- Every original pair, including boundary and coincident pairs, keeps
its EXACT Holder quotient under translation. -/
theorem holderQuotient_translation (u : E → F) (p : E) (a : ℝ) (x y : E) :
    ‖u (p+x)-u (p+y)‖/dist x y^a = ‖u (p+x)-u (p+y)‖/dist (p+x) (p+y)^a := by
  have hd : dist (p+x) (p+y) = dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    abel
  rw [hd]

theorem eHolderSeminormOn_translation (s : Set E) (u : E → F) (p : E) (a : ℝ) :
    eHolderSeminormOn ((fun x : E => p+x) ⁻¹' s) a (fun x => u (p+x)) = eHolderSeminormOn s a u := by
  have hinv (x : E) : p+(x-p)=x := by abel
  apply le_antisymm
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    rw [holderQuotient_translation]
    exact le_iSup_of_le (⟨p+x,x.property⟩ : s) (le_iSup_of_le (⟨p+y,y.property⟩ : s) le_rfl)
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    have hx : p+((x : E)-p) ∈ s := by rw [hinv]; exact x.property
    have hy : p+((y : E)-p) ∈ s := by rw [hinv]; exact y.property
    have h : ENNReal.ofReal (‖u (p+((x : E)-p))-u (p+((y : E)-p))‖ /
        dist ((x : E)-p) ((y : E)-p)^a) ≤
        eHolderSeminormOn ((fun x : E => p+x) ⁻¹' s) a (fun x => u (p+x)) :=
      le_iSup_of_le (⟨(x : E)-p,hx⟩ : (fun x : E => p+x) ⁻¹' s)
        (le_iSup_of_le (⟨(y : E)-p,hy⟩ : (fun x : E => p+x) ⁻¹' s) le_rfl)
    rw [holderQuotient_translation,hinv,hinv] at h
    exact h

/-- The COMPLETE original source norm is exactly translation invariant,
for EVERY order/radius/exponent, with the original source carrier explicit. -/
theorem eScaledHolderNorm_translation (s : Set E) (u : E → F) (p : E) (k : ℕ) (a r : ℝ) :
    eScaledHolderNorm ((fun x : E => p+x) ⁻¹' s) k a r (fun x => u (p+x)) =
      eScaledHolderNorm s k a r u := by
  simp only [eScaledHolderNorm,iteratedFDerivWithin_translation,eSupNormOn_translation,
    eHolderSeminormOn_translation]

/-- Actual regularity in translated coordinates is equivalent in BOTH
directions, proved by the true forward/inverse smooth translations. -/
theorem contDiffOn_translation_iff (s : Set E) (u : E → F) (p : E) (k : ℕ) :
    ContDiffOn ℝ k (fun x => u (p+x)) ((fun x : E => p+x) ⁻¹' s) ↔ ContDiffOn ℝ k u s := by
  have hinv (x : E) : p+(x-p)=x := by abel
  constructor
  · intro hu
    have hmap : MapsTo (fun x : E => x-p) s ((fun x : E => p+x) ⁻¹' s) := by
      intro x hx
      change p+(x-p) ∈ s
      rw [hinv]
      exact hx
    have h := hu.comp (contDiff_id.sub contDiff_const).contDiffOn hmap
    simpa only [Function.comp_def,hinv,id_eq] using h
  · intro hu
    exact hu.comp (contDiff_const.add contDiff_id).contDiffOn (mapsTo_preimage (fun x : E => p+x) s)

/-- The genuine finite Holder class is transported in BOTH directions,
without extensions or any given boundary/derivative compatibility. -/
theorem memScaledHolder_translation_iff (s : Set E) (u : E → F) (p : E) (k : ℕ) (a r : ℝ) :
    MemScaledHolder ((fun x : E => p+x) ⁻¹' s) k a r (fun x => u (p+x)) ↔
      MemScaledHolder s k a r u := by
  simp only [MemScaledHolder,contDiffOn_translation_iff,eScaledHolderNorm_translation]

theorem scaledHolderNorm_translation (s : Set E) (u : E → F) (p : E) (k : ℕ) (a r : ℝ)
    (_hu : MemScaledHolder s k a r u) :
    scaledHolderNorm ((fun x : E => p+x) ⁻¹' s) k a r (fun x => u (p+x)) =
      scaledHolderNorm s k a r u := by
  unfold scaledHolderNorm
  rw [eScaledHolderNorm_translation]

/-- Unique differentiability of the ACTUAL original carrier is equivalent
in translated coordinates; both directions use real derivative/image geometry. -/
theorem uniqueDiffOn_translation_iff (s : Set E) (p : E) :
    UniqueDiffOn ℝ ((fun x : E => p+x) ⁻¹' s) ↔ UniqueDiffOn ℝ s := by
  have hinv (x : E) : p+(x-p)=x := by abel
  constructor
  · intro hs
    have h := hs.image (f := fun x : E => p+x)
      (f' := fun _ => ContinuousLinearMap.id ℝ E)
      (fun x hx => ((hasFDerivAt_id x).const_add p).hasFDerivWithinAt) (fun _ _ => denseRange_id)
    change UniqueDiffOn ℝ (p +ᵥ ((fun x : E => p+x) ⁻¹' s)) at h
    rwa [translation_image_preimage] at h
  · intro hs
    have h := hs.image (f := fun x : E => x-p)
      (f' := fun _ => ContinuousLinearMap.id ℝ E)
      (fun x hx => ((hasFDerivAt_id x).sub_const p).hasFDerivWithinAt) (fun _ _ => denseRange_id)
    have he : (fun x : E => x-p) '' s = (fun x : E => p+x) ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change p+(y-p) ∈ s
        rw [hinv]
        exact hy
      · intro hx
        refine ⟨p+x,hx,?_⟩
        abel
    rwa [he] at h

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]


variable {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]


end SteklovLean.Realization.Finite.ScaledHolder



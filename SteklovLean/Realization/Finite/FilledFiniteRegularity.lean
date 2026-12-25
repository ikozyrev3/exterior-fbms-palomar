module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.FinitePunctureHalfSpaceCharts
public import SteklovLean.HigherCodimensionImmersionCoordinates

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open Metric Set Topology ChartedSpace IsManifold
open Manifold
open scoped Manifold

open scoped ContDiff

namespace SteklovLean.Realization.Finite.FilledFiniteRegularity

open FinitePunctureValueGluing FinitePunctureTopology
  FinitePunctureOpenCharts FinitePunctureChartedSpace
  FinitePunctureHalfSpaceCharts ComplexHalfSpaceInteriorChart

variable {n : WithTop ℕ∞}
variable {M J : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) n M]

theorem oldNew_source_data
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ∀ {x : EuclideanHalfSpace 2},
      x ∈ ((liftedOriginalChart p R hR htarget e).symm ≫ₕ
        halfSpaceFilledChart p R hR htarget hdisjoint l).source →
      x ∈ e.target ∧ e.symm x ∈ (p l).source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro x hx
  rw [OpenPartialHomeomorph.trans_source] at hx
  have hxTarget : x ∈ e.target := by
    simpa [liftedOriginalChart] using hx.1
  have hxNew : ofOriginal (e.symm x) ∈
      (halfSpaceFilledChart p R hR htarget hdisjoint l).source := by
    simpa [liftedOriginalChart] using hx.2
  rw [halfSpaceFilledChart_source, filledChart_source,
    range_filledDiskMap_eq p R hR htarget l] at hxNew
  rcases hxNew with hxPuncture | ⟨q, hq, hqeq⟩
  · simp [puncture, ofOriginal] at hxPuncture
  · have : e.symm x = q := Sum.inl.inj hqeq.symm
    exact ⟨hxTarget, this ▸ hq⟩

theorem oldNew_apply
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ∀ {x : EuclideanHalfSpace 2},
      x ∈ ((liftedOriginalChart p R hR htarget e).symm ≫ₕ
        halfSpaceFilledChart p R hR htarget hdisjoint l).source →
      ((liftedOriginalChart p R hR htarget e).symm ≫ₕ
        halfSpaceFilledChart p R hR htarget hdisjoint l) x =
        complexToHalfSpace (p l (e.symm x)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro x hx
  have hdata := oldNew_source_data p R hR htarget hdisjoint e l hx
  rw [OpenPartialHomeomorph.trans_apply]
  change halfSpaceFilledChart p R hR htarget hdisjoint l
    (ofOriginal (e.symm x)) = _
  rw [halfSpaceFilledChart, modeledFilledChart,
    OpenPartialHomeomorph.trans_apply,
    filledChart_ofOriginal p R hR htarget hdisjoint l hdata.2]
  rfl

/-- Smoothness of every old/new transition follows from smoothness of the
original conformal puncture coordinate. -/
theorem contMDiffOn_oldNewTransition
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) n
      (p l) (p l).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    let t := (liftedOriginalChart p R hR htarget e).symm ≫ₕ
      halfSpaceFilledChart p R hR htarget hdisjoint l
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) n t t.source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let t := (liftedOriginalChart p R hR htarget e).symm ≫ₕ
    halfSpaceFilledChart p R hR htarget hdisjoint l
  have heMax : e ∈ maximalAtlas (𝓡∂ 2) n M :=
    StructureGroupoid.subset_maximalAtlas _ he
  have heInv : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) n e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas heMax
  have hpe : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) n
      (p l ∘ e.symm) t.source :=
    (hp l).comp (heInv.mono (fun x hx ↦
      (oldNew_source_data p R hR htarget hdisjoint e l hx).1))
      (fun x hx ↦ (oldNew_source_data p R hR htarget hdisjoint e l hx).2)
  have hcomp : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) n
      (complexToHalfSpace ∘ p l ∘ e.symm) t.source :=
    (contMDiff_complexToHalfSpace.of_le le_top).comp_contMDiffOn hpe
  apply hcomp.congr
  intro x hx
  simpa only [Function.comp_apply] using
    oldNew_apply p R hR htarget hdisjoint e l hx

theorem newOld_source_data
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ∀ {y : EuclideanHalfSpace 2},
      y ∈ ((halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
        liftedOriginalChart p R hR htarget e).source →
      y ∈ complexInteriorChart.target ∧
        complexInteriorChart.symm y ∈ (p l).target ∧
          (p l).symm (complexInteriorChart.symm y) ∈ e.source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  have hyNewTarget : y ∈
      (halfSpaceFilledChart p R hR htarget hdisjoint l).target := hy.1
  have hyModel : y ∈ complexInteriorChart.target := by
    rw [complexInteriorChart_target]
    exact halfSpaceFilledChart_target_subset_modelInterior
      p R hR htarget hdisjoint l hyNewTarget
  have hzBall : complexInteriorChart.symm y ∈ ball (0 : ℂ) (R l) := by
    rw [halfSpaceFilledChart, modeledFilledChart,
      OpenPartialHomeomorph.trans_target] at hyNewTarget
    rw [filledChart_target] at hyNewTarget
    exact hyNewTarget.2
  have hOld :
      (halfSpaceFilledChart p R hR htarget hdisjoint l).symm y ∈
        ofOriginal '' e.source := by
    simpa [liftedOriginalChart] using hy.2
  have hFilledOld :
      (filledChart p R hR htarget hdisjoint l).symm
          (complexInteriorChart.symm y) ∈ ofOriginal '' e.source := by
    simpa [halfSpaceFilledChart, modeledFilledChart,
      OpenPartialHomeomorph.coe_trans_symm] using hOld
  have hz0 : complexInteriorChart.symm y ≠ 0 := by
    intro hz0
    rw [hz0, filledChart_symm_zero] at hFilledOld
    rcases hFilledOld with ⟨q, _hq, hq⟩
    simp [puncture, ofOriginal] at hq
  have hzTarget : complexInteriorChart.symm y ∈ (p l).target := by
    rw [htarget l]
    exact ⟨hzBall, hz0⟩
  rw [filledChart_symm_ne_zero p R hR htarget hdisjoint l hzBall hz0]
    at hFilledOld
  rcases hFilledOld with ⟨q, hq, hqeq⟩
  have hpEq : (p l).symm (complexInteriorChart.symm y) = q :=
    Sum.inl.inj hqeq.symm
  exact ⟨hyModel, hzTarget, hpEq ▸ hq⟩

theorem newOld_apply
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    ∀ {y : EuclideanHalfSpace 2},
      y ∈ ((halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
        liftedOriginalChart p R hR htarget e).source →
      ((halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
        liftedOriginalChart p R hR htarget e) y =
        e ((p l).symm (complexInteriorChart.symm y)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  intro y hy
  have hdata := newOld_source_data p R hR htarget hdisjoint e l hy
  rw [OpenPartialHomeomorph.trans_apply]
  have hzBall : complexInteriorChart.symm y ∈ ball (0 : ℂ) (R l) := by
    rw [htarget l] at hdata
    exact hdata.2.1.1
  have hz0 : complexInteriorChart.symm y ≠ 0 := by
    rw [htarget l] at hdata
    exact hdata.2.1.2
  simp only [halfSpaceFilledChart, modeledFilledChart,
    OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply]
  rw [filledChart_symm_ne_zero p R hR htarget hdisjoint l hzBall hz0]
  exact OpenPartialHomeomorph.lift_openEmbedding_apply _ _

/-- Smoothness of every new/old transition follows from smoothness of the
inverse original conformal puncture coordinate. -/
theorem contMDiffOn_newOldTransition
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hpInv : ∀ l, ContMDiffOn (modelWithCornersSelf ℝ ℂ) (𝓡∂ 2) n
      (p l).symm (p l).target)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 2))
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    let t := (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
      liftedOriginalChart p R hR htarget e
    ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) n t t.source := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  let t := (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
    liftedOriginalChart p R hR htarget e
  have heMax : e ∈ maximalAtlas (𝓡∂ 2) n M :=
    StructureGroupoid.subset_maximalAtlas _ he
  have heFwd : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) n e e.source :=
    contMDiffOn_of_mem_maximalAtlas heMax
  have hmodel : ContMDiffOn (𝓡∂ 2) (modelWithCornersSelf ℝ ℂ) n
      complexInteriorChart.symm t.source :=
    (contMDiffOn_complexInteriorChart_symm.of_le le_top).mono (fun y hy ↦
      (newOld_source_data p R hR htarget hdisjoint e l hy).1)
  have hpModel : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) n
      ((p l).symm ∘ complexInteriorChart.symm) t.source :=
    (hpInv l).comp hmodel (fun y hy ↦
      (newOld_source_data p R hR htarget hdisjoint e l hy).2.1)
  have hcomp : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) n
      (e ∘ (p l).symm ∘ complexInteriorChart.symm) t.source :=
    heFwd.comp hpModel (fun y hy ↦
      (newOld_source_data p R hR htarget hdisjoint e l hy).2.2)
  apply hcomp.congr
  intro y hy
  simpa only [Function.comp_apply] using
    newOld_apply p R hR htarget hdisjoint e l hy


/-- Assemble the actual filled atlas at the stated regularity. Every
old/new and new/old transition is proved from the two original chart maps. -/
theorem filling_isManifold (hn : n ≤ ∞)
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) n (p l) (p l).source)
    (hpi : ∀ l, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) n (p l).symm (p l).target) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    IsManifold (𝓡∂ 2) n (Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  have hOldNew : ∀ e ∈ atlas (EuclideanHalfSpace 2) M, ∀ l,
      (liftedOriginalChart p R hR htarget e).symm ≫ₕ
        halfSpaceFilledChart p R hR htarget hdisjoint l ∈ contDiffGroupoid n (𝓡∂ 2) := by
    intro e he l
    apply mem_contDiffGroupoid_of_contMDiffOn
    · exact contMDiffOn_oldNewTransition p R hR htarget hdisjoint hp e he l
    · change ContMDiffOn _ _ n
        ((halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
          liftedOriginalChart p R hR htarget e) _
      exact contMDiffOn_newOldTransition p R hR htarget hdisjoint hpi e he l
  have hNewOld : ∀ l, ∀ e ∈ atlas (EuclideanHalfSpace 2) M,
      (halfSpaceFilledChart p R hR htarget hdisjoint l).symm ≫ₕ
        liftedOriginalChart p R hR htarget e ∈ contDiffGroupoid n (𝓡∂ 2) := by
    intro l e he
    simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using (contDiffGroupoid n (𝓡∂ 2)).symm (hOldNew e he l)
  letI : HasGroupoid (Filling (M := M) (J := J)) (contDiffGroupoid n (𝓡∂ 2)) :=
    fillingHasGroupoid (contDiffGroupoid n (𝓡∂ 2)) p R hR htarget
      (halfSpaceFilledChart p R hR htarget hdisjoint)
      (puncture_mem_halfSpaceFilledChart_source p R hR htarget hdisjoint)
      hOldNew hNewOld (fun l k ↦ contDiffGroupoid_le hn
        (halfSpaceFilledChart_newNew_mem_contDiffGroupoid p R hR htarget hdisjoint l k))
  exact IsManifold.mk' (𝓡∂ 2) n _


/-- Added punctures lie in the interior for the proved finite-regularity
atlas; this does not require an infinitely smooth source coordinate. -/
theorem filling_puncture_isInteriorPoint (hn : n ≤ ∞) (h1 : 1 ≤ n)
    (p : J → OpenPartialHomeomorph M ℂ) (R : J → ℝ)
    (hR : ∀ l, 0 < R l)
    (htarget : ∀ l, (p l).target = ball (0 : ℂ) (R l) \ {0})
    (hdisjoint : ∀ {l k : J}, l ≠ k → Disjoint (p l).source (p k).source)
    (hp : ∀ l, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) n (p l) (p l).source)
    (hpi : ∀ l, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) n (p l).symm (p l).target) (l : J) :
    letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
    letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
      halfSpaceFillingChartedSpace p R hR htarget hdisjoint
    (𝓡∂ 2).IsInteriorPoint (puncture l : Filling (M := M) (J := J)) := by
  letI : TopologicalSpace (Filling (M := M) (J := J)) := fillingTopology p R
  letI : ChartedSpace (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) :=
    halfSpaceFillingChartedSpace p R hR htarget hdisjoint
  letI : IsManifold (𝓡∂ 2) n (Filling (M := M) (J := J)) :=
    filling_isManifold hn p R hR htarget hdisjoint hp hpi
  let e := halfSpaceFilledChart p R hR htarget hdisjoint l
  have hs : (puncture l : Filling (M := M) (J := J)) ∈ e.source :=
    puncture_mem_halfSpaceFilledChart_source p R hR htarget hdisjoint l
  have ha : e ∈ atlas (EuclideanHalfSpace 2) (Filling (M := M) (J := J)) := by
    dsimp [e]
    rw [← halfSpaceFillingChartedSpace_chartAt_puncture p R hR htarget hdisjoint l]
    exact chart_mem_atlas _ _
  apply ((𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := n) (ne_of_gt (lt_of_lt_of_le zero_lt_one h1)) ha hs).2
  have ht := e.map_source hs
  exact e.mem_interior_extend_target ht
    (halfSpaceFilledChart_target_subset_modelInterior p R hR htarget hdisjoint l ht)

end SteklovLean.Realization.Finite.FilledFiniteRegularity

namespace SteklovLean.Realization.Finite
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureHalfSpaceCharts
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite



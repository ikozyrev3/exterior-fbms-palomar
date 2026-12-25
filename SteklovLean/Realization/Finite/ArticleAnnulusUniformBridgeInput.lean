module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ActualAnnulusGraphBoundary

@[expose] public section

/-! The actual annulus supplies both scaled graph control and the straight
Neumann edge condition in one and the same vertical graph chart. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The actual annulus has the source Neumann condition in any one of its
centered vertical graph charts, provided the graph is differentiable at the
nearby boundary image. -/
theorem articleActualAnnulusGraph_neumann_germ_of_chart {c θ : ℝ}
    (hc : 0 < c) (hc1 : c < 1)
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (hq : (Real.artanh c, θ) ∈ e.source)
    (_ht : (0 : ℝ × ℝ) ∈ e.target)
    (_hcenter : e.symm 0 = (Real.artanh c, θ))
    (hheight : ContDiffAt ℝ 1
      (fun y => (articleAnnulusVerticalParam c θ (e.symm y)).2) 0)
    (hgraph : ∀ y ∈ e.target,
      articleAnnulusVerticalParam c θ (e.symm y) =
        (y, (articleAnnulusVerticalParam c θ (e.symm y)).2)) :
    ∀ᶠ φ in 𝓝 θ,
      (articleAnnulusVerticalParam c θ (Real.artanh c, φ)).1.1 = 0 ∧
      HasDerivAt (fun x => (articleAnnulusVerticalParam c θ
        (e.symm (x,
          (articleAnnulusVerticalParam c θ (Real.artanh c, φ)).1.2))).2)
        0 0 := by
  let F := articleAnnulusVerticalParam c θ
  let Q := fun φ : ℝ => (Real.artanh c, φ)
  have hX0 : (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) θ) + sphereChartXAxis ≠ 0 := by
    rw [articleAnnulusHalfCenterFrame_symm_center hc hc1]
    intro h
    have hh := congrArg (fun X : ExteriorAmbient => X.ofLp 0) h
    norm_num [sphereChartXAxis] at hh
  have hcont : Continuous (fun φ => (articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (Real.artanh c) φ) + sphereChartXAxis) := by
    have hm : ContDiff ℝ ∞ (fun φ => annulusPosition c (Real.artanh c) φ) := by
      apply (contDiff_piLp 2).2
      intro i
      fin_cases i <;>
        simp [annulusPosition, annulusCoordinates, annulusRadius, annulusHeight] <;>
        fun_prop
    exact ((articleAnnulusHalfCenterFrame c θ 0).symm.continuous.comp hm.continuous).add
      continuous_const
  have hQ : Continuous Q := by
    dsimp [Q]
    fun_prop
  have hmem : ∀ᶠ φ in 𝓝 θ, Q φ ∈ e.source :=
    hQ.continuousAt (e.open_source.mem_nhds hq)
  have hD : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ),
      DifferentiableAt ℝ
        (fun y => (articleAnnulusVerticalParam c θ (e.symm y)).2) y := by
    filter_upwards [hheight.eventually (by norm_num)] with y hy
    exact hy.differentiableAt (by norm_num)
  have hFcont : ContinuousAt F (Q θ) :=
    (articleAnnulusVerticalParam_contDiffAt hc hc1 θ).continuousAt
  have himageD : ∀ᶠ φ in 𝓝 θ,
      DifferentiableAt ℝ
        (fun y => (F (e.symm y)).2) (F (Q φ)).1 := by
    have hzero : F (Q θ) = (0, 0) := by
      simp [F, Q, articleAnnulusVerticalParam,
        articleAnnulusVerticalCoordinates, articleActualAnnulusChart_center hc hc1]
    have hD' : ∀ᶠ y in 𝓝 (F (Q θ)).1,
        DifferentiableAt ℝ (fun y => (F (e.symm y)).2) y := by
      rw [hzero]
      exact hD
    exact (continuous_fst.continuousAt.comp (hFcont.comp hQ.continuousAt)).tendsto.eventually hD'
  filter_upwards [hmem, hcont.continuousAt.eventually_ne hX0, himageD]
      with φ hφ hne hd
  have haxis : (F (Q φ)).1.1 = 0 := by
    exact articleActualAnnulusChart_boundary_axis hc hc1 θ 0 φ
  refine ⟨haxis, ?_⟩
  simpa only [F, Q, haxis] using
    articleActualAnnulusGraph_neumann hc hc1 θ φ e hgraph hφ hd hne


end SteklovLean.Realization.Finite



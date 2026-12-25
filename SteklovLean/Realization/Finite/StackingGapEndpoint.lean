module

public import SteklovLean.Realization.Finite.StackingGapPotential
public import SteklovLean.Realization.Finite.StackingKernelEndpoint

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- At the left end of an actual gap, its unique endpoint pole diverges
and every other original kernel contribution has a finite genuine limit. -/
theorem stackingGapPotential_tendsto_atBot_left {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (j : I) (a : ℝ) (hj : v j = a)
    (hother : ∀ k, k ≠ j → a-v k ∈ Ioo 0 (2*Real.pi)) :
    Tendsto (stackingGapPotential v) (𝓝[>] a) atBot := by
  have hsub : Tendsto (fun t : ℝ => t-v j) (𝓝[>] a) (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => t-v j) := by fun_prop
      convert! (hc.tendsto a).mono_left nhdsWithin_le_nhds using 1 <;> simp [hj]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_ne_zero.mpr (by rw [hj]; exact ne_of_gt ht)
  have hsing := (boundaryArticleKernel_tendsto_atBot_pole
    (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1)).comp hsub
  have hrest : ContinuousAt (fun t : ℝ => ∑ k ∈ Finset.univ.erase j,
      boundaryArticleKernel (4/5) (t-v k)) a := by
    apply tendsto_finsetSum
    intro k hk
    have hc := (boundaryArticleKernel_contDiffAt
      (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1)
      (hother k (Finset.mem_erase.mp hk).1)).continuousAt
    have hs : ContinuousAt (fun t : ℝ => t-v k) a := by fun_prop
    exact hc.comp (f := fun t : ℝ => t-v k) hs
  have hh := (hrest.tendsto.mono_left nhdsWithin_le_nhds).add_atBot hsing
  convert! hh using 1
  funext t
  exact (Finset.sum_erase_add (s := Finset.univ)
    (f := fun k => boundaryArticleKernel (4/5) (t-v k)) (Finset.mem_univ j)).symm

/-- Right endpoint of the actual lifted gap; the endpoint pole difference
approaches 2pi, including the full-period gap for a single original centre. -/
theorem stackingGapPotential_tendsto_atBot_right {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (j : I) (b : ℝ) (hj : b-v j = 2*Real.pi)
    (hother : ∀ k, k ≠ j → b-v k ∈ Ioo 0 (2*Real.pi)) :
    Tendsto (stackingGapPotential v) (𝓝[<] b) atBot := by
  have hsub : Tendsto (fun t : ℝ => t-v j) (𝓝[<] b) (𝓝[<] (2*Real.pi)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun t : ℝ => t-v j) := by fun_prop
      convert! (hc.tendsto b).mono_left nhdsWithin_le_nhds using 1 <;> simp [hj]
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t-v j < 2*Real.pi
      have ht' : t < b := ht
      linarith
  have hsing := boundaryArticleKernel_four_fifths_tendsto_atBot_right_endpoint.comp hsub
  have hrest : ContinuousAt (fun t : ℝ => ∑ k ∈ Finset.univ.erase j,
      boundaryArticleKernel (4/5) (t-v k)) b := by
    apply tendsto_finsetSum
    intro k hk
    have hc := (boundaryArticleKernel_contDiffAt
      (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1)
      (hother k (Finset.mem_erase.mp hk).1)).continuousAt
    have hs : ContinuousAt (fun t : ℝ => t-v k) b := by fun_prop
    exact hc.comp (f := fun t : ℝ => t-v k) hs
  have hh := (hrest.tendsto.mono_left nhdsWithin_le_nhds).add_atBot hsing
  convert! hh using 1
  funext t
  exact (Finset.sum_erase_add (s := Finset.univ)
    (f := fun k => boundaryArticleKernel (4/5) (t-v k)) (Finset.mem_univ j)).symm

end SteklovLean.Realization.Finite



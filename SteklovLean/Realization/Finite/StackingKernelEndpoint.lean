module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import SteklovLean.Realization.Finite.BoundaryKernelDiagonalLimit
public import SteklovLean.Realization.Finite.BoundaryTraceSmoothness

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Original article kernel tends to minus infinity at its actual pole,
from BOTH sides, by the proved native logarithmic diagonal asymptotic. -/
theorem boundaryArticleKernel_tendsto_atBot_pole {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    Tendsto (boundaryArticleKernel c) (𝓝[≠] (0 : ℝ)) atBot := by
  have hr := (boundaryArticleRegularDiagonal_hasLimit hc hc1).add_const (c/(2*criticality c))
  have hl : Tendsto (fun t : ℝ => Real.log |t|) (𝓝[≠] (0 : ℝ)) atBot := by
    simpa only [Real.log_abs] using Real.tendsto_log_nhdsNE_zero
  have hh := hr.add_atBot hl
  convert hh using 1
  funext t
  ring

/-- Native angular periodicity transfers the endpoint blowdown to 2pi. -/
theorem boundaryArticleKernel_four_fifths_tendsto_atBot_right_endpoint :
    Tendsto (boundaryArticleKernel (4/5)) (𝓝[<] (2*Real.pi)) atBot := by
  have hsub : Tendsto (fun t : ℝ => t-2*Real.pi) (𝓝[<] (2*Real.pi)) (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h := ((continuous_id : Continuous (fun t : ℝ => t)).sub
        (continuous_const : Continuous (fun _ : ℝ => 2*Real.pi))).tendsto (2*Real.pi)
      convert! h.mono_left nhdsWithin_le_nhds using 1 <;> simp
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_ne_zero.mpr (ne_of_lt ht)
  have hh := (boundaryArticleKernel_tendsto_atBot_pole
    (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1)).comp hsub
  have he (t : ℝ) : boundaryArticleKernel (4/5) (t-2*Real.pi) = boundaryArticleKernel (4/5) t := by
    apply boundaryArticleKernel_eq_of_coe_eq
    simp only [Real.Angle.coe_sub,Real.Angle.coe_two_pi,sub_zero]
  simpa only [Function.comp_def,he] using hh

end SteklovLean.Realization.Finite



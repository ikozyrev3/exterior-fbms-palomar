module

public import SteklovLean.Realization.Finite.StackingGapEndpoint
public import SteklovLean.Realization.Finite.StackingGapUniqueness

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- A continuous potential with genuine blowdown at both endpoints attains
its maximum inside the original open interval. -/
theorem exists_isMaxOn_Ioo_of_endpoint_atBot {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : ContinuousOn f (Ioo a b))
    (ha : Tendsto f (𝓝[>] a) atBot) (hb : Tendsto f (𝓝[<] b) atBot) :
    ∃ z ∈ Ioo a b, IsMaxOn f (Ioo a b) z := by
  obtain ⟨x,hxa,hxb⟩ := exists_between hab
  have hl := ha.eventually_lt_atBot (f x)
  have hr := hb.eventually_lt_atBot (f x)
  obtain ⟨u,hu,huval⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  obtain ⟨v,hv,hvval⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hr
  have hau : a < u := hu
  have hvb : v < b := hv
  obtain ⟨l,hal,hlmin⟩ := exists_between (lt_min hau hxa)
  obtain ⟨r,hrmax,hrb⟩ := exists_between (max_lt hxb hvb)
  have hlx : l < x := hlmin.trans_le (min_le_right _ _)
  have hlu : l < u := hlmin.trans_le (min_le_left _ _)
  have hxr : x < r := (le_max_left _ _).trans_lt hrmax
  have hvr : v < r := (le_max_right _ _).trans_lt hrmax
  have hsub : Icc l r ⊆ Ioo a b := fun y hy =>
    ⟨hal.trans_le hy.1,hy.2.trans_lt hrb⟩
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc l r).Nonempty from ⟨x,hlx.le,hxr.le⟩) (hf.mono hsub)
  refine ⟨z,hsub hz,?_⟩
  have hfx : f x ≤ f z := hm ⟨hlx.le,hxr.le⟩
  intro y hy
  by_cases hyl : y < l
  · exact (huval ⟨hy.1,hyl.trans hlu⟩).le.trans hfx
  · by_cases hry : r < y
    · exact (hvval ⟨hvr.trans hry,hy.2⟩).le.trans hfx
    · exact hm ⟨le_of_not_gt hyl,le_of_not_gt hry⟩

/-- An actual original gap potential has a unique critical phase, which
is an interior maximum. All endpoint and lift hypotheses are geometric. -/
theorem stackingGapPotential_exists_unique_maximum {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (a b : ℝ) (hab : a < b) (jl jr : I)
    (hl : v jl = a) (hr : b-v jr = 2*Real.pi)
    (hlother : ∀ k, k ≠ jl → a-v k ∈ Ioo 0 (2*Real.pi))
    (hrother : ∀ k, k ≠ jr → b-v k ∈ Ioo 0 (2*Real.pi))
    (hgap : ∀ t ∈ Ioo a b, ∀ j, t-v j ∈ Ioo 0 (2*Real.pi)) :
    ∃ z ∈ Ioo a b, stackingGapForce v z = 0 ∧
      IsMaxOn (stackingGapPotential v) (Ioo a b) z ∧
      ∀ y ∈ Ioo a b, stackingGapForce v y = 0 → y = z := by
  letI : Nonempty I := ⟨jl⟩
  have hc : ContinuousOn (stackingGapPotential v) (Ioo a b) := fun t ht =>
    (stackingGapPotential_hasDerivAt v t (hgap t ht)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hm⟩ := exists_isMaxOn_Ioo_of_endpoint_atBot hab hc
    (stackingGapPotential_tendsto_atBot_left v jl a hl hlother)
    (stackingGapPotential_tendsto_atBot_right v jr b hr hrother)
  have hloc : IsLocalMax (stackingGapPotential v) z := hm.isLocalMax (isOpen_Ioo.mem_nhds hz)
  have hzero := hloc.hasDerivAt_eq_zero (stackingGapPotential_hasDerivAt v z (hgap z hz))
  refine ⟨z,hz,hzero,hm,?_⟩
  intro y hy hf
  exact (stackingGapForce_strictAntiOn v a b hgap).injOn hy hz (hf.trans hzero.symm)

end SteklovLean.Realization.Finite



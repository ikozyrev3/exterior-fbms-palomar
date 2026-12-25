module

public import SteklovLean.Realization.Finite.OpenIntervalMaximum

@[expose] public section

noncomputable section
open Set
namespace SteklovLean.Realization.Finite

/-- The wrap gap of original real phases needs no change of representatives.
Its endpoints may come from the SAME centre when the interface has one pole. -/
theorem stackingWrapGap_geometry {I : Type*} (v : I → ℝ) (m a : ℝ)
    (hv : ∀ j, m ≤ v j ∧ v j ≤ a) (hspan : a-m < 2*Real.pi)
    (hinj : Function.Injective v) (jl jr : I) (hl : v jl = a) (hr : v jr = m) :
    a < m+2*Real.pi ∧ v jl = a ∧ (m+2*Real.pi)-v jr = 2*Real.pi ∧
    (∀ k, k ≠ jl → a-v k ∈ Ioo 0 (2*Real.pi)) ∧
    (∀ k, k ≠ jr → (m+2*Real.pi)-v k ∈ Ioo 0 (2*Real.pi)) ∧
    (∀ t ∈ Ioo a (m+2*Real.pi), ∀ j, t-v j ∈ Ioo 0 (2*Real.pi)) := by
  refine ⟨by linarith,hl,by rw [hr]; ring,?_,?_,?_⟩
  · intro k hk
    have hh := hv k
    have hne : v k ≠ a := fun h => hk (hinj (h.trans hl.symm))
    have hlt : v k < a := lt_of_le_of_ne hh.2 hne
    constructor <;> linarith [hh.1]
  · intro k hk
    have hh := hv k
    have hne : m ≠ v k := fun h => hk (hinj (h.symm.trans hr.symm))
    have hlt : m < v k := lt_of_le_of_ne hh.1 hne
    constructor <;> linarith [hh.2]
  · intro t ht j
    have hh := hv j
    have ht0 : a < t := ht.1
    have ht1 : t < m+2*Real.pi := ht.2
    constructor <;> linarith [hh.1,hh.2]

/-- Actual wrap-gap maximum and unique zero force, constructed from original
minimum/maximum centres. In particular this covers the one-centre case. -/
theorem stackingWrapGap_exists_unique_maximum {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (m a : ℝ)
    (hv : ∀ j, m ≤ v j ∧ v j ≤ a) (hspan : a-m < 2*Real.pi)
    (hinj : Function.Injective v) (jl jr : I) (hl : v jl = a) (hr : v jr = m) :
    ∃ z ∈ Ioo a (m+2*Real.pi), stackingGapForce v z = 0 ∧
      IsMaxOn (stackingGapPotential v) (Ioo a (m+2*Real.pi)) z ∧
      ∀ y ∈ Ioo a (m+2*Real.pi), stackingGapForce v y = 0 → y = z := by
  obtain ⟨hab,hleft,hright,hlother,hrother,hgap⟩ :=
    stackingWrapGap_geometry v m a hv hspan hinj jl jr hl hr
  exact stackingGapPotential_exists_unique_maximum v a (m+2*Real.pi) hab jl jr
    hleft hright hlother hrother hgap

end SteklovLean.Realization.Finite



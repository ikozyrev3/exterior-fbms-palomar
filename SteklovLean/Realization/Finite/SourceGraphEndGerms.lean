module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import SteklovLean.Realization.Finite.SourceGraphTailComponents

@[expose] public section

/-! Genuine source-end matching by original far-tail germs. The condition
uses actual component neighborhoods, not an equality with a desired end
or any separation/parallelism conclusion. -/
noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
open CompactComplementEnds

variable {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}

/-- A chart represents the OUTER germ of e precisely when sufficiently
far ORIGINAL tails lie in each actual compact-complement neighborhood.
One neighborhood lying in the chart does not suffice. -/
def RegularGraphEndPresentation.RepresentsSourceEnd
    (G : RegularGraphEndPresentation X) (e : SourceEnd M) : Prop :=
  ∀ K : Compacta M, ∃ S : ℝ, G.radius ≤ S ∧ G.tail S ⊆ neighborhood e K

theorem RegularGraphEndPresentation.represents_canonical_sourceEnd
    (G : RegularGraphEndPresentation X) (hX : Continuous X) :
    G.RepresentsSourceEnd (G.sourceEnd hX) := by
  intro K
  exact ⟨G.compactTailRadius hX K, (G.compactTailRadius_spec hX K).1,
    G.tail_subset_sourceEnd_neighborhood hX K⟩

/-- Actual component neighborhoods that meet have equal labels. -/
theorem sourceEnd_component_eq_of_neighborhood_intersects
    (e f : SourceEnd M) (K : Compacta M)
    (hm : (neighborhood e K ∩ neighborhood f K).Nonempty) :
    e.component K = f.component K := by
  obtain ⟨p,⟨q,hq,hqp⟩,⟨r,hr,hrp⟩⟩ := hm
  have hqr : q = r := Subtype.ext (hqp.trans hrp.symm)
  subst r
  exact hq.symm.trans hr

/-- The genuine outer chart germ PROVES matching with the actual native
end. A common farther point identifies every compact-complement label. -/
theorem RegularGraphEndPresentation.sourceEnd_eq_of_represents
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (e : SourceEnd M)
    (he : G.RepresentsSourceEnd e) : G.sourceEnd hX = e := by
  apply SourceEnd.ext
  funext K
  obtain ⟨S,hS,hsub⟩ := he K
  let T := G.compactTailRadius hX K
  have ht := G.compactTailRadius_spec hX K
  have hR : G.radius ≤ max S T := hS.trans (le_max_left S T)
  have h1 : 1 ≤ max S T := ht.2.1.trans (le_max_right S T)
  obtain ⟨p,hp⟩ := (G.tail_connected hR h1).nonempty
  apply sourceEnd_component_eq_of_neighborhood_intersects
  exact ⟨p, G.tail_subset_sourceEnd_neighborhood hX K
    (G.tail_mono (le_max_right S T) hp), hsub (G.tail_mono (le_max_left S T) hp)⟩


end SteklovLean.Realization.Finite



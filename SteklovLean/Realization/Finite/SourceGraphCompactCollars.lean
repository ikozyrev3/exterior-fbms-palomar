module

public import SteklovLean.Realization.Finite.SourceGraphEndGerms
public import SteklovLean.SourceEndNeighborhoods

@[expose] public section

/-! Actual compact source collars derived from the original graph chart.
A single end neighborhood inside a STRICT far tail determines the outer
end. No bounded-gradient, properness or derivative estimate is required. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open CompactComplementEnds SourceEndNeighborhoods
variable {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}

/-- The ORIGINAL source image of a closed planar annulus in the chart. -/
def RegularGraphEndPresentation.closedCollar (G : RegularGraphEndPresentation X)
    (S T : ℝ) : Set M :=
  (fun z : {z : ℂ // G.radius < ‖z‖} ↦ (G.parameter z : M)) ''
    {z | S ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ T}

/-- Compactness comes from the actual continuous ORIGINAL chart on an
annulus strictly outside its removed disk, not from a curvature estimate. -/
theorem RegularGraphEndPresentation.closedCollar_isCompact
    (G : RegularGraphEndPresentation X) {S : ℝ} (hS : G.radius < S) (T : ℝ) :
    IsCompact (G.closedCollar S T) := by
  let A : Set ℂ := {z | S ≤ ‖z‖ ∧ ‖z‖ ≤ T}
  have hA : IsCompact A := by
    have he : A = Metric.closedBall (0 : ℂ) T ∩ {z | S ≤ ‖z‖} := by
      ext z
      simp [A, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [he]
    exact (isCompact_closedBall (0 : ℂ) T).inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : A ⊆ Set.range (Subtype.val : {z : ℂ // G.radius < ‖z‖} → ℂ) := by
    intro z hz
    exact ⟨⟨z,hS.trans_le hz.1⟩,rfl⟩
  have hc : IsCompact (Subtype.val ⁻¹' A : Set {z : ℂ // G.radius < ‖z‖}) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hA hsub
  exact hc.image (continuous_subtype_val.comp G.parameter.continuous)

/-- The part discarded by moving the ORIGINAL tail outward lies in the
actual closed source collar. -/
theorem RegularGraphEndPresentation.tail_diff_subset_closedCollar
    (G : RegularGraphEndPresentation X) (S T : ℝ) :
    G.tail S \ G.tail T ⊆ G.closedCollar S T := by
  rintro p ⟨⟨z,hz,rfl⟩,hp⟩
  have hT : ‖z.1‖ ≤ T := by
    by_contra h
    exact hp ⟨z,lt_of_not_ge h,rfl⟩
  exact ⟨z,⟨hz.le,hT⟩,rfl⟩

/-- A single actual end neighborhood inside a STRICT tail survives EVERY
further truncation, by removing only a DERIVED compact source collar. -/
theorem RegularGraphEndPresentation.end_neighborhood_survives_tail
    (G : RegularGraphEndPresentation X) {S : ℝ} (hS : G.radius < S)
    (e : SourceEnd M) (K : Compacta M) (hK : neighborhood e K ⊆ G.tail S)
    (T : ℝ) : ∃ L : Compacta M, neighborhood e L ⊆ G.tail T := by
  let C : Compacta M := ⟨G.closedCollar S T,G.closedCollar_isCompact hS T⟩
  let L : Compacta M := ⟨K.1 ∪ C.1,K.2.union C.2⟩
  refine ⟨L,?_⟩
  intro p hp
  have hpK : p ∈ neighborhood e K := neighborhood_mono e subset_union_left hp
  have hpS := hK hpK
  by_contra hpT
  have hpC : p ∈ C.1 := G.tail_diff_subset_closedCollar S T ⟨hpS,hpT⟩
  have hpL : p ∉ L.1 := neighborhood_subset_compl e L hp
  exact hpL (Or.inr hpC)

/-- A finite local coverage condition for an actual OUTER end chart:
one component neighborhood lies in a chart tail strictly beyond its inner
circle. This is not end equality, cofinality or separation as input. -/
def RegularGraphEndPresentation.IsOuterEndChart
    (G : RegularGraphEndPresentation X) (e : SourceEnd M) : Prop :=
  ∃ S : ℝ, G.radius < S ∧ ∃ K : Compacta M, neighborhood e K ⊆ G.tail S

/-- A SINGLE genuine strict outer-end chart neighborhood implies the full
original tail-germ condition at EVERY compact source set. -/
theorem RegularGraphEndPresentation.represents_of_outerEndChart
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (e : SourceEnd M)
    (he : G.IsOuterEndChart e) : G.RepresentsSourceEnd e := by
  obtain ⟨S,hS,K0,hK0⟩ := he
  intro K
  obtain ⟨T,hRT,h1T,hconn,hdis⟩ := G.exists_connected_tail_avoiding hX K
  obtain ⟨L,hL⟩ := G.end_neighborhood_survives_tail hS e K0 hK0 T
  let P : Compacta M := ⟨K.1 ∪ L.1,K.2.union L.2⟩
  obtain ⟨p,hp⟩ := neighborhood_nonempty e P
  have hpK : p ∈ neighborhood e K := neighborhood_mono e subset_union_left hp
  have hpL : p ∈ neighborhood e L := neighborhood_mono e subset_union_right hp
  exact ⟨T,hRT,preconnected_subset_neighborhood e K hconn.isPreconnected hdis
    ⟨p,hL hpL,hpK⟩⟩

/-- The native source end is DERIVED from one finite original outer-chart
coverage condition; no canonical-end equality is an input field. -/
theorem RegularGraphEndPresentation.sourceEnd_eq_of_outerEndChart
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (e : SourceEnd M)
    (he : G.IsOuterEndChart e) : G.sourceEnd hX = e :=
  G.sourceEnd_eq_of_represents hX e (G.represents_of_outerEndChart hX e he)


open Bundle Manifold
open scoped Manifold
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]


end SteklovLean.Realization.Finite



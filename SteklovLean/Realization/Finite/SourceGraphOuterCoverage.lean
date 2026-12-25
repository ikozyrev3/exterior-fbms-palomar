module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import SteklovLean.Realization.Finite.SourceGraphCompactCollars

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open CompactComplementEnds SourceEndNeighborhoods
variable {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}

def RegularGraphEndPresentation.closedOuterTail (G : RegularGraphEndPresentation X) (S : ℝ) : Set M :=
  (fun z : {z : ℂ // G.radius < ‖z‖} ↦ (G.parameter z : M)) '' {z | S ≤ ‖z.1‖}

theorem RegularGraphEndPresentation.tail_isOpen (G : RegularGraphEndPresentation X) (S : ℝ) :
    IsOpen (G.tail S) := by
  have ho : IsOpen {z : {z : ℂ // G.radius < ‖z‖} | S < ‖z.1‖} :=
    isOpen_lt continuous_const continuous_subtype_val.norm
  have hh := G.source_open.isOpenMap_subtype_val _ (G.parameter.isOpenMap _ ho)
  simpa only [RegularGraphEndPresentation.tail, Set.image_image, Function.comp_def] using hh

theorem RegularGraphEndPresentation.closedOuterTail_isClosed [T2Space M]
    (G : RegularGraphEndPresentation X) (hX : Continuous X) {S : ℝ} (hS : G.radius < S) :
    IsClosed (G.closedOuterTail S) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let T := ‖G.horizontal x‖+1
  have hxC : x ∉ G.closedCollar S T := by
    rintro ⟨z,hz,rfl⟩
    exact hx ⟨z,hz.1,rfl⟩
  have hU : {y : M | ‖G.horizontal y‖ < T} ∈ 𝓝 x :=
    (isOpen_lt (G.horizontal_continuous hX).norm continuous_const).mem_nhds (by dsimp [T]; linarith)
  have hC : (G.closedCollar S T)ᶜ ∈ 𝓝 x :=
    (G.closedCollar_isCompact hS T).isClosed.isOpen_compl.mem_nhds hxC
  filter_upwards [hU,hC] with y hy hny
  rintro ⟨z,hz,rfl⟩
  have hzT : ‖z.1‖ ≤ T := by
    rw [G.horizontal_parameter] at hy
    exact hy.le
  exact hny ⟨z,⟨hz,hzT⟩,rfl⟩

theorem RegularGraphEndPresentation.tail_clopen_off_circle [T2Space M]
    (G : RegularGraphEndPresentation X) (hX : Continuous X) {S : ℝ} (hS : G.radius < S) :
    IsClopen (Subtype.val ⁻¹' G.tail S : Set ((G.closedCollar S S)ᶜ : Set M)) := by
  have he : (Subtype.val ⁻¹' G.tail S : Set ((G.closedCollar S S)ᶜ : Set M)) =
      Subtype.val ⁻¹' G.closedOuterTail S := by
    ext x
    constructor
    · rintro ⟨z,hz,hzx⟩
      change S < ‖z.1‖ at hz
      exact ⟨z,hz.le,hzx⟩
    · rintro ⟨z,hz,hzx⟩
      have hn : ‖z.1‖ ≠ S := by
        intro heq
        exact x.2 ⟨z,⟨heq.ge,heq.le⟩,hzx⟩
      exact ⟨z,lt_of_le_of_ne hz (Ne.symm hn),hzx⟩
  refine ⟨?_, (G.tail_isOpen S).preimage continuous_subtype_val⟩
  rw [he]
  exact (G.closedOuterTail_isClosed hX hS).preimage continuous_subtype_val

theorem RegularGraphEndPresentation.sourceEnd_neighborhood_subset_tail [T2Space M]
    (G : RegularGraphEndPresentation X) (hX : Continuous X) {S : ℝ}
    (hS : G.radius < S) (h1 : 1 ≤ S) :
    neighborhood (G.sourceEnd hX) ⟨G.closedCollar S S,G.closedCollar_isCompact hS S⟩ ⊆ G.tail S := by
  let K : Compacta M := ⟨G.closedCollar S S,G.closedCollar_isCompact hS S⟩
  let T := max S (G.compactTailRadius hX K)
  obtain ⟨p,hp⟩ := (G.tail_connected (hS.le.trans (le_max_left _ _))
    (h1.trans (le_max_left _ _))).nonempty
  have hpS : p ∈ G.tail S := G.tail_mono (le_max_left _ _) hp
  have hpN : p ∈ neighborhood (G.sourceEnd hX) K :=
    G.tail_subset_sourceEnd_neighborhood hX K (G.tail_mono (le_max_right _ _) hp)
  obtain ⟨r,hr,hrp⟩ := hpN
  have hrS : r ∈ (Subtype.val ⁻¹' G.tail S : Set (K.1ᶜ : Set M)) := by
    change r.1 ∈ G.tail S
    rw [hrp]
    exact hpS
  have hc : IsClopen (Subtype.val ⁻¹' G.tail S : Set (K.1ᶜ : Set M)) :=
    G.tail_clopen_off_circle hX hS
  rintro x ⟨q,hq,rfl⟩
  exact hc.connectedComponent_subset hrS (ConnectedComponents.coe_eq_coe'.mp (hq.trans hr.symm))


end SteklovLean.Realization.Finite



module

public import SteklovLean.Realization.Finite.LogarithmicGraphEnds
public import SteklovLean.Realization.Finite.VerticalFrameDecomposition

@[expose] public section

/-! Literal source regular multiplicity-one graph presentations. These
retain the actual source carrier, source neighborhood and map; no bounded
gradient or differentiated remainder is silently added. -/
noncomputable section
open Set
open scoped ContDiff
namespace SteklovLean.Realization.Finite

theorem horizontalEndGraphPoint_plane (f : ℂ → ℝ) (z : ℂ) :
    graphPlaneProjection (horizontalEndGraphPoint f z) = z := by
  apply Complex.ext <;> rfl


variable {M : Type*} [TopologicalSpace M]

/-- A regular graph presentation on the ACTUAL original source neighborhood.
This is definition-level geometric DATA; it does not assert that every
surface or every topological end admits such a presentation. -/
structure RegularGraphEndPresentation (X : M → ExteriorAmbient) where
  radius : ℝ
  radius_pos : 0 < radius
  height : ℂ → ℝ
  height_smooth : ContDiffOn ℝ ∞ height {z : ℂ | radius < ‖z‖}
  frame : ExteriorAmbient ≃ᵃⁱ[ℝ] ExteriorAmbient
  source : Set M
  source_open : IsOpen source
  parameter : {z : ℂ // radius < ‖z‖} ≃ₜ source
  graph_eq : ∀ z, frame (X (parameter z : M)) = horizontalEndGraphPoint height z.1
  growth : ℝ
  offset : ℝ
  expansion : LogarithmicHeightExpansion height growth offset

variable {X : M → ExteriorAmbient}

/-- Exact position in the ORIGINAL ambient frame. -/
theorem RegularGraphEndPresentation.position (G : RegularGraphEndPresentation X)
    (z : {z : ℂ // G.radius < ‖z‖}) :
    X (G.parameter z : M) = G.frame.symm (horizontalEndGraphPoint G.height z.1) := by
  apply G.frame.injective
  rw [G.frame.apply_symm_apply]
  exact G.graph_eq z

theorem RegularGraphEndPresentation.source_parameter (G : RegularGraphEndPresentation X)
    (p : M) (hp : p ∈ G.source) :
    ∃ z : {z : ℂ // G.radius < ‖z‖}, (G.parameter z : M) = p := by
  obtain ⟨z, hz⟩ := G.parameter.surjective ⟨p, hp⟩
  exact ⟨z, congrArg Subtype.val hz⟩


/-- Actual far source tail, retaining the original chart points. -/
def RegularGraphEndPresentation.tail (G : RegularGraphEndPresentation X) (S : ℝ) : Set M :=
  (fun z : {z : ℂ // G.radius < ‖z‖} ↦ (G.parameter z : M)) '' {z | S < ‖z.1‖}

theorem RegularGraphEndPresentation.tail_subset (G : RegularGraphEndPresentation X) (S : ℝ) :
    G.tail S ⊆ G.source := by
  rintro p ⟨z, hz, rfl⟩
  exact (G.parameter z).property

theorem RegularGraphEndPresentation.tail_mono (G : RegularGraphEndPresentation X)
    {S T : ℝ} (hST : S ≤ T) : G.tail T ⊆ G.tail S := by
  rintro p ⟨z, hz, rfl⟩
  exact ⟨z, hST.trans_lt hz, rfl⟩


def RegularGraphEndPresentation.horizontal (G : RegularGraphEndPresentation X) (p : M) : ℂ :=
  graphPlaneProjection (G.frame (X p))

theorem RegularGraphEndPresentation.horizontal_parameter (G : RegularGraphEndPresentation X)
    (z : {z : ℂ // G.radius < ‖z‖}) : G.horizontal (G.parameter z : M) = z.1 := by
  unfold RegularGraphEndPresentation.horizontal
  rw [G.graph_eq, horizontalEndGraphPoint_plane]

theorem RegularGraphEndPresentation.horizontal_continuous (G : RegularGraphEndPresentation X)
    (hX : Continuous X) : Continuous G.horizontal :=
  graphPlaneProjectionLinear.continuous_of_finiteDimensional.comp (G.frame.continuous.comp hX)

/-- Every compact ORIGINAL source set is avoided by a sufficiently far
actual source tail. This is derived from continuity and exact graph
coordinates, not assumed as an end field; properness is unnecessary. -/
theorem RegularGraphEndPresentation.tail_avoids_compact (G : RegularGraphEndPresentation X)
    (hX : Continuous X) {K : Set M} (hK : IsCompact K) :
    ∃ S : ℝ, G.radius ≤ S ∧ Disjoint K (G.tail S) := by
  obtain ⟨B, hB⟩ := (hK.image (G.horizontal_continuous hX)).isBounded.exists_norm_le
  let S := max G.radius B + 1
  have hRS : G.radius ≤ S := by dsimp [S]; linarith [le_max_left G.radius B]
  have hBS : B < S := by dsimp [S]; linarith [le_max_right G.radius B]
  refine ⟨S, hRS, Set.disjoint_left.mpr ?_⟩
  rintro p hp ⟨z, hz, rfl⟩
  have hb := hB (G.horizontal (G.parameter z : M)) ⟨_, hp, rfl⟩
  rw [G.horizontal_parameter] at hb
  exact (not_lt_of_ge hb) (hBS.trans hz)

open Bundle Manifold
open scoped Manifold
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

end SteklovLean.Realization.Finite



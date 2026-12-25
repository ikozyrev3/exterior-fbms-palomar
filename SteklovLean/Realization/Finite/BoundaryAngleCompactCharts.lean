module

public import SteklovLean.Realization.Finite.BoundaryTraceSmoothness
public import SteklovLean.Realization.Finite.CriticalDoublingCoordinates

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Two continuous real lifts of distinct native angles admit a single
compact positive punctured chart throughout a neighborhood. -/
theorem boundaryAngle_pair_compact_chart {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hne : (f x : AddCircle (2*Real.pi)) ≠ (g x : AddCircle (2*Real.pi))) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (0 : ℝ) (2*Real.pi) ∧
      ∀ᶠ y in 𝓝 x, ∃ t ∈ K,
        (f y : AddCircle (2*Real.pi)) = (g y : AddCircle (2*Real.pi))+(t : AddCircle (2*Real.pi)) := by
  obtain ⟨theta,ht,ha⟩ := angle_exists_positive_representative
    ((f x : Real.Angle)-(g x : Real.Angle)) (sub_ne_zero.mpr hne)
  let lo := theta/2
  let hi := (theta+2*Real.pi)/2
  let r := fun y => theta+(f y-g y)-(f x-g x)
  have hr : ContinuousAt r x := by dsimp [r]; fun_prop
  have hrx : r x = theta := by dsimp [r]; ring
  have hmem : r x ∈ Ioo lo hi := by rw [hrx]; dsimp [lo,hi]; constructor <;> linarith [ht.1,ht.2]
  refine ⟨Icc lo hi,isCompact_Icc,?_,?_⟩
  · intro t htm
    dsimp [lo,hi] at htm
    constructor <;> linarith [ht.1,ht.2,htm.1,htm.2]
  · filter_upwards [hr.eventually (isOpen_Ioo.mem_nhds hmem)] with y hy
    refine ⟨r y,⟨hy.1.le,hy.2.le⟩,?_⟩
    have he : (r y : Real.Angle) = (f y : Real.Angle)-(g y : Real.Angle) := by
      dsimp [r]
      simp only [ha]
      abel
    change (f y : Real.Angle) = (g y : Real.Angle)+(r y : Real.Angle)
    rw [he]
    abel

/-- A finite separated native configuration has ONE compact positive
relative-angle carrier valid simultaneously for ALL pairs on ONE neighborhood. -/
theorem boundaryAngles_compact_chart_neighborhood {X J : Type*}
    [TopologicalSpace X] [Fintype J] {f : J → X → ℝ} {x : X}
    (hf : ∀ j, ContinuousAt (f j) x)
    (hinj : Function.Injective (fun j => (f j x : AddCircle (2*Real.pi)))) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (0 : ℝ) (2*Real.pi) ∧
      ∀ᶠ y in 𝓝 x, ∀ j k : J, k ≠ j → ∃ t ∈ K,
        (f j y : AddCircle (2*Real.pi)) = (f k y : AddCircle (2*Real.pi))+(t : AddCircle (2*Real.pi)) := by
  classical
  have hp : ∀ p : J × J, ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo (0 : ℝ) (2*Real.pi) ∧
      ∀ᶠ y in 𝓝 x, p.2 ≠ p.1 → ∃ t ∈ K,
        (f p.1 y : AddCircle (2*Real.pi)) = (f p.2 y : AddCircle (2*Real.pi))+(t : AddCircle (2*Real.pi)) := by
    intro p
    by_cases he : p.2 = p.1
    · refine ⟨∅,isCompact_empty,empty_subset _,?_⟩
      filter_upwards [] with y hn
      exact (hn he).elim
    · obtain ⟨K,hK,hs,hchart⟩ := boundaryAngle_pair_compact_chart (hf p.1) (hf p.2)
        (fun h => he (hinj h).symm)
      exact ⟨K,hK,hs,hchart.mono (fun y hy _ => hy)⟩
  choose K hK hs he using hp
  refine ⟨⋃ p : J × J, K p,isCompact_iUnion hK,?_,?_⟩
  · exact iUnion_subset hs
  · filter_upwards [Filter.eventually_all.mpr he] with y hy
    intro j k hne
    obtain ⟨t,ht,ha⟩ := hy (j,k) hne
    exact ⟨t,mem_iUnion.mpr ⟨(j,k),ht⟩,ha⟩

/-- The source seven-group coordinates have an actual OPEN neighborhood
with one compact punctured relative-angle carrier; native separation at the
base point is the only input, not a separation neighborhood assumption. -/
theorem doublingBoundaryAngles_open_compact_chart {I J : Type*}
    [Fintype I] [Fintype J] (y0 : FiniteDoublingCoordinates I J)
    (hinj : Function.Injective (fun j => (doublingBoundaryAngle y0 j : AddCircle (2*Real.pi)))) :
    ∃ K : Set ℝ, ∃ U : Set (FiniteDoublingCoordinates I J),
      IsCompact K ∧ K ⊆ Ioo (0 : ℝ) (2*Real.pi) ∧ IsOpen U ∧ y0 ∈ U ∧
      ∀ y ∈ U, ∀ j k : J, k ≠ j → ∃ t ∈ K,
        (doublingBoundaryAngle y j : AddCircle (2*Real.pi)) =
          (doublingBoundaryAngle y k : AddCircle (2*Real.pi))+(t : AddCircle (2*Real.pi)) := by
  have hc : ∀ j : J, ContinuousAt (fun y : FiniteDoublingCoordinates I J => doublingBoundaryAngle y j) y0 := by
    intro j
    unfold doublingBoundaryAngle
    fun_prop
  obtain ⟨K,hK,hsub,hchart⟩ := boundaryAngles_compact_chart_neighborhood hc hinj
  obtain ⟨U,hU,hUopen,hy0⟩ := mem_nhds_iff.mp hchart
  exact ⟨K,U,hK,hsub,hUopen,hy0,fun y hy => hU hy⟩


end SteklovLean.Realization.Finite



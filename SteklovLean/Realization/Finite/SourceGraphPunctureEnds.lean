module

public import SteklovLean.Realization.Finite.NativeEndPlaneLimits

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open CompactComplementEnds SourceEndNeighborhoods


variable {M : Type*} [TopologicalSpace M] {X : M → ExteriorAmbient}


def RegularGraphEndPresentation.punctureCoordinate (G : RegularGraphEndPresentation X) (x : M) : ℂ :=
  (G.horizontal x)⁻¹


variable [T2Space M]

/-- Whole actual tails form a neighborhood basis at the native end. -/
theorem RegularGraphEndPresentation.mem_nativeEndFilter_iff_tail
    (G : RegularGraphEndPresentation X) (hX : Continuous X) (s : Set M) :
    s ∈ nativeSourceEndFilter (G.sourceEnd hX) ↔
      ∃ S : ℝ, G.radius < S ∧ 1 ≤ S ∧ G.tail S ⊆ s := by
  constructor
  · rintro ⟨K,hK⟩
    let S := max (G.compactTailRadius hX K) (max G.radius 1)+1
    have hS : G.radius < S := by
      dsimp [S]
      linarith [le_max_right (G.compactTailRadius hX K) (max G.radius 1),le_max_left G.radius 1]
    have h1 : 1 ≤ S := by
      dsimp [S]
      linarith [le_max_right (G.compactTailRadius hX K) (max G.radius 1),le_max_right G.radius 1]
    have hT : G.compactTailRadius hX K ≤ S := by
      dsimp [S]
      linarith [le_max_left (G.compactTailRadius hX K) (max G.radius 1)]
    exact ⟨S,hS,h1,(G.tail_mono hT).trans ((G.tail_subset_sourceEnd_neighborhood hX K).trans hK)⟩
  · rintro ⟨S,_,_,hS⟩
    exact Filter.mem_of_superset (G.tail_mem_nativeSourceEndFilter hX S) hS

theorem RegularGraphEndPresentation.punctureCoordinate_native_end_tendsto
    (G : RegularGraphEndPresentation X) (hX : Continuous X) :
    Tendsto G.punctureCoordinate (nativeSourceEndFilter (G.sourceEnd hX)) (𝓝[≠] (0 : ℂ)) := by
  have hh : Tendsto G.horizontal (nativeSourceEndFilter (G.sourceEnd hX)) (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.mp (G.horizontal_norm_native_end_tendsto hX)
  exact tendsto_inv₀_cobounded'.comp hh

/-- Approaching the actual puncture is equivalent to approaching the native
source end, for paths eventually in the original graph neighborhood. -/
theorem RegularGraphEndPresentation.tendsto_native_end_iff_puncture
    (G : RegularGraphEndPresentation X) (hX : Continuous X)
    {α : Type*} {l : Filter α} (p : α → M) :
    Tendsto p l (nativeSourceEndFilter (G.sourceEnd hX)) ↔
      (∀ᶠ a in l, p a ∈ G.source) ∧
      Tendsto (fun a ↦ G.punctureCoordinate (p a)) l (𝓝[≠] (0 : ℂ)) := by
  constructor
  · intro hp
    exact ⟨hp.eventually (G.source_mem_nativeSourceEndFilter hX),
      (G.punctureCoordinate_native_end_tendsto hX).comp hp⟩
  · rintro ⟨hsource,hp⟩
    apply Filter.tendsto_def.mpr
    intro s hs
    obtain ⟨S,hRS,h1S,hsub⟩ := (G.mem_nativeEndFilter_iff_tail hX s).mp hs
    have hS : 0 < S := by linarith
    have hzero := hp.mono_right inf_le_left
    have hn : Tendsto (fun a ↦ ‖G.punctureCoordinate (p a)‖) l (𝓝 0) := by
      simpa only [norm_zero,Function.comp_def] using (continuous_norm.tendsto (0 : ℂ)).comp hzero
    have hsmall : ∀ᶠ a in l, ‖G.punctureCoordinate (p a)‖ < S⁻¹ :=
      hn.eventually (Iio_mem_nhds (inv_pos.mpr hS))
    filter_upwards [hsource,hsmall] with a ha hb
    let z := G.parameter.symm ⟨p a,ha⟩
    have hz : (G.parameter z : M) = p a :=
      congrArg Subtype.val (G.parameter.apply_symm_apply ⟨p a,ha⟩)
    have he : G.punctureCoordinate (p a) = z.1⁻¹ := by
      unfold RegularGraphEndPresentation.punctureCoordinate
      rw [← hz,G.horizontal_parameter]
    rw [he,norm_inv] at hb
    have hzS : S < ‖z.1‖ := (inv_lt_inv₀ (G.radius_pos.trans z.2) hS).mp hb
    exact hsub ⟨z,hzS,hz⟩

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))


end SteklovLean.Realization.Finite



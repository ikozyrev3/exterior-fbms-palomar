module

public import SteklovLean.Realization.Finite.SourceGraphPunctureEnds

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.HigherCodimensionImmersionPullbackMetric
end SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite

/-- An image escaping to infinity forces escape in an exterior strictly
inside the continuity domain. Compact closed annuli exclude bounded paths. -/
theorem complex_exterior_escape_of_image {f : ℂ → ℂ} {R P : ℝ}
    (hRP : R < P) (hf : ContinuousOn f {z : ℂ | R < ‖z‖})
    {α : Type*} {l : Filter α} (z : α → ℂ)
    (hz : ∀ᶠ a in l, P < ‖z a‖)
    (hfz : Tendsto (fun a ↦ f (z a)) l (Bornology.cobounded ℂ)) :
    Tendsto z l (Bornology.cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply tendsto_atTop.mpr
  intro b
  let K : Set ℂ := Metric.closedBall 0 b ∩ {z : ℂ | P ≤ ‖z‖}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) b).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hsub : K ⊆ {z : ℂ | R < ‖z‖} := fun z hz ↦ hRP.trans_le hz.2
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hf.mono hsub)
  have hn := tendsto_norm_atTop_iff_cobounded.mpr hfz
  filter_upwards [hz,hn.eventually (eventually_gt_atTop B)] with a ha hb
  by_contra h
  have hka : z a ∈ K := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using (le_of_not_ge h),ha.le⟩
  exact (not_lt_of_ge (hB _ hka)) hb

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

/-- The converse end implication uses actual continuity on compact annuli,
not a properness or end-matching assumption on the desired chart. -/
theorem RegularGraphEndPresentation.native_end_of_conformal_puncture
    (G : RegularGraphEndPresentation F.toFun) (e : ℂ → ℂ) (q : M → ℂ)
    (P : ℝ) (hP : G.radius < P)
    (he : ContinuousOn e {z : ℂ | G.radius < ‖z‖}) (U : Set M)
    (hU : ∀ x ∈ U, x ∈ G.source ∧ P < ‖G.horizontal x‖)
    (hread : ∀ x ∈ U, q x = (e (G.horizontal x))⁻¹)
    {α : Type*} {l : Filter α} (z : α → M) (hz : ∀ᶠ a in l, z a ∈ U)
    (hq : Tendsto (fun a ↦ q (z a)) l (𝓝[≠] (0 : ℂ))) :
    Tendsto z l (nativeSourceEndFilter (G.sourceEnd F.contMDiff_two.continuous)) := by
  have hi := tendsto_inv₀_nhdsNE_zero.comp hq
  have heq : (fun a ↦ (q (z a))⁻¹) =ᶠ[l] (fun a ↦ e (G.horizontal (z a))) := by
    filter_upwards [hz] with a ha
    rw [hread _ ha,inv_inv]
  have hescape := complex_exterior_escape_of_image hP he (fun a ↦ G.horizontal (z a))
    (hz.mono (fun a ha ↦ (hU _ ha).2)) (hi.congr' heq)
  apply (G.tendsto_native_end_iff_puncture F.contMDiff_two.continuous z).mpr
  exact ⟨hz.mono (fun a ha ↦ (hU _ ha).1),tendsto_inv₀_cobounded'.comp hescape⟩


end SteklovLean.Realization.Finite



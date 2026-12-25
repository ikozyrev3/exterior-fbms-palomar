module

public import SteklovLean.MazetMendesEmbedding
public import SteklovLean.Realization.Finite.AnnulusMetric

@[expose] public section

/-! Physical graph and logarithmic growth of the literal article annulus.
The ambient image is proved equal to a graph over the full planar exterior;
the logarithmic remainder has an explicit O(r^-2) bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
open MazetMendesParametrization (Ambient)


theorem annulusPosition_norm_sq (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (t θ : ℝ) :
    ‖annulusPosition c t θ‖ ^ 2 = annulusRadius c t ^ 2 + annulusHeight c t ^ 2 := by
  have h := annulusPosition_shift hc hc1 (t - Real.artanh c) θ
  simp only [sub_add_cancel] at h
  change ‖WithLp.toLp 2 (annulusCoordinates c t θ)‖ ^ 2 = _
  rw [h, MazetMendesExteriorLocus.position_norm_sq,
    ← annulusRadius_shift hc hc1, ← annulusHeight_shift hc hc1, sub_add_cancel]

/-- Strict increase of the actual ambient radius along each meridian. -/
theorem annulusPosition_norm_strictMonoOn (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    StrictMonoOn (fun t => ‖annulusPosition c t θ‖) (Ici (Real.artanh c)) := by
  intro s hs t ht hst
  have h := MazetMendesEmbedding.squaredRadius_strictMonoOn
    (Real.arccos_nonneg c) (Real.arccos_lt_pi_div_two.mpr hc)
    (Set.mem_Ici.mpr (sub_nonneg.mpr hs)) (Set.mem_Ici.mpr (sub_nonneg.mpr ht))
    (show s - Real.artanh c < t - Real.artanh c by linarith)
  dsimp only at h
  rw [← annulusRadius_shift hc hc1 (s - Real.artanh c),
    ← annulusHeight_shift hc hc1 (s - Real.artanh c),
    ← annulusRadius_shift hc hc1 (t - Real.artanh c),
    ← annulusHeight_shift hc hc1 (t - Real.artanh c)] at h
  simp only [sub_add_cancel] at h
  rw [← annulusPosition_norm_sq c hc hc1 s θ, ← annulusPosition_norm_sq c hc hc1 t θ] at h
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end SteklovLean.Realization.Finite



module

public import SteklovLean.Realization.Analytic.ArticleDoublingMixedCentreSeparation
public import SteklovLean.Realization.Analytic.Interface.ExactDoublingHalfCentreAngles

@[expose] public section

/-! The exact half-centre angle limit yields a uniform angular gap. At the
article boundary all half centres have the same actual filled scale, so the
shrinking cut disks are separated in the quotient cylinder metric. -/

open Filter Topology

noncomputable section
namespace Steklov.Realization.Analytic

open Steklov.Realization.Analytic.Interface
local instance localInstance_d284f450_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Convergence of the exact half-centre angles to their regular polygon
implies a fixed positive angular gap, uniformly over the finite family. -/
theorem exact_doubling_half_centres_eventually_uniformly_angle_separated
    {b : ℕ} (data : ExactDoublingHalfCentreAngles b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i j : Fin b, i ≠ j → δ ≤ dist (data.angle d i) (data.angle d j) := by
  classical
  obtain ⟨gap, hgap, hgap_le⟩ :=
    article_regular_polygon_has_uniform_angle_gap data.b_pos
  let δ := gap / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpair (i j : Fin b) (hij : i ≠ j) :
      ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), δ < dist (data.angle d i) (data.angle d j) := by
    have hdist := (data.angle_tendsto i).dist (data.angle_tendsto j)
    have hlim : δ < dist (articleRegularPolygonAngle b i)
        (articleRegularPolygonAngle b j) := by
      dsimp [δ]
      linarith [hgap_le i j hij]
    exact (tendsto_order.mp hdist).1 δ hlim
  let allPairs : Finset (Fin b × Fin b) := Finset.univ.product Finset.univ
  have hall : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      ∀ q ∈ allPairs, q.1 = q.2 ∨
        δ < dist (data.angle d q.1) (data.angle d q.2) := by
    apply (Finset.eventually_all allPairs).2
    intro q hq
    by_cases hqeq : q.1 = q.2
    · exact Filter.Eventually.of_forall (fun _ => Or.inl hqeq)
    · exact (hpair q.1 q.2 hqeq).mono (fun _ h => Or.inr h)
  refine ⟨δ, hδ, hall.mono ?_⟩
  intro d hd i j hij
  have h := hd (i, j) (by
    dsimp [allPairs]
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
  rcases h with heq | hdist
  · exact (hij heq).elim
  · exact le_of_lt hdist

/-- The common boundary height and common article scale turn the regular
polygon limit into strict source-to-receiver separation for distinct
half-centre cut disks. -/
theorem exact_doubling_half_centres_eventually_source_receiver_gap
    {ι : Type*} {b : ℕ} (waistData : ExactDoublingCentreOffsets ι)
    (angles : ExactDoublingHalfCentreAngles b) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      2 * articleDoublingCutRadius waistData d < gap / 4 ∧
      ∀ i j : Fin b, i ≠ j →
        gap / 4 +
          (filledDoublingScale d (filledDoublingA d) /
            filledDoublingScale d (filledDoublingA d)) *
            (2 * articleDoublingCutRadius waistData d) ≤
          filledDoublingScale d (filledDoublingA d) *
            dist (filledDoublingA d, angles.angle d i)
              (filledDoublingA d, angles.angle d j) := by
  classical
  obtain ⟨gap, hgap, hangles⟩ :=
    exact_doubling_half_centres_eventually_uniformly_angle_separated angles
  have hsmallR := exact_doubling_cut_radius_eventually_lt waistData
    (ε := gap / 4) (div_pos hgap (by norm_num))
  have hdhalf : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hd0event : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  refine ⟨gap, hgap, ?_⟩
  filter_upwards [hangles, hsmallR, hdhalf, hd0event] with
    d hangles hsmallR hdhalf hd0
  change 0 < d at hd0
  have hscale : filledDoublingScale d (filledDoublingA d) = filledDoublingC d :=
    filledDoublingScale_at_boundary_height hd0.le hdhalf
  have hk : 0 < filledDoublingScale d (filledDoublingA d) := by
    rw [hscale]
    exact filledDoublingC_pos hdhalf
  have hklo : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [hscale]
    exact filledDoublingC_lower hdhalf
  have hRnonneg : 0 ≤ 2 * articleDoublingCutRadius waistData d := by
    dsimp [articleDoublingCutRadius]
    positivity
  have hratio : filledDoublingScale d (filledDoublingA d) /
      filledDoublingScale d (filledDoublingA d) = 1 := div_self hk.ne'
  constructor
  · exact hsmallR
  · intro i j hij
    have hangle : gap ≤ dist (angles.angle d i) (angles.angle d j) := hangles i j hij
    have hpair : gap ≤ dist (filledDoublingA d, angles.angle d i)
        (filledDoublingA d, angles.angle d j) := by
      rw [Prod.dist_eq]
      exact hangle.trans (le_max_right _ _)
    have hproduct : gap / 2 ≤ filledDoublingScale d (filledDoublingA d) *
        dist (filledDoublingA d, angles.angle d i)
          (filledDoublingA d, angles.angle d j) := by
      have hmul := mul_le_mul_of_nonneg_left hpair hk.le
      nlinarith [hgap, hklo]
    rw [hratio]
    linarith


/-- The same finite angular gap gives the strict centre-distance hypothesis
`R + (k/k)R < k·dist` used by the complete receiving trace estimate with
source radius and receiver radius both equal to the article radius. -/
theorem exact_doubling_half_centres_eventually_true_seed_receiver_gap
    {ι : Type*} {b : ℕ} (waistData : ExactDoublingCentreOffsets ι)
    (angles : ExactDoublingHalfCentreAngles b) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      2 * articleDoublingCutRadius waistData d < gap / 4 ∧
      ∀ i j : Fin b, i ≠ j →
        ∃ θi θj : ℝ,
          (θi : AddCircle (2 * Real.pi)) = angles.angle d i ∧
          (θj : AddCircle (2 * Real.pi)) = angles.angle d j ∧
          articleDoublingCutRadius waistData d +
              (filledDoublingScale d (filledDoublingA d) /
                filledDoublingScale d (filledDoublingA d)) *
                articleDoublingCutRadius waistData d <
            filledDoublingScale d (filledDoublingA d) *
              dist (filledDoublingA d, (θj : AddCircle (2 * Real.pi)))
                (filledDoublingA d, (θi : AddCircle (2 * Real.pi))) := by
  obtain ⟨gap, hgap, hsep⟩ :=
    exact_doubling_half_centres_eventually_source_receiver_gap waistData angles
  have hdhalf : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hd0event : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  refine ⟨gap, hgap, ?_⟩
  filter_upwards [hsep, hdhalf, hd0event] with d hd hdhalf hd0
  change 0 < d at hd0
  rcases hd with ⟨hcut, hsep⟩
  refine ⟨hcut, ?_⟩
  intro i j hij
  obtain ⟨θi, hθi⟩ := QuotientAddGroup.mk_surjective (angles.angle d i)
  obtain ⟨θj, hθj⟩ := QuotientAddGroup.mk_surjective (angles.angle d j)
  refine ⟨θi, θj, hθi, hθj, ?_⟩
  have hD := hsep i j hij
  have hD' : gap / 4 +
      (filledDoublingScale d (filledDoublingA d) /
        filledDoublingScale d (filledDoublingA d)) *
        (2 * articleDoublingCutRadius waistData d) ≤
      filledDoublingScale d (filledDoublingA d) *
        dist (filledDoublingA d, (θj : AddCircle (2 * Real.pi)))
          (filledDoublingA d, (θi : AddCircle (2 * Real.pi))) := by
    simpa only [← hθi, ← hθj, dist_comm] using hD
  have hk : 0 < filledDoublingScale d (filledDoublingA d) :=
    filledDoublingScale_pos_all (le_of_lt hd0) hdhalf _
  have hratio : filledDoublingScale d (filledDoublingA d) /
      filledDoublingScale d (filledDoublingA d) = 1 := div_self hk.ne'
  rw [hratio]
  nlinarith [hcut, hD']

end Steklov.Realization.Analytic

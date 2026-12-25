module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticleAmbientChord

@[expose] public section

/-! A chord cutoff retaining a strict fraction of the matching logarithm. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)

def chordCutoff (v d : ℝ) := Real.exp (3*v/(5*d))

theorem chordCutoff_spec {v d : ℝ} (hd : 0 < d) (hv : v ≤ 0) :
    0 < chordCutoff v d ∧ chordCutoff v d ≤ 1 ∧
    d * |Real.log (chordCutoff v d)| = -3*v/5 := by
  have hn : 3*v/(5*d) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr hn,by
    rw [chordCutoff,Real.log_exp,abs_of_nonpos hn]
    field_simp⟩

theorem chordCutoff_ambient {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      let c := realizationCriticalParameter d
      ∀ p q : HalfCylinder (Real.artanh c), (p.1 : ℝ) ≤ realizationCriticalHeight d + 2 →
      Real.sqrt τ ≤ centreDistance p q →
      chordCutoff v d ≤ cylinderPoleChordSeparation p q := by
  let L := Real.exp (Real.artanh (Real.sqrt (1/2)) + 2)
  have hL : 0 < L := Real.exp_pos _
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    exp_reciprocal_eventually_le_pow 10 (show 0 < G/5 by positivity)
      (show 0 < 6*L by positivity)] with d hd hd1 hpow v hv τ c p q hp hq
  change 0 < d at hd
  have hs : chordCutoff v d ≤ Real.exp ((-(G/5)/2)/d) * Real.sqrt τ := by
    unfold chordCutoff τ finiteDoublingWaistScale
    rw [Real.sqrt_eq_rpow,← Real.exp_mul,← Real.exp_add,Real.exp_le_exp]
    field_simp
    linarith
  unfold realizationCriticalHeight at hp
  rw [one_div] at hp
  have hr : annulusRadius c p.1 ≤ L * d⁻¹ ^ 10 :=
    (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl p.1.property hp).2.1
  have hn : 0 < neckScale c := lt_of_lt_of_le (by norm_num) (critical_neck_lower hd hd1)
  by_contra! h
  have h1 := (chordCutoff_spec hd (show v ≤ 0 by linarith)).2.1
  have hm := ambient_chord_upper hn p q h1 h.le
  have hB : 3 * (L * d⁻¹ ^ 10) * Real.exp ((-(G/5)/2)/d) < 1 := by
    rw [inv_pow]
    field_simp at hpow ⊢
    linarith [show 0 < d^10 by positivity]
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  apply hq.not_gt
  refine hm.trans_lt ?_
  calc
    _ ≤ 3 * (L * d⁻¹ ^ 10) * (Real.exp ((-(G/5)/2)/d) * Real.sqrt τ) := by
      have := (chordCutoff_spec hd (show v ≤ 0 by linarith)).1
      gcongr
    _ < _ := by rw [← mul_assoc]; exact mul_lt_of_lt_one_left (Real.sqrt_pos.mpr ht) hB

variable {U V : Type} [Fintype U] [Fintype V] {d ε : ℝ}
variable {A : FiniteDoublingData (realizationCriticalParameter d) U V}

theorem seamGap.nearest [Nonempty V] (h : seamGap A ε)
    (q : HalfCylinder (Real.artanh (realizationCriticalParameter d))) :
    ∃ j : U ⊕ V, ∀ k, k ≠ j → ε ≤ cylinderPoleChordSeparation (seamPole A k) q := by
  let D (k) := cylinderPoleChordSeparation (seamPole A k) q
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ D Finset.univ_nonempty
  refine ⟨j,fun k hne => ?_⟩
  have u := cylinder_chord_triangle (seamPole A j) (seamPole A k) q
  change _ ≤ 3 * (D j + D k) at u
  change ε ≤ D k
  linarith [hj k (Finset.mem_univ k),h.2 j k hne.symm]

end SteklovLean.Realization.Finite.BridgeScale

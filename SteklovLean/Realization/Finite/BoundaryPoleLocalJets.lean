module

public import Mathlib.Analysis.Normed.Group.Tannery
public import SteklovLean.Realization.Finite.BoundaryPoleModeJets

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- A positive height gap makes every native radial derivative summable. -/
theorem boundaryPoleCoefficient_gap_majorant (m : ℕ) {c ε : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (he : 0 < ε) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ k t, Real.artanh c + ε ≤ t →
      |iteratedDeriv m (boundaryPoleCoefficient c (k+1)) t| ≤ b k := by
  obtain ⟨C,hC,hb⟩ := boundaryPoleCoefficient_iteratedDeriv_bound m
  let b := fun k : ℕ => C * (((k+1 : ℕ) : ℝ)^m) * Real.exp (-ε * ((k+1 : ℕ) : ℝ))
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul m he).comp_injective
    (show Function.Injective (fun k : ℕ => k+1) from fun _ _ h => Nat.add_right_cancel h)
  have hs' : Summable b := by
    simpa only [b, Function.comp_def, mul_assoc] using hs.mul_left C
  refine ⟨b,hs',?_⟩
  intro k t ht
  have hc0 : 0 < c := by linarith
  have ht0 : 0 ≤ t := by
    have ha : 0 ≤ Real.artanh c := Real.artanh_nonneg (by linarith)
    linarith
  have hh := hb c hc hc1 (k+1) (by omega) t ht0
  refine hh.trans ?_
  dsimp [b]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hk : (0 : ℝ) ≤ (k+1 : ℕ) := by positivity
  nlinarith [mul_nonneg hk (show 0 ≤ t - Real.artanh c - ε by linarith)]

/-- The native field equals the absolutely convergent local series at every
strictly interior height. -/
theorem boundaryCylinderPolePullback_eq_local_tsum {c t : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c < t)
    (v : AddCircle (2*Real.pi)) (φ : ℝ) :
    boundaryCylinderPolePullback c v t φ = radialW t / (2*criticality c) +
      ∑' k : ℕ, boundaryPoleCoefficient c (k+1) t * Real.cos (((k+1 : ℕ) : ℝ) * φ) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨b,hb,hbound⟩ := boundaryPoleCoefficient_gap_majorant 0 hc hc1
    (show 0 < t - Real.artanh c by linarith)
  have hs : Summable (fun k : ℕ => boundaryPoleCoefficient c (k+1) t *
      Real.cos (((k+1 : ℕ) : ℝ) * φ)) := by
    apply Summable.of_norm_bounded hb
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    have hh := hbound k t (by linarith)
    simp only [iteratedDeriv_zero] at hh
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hh
  have hl := (tendsto_const_nhds (x := radialW t / (2*criticality c))).add hs.hasSum.tendsto_sum_nat
  have he : (fun N : ℕ => radialW t / (2*criticality c) +
      ∑ k ∈ Finset.range N, boundaryPoleCoefficient c (k+1) t * Real.cos (((k+1 : ℕ) : ℝ) * φ)) =
      (fun N => boundaryPolePartialSum c N t φ) := by
    funext N
    unfold boundaryPolePartialSum
    congr 1
  rw [he] at hl
  exact tendsto_nhds_unique (boundaryPolePartialSum_tendsto_actual hc0 hc1 v ht φ) hl

/-- Actual radial differentiation of the native field at any interior height. -/
theorem boundaryCylinderPolePullback_hasDerivAt_local {c t : ℝ}
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (ht : Real.artanh c < t)
    (v : AddCircle (2*Real.pi)) (φ : ℝ) :
    HasDerivAt (fun s => boundaryCylinderPolePullback c v s φ)
      ((1 - radialW t ^ 2) / (2*criticality c) +
        ∑' k : ℕ, deriv (boundaryPoleCoefficient c (k+1)) t *
          Real.cos (((k+1 : ℕ) : ℝ) * φ)) t := by
  let ε := (t - Real.artanh c) / 2
  have he : 0 < ε := by dsimp [ε]; linarith
  have ht' : Real.artanh c + ε < t := by dsimp [ε]; linarith
  obtain ⟨b,hb,hbound⟩ := boundaryPoleCoefficient_gap_majorant 1 hc hc1 he
  have hd (k : ℕ) (s : ℝ) := (boundaryPoleCoefficient_hasDerivAt c (k+1) s).mul_const
    (Real.cos (((k+1 : ℕ) : ℝ) * φ))
  have hs : Summable (fun k : ℕ => boundaryPoleCoefficient c (k+1) t *
      Real.cos (((k+1 : ℕ) : ℝ) * φ)) := by
    obtain ⟨a,ha,hab⟩ := boundaryPoleCoefficient_gap_majorant 0 hc hc1 he
    apply Summable.of_norm_bounded ha
    intro k
    rw [Real.norm_eq_abs, abs_mul]
    have hh := hab k t ht'.le
    simp only [iteratedDeriv_zero] at hh
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hh
  have hb' (k : ℕ) (s : ℝ) (h : s ∈ Ioi (Real.artanh c + ε)) :
      ‖deriv (boundaryPoleCoefficient c (k+1)) s * Real.cos (((k+1 : ℕ) : ℝ) * φ)‖ ≤ b k := by
    rw [Real.norm_eq_abs, abs_mul]
    have hh := hbound k s h.le
    simp only [iteratedDeriv_one] at hh
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hh
  have hh := hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioi
    (convex_Ioi (Real.artanh c + ε)).isPreconnected
    (g := fun k s => boundaryPoleCoefficient c (k+1) s * Real.cos (((k+1 : ℕ) : ℝ) * φ))
    (g' := fun k s => deriv (boundaryPoleCoefficient c (k+1)) s * Real.cos (((k+1 : ℕ) : ℝ) * φ))
    (fun k s _ => ((hd k s).congr_deriv (by rw [(boundaryPoleCoefficient_hasDerivAt c (k+1) s).deriv])))
    hb' ht' hs ht'
  have heq : (fun s => boundaryCylinderPolePullback c v s φ) =ᶠ[𝓝 t]
      (fun s => radialW s / (2*criticality c) + ∑' k : ℕ,
        boundaryPoleCoefficient c (k+1) s * Real.cos (((k+1 : ℕ) : ℝ) * φ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact boundaryCylinderPolePullback_eq_local_tsum hc hc1 hs v φ
  exact (((radialW_derivative t).div_const _).add hh).congr_of_eventuallyEq heq

end SteklovLean.Realization.Finite



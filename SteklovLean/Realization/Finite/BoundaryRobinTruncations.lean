module

public import SteklovLean.Realization.Finite.BoundaryPolePullback

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The ACTUAL positive cosine coefficient of the source boundary field. -/
def boundaryPoleCoefficient (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  -(greenDecayingMode c n t / greenModeNu c n)

theorem boundaryPoleCoefficient_hasDerivAt (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (boundaryPoleCoefficient c n)
      (-(deriv (greenDecayingMode c n) t / greenModeNu c n)) t := by
  exact ((greenDecayingMode_derivative c n t).div_const _).neg |>.congr_deriv
    (by rw [(greenDecayingMode_derivative c n t).deriv])


/-- The literal source truncation of P in centered angular coordinates. -/
def boundaryPolePartialSum (c : ℝ) (N : ℕ) (t θ : ℝ) : ℝ :=
  radialW t / (2 * criticality c) + ∑ n ∈ Finset.range N,
    boundaryPoleCoefficient c (n + 1) t * Real.cos (((n + 1 : ℕ) : ℝ) * θ)


/-- The literal truncations converge to the ACTUAL native boundary field
at every interior-height point. This ties the computed Robin truncations
to the source field, rather than to a freely chosen approximation. -/
theorem boundaryPolePartialSum_tendsto_actual {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) {t : ℝ} (ht : Real.artanh c < t) (φ : ℝ) :
    Tendsto (fun N => boundaryPolePartialSum c N t φ) atTop
      (𝓝 (boundaryCylinderPolePullback c ϑ t φ)) := by
  have hs := boundaryCylinderPoleField_modes_hasSum hc hc1 ϑ
    (poleAngularSlice (boundaryCylinderPoint c ϑ) ⟨t, ht.le⟩ (ne_of_gt ht) φ)
  dsimp only [poleAngularSlice, boundaryCylinderPoint] at hs
  have ha : (ϑ + (φ : AddCircle (2 * Real.pi)) : AddCircle (2 * Real.pi)) - ϑ =
      (φ : Real.Angle) := by abel
  rw [ha] at hs
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff] at hs
  change Tendsto (fun N => ∑ k ∈ Finset.range N,
    greenDecayingMode c (k + 1) t / greenModeNu c (k + 1) *
      Real.Angle.cos ((k + 1) • (φ : Real.Angle))) atTop
    (𝓝 ((-1 / 2 : ℝ) * greenAngleNonzeroSum c t (Real.artanh c) (φ : Real.Angle))) at hs
  simp_rw [angle_harmonic_cos_coe] at hs
  have hq : Tendsto (fun N => ∑ n ∈ Finset.range N,
      boundaryPoleCoefficient c (n + 1) t * Real.cos (((n + 1 : ℕ) : ℝ) * φ)) atTop
      (𝓝 ((1 / 2 : ℝ) * greenAngleNonzeroSum c t (Real.artanh c) (φ : Real.Angle))) := by
    have hneg := hs.neg
    have hhalf : -((-1 / 2 : ℝ) * greenAngleNonzeroSum c t (Real.artanh c) (φ : Real.Angle)) =
        (1 / 2 : ℝ) * greenAngleNonzeroSum c t (Real.artanh c) (φ : Real.Angle) := by ring
    rw [hhalf] at hneg
    convert hneg using 1
    funext N
    simp only [boundaryPoleCoefficient, neg_mul, Finset.sum_neg_distrib]
  rw [boundaryCylinderPolePullback_formula hc hc1 ϑ ht φ]
  exact tendsto_const_nhds.add hq

end SteklovLean.Realization.Finite



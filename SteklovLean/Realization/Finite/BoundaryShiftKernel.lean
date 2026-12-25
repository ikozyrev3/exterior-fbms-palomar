module

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import SteklovLean.Realization.Finite.CylinderGreenField

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Finset
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Literal source boundary kernel with NATURAL summation order.
No unconditional sum is used for this generally conditional Fourier series. -/
def boundaryShiftKernel (a theta : ℝ) : ℝ :=
  ∑'[SummationFilter.conditional ℕ] k : ℕ,
    -Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + a)

/-- The source indices both lie in the full permitted range a>-1. -/
theorem boundaryShiftKernel_indices {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    -1 < c - Real.sqrt (1 - c ^ 2) ∧ -1 < c + Real.sqrt (1 - c ^ 2) := by
  have hs : Real.sqrt (1 - c ^ 2) ≤ 1 := (Real.sqrt_le_one).mpr (by nlinarith)
  have hp := Real.sqrt_nonneg (1 - c ^ 2)
  constructor <;> linarith

/-- Exact partial fractions of the ORIGINAL decaying-mode boundary trace,
including exceptional n=1. Every original denominator is nonzero by proof. -/
theorem boundaryPoleCoefficient_partial_fractions {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    greenDecayingMode c n (Real.artanh c) / greenModeNu c n =
      (1 / 2 : ℝ) * (1 / ((n : ℝ) + (c - Real.sqrt (1 - c ^ 2))) +
        1 / ((n : ℝ) + (c + Real.sqrt (1 - c ^ 2)))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt (1 - c ^ 2) ≤ 1 := (Real.sqrt_le_one).mpr (by nlinarith)
  have hm : (n : ℝ) + (c - Real.sqrt (1 - c ^ 2)) ≠ 0 := by linarith
  have hp : (n : ℝ) + (c + Real.sqrt (1 - c ^ 2)) ≠ 0 := by nlinarith [Real.sqrt_nonneg (1 - c ^ 2)]
  have hsq := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by nlinarith)
  have hN : greenModeNu c n = ((n : ℝ) + (c - Real.sqrt (1 - c ^ 2))) *
      ((n : ℝ) + (c + Real.sqrt (1 - c ^ 2))) := by
    unfold greenModeNu criticality
    nlinarith
  rw [greenDecayingMode_boundary hc hc1, hN]
  field_simp
  ring

/-- Dirichlet convergence of the ACTUAL shifted Fourier series for EVERY
a>-1 away from its angular pole, in the original natural order. -/
theorem boundaryShiftKernel_summable {a theta : ℝ} (ha : -1 < a)
    (hphase : Complex.exp ((theta : ℂ) * Complex.I) ≠ 1) :
    Summable (fun k : ℕ => -Real.cos (((k + 1 : ℕ) : ℝ) * theta) /
      (((k + 1 : ℕ) : ℝ) + a)) (SummationFilter.conditional ℕ) := by
  have hweight : Antitone (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + a)) := by
    intro i j hij
    apply one_div_le_one_div_of_le
    · have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      push_cast
      linarith
    · have hij' : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 1
      linarith
  have hzero : Tendsto (fun k : ℕ => 1 / (((k + 1 : ℕ) : ℝ) + a)) atTop (𝓝 (0 : ℝ)) := by
    have hh := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 + a) (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one, add_assoc] using hh
  have hC := hweight.cauchySeq_series_mul_of_tendsto_zero_of_bounded hzero (cosine_partial_sums_bound hphase)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hC.neg
  refine ⟨l, ?_⟩
  change Tendsto (fun J : Finset ℕ => ∑ k ∈ J,
    -Real.cos (((k + 1 : ℕ) : ℝ) * theta) / (((k + 1 : ℕ) : ℝ) + a))
    (SummationFilter.conditional ℕ).filter (𝓝 l)
  rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  have he : (fun N : ℕ => -(∑ k ∈ range N, (1 / (((k + 1 : ℕ) : ℝ) + a)) •
      Real.cos (((k + 1 : ℕ) : ℝ) * theta))) =
      (fun N : ℕ => ∑ k ∈ range N, -Real.cos (((k + 1 : ℕ) : ℝ) * theta) /
        (((k + 1 : ℕ) : ℝ) + a)) := by
    funext N
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    simp only [smul_eq_mul]
    ring
  change Tendsto (fun N : ℕ => -(∑ k ∈ range N, (1 / (((k + 1 : ℕ) : ℝ) + a)) •
      Real.cos (((k + 1 : ℕ) : ℝ) * theta))) atTop (𝓝 l) at hl
  rwa [he] at hl

/-- Actual ordered HasSum, not a totalized tsum standing in for convergence. -/
theorem boundaryShiftKernel_hasSum {a theta : ℝ} (ha : -1 < a)
    (hphase : Complex.exp ((theta : ℂ) * Complex.I) ≠ 1) :
    HasSum (fun k : ℕ => -Real.cos (((k + 1 : ℕ) : ℝ) * theta) /
      (((k + 1 : ℕ) : ℝ) + a)) (boundaryShiftKernel a theta) (SummationFilter.conditional ℕ) :=
  (boundaryShiftKernel_summable ha hphase).hasSum

/-- Exact original logarithmic kernel at a=0, with actual conditional convergence. -/
theorem boundaryShiftKernel_zero {theta : ℝ}
    (hphase : Complex.exp ((theta : ℂ) * Complex.I) ≠ 1) :
    boundaryShiftKernel 0 theta = Real.log ‖1 - Complex.exp ((theta : ℂ) * Complex.I)‖ := by
  simpa only [boundaryShiftKernel, add_zero] using (hasSum_boundaryCosine_log hphase).tsum_eq

/-- The exact original averaged shifted boundary kernel, including its
constant Fourier mode. -/
def boundaryArticleKernel (c theta : ℝ) : ℝ :=
  c / (2 * criticality c) + (1 / 2 : ℝ) *
    (boundaryShiftKernel (c - Real.sqrt (1 - c ^ 2)) theta +
      boundaryShiftKernel (c + Real.sqrt (1 - c ^ 2)) theta)

/-- First clause of the source boundary-kernel lemma for the ACTUAL
native boundary pole field, at EVERY other point of the physical boundary.
The equality uses proved convergence of both shifted Fourier series. -/
theorem boundaryCylinderPoleField_eq_shiftKernel {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (v : AddCircle (2 * Real.pi))
    (q : {q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) // q ≠ boundaryCylinderPoint c v})
    (hq : (q.1.1 : ℝ) = Real.artanh c) :
    boundaryCylinderPoleField c v q =
      boundaryArticleKernel c (Real.Angle.toReal ((q.1.2 : Real.Angle) - (v : Real.Angle))) := by
  let phi := Real.Angle.toReal ((q.1.2 : Real.Angle) - (v : Real.Angle))
  have hangle : ((q.1.2 : Real.Angle) - (v : Real.Angle)) ≠ 0 := by
    intro he
    apply q.2
    apply Prod.ext
    · exact Subtype.ext hq
    · exact sub_eq_zero.mp he
  have hphase : Complex.exp ((phi : ℂ) * Complex.I) ≠ 1 := by
    apply angle_coe_ne_zero_implies_phase_ne_one
    simpa only [phi, Real.Angle.coe_toReal] using hangle
  obtain ⟨ha, hb⟩ := boundaryShiftKernel_indices hc hc1
  have hs := ((boundaryShiftKernel_hasSum ha hphase).add
    (boundaryShiftKernel_hasSum hb hphase)).mul_left (-1 / 2 : ℝ)
  have he : (fun k : ℕ => (greenDecayingMode c (k + 1) q.1.1 / greenModeNu c (k + 1)) *
      Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - (v : Real.Angle)))) =
      (fun k : ℕ => (-1 / 2 : ℝ) *
        (-Real.cos (((k + 1 : ℕ) : ℝ) * phi) / (((k + 1 : ℕ) : ℝ) + (c - Real.sqrt (1 - c ^ 2))) +
        -Real.cos (((k + 1 : ℕ) : ℝ) * phi) / (((k + 1 : ℕ) : ℝ) + (c + Real.sqrt (1 - c ^ 2))))) := by
    funext k
    have hcos : Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - (v : Real.Angle))) =
        Real.cos (((k + 1 : ℕ) : ℝ) * phi) := by
      simpa only [phi, Real.Angle.coe_toReal] using angle_harmonic_cos_coe phi (k + 1)
    rw [hq, boundaryPoleCoefficient_partial_fractions hc hc1 (by omega : 1 ≤ k + 1), hcos]
    simp only [div_eq_mul_inv]
    ring
  have hs' : HasSum (fun k : ℕ => (greenDecayingMode c (k + 1) q.1.1 / greenModeNu c (k + 1)) *
      Real.Angle.cos ((k + 1) • ((q.1.2 : Real.Angle) - (v : Real.Angle))))
      ((-1 / 2 : ℝ) * (boundaryShiftKernel (c - Real.sqrt (1 - c ^ 2)) phi +
        boundaryShiftKernel (c + Real.sqrt (1 - c ^ 2)) phi)) (SummationFilter.conditional ℕ) := by
    rw [he]
    exact hs
  unfold boundaryCylinderPoleField boundaryArticleKernel
  rw [hs'.tsum_eq, hq, radialW_boundary hc hc1]
  change c / (2 * criticality c) - (-1 / 2 : ℝ) *
    (boundaryShiftKernel (c - Real.sqrt (1 - c ^ 2)) phi + boundaryShiftKernel (c + Real.sqrt (1 - c ^ 2)) phi) = _
  ring

/-- Exact indices in the original c=4/5 example, with the genuine square root. -/
theorem boundaryShiftKernel_four_fifths_indices :
    (4 / 5 : ℝ) - Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 1 / 5 ∧
      (4 / 5 : ℝ) + Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 7 / 5 := by
  have hs : Real.sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    norm_num
  rw [hs]
  norm_num

/-- Exact source c=4/5 boundary-kernel example, including its constant mode.
Its concavity is a separate analytic assertion. -/
theorem boundaryArticleKernel_four_fifths (theta : ℝ) :
    boundaryArticleKernel (4 / 5) theta = -10 / 7 + (1 / 2 : ℝ) *
      (boundaryShiftKernel (1 / 5) theta + boundaryShiftKernel (7 / 5) theta) := by
  unfold boundaryArticleKernel
  rw [boundaryShiftKernel_four_fifths_indices.1, boundaryShiftKernel_four_fifths_indices.2]
  norm_num [criticality]

end SteklovLean.Realization.Finite



module

public import SteklovLean.Realization.Finite.BoundaryKernelDiagonalLimit
public import SteklovLean.Realization.Finite.BoundaryPoleRegularPart
public import SteklovLean.Realization.Finite.CriticalBackgroundLimits

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The original summable Green remainder on the boundary equals the
actual regular Fourier correction, even at the angular pole. -/
theorem greenPositiveRemainderSum_boundary_regular_correction {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (theta : ℝ) :
    greenPositiveRemainderSum c (Real.artanh c) (Real.artanh c) theta =
      (1/2 : ℝ)*(boundaryKernelRegularCorrection (c-Real.sqrt (1-c^2)) theta+
        boundaryKernelRegularCorrection (c+Real.sqrt (1-c^2)) theta) := by
  obtain ⟨hm,hp⟩ := boundaryShiftKernel_indices hc hc1
  unfold greenPositiveRemainderSum boundaryKernelRegularCorrection
  rw [← (boundaryKernelDiagonalTerm_summable hm theta).tsum_add
    (boundaryKernelDiagonalTerm_summable hp theta),← tsum_mul_left]
  apply tsum_congr
  intro k
  have hn : 1 ≤ k+1 := by omega
  have hnpos : (0 : ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  have hdm : ((k+1 : ℕ) : ℝ)+(c-Real.sqrt (1-c^2)) ≠ 0 := by
    have hk : (1 : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  have hdp : ((k+1 : ℕ) : ℝ)+(c+Real.sqrt (1-c^2)) ≠ 0 := by
    have hk : (1 : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  unfold greenFourierRemainder
  rw [robinGreenCoefficient_boundaryPole_positive hc hc1 hn le_rfl,neg_div,
    boundaryPoleCoefficient_partial_fractions hc hc1 hn]
  rw [show Real.artanh c+Real.artanh c-2*Real.artanh c=0 by ring]
  simp only [sub_self,abs_zero,mul_zero,Real.exp_zero]
  unfold boundaryKernelDiagonalTerm
  field_simp
  ring

/-- The canonical punctured article diagonal is EXACTLY the original native
self regular value after its original divergent zero mode is removed. -/
theorem boundaryCylinderPoleRegularPart_self_eq {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (v : AddCircle (2*Real.pi)) :
    boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v) =
      c/(2*criticality c)+boundaryArticleRegularDiagonal c := by
  unfold boundaryCylinderPoleRegularPart
  rw [cylinderPoleCoordinates_self,logarithmicPoleCorrection_zero]
  change radialW (Real.artanh c)/(2*criticality c)+
    greenPositiveRemainderSum c (Real.artanh c) (Real.artanh c) 0+0 = _
  rw [radialW_boundary hc hc1,greenPositiveRemainderSum_boundary_regular_correction hc hc1,
    boundaryArticleRegularDiagonal_eq hc hc1,add_zero]

/-- Quantitative decay of the ACTUAL boundary self regular term, uniformly
in every original native angular pole. No assigned singular value is used. -/
theorem criticalBoundaryRegularPart_self_linear_rate :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : AddCircle (2*Real.pi),
      |d*boundaryCylinderPoleRegularPart (realizationCriticalParameter d) v
        (boundaryCylinderPoint (realizationCriticalParameter d) v)-realizationCriticalParameter 0/2| ≤ A*d := by
  let B := |boundaryStarRegularDiagonal|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound : ∀ᶠ d : ℝ in 𝓝[>] 0,
      |boundaryArticleRegularDiagonal (realizationCriticalParameter d)| ≤ B := by
    exact (boundaryArticleRegularDiagonal_critical_limit.abs.eventually_lt_const
      (show |boundaryStarRegularDiagonal| < B by dsimp [B]; linarith)).mono (fun d hd => hd.le)
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hb hdpos hdhalf
  intro v
  have hd : 0 < d := hdpos
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)
  rw [boundaryCylinderPoleRegularPart_self_eq hc.1 hc.2,
    realizationCriticalParameter_criticality (show d ≤ 1 by linarith)]
  have he : d*(realizationCriticalParameter d/(2*d)+
      boundaryArticleRegularDiagonal (realizationCriticalParameter d))-realizationCriticalParameter 0/2 =
      (realizationCriticalParameter d-realizationCriticalParameter 0)/2+
        d*boundaryArticleRegularDiagonal (realizationCriticalParameter d) := by
    field_simp
    ring
  rw [he]
  have ha := abs_add_le ((realizationCriticalParameter d-realizationCriticalParameter 0)/2)
    (d*boundaryArticleRegularDiagonal (realizationCriticalParameter d))
  rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2),abs_mul,abs_of_pos hd] at ha
  have hp := realizationCriticalParameter_sub_zero_bound hd.le hdhalf.le
  have hh := mul_le_mul_of_nonneg_left hb hd.le
  nlinarith


end SteklovLean.Realization.Finite



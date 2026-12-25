module

public import SteklovLean.Realization.Analytic.FilledPeriodizedSeedResidual
public import SteklovLean.Realization.Analytic.VerticalPeriodizationSeparation
public import SteklovLean.Realization.Analytic.VerticalPeriodizationStrip

@[expose] public section

/-! The actual cutoff Poisson seed is linear in the complete circle data.
Its periodization is summable and uniformly bounded, including all choices
in the existing polar reconstruction. No regularity inside the holes is claimed. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_174deb6d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def holeCartesianSeedLinearMap (R : ℝ) (α : ℝ≥0) : CircleC2Jet α →ₗ[ℝ] (ℂ→ℝ) where
  toFun f := holeCartesianFixedCutoffComplexValue R f
  map_add' f g := by
    funext z
    change holeCartesianFixedCutoffComplexValue R (f+g) z=
      holeCartesianFixedCutoffComplexValue R f z+holeCartesianFixedCutoffComplexValue R g z
    unfold holeCartesianFixedCutoffComplexValue holeCartesianFixedCutoffValue polarScalarCartesian
    split_ifs
    · simp only [holeFixedCutoffValue,holeExteriorPoissonValue,logarithmicPoissonValue]
      change _*((circlePoissonFamily _) (f.val.1+g.val.1)) _=_
      rw [map_add]
      simp only [ContinuousMap.add_apply]
      ring
    · exact (zero_add _).symm
  map_smul' c f := by
    funext z
    change holeCartesianFixedCutoffComplexValue R (c • f) z=c*holeCartesianFixedCutoffComplexValue R f z
    unfold holeCartesianFixedCutoffComplexValue holeCartesianFixedCutoffValue polarScalarCartesian
    split_ifs
    · simp only [holeFixedCutoffValue,holeExteriorPoissonValue,logarithmicPoissonValue]
      change _*((circlePoissonFamily _) (c • f.val.1)) _=_
      rw [map_smul]
      simp only [ContinuousMap.smul_apply,smul_eq_mul]
      ring
    · exact (mul_zero c).symm

theorem abs_holeCartesianSeed_le (R : ℝ) {α : ℝ≥0} (f : CircleC2Jet α) (z : ℂ) :
    |holeCartesianFixedCutoffComplexValue R f z|≤filledRadialCutoffBound 0*‖f‖ := by
  unfold holeCartesianFixedCutoffComplexValue holeCartesianFixedCutoffValue polarScalarCartesian
  split_ifs with h
  · unfold holeFixedCutoffValue holeExteriorPoissonValue logarithmicPoissonValue
    rw [abs_mul]
    apply mul_le_mul (abs_filledRadialCutoffDerivative_le 0 _)
    · exact ((ContinuousMap.norm_coe_le_norm _ _).trans
        (norm_circlePoissonFamily_apply_le _ f.val.1)).trans (norm_fst_le f.val)
    · exact abs_nonneg _
    · exact filledRadialCutoffBound_nonneg 0
  · simpa only [abs_zero] using mul_nonneg (filledRadialCutoffBound_nonneg 0) (norm_nonneg f)

section
variable {d : ℝ} {α : ℝ≥0} (hd0 : FilledRange d) (hd : d≤1/2)
    (t : Ici (filledDoublingA d)) (θ0 R : ℝ)

def filledPhysicalQuotientSeedLinearMap : CircleC2Jet α →ₗ[ℝ]
    (FilledCylinder (filledDoublingA d)→ℝ) where
  toFun f := filledPhysicalQuotientSeed t θ0 R f
  map_add' f g := by
    funext p
    rcases p with ⟨s,φ⟩
    obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective φ
    change verticalPeriodization _ (holeCartesianSeedLinearMap R α (f+g)) _=_
    rw [map_add]
    unfold verticalPeriodization
    exact (vertical_periodization_summable
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) (filledDoublingScale_pos hd0 hd t.property))
      _ (fun z hz ↦ holeCartesianFixedCutoffComplexValue_zero f z hz) _).tsum_add
      (vertical_periodization_summable
        (mul_pos (mul_pos (by norm_num) Real.pi_pos) (filledDoublingScale_pos hd0 hd t.property))
        _ (fun z hz ↦ holeCartesianFixedCutoffComplexValue_zero g z hz) _)
  map_smul' c f := by
    funext p
    rcases p with ⟨s,φ⟩
    obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective φ
    change verticalPeriodization _ (holeCartesianSeedLinearMap R α (c • f)) _=_
    rw [map_smul]
    unfold verticalPeriodization
    exact tsum_mul_left

include hd0 hd in
theorem abs_filledPhysicalQuotientSeed_le (f : CircleC2Jet α)
    (p : FilledCylinder (filledDoublingA d)) :
    |filledPhysicalQuotientSeed t θ0 R f p|≤(4*filledRadialCutoffBound 0)*‖f‖ := by
  rcases p with ⟨s,φ⟩
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective φ
  exact (abs_verticalPeriodization_le (filledDoubling_physical_angular_period_ge_three hd0 hd t)
    _ (fun z hz ↦ holeCartesianFixedCutoffComplexValue_zero f z (by linarith))
    (abs_holeCartesianSeed_le R f) _).trans_eq (mul_assoc _ _ _).symm

def filledPhysicalQuotientSeedEvalCLM (p : FilledCylinder (filledDoublingA d)) :
    CircleC2Jet α →L[ℝ] ℝ :=
  ((LinearMap.proj p).comp (filledPhysicalQuotientSeedLinearMap hd0 hd t θ0 R)).mkContinuous
    (4*filledRadialCutoffBound 0) (fun f ↦ abs_filledPhysicalQuotientSeed_le hd0 hd t θ0 R f p)

end
end Steklov.Realization.Analytic

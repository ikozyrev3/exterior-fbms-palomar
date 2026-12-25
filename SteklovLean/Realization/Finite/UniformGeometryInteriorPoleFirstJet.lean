module

public import SteklovLean.Realization.Finite.UniformGeometryArticlePoleJets
public import SteklovLean.Realization.Finite.UniformGeometryGreenRegularity
public import SteklovLean.Realization.Finite.UniformGeometryLogPoleJets

@[expose] public section

/-! A native-gap first-jet estimate for the original interior pole field.
The singular logarithm is kept in its four independent article coordinates;
the source-rate error is the actual finite-parameter field error. -/

noncomputable section
set_option maxHeartbeats 600000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Relative target/source coordinates for the compactness-free physical
separation adapter. -/
def articlePoleTwoPointRelativeMap :
    ArticlePoleCoordinates →L[ℝ] ArticleRelativePoleCoordinates := {
  toLinearMap := {
    toFun := fun q => (q.1, q.2.1 - q.2.2)
    map_add' := by intro a b; ext <;> dsimp <;> ring
    map_smul' := by intro r a; ext <;> dsimp <;> ring
  }
  cont := by fun_prop
}


theorem interiorFlatLogTarget_eq_flatLogNormPole_add_articlePoleSmoothLogPart
    (q : ArticlePoleCoordinates)
    (hdiag : Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) ≠
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I)) :
    interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2 =
      flatLogNormPole (articlePoleRelativePlane q) + articlePoleSmoothLogPart q := by
  let w := articlePoleRelativeDisplacement q
  have hwExp : Complex.exp w ≠ 1 :=
    relativeComplexPoints_displacement_exp_ne_one q.1.1 q.1.2
      (q.2.1 - q.2.2)
      ((twoAngleComplexPoints_ne_iff_relative _ _ _ _).mp hdiag)
  have hw : w ≠ 0 := by
    intro h
    apply hwExp
    simp [h]
  have hdslope : dslope Complex.exp 0 w ≠ 0 := by
    intro h
    have hfactor : w * dslope Complex.exp 0 w = Complex.exp w - 1 := by
      simpa only [sub_zero, smul_eq_mul, Complex.exp_zero] using
        sub_smul_dslope Complex.exp 0 w
    rw [h, mul_zero] at hfactor
    apply hwExp
    exact sub_eq_zero.mp hfactor.symm
  have htarget := log_norm_exp_sub_exp hdiag
  have hdiff : ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) -
      ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I) = w := by
    dsimp [w, articlePoleRelativeDisplacement]
    push_cast
    ring
  rw [hdiff] at htarget
  have hcorr := exponentialLogCorrection_eq_log_difference hw hdslope
  have hnorm : ‖1 - Complex.exp w‖ = ‖Complex.exp w - 1‖ := norm_sub_rev _ _
  have hbase : interiorFlatLogTarget q.1.1 q.1.2 q.2.1 q.2.2 =
      flatLogNormPole (articlePoleRelativePlane q) + exponentialLogCorrection w := by
    have hflat : flatLogNormPole (articlePoleRelativePlane q) = Real.log ‖w‖ := by
      change Real.log ‖Complex.orthonormalBasisOneI.repr w‖ = _
      rw [LinearIsometryEquiv.norm_map]
    change Real.log ‖Complex.exp ((q.1.1 : ℂ) + (q.2.1 : ℂ) * Complex.I) -
      Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I)‖ -
      Real.log ‖Complex.exp ((q.1.2 : ℂ) + (q.2.2 : ℂ) * Complex.I)‖ = _
    rw [htarget]
    rw [hnorm] at hcorr
    change Real.log ‖Complex.exp w - 1‖ =
      flatLogNormPole (articlePoleRelativePlane q) + exponentialLogCorrection w
    rw [hflat]
    linear_combination hcorr
  have hsinch : poleSinch (articlePoleRelativeDisplacement q / 2) ≠ 0 := by
    exact poleSinch_ne_zero_of_exp_ne_one _ (by
      simpa [w, articlePoleRelativeDisplacement] using hwExp)
  rw [exponentialLogCorrection_eq_centered hsinch] at hbase
  have hre : (articlePoleRelativeDisplacement q).re = q.1.1 - q.1.2 := by
    simp [articlePoleRelativeDisplacement]
  have hcenter : poleCenteredLogCorrection (articlePoleRelativeDisplacement q) =
      smoothLogarithmicPoleCorrection (q.1.1 - q.1.2, q.2.1 - q.2.2) := by
    simp [smoothLogarithmicPoleCorrection, poleComplexCoordinates,
      articlePoleRelativeDisplacement]
  simpa [articlePoleSmoothLogPart, hre, hcenter] using hbase


end SteklovLean.Realization.Finite



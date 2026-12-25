module

public import SteklovLean.Realization.Analytic.FilledLocalPatchInterpolation
public import SteklovLean.Realization.Analytic.FilledNativeCorrectionC2Jet
public import SteklovLean.Realization.Analytic.Holder.ScaledForwardHolderCoefficient
public import SteklovLean.Realization.Analytic.HoleGlobalNativeStripPatchBound
public import SteklovLean.Realization.Analytic.HoleGlobalObservationCap
public import SteklovLean.Realization.Analytic.HoleNativePatchSmallness

@[expose] public section

/-! Genuine scaled C2,alpha norms of SAME true native Omega correction on ANY
finite native radial strip. The source and its scale are unchanged. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory

/-- The strip estimate for any number `N ≥ 0` in place of the norm of the datum. -/
theorem filledPeriodizedCorrection_global_native_strip_C2_bound_of_norm {d δ C R b h N : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (hN : 0≤N)
    (hR : 0<R) (hR1 : R≤1) {L : ℝ} (htrunc : t.val≤filledDoublingT d+L)
    (q : Source ℂ α) (hsupp : ∀ z, 4≤‖z‖ → values q z=0)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t θ0 q p)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hNorm : |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
      (‖values G‖+(nnHolderNorm α (values G) : ℝ)))
    (hqscaled : sourceScaledHolderNorm R q≤(holeResidualSharpCompactConstant α/R)*N)
    (hglobal : ∀ p : FilledCylinder (filledDoublingA d), |filledWeightedEndValue δ C U p|≤
      holeGlobalCorrectionValueBound α d t.val p.1.val R N)
    (D : Set (FilledCylinder (filledDoublingA d))) (hD : ∀ p∈D, p.1.val≤b)
    (hh : 0<h) (hhR : h≤R/4) :
    let E := filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le C U
    filledScaledPatchC2Norm h D E≤holeGlobalNativeStripPatchBound α δ L d t.val b R N := by
  let E := filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le C U
  let K0 := filledCorrectionPolynomialConstant α δ L*(1/|d|)^41
  let K := 8*filledOmegaC2JetBound*K0
  let J := K*holeResidualSharpCompactConstant α*R*N
  let A := max (holeGlobalCorrectionValueBound α d t.val
    (t.val+(|filledDoublingA d-t.val|+|b+1-t.val|)) R N) 0
  have hK0 : 0≤K0 := mul_nonneg (filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L) (by positivity)
  have hK : 0≤K := by dsimp only [K]; positivity [filledOmegaC2JetBound_nonneg]
  have hJ : 0≤J := by dsimp only [J]; positivity [holeResidualSharpCompactConstant_nonneg hα]
  have hS : 0≤sourceScaledHolderNorm R q := by rw [sourceScaledHolderNorm_eq]; positivity
  have hpoly := filledPeriodizedCorrection_polynomial_norm_bound hd0 hd hδ hδ1 hα1.le
    t htrunc θ0 hR hR1 q hsupp G hG U hNorm
  have hcn : |C|+16*‖U‖≤16*K0*sourceScaledHolderNorm R q/R^(α : ℝ) := by
    calc
      _ ≤ 16*(|C|+‖U‖) := by nlinarith [abs_nonneg C]
      _ ≤ 16*(K0*sourceScaledHolderNorm R q/R^(α : ℝ)) :=
        mul_le_mul_of_nonneg_left hpoly (by norm_num)
      _ = _ := by ring
  have hnorm : ‖E‖≤16*K*sourceScaledHolderNorm R q/R^(α : ℝ) := by
    calc
      _ ≤ 8*filledOmegaC2JetBound*(|C|+16*‖U‖) :=
        norm_filledNativeCorrectionC2Jet_le hd0.le hd hα1.le hδ.le hδ1.le C U
      _ ≤ 8*filledOmegaC2JetBound*(16*K0*sourceScaledHolderNorm R q/R^(α : ℝ)) :=
        mul_le_mul_of_nonneg_left hcn (by positivity [filledOmegaC2JetBound_nonneg])
      _ = _ := by dsimp only [K]; ring
  have hj := scaled_forward_holder_coefficient_bound hR hh.le hhR α.property
    (norm_nonneg E) hK hS hnorm hqscaled
  suffices hpatch : filledScaledPatchC2Norm h D E≤25*A+65*J by
    exact hpatch.trans_eq (by dsimp only [A,J,K,K0,holeGlobalNativeStripPatchBound]; ring)
  apply filledScaledPatchC2Norm_local_interpolation E D hh (le_max_right _ _) hJ _ hj
  intro p hp
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective p.2
  refine ⟨θ,hθ,?_⟩
  intro s hs hs' y hy
  have hdisp := observation_displacement_le_forward_strip_cap (t := t.val) s.property
    (show s.val≤b+2*h by linarith [hD p hp]) (show 2*h≤1 by linarith)
  have hv := (hglobal (s,(y : AddCircle (2*Real.pi)))).trans
    (holeGlobalCorrectionValueBound_mono_displacement hd0.le hd hα hR.le hN t hdisp)
  have hv0 : values (E.val 0) (s,(y : AddCircle (2*Real.pi)))=
      filledDoublingArticleOmega d (s.val,y)*filledWeightedEndValue δ C U (s,(y : AddCircle (2*Real.pi))) := by
    dsimp only [E,filledNativeCorrectionC2Jet]
    rw [filledC2JetProduct_value,filledOmegaC2Jet_value hd0.le hd hα1.le _ y]
    rfl
  change |values (E.val 0) (s,(y : AddCircle (2*Real.pi)))|≤A
  rw [hv0,abs_mul,abs_of_pos (filledDoublingArticleOmega_pos hd0.le hd (s.val,y))]
  have hbound := mul_le_mul_of_nonneg_right
    (filledDoublingArticleOmega_uniform_bounds hd0.le hd (s.val,y) s.property).2
    (abs_nonneg (filledWeightedEndValue δ C U (s,(y : AddCircle (2*Real.pi)))))
  rw [one_mul] at hbound
  exact hbound.trans (hv.trans (le_max_left _ _))

theorem filledPeriodizedCorrection_global_native_strip_C2_bound {d δ C R b h : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t : Ici (filledDoublingA d)) (θ0 : ℝ) (f : CircleC2Jet α)
    (hR : 0<R) (hR1 : R≤1) {L : ℝ} (htrunc : t.val≤filledDoublingT d+L)
    (q : Source ℂ α) (hsupp : ∀ z, 4≤‖z‖ → values q z=0)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t θ0 q p)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hNorm : |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
      (‖values G‖+(nnHolderNorm α (values G) : ℝ)))
    (hqscaled : sourceScaledHolderNorm R q≤(holeResidualSharpCompactConstant α/R)*‖f‖)
    (hglobal : ∀ p : FilledCylinder (filledDoublingA d), |filledWeightedEndValue δ C U p|≤
      holeGlobalCorrectionValueBound α d t.val p.1.val R ‖f‖)
    (D : Set (FilledCylinder (filledDoublingA d))) (hD : ∀ p∈D, p.1.val≤b)
    (hh : 0<h) (hhR : h≤R/4) :
    let E := filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le C U
    filledScaledPatchC2Norm h D E≤holeGlobalNativeStripPatchBound α δ L d t.val b R ‖f‖ :=
  filledPeriodizedCorrection_global_native_strip_C2_bound_of_norm hd0 hd hδ hδ1 hα hα1 t θ0 (norm_nonneg f)
    hR hR1 htrunc q hsupp G hG U hNorm hqscaled hglobal D hD hh hhR

end Steklov.Realization.Analytic

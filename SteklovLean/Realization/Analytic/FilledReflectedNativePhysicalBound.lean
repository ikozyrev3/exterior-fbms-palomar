module

public import SteklovLean.Realization.Analytic.FilledCorrectionEndPotentialBound
public import SteklovLean.Realization.Analytic.FilledCorrectionPolynomialNorm
public import SteklovLean.Realization.Analytic.FilledFoldedPhysicalPatch
public import SteklovLean.Realization.Analytic.FilledNativeShiftedNeumannJet
public import SteklovLean.Realization.Analytic.FilledPhysicalPatchRadius
public import SteklovLean.Realization.Analytic.FilledReflectedLocalInterpolation
public import SteklovLean.Realization.Analytic.Holder.ScaledForwardHolderCoefficient
public import SteklovLean.Realization.Analytic.PhysicalCentreForwardRectangle

@[expose] public section

/-! Original-source control of the SAME reflected native correction at a
boundary-centred cut; the auxiliary translation keeps the original scale. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory

theorem filledPeriodizedCorrection_reflected_native_physical_patch_bound {d δ C R Cq N M : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (t0 : Ici (filledDoublingA d)) (ht0 : t0.val=filledDoublingA d) (θ0 : ℝ)
    (q : Source ℂ α) (hint : Integrable (fun z : ℂ => |values q z|) volume)
    (hR : 0<R) (hCq : 0≤Cq) (hN : 0≤N)
    (hq : ∀ z, |values q z|≤(Cq/R)*N)
    (hsupp : ∀ z, 4≤‖z‖ → values q z=0)
    (hzero : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      2≤‖z‖ → values q z=0)
    (hmass : (∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      |values q z| ∂volume)≤M)
    (G : FilledCylinderSource (filledDoublingA d) α)
    (hG : ∀ p, values G p=Real.exp (δ*p.1.val)*filledNativeToCylinderFactor d p.1.val*
      filledPhysicalPeriodizedForcing t0 θ0 q p)
    (U : FilledC2HolderJet (filledDoublingA d) α)
    (hPDE : ∀ p, filledDoublingA d<p.1.val →
      filledWeightedEndJacobi δ C U p=filledNativeToCylinderFactor d p.1.val*
        filledPhysicalPeriodizedForcing t0 θ0 q p)
    (hRobin : ∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0)
    {L : ℝ} (htrunc : t0.val≤filledDoublingT d+L) (hR1 : R≤1)
    (hqscaled : sourceScaledHolderNorm R q≤(Cq/R)*N)
    (hNorm : |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*
      (‖values G‖+(nnHolderNorm α (values G) : ℝ)))
    (Z : Set (filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (filledDoublingA d+3,θ0)))
    (hZ : ∀ z∈Z, ‖z.val‖≤1) :
    let k := filledDoublingScale d t0.val
    let B := Real.pi*Cq*R*(3+|Real.log R|)*N+
      (1+|Real.log R|+Real.log (4+2*Real.pi*k))*M
    let H := 3*B+(|Real.log k|+Real.log 2)*M
    let A := (filledGreenStripMassCoefficient d (t0.val+8)*((12*Real.exp 8)*M)+
      2*((12*Real.exp 8)*H))/(2*Real.pi)
    let K := 8*filledOmegaC2JetBound*(filledCorrectionPolynomialConstant α δ L*(1/|d|)^41)
    let E := filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le C U
    filledPhysicalScaledPatchC2Norm d (filledDoublingScale_pos hd0.le hd t0.property)
      (filledDoublingA d+3,θ0) R Z
        (filledNativeShiftedNeumannJet hd0.le hd hα hα1.le hδ.le hδ1.le C U hRobin 3)≤
      512*(25*max A 0+130*(K*Cq*R*N)) := by
  let k := filledDoublingScale d t0.val
  let B := Real.pi*Cq*R*(3+|Real.log R|)*N+
    (1+|Real.log R|+Real.log (4+2*Real.pi*k))*M
  let H := 3*B+(|Real.log k|+Real.log 2)*M
  let A := (filledGreenStripMassCoefficient d (t0.val+8)*((12*Real.exp 8)*M)+
    2*((12*Real.exp 8)*H))/(2*Real.pi)
  let K := 8*filledOmegaC2JetBound*(filledCorrectionPolynomialConstant α δ L*(1/|d|)^41)
  let E := filledNativeCorrectionC2Jet hd0.le hd hα1.le hδ.le hδ1.le C U
  let h := R/(8*k)
  let K0 := filledCorrectionPolynomialConstant α δ L*(1/|d|)^41
  have hk : 0<k := filledDoublingScale_pos hd0.le hd t0.property
  have hklo : 1/2≤k := (filledDoublingC_lower hd).trans (filledDoublingScale_lower hd0.le hd t0.property)
  have hh : 0<h := div_pos hR (by positivity : 0<8*k)
  have hstep : h≤R/4 := by
    apply (div_le_iff₀ (by positivity : 0<8*k)).mpr
    nlinarith [mul_nonneg hR.le (by linarith : 0≤2*k-1)]
  have hsmall : 4*k*h≤1 := by
    have he : 4*k*h=R/2 := by dsimp only [h]; field_simp; ring
    rw [he]
    linarith
  have hΩ : 0≤filledOmegaC2JetBound := (norm_nonneg _).trans (norm_filledOmegaC2Jet_le hd0.le hd hα1.le)
  have hK0 : 0≤K0 := mul_nonneg (filledCorrectionPolynomialConstant_nonneg α hδ hδ1 L) (by positivity)
  have hK : 0≤K := by dsimp only [K]; positivity
  have hpoly : |C|+‖U‖≤K0*sourceScaledHolderNorm R q/R^(α : ℝ) :=
    filledPeriodizedCorrection_polynomial_norm_bound hd0 hd hδ hδ1 hα1.le t0 htrunc θ0 hR hR1 q hsupp G hG U hNorm
  have hcn : |C|+16*‖U‖≤16*K0*sourceScaledHolderNorm R q/R^(α : ℝ) := by
    calc
      _ ≤ 16*(|C|+‖U‖) := by nlinarith [abs_nonneg C]
      _ ≤ 16*(K0*sourceScaledHolderNorm R q/R^(α : ℝ)) := mul_le_mul_of_nonneg_left hpoly (by norm_num)
      _ = _ := by ring
  have hnorm : ‖E‖≤16*K*sourceScaledHolderNorm R q/R^(α : ℝ) := by
    calc
      _ ≤ 8*filledOmegaC2JetBound*(|C|+16*‖U‖) := norm_filledNativeCorrectionC2Jet_le hd0.le hd hα1.le hδ.le hδ1.le C U
      _ ≤ 8*filledOmegaC2JetBound*(16*K0*sourceScaledHolderNorm R q/R^(α : ℝ)) :=
        mul_le_mul_of_nonneg_left hcn (by positivity)
      _ = _ := by dsimp only [K,K0]; ring
  have hS : 0≤sourceScaledHolderNorm R q := by rw [sourceScaledHolderNorm_eq]; positivity
  have hjet := scaled_forward_holder_coefficient_bound hR hh.le hstep α.property (norm_nonneg E) hK hS hnorm hqscaled
  let D := filledDoublingPhysicalEndCylinderMap d k (filledDoublingA d+3,θ0) '' Z
  have hpatch : ∀ p∈D, ∃ θ : ℝ,
      (θ : AddCircle (2*Real.pi))=(filledShiftedFold (filledDoublingA d) 3 p).2 ∧
      ‖physicalCentreMeasureCoordinates k (t0.val,θ0)
        ((filledShiftedFold (filledDoublingA d) 3 p).1.val,θ)‖≤1 := by
    rw [ht0]
    exact filledShiftedFold_physical_patch d θ0 3 hk Z hZ

  have hrect : ∀ p∈D, ∃ θ : ℝ, (θ : AddCircle (2*Real.pi))=(filledShiftedFold (filledDoublingA d) 3 p).2 ∧
      ∀ s : Ici (filledDoublingA d), (filledShiftedFold (filledDoublingA d) 3 p).1.val≤s.val → s.val≤(filledShiftedFold (filledDoublingA d) 3 p).1.val+2*h →
        ∀ y∈Icc θ (θ+2*h), |values (E.val 0) (s,(y : AddCircle (2*Real.pi)))|≤max A 0 := by
    intro p hp
    obtain ⟨θ,hθ,hphys⟩ := hpatch p hp
    refine ⟨θ,hθ,?_⟩
    intro s hs hs' y hy
    have hx := physicalCentre_forward_rectangle_norm_le hk hh.le (t0.val,θ0) ((filledShiftedFold (filledDoublingA d) 3 p).1.val,θ) hphys hsmall ⟨hs,hs'⟩ hy
    have hX := physicalCentreCylinderProjection_coordinates hk.ne' (t0.val,θ0) (s.val,y)
    have hb := filledPeriodizedCorrection_near_value_bound hd0 hd hδ hδ1 hα hα1 t0 θ0 q hint
      hR hCq hN hq hsupp hzero hmass G hG U hPDE hRobin (s,(y : AddCircle (2*Real.pi)))
      (physicalCentreMeasureCoordinates k (t0.val,θ0) (s.val,y)) hx hX
    have hv : values (E.val 0) (s,(y : AddCircle (2*Real.pi)))=
        filledDoublingArticleOmega d (s.val,y)*filledWeightedEndValue δ C U (s,(y : AddCircle (2*Real.pi))) := by
      dsimp only [E,filledNativeCorrectionC2Jet]
      rw [filledC2JetProduct_value,filledOmegaC2Jet_value hd0.le hd hα1.le _ y]
      rfl
    rw [hv,abs_mul,abs_of_pos (filledDoublingArticleOmega_pos hd0.le hd (s.val,y))]
    have hbound := mul_le_mul_of_nonneg_right
      (filledDoublingArticleOmega_uniform_bounds hd0.le hd (s.val,y) s.property).2
      (abs_nonneg (filledWeightedEndValue δ C U (s,(y : AddCircle (2*Real.pi)))))
    rw [one_mul] at hbound
    exact hbound.trans (hb.trans (le_max_left A 0))
  have hNeumann := filledNativeCorrectionC2Jet_neumann hd0.le hd hα1.le hδ.le hδ1.le C U hRobin
  let F := filledShiftedNeumannJet hα E hNeumann 3
  have hb := filledShiftedNeumannJet_local_interpolation hα E hNeumann D hh (le_max_right A 0)
    (by positivity : 0≤K*Cq*R*N) hrect hjet
  have ht := filledPhysicalScaledPatchC2Norm_le d hk (by positivity : 0≤R/8)
    (filledDoublingA d+3,θ0) Z F
  rw [show (R/8)/k=h by dsimp only [h]; ring] at ht
  have hradius := filledPhysicalScaledPatchC2Norm_eight_le d hk (by positivity : 0≤R/8)
    (filledDoublingA d+3,θ0) hα1.le Z F
  rw [show 8*(R/8)=R by ring] at hradius
  exact hradius.trans (mul_le_mul_of_nonneg_left (ht.trans hb) (by norm_num : (0 : ℝ)≤512))

end Steklov.Realization.Analytic

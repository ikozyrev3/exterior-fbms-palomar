module

public import SteklovLean.Realization.Analytic.HalfExteriorLinearSourceExtension
public import SteklovLean.Realization.Analytic.HoleResidualExteriorScaledNorm
public import SteklovLean.Realization.Analytic.HoleResidualGlobalCompactSource
public import SteklovLean.Realization.Analytic.HoleResidualLocalScaledNorm
public import SteklovLean.Realization.Analytic.HoleResidualSharpCompactSource

@[expose] public section

/-! Actual boundary-centred residuals admit the explicit bounded linear
extension backend, with the SAME previously used sharp constant. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory
local instance localInstance_c660e926_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem boundary_exterior_domain_eq_halfClosedExterior {d k R : ℝ} (hk : 0<k)
    (base : ℝ×ℝ) (hbase : base.1=filledDoublingA d) :
    {z : ℂ | z∈filledDoublingComplexEndDomain d k base ∧ R≤‖z‖}=halfClosedExterior R := by
  ext z
  simp only [Set.mem_ofPred_eq,halfClosedExterior,mem_filledDoublingComplexEndDomain_iff hk,hbase,sub_self,mul_zero]

theorem half_linear_extension_sharp_scalar {C R N M : ℝ}
    (hC : 0≤C) (hR : 0<R) (hN : 0≤N) (hM : 2≤M) :
    4*(5*(C*R/R^2*N))≤((10*M*C)/R)*N := by
  have he : 4*(5*(C*R/R^2*N))=(20*C/R)*N := by field_simp [hR.ne']; ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ hN
  apply div_le_div_of_nonneg_right _ hR.le
  nlinarith only [mul_le_mul_of_nonneg_right hM hC]

theorem exists_holeResidualSharpCompactSource_half_linear_extension {d R : ℝ}
    (hd0 : FilledRange d) (hd : d≤1/2) (t : Ici (filledDoublingA d)) (θ0 : ℝ)
    (hcentre : t.val=filledDoublingA d) (hR : 0<R) (hR1 : R≤1)
    {α : ℝ≥0} (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : CircleC2Jet α) (hf : (∫ θ, f.val.1 θ ∂AddCircle.haarAddCircle)=0) :
    let S := filledDoublingComplexEndDomain d (filledDoublingScale d t.val) (t.val,θ0)
    ∃ e : Source (halfClosedExterior R) α,
      sourceScaledHolderNorm R e≤5*(holeGlobalMetricResidualConstant α*R/R^2*‖f‖) ∧
      let q := halfExteriorSourceExtensionCLM hR α e
      (∀ s : Icc R 1, ∀ x : {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val},
        values q x.val=
          values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
            (holeAnnularEndInclusion S (hR.trans_le s.property.1) x)) ∧
      (∀ z∈S, R<‖z‖ → values q z=holeGlobalResidualPointValue hd0 hd t θ0 R f z) ∧
      (∀ z∈S, 2≤‖z‖ → values q z=0) ∧
      (∀ z : ℂ, 4≤‖z‖ → values q z=0) ∧
      HasCompactSupport (fun z : ℂ => values q z) ∧
      sourceScaledHolderNorm R q≤(holeResidualSharpCompactConstant α/R)*‖f‖ ∧
      (∀ z : ℂ, |values q z|≤(holeResidualSharpCompactConstant α/R)*‖f‖) ∧
      (∀ s : Icc R 1, sourceScaledHolderNorm s.val (s.val^2 • sourceRestriction
        {z : ℂ | z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val} q)≤holeGlobalMetricResidualConstant α*R*‖f‖) ∧
      (∀ z : ℂ, 2≤‖z‖ → values q z=0) := by
  intro S
  obtain ⟨g,hg,hgnative,hgzero,hgout,hgcompact,hgn⟩ :=
    exists_holeResidualGlobalCompactSource hd0 hd t θ0 hR hR1 hα hα1 f hf
  have hk := filledDoublingScale_pos hd0 hd t.property
  have hD : {z : ℂ | z∈S ∧ R≤‖z‖}=halfClosedExterior R :=
    boundary_exterior_domain_eq_halfClosedExterior (R:=R) hk (t.val,θ0) hcentre
  let e := sourceRestriction (halfClosedExterior R) g
  have hen : sourceScaledHolderNorm R e≤5*(holeGlobalMetricResidualConstant α*R/R^2*‖f‖) := by
    change sourceScaledHolderNorm R (sourceRestriction (halfClosedExterior R) g)≤_
    rw [← hD]
    exact holeResidual_exterior_scaled_norm_le hd0 hd t θ0 hR hR1 hα hα1 f hf g hg hgzero
  let q := halfExteriorSourceExtensionCLM hR α e
  have he (z : ℂ) (hz : z∈S) (hzR : R≤‖z‖) : values q z=values g z := by
    let x : halfClosedExterior R := ⟨z,by rw [← hD]; exact ⟨hz,hzR⟩⟩
    exact halfExteriorSourceExtension_on_exterior hR e x
  have hezero : ∀ z : halfClosedExterior R, 2≤‖z.val‖ → values e z=0 := by
    intro z hz
    have hzS : z.val∈S := by
      have hzD : z.val∈{z : ℂ | z∈S ∧ R≤‖z‖} := by rw [hD]; exact z.property
      exact hzD.1
    exact hgzero z.val hzS hz
  have hzero2 : ∀ z : ℂ, 2≤‖z‖ → values q z=0 :=
    halfExteriorSourceExtension_zero_far hR (hR1.trans (by norm_num)) e hezero
  have htrace : ∀ s : Icc R 1, ∀ x : {z : ℂ // z∈S ∧ s.val≤‖z‖ ∧ ‖z‖≤2*s.val},
      values q x.val=values (holeGlobalUnnormalizedResidualSource hd0 hd t hR s.property.1 s.property.2 hα hα1 f hf)
        (holeAnnularEndInclusion S (hR.trans_le s.property.1) x) := by
    intro s x
    exact (he x.val x.property.1 (s.property.1.trans x.property.2.1)).trans (hg s x)
  have hsharp : sourceScaledHolderNorm R q≤(holeResidualSharpCompactConstant α/R)*‖f‖ := by
    have h := (scaledNorm_halfExteriorSourceExtension_le_four hR hα1.le e hR.le).trans
      (mul_le_mul_of_nonneg_left hen (by norm_num : (0 : ℝ)≤4))
    apply h.trans
    unfold holeResidualSharpCompactConstant
    exact half_linear_extension_sharp_scalar (holeGlobalMetricResidualConstant_nonneg hα) hR (norm_nonneg f) (le_max_left _ _)
  refine ⟨e,hen,htrace,?_,?_,?_,?_,hsharp,?_,?_,hzero2⟩
  · intro z hz hzR
    exact (he z hz hzR.le).trans (hgnative z hz hzR)
  · intro z hz hz2
    exact hzero2 z hz2
  · intro z hz4
    exact hzero2 z (by linarith only [hz4])
  · exact halfExteriorSourceExtension_hasCompactSupport hR (hR1.trans (by norm_num)) e hezero
  · intro z
    exact (abs_values_le_sourceScaledHolderNorm hR.le q z).trans hsharp
  · intro s
    exact holeResidual_annular_scaled_norm_le hd0 hd t θ0 hR s.property.1 s.property.2 hα hα1 f hf q (htrace s)

end Steklov.Realization.Analytic

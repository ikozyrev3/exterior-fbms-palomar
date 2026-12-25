module

public import SteklovLean.Realization.Analytic.FilledDoublingAreaIntegralBound
public import SteklovLean.Realization.Analytic.PhysicalCylinderSourcePotential
public import SteklovLean.Realization.Analytic.QuotientPeriodizedWeightedArea

@[expose] public section

/-! Numerical original-source control of the periodized quotient potential.
The centre-scale dependence is explicit and has not been declared uniform. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set MeasureTheory

theorem quotient_periodized_log_potential_bound {d : ℝ} {α : ℝ≥0}
    (hd0 : FilledRange d) (hd : d≤1/2) (t0 : Ici (filledDoublingA d)) (θ0 : ℝ)
    (q : Source ℂ α) (hint : Integrable (fun z : ℂ => |values q z|) volume)
    {R C N M : ℝ} (hR : 0<R) (hC : 0≤C) (hN : 0≤N)
    (hq : ∀ z, |values q z|≤(C/R)*N)
    (hsupp : ∀ z, 4≤‖z‖ → values q z=0)
    (hzero : ∀ z∈filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      2≤‖z‖ → values q z=0)
    (hmass : (∫ z in filledDoublingComplexEndDomain d (filledDoublingScale d t0.val) (t0.val,θ0),
      |values q z| ∂volume)≤M)
    (x : ℂ) (hx : ‖x‖≤2) :
    let k := filledDoublingScale d t0.val
    let X := physicalCentreCylinderProjection k (t0.val,θ0) x
    let K := physicalCylinderLogWeight k (t0.val,θ0) X
    let S := filledDoublingComplexEndDomain d k (t0.val,θ0)
    let B := Real.pi*C*R*(3+|Real.log R|)*N+
      (1+|Real.log R|+Real.log (4+2*Real.pi*k))*M
    let H := 3*B+(|Real.log k|+Real.log 2)*M
    IntegrableOn (fun z => K z*|values q z|) S
      (filledDoublingPhysicalAreaMeasure hd0 hd t0.val θ0) ∧
      (∫ p : ℝ×AddCircle (2*Real.pi), (filledDoublingScale d p.1)^2*|Real.log (dist X p)| *
        |physicalCentreQuotientPeriodization k (t0.val,θ0) (values q) p|
        ∂(volume.restrict (Ici (filledDoublingA d))).prod volume)≤(4*Real.exp 8)*H := by
  let k := filledDoublingScale d t0.val
  let X := physicalCentreCylinderProjection k (t0.val,θ0) x
  let K := physicalCylinderLogWeight k (t0.val,θ0) X
  let S := filledDoublingComplexEndDomain d k (t0.val,θ0)
  have hk : 0<k := filledDoublingScale_pos hd0 hd t0.property
  have hS : MeasurableSet S := by
    have he : S={z : ℂ | k*(filledDoublingA d-t0.val)≤z.re} :=
      Set.ext (fun z => mem_filledDoublingComplexEndDomain_iff hk (t0.val,θ0) z)
    rw [he]
    exact measurableSet_le measurable_const Complex.continuous_re.measurable
  obtain ⟨hiK,hK⟩ := physical_cylinder_log_source_potential_bound q hint hS hR hC hN hk
    (filledDoubling_physical_angular_period_ge_three hd0 hd t0) hq hzero hmass (t0.val,θ0) x hx
  have hmK : Measurable (fun z => K z*|values q z|) :=
    (measurable_physicalCylinderLogWeight k (t0.val,θ0) X).mul (values q).continuous.abs.measurable
  obtain ⟨hiA,hA⟩ := filledDoubling_area_integral_le_euclidean hd0 hd t0 θ0 hS
    (fun z => K z*|values q z|) hmK hiK
    (fun z hz => mul_nonneg (physicalCylinderLogWeight_nonneg k (t0.val,θ0) X z) (abs_nonneg _))
    (by intro z hz hz2; rw [hzero z hz hz2,abs_zero,mul_zero])
  refine ⟨hiA, ?_⟩
  have hQ := quotient_periodized_log_area_le hd0 hd t0 θ0 q hsupp X hiA
  have h := hQ.trans (mul_le_mul_of_nonneg_left
    (hA.trans (mul_le_mul_of_nonneg_left hK (Real.exp_pos 8).le)) (by norm_num : (0 : ℝ)≤4))
  simpa only [k,X,K,S,mul_assoc] using h

end Steklov.Realization.Analytic

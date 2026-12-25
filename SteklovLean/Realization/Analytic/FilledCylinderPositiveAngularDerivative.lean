module

public import SteklovLean.Realization.Analytic.FilledCylinderAngularDerivative
public import SteklovLean.Realization.Analytic.FilledCylinderHigherPositiveSum

@[expose] public section

/-! Actual all-positive-c higher Green synthesis; criticality is explicit.
All unchanged functions retain their original definitions. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_3e348563_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderHigherMode_frequency_weighted_bound_positive {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    Real.exp (δ*t)*(n : ℝ)*|filledCylinderHigherMode hα c d δ f sine n t|≤
      16*(‖f‖*(Real.pi/(n : ℝ))^(α : ℝ))/(n : ℝ) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have h := mul_le_mul_of_nonneg_left
    (filledCylinderHigherMode_weighted_bound_positive hα hc hcritical hδ hδ1 f sine n hn ht) hn0.le
  have heq : (n : ℝ)*(16*(‖f‖*(Real.pi/(n : ℝ))^(α : ℝ))/(n : ℝ)^2)=
      16*(‖f‖*(Real.pi/(n : ℝ))^(α : ℝ))/(n : ℝ) := by field_simp
  rw [heq] at h
  nlinarith only [h]

theorem filledCylinderAngularDerivativeTerm_bound_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (n : ℕ) (p : FilledCylinder a) :
    ‖filledCylinderAngularDerivativeTerm hα c d δ f n p‖≤filledCylinderDerivativeMajorant f n := by
  have hk : (0:ℝ)≤((n+2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h0 := filledCylinderHigherMode_frequency_weighted_bound_positive hα hc hcritical hδ hδ1 f false (n+2) (by omega) p.1.property
  have h1 := filledCylinderHigherMode_frequency_weighted_bound_positive hα hc hcritical hδ hδ1 f true (n+2) (by omega) p.1.property
  have hc0 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
    (show 0≤Real.exp (δ*p.1.val)*((n+2 : ℕ) : ℝ)*|filledCylinderHigherMode hα c d δ f false (n+2) p.1.val| by positivity)
  have hs0 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
    (show 0≤Real.exp (δ*p.1.val)*((n+2 : ℕ) : ℝ)*|filledCylinderHigherMode hα c d δ f true (n+2) p.1.val| by positivity)
  have ht := mul_le_mul_of_nonneg_left (abs_add_le
    (-((n+2 : ℕ) : ℝ)*filledCylinderHigherMode hα c d δ f false (n+2) p.1.val*circleSine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
    (((n+2 : ℕ) : ℝ)*filledCylinderHigherMode hα c d δ f true (n+2) p.1.val*circleCosine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2))
    (Real.exp_pos (δ*p.1.val)).le
  simp only [abs_mul,abs_neg,abs_of_nonneg hk] at ht
  rw [Real.norm_eq_abs,filledCylinderAngularDerivativeTerm,abs_mul,abs_of_pos (Real.exp_pos (δ*p.1.val))]
  unfold filledCylinderDerivativeMajorant
  have hp : 0≤(‖f‖*(Real.pi/((n+2 : ℕ) : ℝ))^(α : ℝ))/((n+2 : ℕ) : ℝ) := by positivity
  simp only [div_eq_mul_inv] at h0 h1 hp ⊢
  nlinarith only [h0,h1,hc0,hs0,ht,hp]

theorem continuous_filledCylinderAngularDerivativeTerm_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (n : ℕ) : Continuous (filledCylinderAngularDerivativeTerm hα c d δ f n) := by
  have hm (sine : Bool) : Continuous (fun t : Ici a => filledCylinderHigherMode hα c d δ f sine (n+2) t.val) := by
    apply continuousOn_iff_continuous_restrict.mp
    intro t ht
    exact (hasDerivWithinAt_filledCylinderHigherMode_positive hα hc hcritical hδ hδ1 f sine (n+2) (by omega) ht).continuousWithinAt
  have he : Continuous (fun p : FilledCylinder a => Real.exp (δ*p.1.val)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  exact he.mul (((continuous_const.mul ((hm false).comp continuous_fst)).mul
    ((continuous_circleSine _ _).comp continuous_snd)).add
    ((continuous_const.mul ((hm true).comp continuous_fst)).mul ((continuous_circleCosine _ _).comp continuous_snd)))


theorem continuous_filledCylinderAngularDerivativeSum_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) : Continuous (filledCylinderAngularDerivativeSum hα c d δ f) :=
  continuous_tsum (continuous_filledCylinderAngularDerivativeTerm_positive hα hc hcritical hδ hδ1 f)
    (summable_filledCylinderDerivativeMajorant hα f) (filledCylinderAngularDerivativeTerm_bound_positive hα hc hcritical hδ hδ1 f)

theorem hasDerivAt_filledCylinderAngularSum_positive {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 0<c) (hcritical : d=1-2*c^2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (t : Ici a) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => filledCylinderHigherWeightedSum hα c d δ f (t,(x : AddCircle (2*Real.pi))))
      (filledCylinderAngularDerivativeSum hα c d δ f (t,(θ : AddCircle (2*Real.pi)))) θ := by
  apply hasDerivAt_tsum (summable_filledCylinderDerivativeMajorant hα f)
    (fun n x => hasDerivAt_filledCylinderAngularTerm hα f n t x)
    (fun n x => filledCylinderAngularDerivativeTerm_bound_positive hα hc hcritical hδ hδ1 f n (t,(x : AddCircle (2*Real.pi))))
    (summable_filledCylinderHigherWeightedTerm_positive hα hc hcritical hδ hδ1 f (t,(0 : AddCircle (2*Real.pi)))) θ


end Steklov.Realization.Analytic

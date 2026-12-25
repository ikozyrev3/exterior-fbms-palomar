module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherModes
public import SteklovLean.Realization.Analytic.FilledHigherWeightedRegularity

@[expose] public section

/-! Uniformly convergent radial derivative series of actual weighted higher
Green modes, including the weight derivative. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_147e84cf_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

def filledCylinderWeightedModeDerivative {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (t : ℝ) : ℝ :=
  δ*(Real.exp (δ*t)*filledCylinderHigherMode hα c d δ f sine n t)+
    Real.exp (δ*t)*filledCylinderHigherModeDerivative hα c d δ f sine n t

theorem hasDerivWithinAt_filledCylinderWeightedMode {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    HasDerivWithinAt (fun x => Real.exp (δ*x)*filledCylinderHigherMode hα c d δ f sine n x)
      (filledCylinderWeightedModeDerivative hα c d δ f sine n t) (Ici a) t := by
  have he := ((Real.hasDerivAt_exp (δ*t)).comp t ((hasDerivAt_id t).const_mul δ)).hasDerivWithinAt (s := Ici a)
  apply (he.mul (hasDerivWithinAt_filledCylinderHigherMode hα hc hd hδ hδ1 f sine n hn ht)).congr_deriv
  unfold filledCylinderWeightedModeDerivative
  simp only [Function.comp_def]
  ring

theorem filledCylinderWeightedModeDerivative_bound {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    |filledCylinderWeightedModeDerivative hα c d δ f sine n t|≤
      65*(‖f‖*(Real.pi/(n : ℝ))^(α : ℝ))/(n : ℝ) := by
  exact filledHigherWeightedValue_derivative_bound (by exact_mod_cast hn) hc hd hδ hδ1 (by positivity) ht
    (continuous_filledCylinderModeSource hα δ f sine n)
    (fun s _ => filledCylinderModeSource_frequency_decay hα δ f sine n (by omega) s)

def filledCylinderRadialDerivativeTerm {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (n : ℕ) (p : FilledCylinder a) : ℝ :=
  filledCylinderWeightedModeDerivative hα c d δ f false (n+2) p.1.val*
    circleCosine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2+
  filledCylinderWeightedModeDerivative hα c d δ f true (n+2) p.1.val*
    circleSine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2

def filledCylinderDerivativeMajorant {a : ℝ} {α : ℝ≥0} (f : FilledCylinderSource a α) (n : ℕ) : ℝ :=
  130*(‖f‖*(Real.pi/((n+2 : ℕ) : ℝ))^(α : ℝ))/((n+2 : ℕ) : ℝ)

theorem summable_filledCylinderDerivativeMajorant {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) : Summable (filledCylinderDerivativeMajorant f) := by
  have hs : Summable (fun n : ℕ => 1/(n : ℝ)^(1+(α : ℝ))) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have heq : filledCylinderDerivativeMajorant f=fun n : ℕ =>
      (130*‖f‖*Real.pi^(α : ℝ))*(1/((n+2 : ℕ) : ℝ)^(1+(α : ℝ))) := by
    funext n
    unfold filledCylinderDerivativeMajorant
    rw [Real.div_rpow Real.pi_pos.le (by positivity),Real.rpow_add (by positivity),Real.rpow_one]
    field_simp
  rw [heq]
  exact ((summable_nat_add_iff 2).mpr hs).mul_left _

theorem filledCylinderRadialDerivativeTerm_bound {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (n : ℕ) (p : FilledCylinder a) :
    ‖filledCylinderRadialDerivativeTerm hα c d δ f n p‖≤filledCylinderDerivativeMajorant f n := by
  have h0 := filledCylinderWeightedModeDerivative_bound hα hc hd hδ hδ1 f false (n+2) (by omega) p.1.property
  have h1 := filledCylinderWeightedModeDerivative_bound hα hc hd hδ hδ1 f true (n+2) (by omega) p.1.property
  have hc0 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderWeightedModeDerivative hα c d δ f false (n+2) p.1.val))
  have hs0 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
    (abs_nonneg (filledCylinderWeightedModeDerivative hα c d δ f true (n+2) p.1.val))
  rw [Real.norm_eq_abs,filledCylinderRadialDerivativeTerm]
  have ht := abs_add_le
    (filledCylinderWeightedModeDerivative hα c d δ f false (n+2) p.1.val*circleCosine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
    (filledCylinderWeightedModeDerivative hα c d δ f true (n+2) p.1.val*circleSine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
  simp only [abs_mul] at ht
  unfold filledCylinderDerivativeMajorant
  simp only [div_eq_mul_inv] at h0 h1 ⊢
  nlinarith only [ht,hc0,hs0,h0,h1]

theorem continuous_filledCylinderRadialDerivativeTerm {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (n : ℕ) :
    Continuous (filledCylinderRadialDerivativeTerm hα c d δ f n) := by
  have hm (sine : Bool) : Continuous (fun t : Ici a => filledCylinderHigherMode hα c d δ f sine (n+2) t.val) :=
    continuousOn_iff_continuous_restrict.mp (fun t ht =>
      (hasDerivWithinAt_filledCylinderHigherMode hα hc hd hδ hδ1 f sine (n+2) (by omega) ht).continuousWithinAt)
  have hm' (sine : Bool) : Continuous (fun t : Ici a => filledCylinderHigherModeDerivative hα c d δ f sine (n+2) t.val) :=
    continuousOn_iff_continuous_restrict.mp (fun t ht =>
      (hasDerivWithinAt_filledCylinderHigherModeDerivative hα hc hd hδ hδ1 f sine (n+2) (by omega) ht).continuousWithinAt)
  have he : Continuous (fun t : Ici a => Real.exp (δ*t.val)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
  have hD (sine : Bool) : Continuous (fun t : Ici a => filledCylinderWeightedModeDerivative hα c d δ f sine (n+2) t.val) :=
    (continuous_const.mul (he.mul (hm sine))).add (he.mul (hm' sine))
  exact (((hD false).comp continuous_fst).mul ((continuous_circleCosine _ _).comp continuous_snd)).add
    (((hD true).comp continuous_fst).mul ((continuous_circleSine _ _).comp continuous_snd))

def filledCylinderRadialDerivativeSum {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (p : FilledCylinder a) : ℝ :=
  ∑' n, filledCylinderRadialDerivativeTerm hα c d δ f n p


theorem continuous_filledCylinderRadialDerivativeSum {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) : Continuous (filledCylinderRadialDerivativeSum hα c d δ f) :=
  continuous_tsum (continuous_filledCylinderRadialDerivativeTerm hα hc hd hδ hδ1 f)
    (summable_filledCylinderDerivativeMajorant hα f) (filledCylinderRadialDerivativeTerm_bound hα hc hd hδ hδ1 f)

end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Analytic.FilledCylinderHigherModes

@[expose] public section

/-! Uniform synthesis of actual weighted higher cosine/sine Green modes on
the full closed half-cylinder, with a source-derived summable majorant. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_6d3e764c_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderHigherMode_coarse_weighted_bound {a c d δ t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : 2≤n) (ht : a≤t) :
    Real.exp (δ*t)*|filledCylinderHigherMode hα c d δ f sine n t|≤32*‖f‖/(n : ℝ)^2 := by
  have h := filledHigherPotential_weighted_frequency_bound (k := (n : ℝ)) (by exact_mod_cast hn) hc hd hδ hδ1
    (show 0≤2*‖f‖ by positivity) ht (continuous_filledCylinderModeSource hα δ f sine n)
    (fun s _ => filledCylinderModeSource_decay hα δ f sine n s)
  simpa only [filledCylinderHigherMode,show (16:ℝ)*(2*‖f‖)=32*‖f‖ by ring] using h

def filledCylinderHigherWeightedTerm {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (n : ℕ) (p : FilledCylinder a) : ℝ :=
  Real.exp (δ*p.1.val)*(filledCylinderHigherMode hα c d δ f false (n+2) p.1.val*
    circleCosine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2+
    filledCylinderHigherMode hα c d δ f true (n+2) p.1.val*
    circleSine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)

def filledCylinderHigherMajorant {a : ℝ} {α : ℝ≥0} (f : FilledCylinderSource a α) (n : ℕ) : ℝ :=
  64*‖f‖*(1/((n+2 : ℕ) : ℝ)^2)

theorem filledCylinderHigherWeightedTerm_bound {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (n : ℕ) (p : FilledCylinder a) :
    ‖filledCylinderHigherWeightedTerm hα c d δ f n p‖≤filledCylinderHigherMajorant f n := by
  have h0 := filledCylinderHigherMode_coarse_weighted_bound hα hc hd hδ hδ1 f false (n+2) (by omega) p.1.property
  have h1 := filledCylinderHigherMode_coarse_weighted_bound hα hc hd hδ hδ1 f true (n+2) (by omega) p.1.property
  have hc0 := mul_le_mul_of_nonneg_left (abs_circleCosine_le_one (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
    (show 0≤Real.exp (δ*p.1.val)*|filledCylinderHigherMode hα c d δ f false (n+2) p.1.val| by positivity)
  have hs0 := mul_le_mul_of_nonneg_left (abs_circleSine_le_one (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
    (show 0≤Real.exp (δ*p.1.val)*|filledCylinderHigherMode hα c d δ f true (n+2) p.1.val| by positivity)
  have ht := mul_le_mul_of_nonneg_left (abs_add_le
    (filledCylinderHigherMode hα c d δ f false (n+2) p.1.val*circleCosine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2)
    (filledCylinderHigherMode hα c d δ f true (n+2) p.1.val*circleSine (2*Real.pi) ((n+2 : ℕ) : ℤ) p.2))
    (Real.exp_pos (δ*p.1.val)).le
  rw [Real.norm_eq_abs,filledCylinderHigherWeightedTerm,abs_mul,abs_of_pos (Real.exp_pos (δ*p.1.val))]
  simp only [abs_mul] at ht
  unfold filledCylinderHigherMajorant
  simp only [div_eq_mul_inv] at h0 h1 ⊢
  nlinarith only [h0,h1,hc0,hs0,ht]

theorem summable_filledCylinderHigherMajorant {a : ℝ} {α : ℝ≥0} (f : FilledCylinderSource a α) :
    Summable (filledCylinderHigherMajorant f) := by
  have hs : Summable (fun n : ℕ => 1/(n : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact ((summable_nat_add_iff 2).mpr hs).mul_left (64*‖f‖)

theorem continuous_filledCylinderHigherWeightedTerm {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (n : ℕ) :
    Continuous (filledCylinderHigherWeightedTerm hα c d δ f n) := by
  have hm (sine : Bool) : Continuous (fun t : Ici a => filledCylinderHigherMode hα c d δ f sine (n+2) t.val) := by
    apply continuousOn_iff_continuous_restrict.mp
    intro t ht
    exact (hasDerivWithinAt_filledCylinderHigherMode hα hc hd hδ hδ1 f sine (n+2) (by omega) ht).continuousWithinAt
  have he : Continuous (fun p : FilledCylinder a => Real.exp (δ*p.1.val)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
  exact he.mul (((hm false).comp continuous_fst).mul ((continuous_circleCosine _ _).comp continuous_snd) |>.add
    (((hm true).comp continuous_fst).mul ((continuous_circleSine _ _).comp continuous_snd)))

def filledCylinderHigherWeightedSum {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (c d δ : ℝ) (f : FilledCylinderSource a α) (p : FilledCylinder a) : ℝ :=
  ∑' n, filledCylinderHigherWeightedTerm hα c d δ f n p

theorem summable_filledCylinderHigherWeightedTerm {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    Summable (fun n => filledCylinderHigherWeightedTerm hα c d δ f n p) :=
  (summable_filledCylinderHigherMajorant f).of_norm_bounded
    (fun n => filledCylinderHigherWeightedTerm_bound hα hc hd hδ hδ1 f n p)


theorem continuous_filledCylinderHigherWeightedSum {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) : Continuous (filledCylinderHigherWeightedSum hα c d δ f) :=
  continuous_tsum (continuous_filledCylinderHigherWeightedTerm hα hc hd hδ hδ1 f)
    (summable_filledCylinderHigherMajorant f) (filledCylinderHigherWeightedTerm_bound hα hc hd hδ hδ1 f)

theorem filledCylinderHigherWeightedSum_bound {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    |filledCylinderHigherWeightedSum hα c d δ f p|≤∑' n, filledCylinderHigherMajorant f n :=
  tsum_of_norm_bounded (summable_filledCylinderHigherMajorant f).hasSum
    (fun n => filledCylinderHigherWeightedTerm_bound hα hc hd hδ hδ1 f n p)

end Steklov.Realization.Analytic

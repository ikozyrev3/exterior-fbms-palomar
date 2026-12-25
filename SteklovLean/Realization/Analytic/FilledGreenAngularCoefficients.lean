module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import SteklovLean.Realization.Analytic.FilledCylinderClosedContinuity
public import SteklovLean.Realization.Analytic.FilledCylinderHigherModes
public import SteklovLean.Realization.Analytic.FilledCylinderHolderReadings
public import SteklovLean.Realization.Analytic.FilledCylinderMeanSource
public import SteklovLean.Realization.Analytic.Holder.CirclePoissonModes

@[expose] public section

/-! Exact angular length-measure pairing with the existing physical source
and its actual modal coefficients. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set
local instance localInstance_82a0fd9e_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem circle_cosine_length_pairing (n : ℕ) (θ : AddCircle (2*Real.pi))
    (g : AddCircle (2*Real.pi) → ℝ) (hg : Continuous g) :
    (∫ φ, circleCosine (2*Real.pi) (n : ℤ) (θ-φ)*g φ ∂volume)=
      (2*Real.pi)*(circleCosine (2*Real.pi) (n : ℤ) θ*
        (∫ φ, circleCosine (2*Real.pi) (n : ℤ) φ*g φ ∂AddCircle.haarAddCircle)+
      circleSine (2*Real.pi) (n : ℤ) θ*
        (∫ φ, circleSine (2*Real.pi) (n : ℤ) φ*g φ ∂AddCircle.haarAddCircle)) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0≤2*Real.pi),smul_eq_mul]
  have hc : Integrable (fun φ => circleCosine (2*Real.pi) (n : ℤ) φ*g φ) AddCircle.haarAddCircle :=
    ((continuous_circleCosine (2*Real.pi) (n : ℤ)).mul hg).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hs : Integrable (fun φ => circleSine (2*Real.pi) (n : ℤ) φ*g φ) AddCircle.haarAddCircle :=
    ((continuous_circleSine (2*Real.pi) (n : ℤ)).mul hg).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have he : (fun φ => circleCosine (2*Real.pi) (n : ℤ) (θ-φ)*g φ)=
      fun φ => circleCosine (2*Real.pi) (n : ℤ) θ*(circleCosine (2*Real.pi) (n : ℤ) φ*g φ)+
        circleSine (2*Real.pi) (n : ℤ) θ*(circleSine (2*Real.pi) (n : ℤ) φ*g φ) := by
    funext φ
    rw [circleCosine_sub]
    ring
  rw [he,integral_add (hc.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul]

theorem filledCylinderPhysicalSource_cosine_length_pairing {a δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (n : ℕ)
    (s : ℝ) (θ : AddCircle (2*Real.pi)) :
    (∫ φ, circleCosine (2*Real.pi) (n : ℤ) (θ-φ)*filledCylinderPhysicalSource δ f s φ ∂volume)=
      Real.pi*(circleCosine (2*Real.pi) (n : ℤ) θ*filledCylinderModeSource hα δ f false n s+
        circleSine (2*Real.pi) (n : ℤ) θ*filledCylinderModeSource hα δ f true n s) := by
  have hg : Continuous (filledCylinderPhysicalSource δ f s) :=
    (continuous_filledCylinderPhysicalSource f).comp (continuous_const.prodMk continuous_id)
  rw [circle_cosine_length_pairing n θ _ hg,
    filledCylinderModeSource_eq_integral,filledCylinderModeSource_eq_integral]
  simp only [filledCircleWeight,Bool.false_eq_true,ite_false,ite_true]
  ring

theorem filledCylinderPhysicalSource_mean_length_pairing {a δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (s : ℝ) :
    (∫ φ, filledCylinderPhysicalSource δ f s φ ∂volume)=
      (2*Real.pi)*filledCylinderPhysicalMeanSource hα δ f s := by
  rw [AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity : 0≤2*Real.pi),smul_eq_mul,
    filledCylinderPhysicalMeanSource_eq_integral]

theorem filledCylinderPhysicalSource_strip_modal_pairing {a δ b : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (n : ℕ)
    (K : ℝ → ℝ) (hK : Continuous K) (θ : AddCircle (2*Real.pi)) :
    (∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      K p.1*circleCosine (2*Real.pi) (n : ℤ) (θ-p.2)*filledCylinderPhysicalSource δ f p.1 p.2
        ∂(volume : Measure ℝ).prod volume)=
      Real.pi*(circleCosine (2*Real.pi) (n : ℤ) θ*
        (∫ s in Icc a b, K s*filledCylinderModeSource hα δ f false n s)+
        circleSine (2*Real.pi) (n : ℤ) θ*
        (∫ s in Icc a b, K s*filledCylinderModeSource hα δ f true n s)) := by
  have hcont : Continuous (fun p : ℝ×AddCircle (2*Real.pi) =>
      K p.1*circleCosine (2*Real.pi) (n : ℤ) (θ-p.2)*filledCylinderPhysicalSource δ f p.1 p.2) :=
    (((hK.comp continuous_fst).mul ((continuous_circleCosine _ _).comp
      (continuous_const.sub continuous_snd))).mul (continuous_filledCylinderPhysicalSource f))
  have hi : IntegrableOn (fun p : ℝ×AddCircle (2*Real.pi) =>
      K p.1*circleCosine (2*Real.pi) (n : ℤ) (θ-p.2)*filledCylinderPhysicalSource δ f p.1 p.2)
      ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))))
      ((volume : Measure ℝ).prod volume) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  unfold IntegrableOn at hi
  rw [← Measure.restrict_prod_eq_prod_univ] at hi ⊢
  rw [integral_prod _ hi]
  have hinner (s : ℝ) :
      (∫ φ, K s*circleCosine (2*Real.pi) (n : ℤ) (θ-φ)*filledCylinderPhysicalSource δ f s φ ∂volume)=
        Real.pi*(circleCosine (2*Real.pi) (n : ℤ) θ*(K s*filledCylinderModeSource hα δ f false n s)+
          circleSine (2*Real.pi) (n : ℤ) θ*(K s*filledCylinderModeSource hα δ f true n s)) := by
    simp_rw [mul_assoc (K s)]
    rw [integral_const_mul,filledCylinderPhysicalSource_cosine_length_pairing hα f n s θ]
    ring
  simp_rw [hinner]
  have hc : IntegrableOn (fun s : ℝ => K s*filledCylinderModeSource hα δ f false n s) (Icc a b) :=
    (hK.mul (continuous_filledCylinderModeSource hα δ f false n)).continuousOn.integrableOn_Icc
  have hs : IntegrableOn (fun s : ℝ => K s*filledCylinderModeSource hα δ f true n s) (Icc a b) :=
    (hK.mul (continuous_filledCylinderModeSource hα δ f true n)).continuousOn.integrableOn_Icc
  rw [integral_const_mul,integral_add (hc.const_mul _) (hs.const_mul _),integral_const_mul,integral_const_mul]

theorem filledHigherGreen_strip_mode_source_pairing {a δ b k c d t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (n : ℕ)
    (θ : AddCircle (2*Real.pi)) :
    (∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      filledHigherGreen k c d a t p.1*circleCosine (2*Real.pi) (n : ℤ) (θ-p.2)*
        filledCylinderPhysicalSource δ f p.1 p.2 ∂(volume : Measure ℝ).prod volume)=
      Real.pi*(circleCosine (2*Real.pi) (n : ℤ) θ*
        (∫ s in Icc a b, filledHigherGreen k c d a t s*filledCylinderModeSource hα δ f false n s)+
        circleSine (2*Real.pi) (n : ℤ) θ*
        (∫ s in Icc a b, filledHigherGreen k c d a t s*filledCylinderModeSource hα δ f true n s)) :=
  filledCylinderPhysicalSource_strip_modal_pairing hα f n _
    ((continuous_filledHigherGreen k c d a t).congr (fun s => filledHigherGreen_symm k c d a s t)) θ

theorem filledCylinderModeSource_zero_of_physicalSource {a δ s : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ)
    (hz : ∀ φ, filledCylinderPhysicalSource δ f s φ=0) :
    filledCylinderModeSource hα δ f sine n s=0 := by
  rw [filledCylinderModeSource_eq_integral]
  simp_rw [hz,mul_zero]
  simp

theorem filledHigherPotential_eq_strip_integral_of_source_support {a δ b k c d t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ)
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ f s φ=0) :
    filledHigherPotential k c d a (filledCylinderModeSource hα δ f sine n) t=
      ∫ s in Icc a b, filledHigherGreen k c d a t s*filledCylinderModeSource hα δ f sine n s := by
  unfold filledHigherPotential
  rw [integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hs => hs.1)
  intro s hs
  have hbs : b<s := by
    by_contra hn
    exact hs.2 ⟨hs.1,le_of_not_gt hn⟩
  rw [filledCylinderModeSource_zero_of_physicalSource hα f sine n (hsupp s hbs),mul_zero]

theorem filledHigherGreen_strip_pairing_existing_modes {a δ b c d t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (n : ℕ)
    (θ : AddCircle (2*Real.pi))
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ f s φ=0) :
    (∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      filledHigherGreen (n : ℝ) c d a t p.1*circleCosine (2*Real.pi) (n : ℤ) (θ-p.2)*
        filledCylinderPhysicalSource δ f p.1 p.2 ∂(volume : Measure ℝ).prod volume)=
      Real.pi*(circleCosine (2*Real.pi) (n : ℤ) θ*filledCylinderHigherMode hα c d δ f false n t+
        circleSine (2*Real.pi) (n : ℤ) θ*filledCylinderHigherMode hα c d δ f true n t) := by
  rw [filledHigherGreen_strip_mode_source_pairing hα f n θ]
  unfold filledCylinderHigherMode
  rw [filledHigherPotential_eq_strip_integral_of_source_support hα f false n hsupp,
    filledHigherPotential_eq_strip_integral_of_source_support hα f true n hsupp]

end Steklov.Realization.Analytic

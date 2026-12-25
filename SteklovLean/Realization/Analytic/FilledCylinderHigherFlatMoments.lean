module

public import SteklovLean.Realization.Analytic.FilledCylinderFourierReading
public import SteklovLean.Realization.Analytic.FilledCylinderHigherFlatSource
public import SteklovLean.Realization.Analytic.NeckGlobalMomentFlatGreen

@[expose] public section

/-! Exact actual Fourier moments of the flat higher RHS, including the
normalization required by the whole-cylinder flat Green inverse. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Holder Neck MeasureTheory
local instance localInstance_2a8faa2f_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledCylinderHighSource_modeSource_higher {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (δ : ℝ) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (t : ℝ) :
    filledCylinderModeSource hα δ (filledCylinderHighSource hα hα1 f) sine (k+2) t=
      filledCylinderModeSource hα δ f sine (k+2) t := by
  have he : values (filledCylinderCoefficientSource hα (filledCylinderHighSource hα hα1 f) sine (k+2))
      (halfLineRetraction a t)=values (filledCylinderCoefficientSource hα f sine (k+2)) (halfLineRetraction a t) := by
    rw [filledCylinderCoefficientSource_fourierCoeff,filledCylinderCoefficientSource_fourierCoeff,
      filledCylinderHighSource_fourierCoeff]
    have hn : ¬(((k+2 : ℕ) : ℤ)=0 ∨ ((k+2 : ℕ) : ℤ)=1 ∨ ((k+2 : ℕ) : ℤ)= -1) := by omega
    simp only [hn,ite_false]
  unfold filledCylinderModeSource filledZeroSourceExtension
  rw [he]

theorem filledCylinderHigherWeightedSum_moment {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (k : ℕ) (t : Ici a) :
    2*(∫ θ, filledCircleWeight sine (k+2) θ*filledCylinderHigherWeightedSum hα c d δ f (t,θ)
      ∂AddCircle.haarAddCircle)=Real.exp (δ*t.val)*filledCylinderHigherMode hα c d δ f sine (k+2) t.val := by
  have hcirc := (continuous_filledCylinderHigherWeightedSum hα hc hd hδ hδ1 f).comp
    (continuous_const.prodMk continuous_id : Continuous (fun θ : AddCircle (2*Real.pi) => (t,θ)))
  have hm := angularMoment_fourierCoeff (2*Real.pi) hcirc sine ((k+2 : ℕ) : ℤ)
  have hp := filledCylinderHigherCoefficient_real_parts hα hc hd hδ hδ1 f t k
  have hm' : (∫ θ, filledCircleWeight sine (k+2) θ*filledCylinderHigherWeightedSum hα c d δ f (t,θ)
      ∂AddCircle.haarAddCircle)=if sine then -(filledCylinderHigherCoefficient hα c d δ f t ((k+2 : ℕ) : ℤ)).im
      else (filledCylinderHigherCoefficient hα c d δ f t ((k+2 : ℕ) : ℤ)).re := by
    cases sine <;> simpa only [angularMoment,realAngularMode,filledCircleWeight,
      Bool.false_eq_true,ite_false,ite_true,Function.comp_def,filledCylinderHigherCoefficient] using hm
  rw [hm']
  cases sine
  · exact hp.1
  · change 2*(-(filledCylinderHigherCoefficient hα c d δ f t ((k+2 : ℕ) : ℤ)).im)=_
    linarith only [hp.2]

theorem filledCylinderHigherFlatSource_coefficient_moment {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (n : ℕ) (t : Ici a) :
    values (filledCylinderCoefficientSource hα
      (filledCylinderHigherFlatSource hα hα1 hc hd ha hδ hδ1 f) sine n) t=
      filledCylinderModeSource hα δ (filledCylinderHighSource hα hα1 f) sine n t.val-
        (2*neckPotential t.val*Real.exp (-δ*t.val))*
          (2*∫ θ, filledCircleWeight sine n θ*filledCylinderHigherWeightedSum hα c d δ f (t,θ)
            ∂AddCircle.haarAddCircle) := by
  rw [filledCylinderCoefficientSource_values,filledCylinderModeSource_eq_integral]
  simp_rw [filledCylinderHigherFlatSource_values]
  have he : (fun θ => filledCircleWeight sine n θ*
      (filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) t.val θ-
        2*neckPotential t.val*(Real.exp (-δ*t.val)*filledCylinderHigherWeightedSum hα c d δ f (t,θ))))=
      (fun θ => filledCircleWeight sine n θ*filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) t.val θ)-
      (fun θ => (2*neckPotential t.val*Real.exp (-δ*t.val))*
        (filledCircleWeight sine n θ*filledCylinderHigherWeightedSum hα c d δ f (t,θ))) := by
    funext θ
    simp only [Pi.sub_apply]
    ring
  have hphys : Continuous (fun θ => filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) t.val θ) :=
    continuous_const.mul ((values (filledCylinderHighSource hα hα1 f)).continuous.comp (continuous_const.prodMk continuous_id))
  have hsum := (continuous_filledCylinderHigherWeightedSum hα hc hd hδ hδ1 f).comp
    (continuous_const.prodMk continuous_id : Continuous (fun θ : AddCircle (2*Real.pi) => (t,θ)))
  have hi0 : Integrable (fun θ => filledCircleWeight sine n θ*
      filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) t.val θ) AddCircle.haarAddCircle := ((continuous_filledCircleWeight sine n).mul hphys).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun θ => (2*neckPotential t.val*Real.exp (-δ*t.val))*
      (filledCircleWeight sine n θ*filledCylinderHigherWeightedSum hα c d δ f (t,θ))) AddCircle.haarAddCircle := (continuous_const.mul ((continuous_filledCircleWeight sine n).mul hsum)).integrable_of_hasCompactSupport
    (μ := AddCircle.haarAddCircle) (HasCompactSupport.of_compactSpace _)
  rw [he]
  change 2*(∫ θ, filledCircleWeight sine n θ*filledCylinderPhysicalSource δ (filledCylinderHighSource hα hα1 f) t.val θ-
    (2*neckPotential t.val*Real.exp (-δ*t.val))*(filledCircleWeight sine n θ*filledCylinderHigherWeightedSum hα c d δ f (t,θ))
    ∂AddCircle.haarAddCircle)=_
  rw [integral_sub hi0 hi1,integral_const_mul]
  ring

theorem filledCylinderHigherFlatSource_coefficient_higher {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (t : Ici a) :
    values (filledCylinderCoefficientSource hα
      (filledCylinderHigherFlatSource hα hα1 hc hd ha hδ hδ1 f) sine (k+2)) t=
      filledCylinderModeSource hα δ f sine (k+2) t.val-
        2*neckPotential t.val*filledCylinderHigherMode hα c d δ f sine (k+2) t.val := by
  rw [filledCylinderHigherFlatSource_coefficient_moment hα hα1 hc hd ha hδ hδ1 f sine (k+2) t,
    filledCylinderHighSource_modeSource_higher,filledCylinderHigherWeightedSum_moment hα hc hd hδ hδ1 f sine k t]
  have he : Real.exp (-δ*t.val)*Real.exp (δ*t.val)=1 := by
    rw [← Real.exp_add,show -δ*t.val+δ*t.val=0 by ring,Real.exp_zero]
  have hm := congrArg (fun x : ℝ => 2*neckPotential t.val*x*filledCylinderHigherMode hα c d δ f sine (k+2) t.val) he
  nlinarith only [hm]

theorem filledCylinderHigherFlatGlobalSource_moment_higher {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (k : ℕ) (t : Ici a) :
    2*globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
      sine ((k+2 : ℕ) : ℤ) t.val=
      filledCylinderModeSource hα δ f sine (k+2) t.val-
        2*neckPotential t.val*filledCylinderHigherMode hα c d δ f sine (k+2) t.val := by
  rw [← filledCylinderHigherFlatSource_coefficient_higher hα hα1 hc hd ha hδ hδ1 f sine k t,
    filledCylinderCoefficientSource_values]
  have hread : globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
      sine ((k+2 : ℕ) : ℤ) t.val=(∫ θ, filledCircleWeight sine (k+2) θ*
        values (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) (t.val,θ) ∂AddCircle.haarAddCircle) := by
    cases sine <;> rfl
  rw [hread]
  have heθ (θ : AddCircle (2*Real.pi)) :
      values (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f) (t.val,θ)=
      values (filledCylinderHigherFlatSource hα hα1 hc hd ha hδ hδ1 f) (t,θ) :=
    filledCylinderGlobalExtensionCLM_on_end _ (t,θ)
  simp_rw [heθ]

theorem filledCylinderHighSource_modeSource_low {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (δ : ℝ) (f : FilledCylinderSource a α)
    (sine : Bool) (n : ℕ) (hn : n<2) (t : ℝ) :
    filledCylinderModeSource hα δ (filledCylinderHighSource hα hα1 f) sine n t=0 := by
  have hlow : (n : ℤ)=0 ∨ (n : ℤ)=1 ∨ (n : ℤ)= -1 := by omega
  have he : values (filledCylinderCoefficientSource hα (filledCylinderHighSource hα hα1 f) sine n)
      (halfLineRetraction a t)=0 := by
    rw [filledCylinderCoefficientSource_fourierCoeff,filledCylinderHighSource_fourierCoeff]
    simp only [hlow,ite_true]
    cases sine <;> norm_num
  unfold filledCylinderModeSource filledZeroSourceExtension
  rw [he,mul_zero]

theorem filledCylinderHigherWeightedSum_moment_low {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hc : 1/2≤c) (hd : d≤1/2) (hδ : 0≤δ) (hδ1 : δ≤1)
    (f : FilledCylinderSource a α) (sine : Bool) (n : ℕ) (hn : n<2) (t : Ici a) :
    (∫ θ, filledCircleWeight sine n θ*filledCylinderHigherWeightedSum hα c d δ f (t,θ)
      ∂AddCircle.haarAddCircle)=0 := by
  have hcirc := (continuous_filledCylinderHigherWeightedSum hα hc hd hδ hδ1 f).comp
    (continuous_const.prodMk continuous_id : Continuous (fun θ : AddCircle (2*Real.pi) => (t,θ)))
  have hm := angularMoment_fourierCoeff (2*Real.pi) hcirc sine (n : ℤ)
  have hz' : filledCylinderHigherCoefficient hα c d δ f t (n : ℤ)=0 :=
    filledCylinderHigherCoefficient_low hα hc hd hδ hδ1 f t n hn
  unfold filledCylinderHigherCoefficient at hz'
  dsimp only [Function.comp_def] at hm
  rw [hz'] at hm
  cases sine <;> simpa only [angularMoment,realAngularMode,filledCircleWeight,
    Bool.false_eq_true,ite_false,ite_true,Complex.zero_re,Complex.zero_im,neg_zero] using hm

theorem filledCylinderHigherFlatSource_coefficient_low {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (n : ℕ) (hn : n<2) (t : Ici a) :
    values (filledCylinderCoefficientSource hα
      (filledCylinderHigherFlatSource hα hα1 hc hd ha hδ hδ1 f) sine n) t=0 := by
  rw [filledCylinderHigherFlatSource_coefficient_moment hα hα1 hc hd ha hδ hδ1 f sine n t,
    filledCylinderHighSource_modeSource_low hα hα1 δ f sine n hn,
    filledCylinderHigherWeightedSum_moment_low hα hc hd hδ hδ1 f sine n hn t]
  ring

theorem filledCylinderHigherFlatGlobalSource_moment_low {a c d δ : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (hc : 1/2≤c) (hd : d≤1/2)
    (ha : 0≤a) (hδ : 0≤δ) (hδ1 : δ≤1) (f : FilledCylinderSource a α)
    (sine : Bool) (n : ℕ) (hn : n<2) (t : ℝ) :
    globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
      sine (n : ℤ) t=0 := by
  have h := filledCylinderHigherFlatSource_coefficient_low hα hα1 hc hd ha hδ hδ1 f sine n hn (halfLineRetraction a t)
  rw [filledCylinderCoefficientSource_values] at h
  have hread : globalSourceMomentBounded (filledCylinderHigherFlatGlobalSource hα hα1 hc hd ha hδ hδ1 f)
      sine (n : ℤ) t=(∫ θ, filledCircleWeight sine n θ*
      values (filledCylinderHigherFlatSource hα hα1 hc hd ha hδ hδ1 f) (halfLineRetraction a t,θ) ∂AddCircle.haarAddCircle) := by
    cases sine <;> rfl
  rw [hread]
  linarith only [h]

end Steklov.Realization.Analytic

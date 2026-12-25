module

public import SteklovLean.Realization.Analytic.FilledCylinderLowModes
public import SteklovLean.Realization.Analytic.FilledGreenAngularCoefficients
public import SteklovLean.Realization.Analytic.FilledZeroGreenRepresentation

@[expose] public section

/-! The actual low Green terms pair with the existing zero/first components
of the genuine source solution, with the article length-measure factors. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

theorem filledCylinderPhysicalSource_strip_mean_pairing {a δ b : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (K : ℝ → ℝ) (hK : Continuous K) :
    (∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      K p.1*filledCylinderPhysicalSource δ f p.1 p.2 ∂(volume : Measure ℝ).prod volume)=
      (2*Real.pi)*(∫ s in Icc a b, K s*filledCylinderPhysicalMeanSource hα δ f s) := by
  have hcont : Continuous (fun p : ℝ×AddCircle (2*Real.pi) =>
      K p.1*filledCylinderPhysicalSource δ f p.1 p.2) :=
    (hK.comp continuous_fst).mul (continuous_filledCylinderPhysicalSource f)
  have hi : IntegrableOn (fun p : ℝ×AddCircle (2*Real.pi) =>
      K p.1*filledCylinderPhysicalSource δ f p.1 p.2)
      ((Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))) ((volume : Measure ℝ).prod volume) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  unfold IntegrableOn at hi
  rw [← Measure.restrict_prod_eq_prod_univ] at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [integral_const_mul,filledCylinderPhysicalSource_mean_length_pairing hα f]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s
  ring

theorem filledFirstPotential_eq_strip_integral_of_source_support {a δ b c t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (sine : Bool)
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ f s φ=0) :
    filledFirstPotential c a (filledCylinderModeSource hα δ f sine 1) t=
      ∫ s in Icc a b, filledFirstGreen c a t s*filledCylinderModeSource hα δ f sine 1 s := by
  unfold filledFirstPotential
  rw [integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hs => hs.1)
  intro s hs
  have hbs : b<s := by
    by_contra hn
    exact hs.2 ⟨hs.1,le_of_not_gt hn⟩
  rw [filledCylinderModeSource_zero_of_physicalSource hα f sine 1 (hsupp s hbs),mul_zero]

theorem filledFirstGreen_strip_pairing_existing_modes {a δ b c t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi))
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ f s φ=0) :
    (∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      filledFirstGreen c a t p.1*circleCosine (2*Real.pi) 1 (θ-p.2)*
        filledCylinderPhysicalSource δ f p.1 p.2 ∂(volume : Measure ℝ).prod volume)=
      Real.pi*(circleCosine (2*Real.pi) 1 θ*filledCylinderFirstMode hα c δ f false t+
        circleSine (2*Real.pi) 1 θ*filledCylinderFirstMode hα c δ f true t) := by
  have hp := filledCylinderPhysicalSource_strip_modal_pairing (δ := δ) (b := b) hα f 1
    (fun s => filledFirstGreen c a t s)
    ((continuous_filledFirstGreen c a t).congr (fun s => filledFirstGreen_symm c a s t)) θ
  norm_num only [Nat.cast_one] at hp
  rw [hp]
  unfold filledCylinderFirstMode
  rw [filledFirstPotential_eq_strip_integral_of_source_support hα f false hsupp,
    filledFirstPotential_eq_strip_integral_of_source_support hα f true hsupp]

theorem filledCylinderZeroMode_eq_strip_integral {a δ b c d t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (hd : d≠0) (hc : |c|≤1)
    (hδ : 0<δ) (htt : a≤t)
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ f s φ=0) :
    filledCylinderZeroMode hα c d δ f t=
      ∫ s in Icc a b, filledZeroGreen c d a t s*filledCylinderPhysicalMeanSource hα δ f s := by
  unfold filledCylinderZeroMode
  rw [← integral_filledZeroGreen_eq_candidate_of_decay hd hc hδ (norm_nonneg f) htt
    (continuous_filledCylinderPhysicalMeanSource hα δ f) (fun s _ => filledCylinderPhysicalMeanSource_decay hα δ f s)]
  rw [integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (fun _ hs => hs.1)
  intro s hs
  have hbs : b<s := by
    by_contra hn
    exact hs.2 ⟨hs.1,le_of_not_gt hn⟩
  rw [filledCylinderPhysicalMeanSource_eq_integral]
  simp_rw [hsupp s hbs]
  simp

theorem filledZeroGreen_strip_pairing_existing_mode {a δ b c d t : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (f : FilledCylinderSource a α) (hd : d≠0) (hc : |c|≤1)
    (hδ : 0<δ) (htt : a≤t)
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ f s φ=0) :
    (∫ p in (Icc a b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      filledZeroGreen c d a t p.1*filledCylinderPhysicalSource δ f p.1 p.2
        ∂(volume : Measure ℝ).prod volume)=
      (2*Real.pi)*filledCylinderZeroMode hα c d δ f t := by
  rw [filledCylinderPhysicalSource_strip_mean_pairing hα f _ (continuous_filledZeroGreen_source c d a t),
    ← filledCylinderZeroMode_eq_strip_integral hα f hd hc hδ htt hsupp]

end Steklov.Realization.Analytic

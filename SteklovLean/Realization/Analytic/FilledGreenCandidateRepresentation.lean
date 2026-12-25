module

public import SteklovLean.Realization.Analytic.FilledCylinderCompleteInverse
public import SteklovLean.Realization.Analytic.FilledDoublingZeroBounds
public import SteklovLean.Realization.Analytic.FilledGreenFourierL1
public import SteklovLean.Realization.Analytic.FilledGreenLowModePairing

@[expose] public section

/-! The existing filled-cylinder candidate equals the normalized full Green
integral for a genuine physical source with finite height support. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck MeasureTheory Set

theorem filledCylinderHigher_unweighted_sum {a : ℝ} {α : ℝ≥0}
    (hα : 0<(α : ℝ)) (c d δ : ℝ) (f : FilledCylinderSource a α) (p : FilledCylinder a) :
    Real.exp (-δ*p.1.val)*filledCylinderHigherWeightedSum hα c d δ f p=
      ∑' n : ℕ, (filledCylinderHigherMode hα c d δ f false (n+2) p.1.val*
        circleCosine (2*Real.pi) (n+2) p.2+
        filledCylinderHigherMode hα c d δ f true (n+2) p.1.val*circleSine (2*Real.pi) (n+2) p.2) := by
  unfold filledCylinderHigherWeightedSum
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold filledCylinderHigherWeightedTerm
  rw [← mul_assoc,← Real.exp_add]
  simp only [neg_mul,neg_add_cancel,Real.exp_zero,one_mul,Nat.cast_add,Nat.cast_ofNat]

theorem abs_filledCylinderPhysicalSource_le_source_norm {a δ s : ℝ} {α : ℝ≥0}
    (ha : 0≤a) (hδ : 0≤δ) (f : FilledCylinderSource a α) (hs : a≤s)
    (φ : AddCircle (2*Real.pi)) :
    |filledCylinderPhysicalSource δ f s φ|≤‖f‖ := by
  unfold filledCylinderPhysicalSource
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-δ*s)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [ha.trans hs])
  exact (mul_le_mul he (abs_values_le_norm f _) (abs_nonneg _) (by norm_num : (0 : ℝ)≤1)).trans_eq (one_mul _)

theorem filledDoublingCandidate_eq_green_strip_integral {d δ b : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hα : 0<(α : ℝ))
    (f : FilledCylinderSource (filledDoublingA d) α) (hb : filledDoublingA d≤b)
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ f s φ=0)
    (p : FilledCylinder (filledDoublingA d)) :
    (∫ x in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
      filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) p.1.val x.1 p.2 x.2*
        filledCylinderPhysicalSource δ f x.1 x.2 ∂(volume : Measure ℝ).prod volume)=
      filledCylinderCandidate hα (filledDoublingC d) d δ f p := by
  have hq := (continuous_filledCylinderPhysicalSource (δ := δ) f).measurable
  have hbound : ∀ x∈((Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi)))),
      |filledCylinderPhysicalSource δ f x.1 x.2|≤‖f‖ := by
    intro x hx
    exact abs_filledCylinderPhysicalSource_le_source_norm (filledDoublingA_nonneg hd) hδ.le f hx.1.1 x.2
  have hseries := filledDoublingGreen_convolution_fourier_expansion hd0 hd p.1.property hb
    (norm_nonneg f) p.2 (fun x => filledCylinderPhysicalSource δ f x.1 x.2) hq hbound
  dsimp only at hseries
  rw [filledZeroGreen_strip_pairing_existing_mode hα f hd0.ne'
    (abs_filledDoublingC_le_one hd0.le hd) hδ p.1.property hsupp,
    filledFirstGreen_strip_pairing_existing_modes hα f p.2 hsupp] at hseries
  have hhigh (n : ℕ) :
      (∫ x in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
        filledHigherGreen ((n+2 : ℕ) : ℝ) (filledDoublingC d) d (filledDoublingA d) p.1.val x.1*
          circleCosine (2*Real.pi) (n+2) (p.2-x.2)*filledCylinderPhysicalSource δ f x.1 x.2
            ∂(volume : Measure ℝ).prod volume)=
        Real.pi*(filledCylinderHigherMode hα (filledDoublingC d) d δ f false (n+2) p.1.val*
          circleCosine (2*Real.pi) (n+2) p.2+
          filledCylinderHigherMode hα (filledDoublingC d) d δ f true (n+2) p.1.val*
            circleSine (2*Real.pi) (n+2) p.2) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat,mul_comm] using
      (filledHigherGreen_strip_pairing_existing_modes (c := filledDoublingC d) (d := d)
        (t := p.1.val) hα f (n+2) p.2 hsupp)
  simp_rw [hhigh] at hseries
  rw [tsum_mul_left] at hseries
  rw [filledCylinderCandidate,filledCylinderHigher_unweighted_sum]
  rw [hseries]
  field_simp [Real.pi_ne_zero]
  ring

theorem exists_filledDoubling_inverse_green_representation {d δ b : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d≤1/2) (hδ : 0<δ) (hδ1 : δ<1)
    (hα : 0<(α : ℝ)) (hα1 : (α : ℝ)<1)
    (f : FilledCylinderSource (filledDoublingA d) α) (hb : filledDoublingA d≤b)
    (hsupp : ∀ s : ℝ, b<s → ∀ φ, filledCylinderPhysicalSource δ f s φ=0) :
    ∃ (C : ℝ) (U : FilledC2HolderJet (filledDoublingA d) α),
      (∀ p : FilledCylinder (filledDoublingA d), filledWeightedEndValue δ C U p=
        ∫ x in (Icc (filledDoublingA d) b)×ˢ(Set.univ : Set (AddCircle (2*Real.pi))),
          filledFullGreenKernel (filledDoublingC d) d (filledDoublingA d) p.1.val x.1 p.2 x.2*
            filledCylinderPhysicalSource δ f x.1 x.2 ∂(volume : Measure ℝ).prod volume) ∧
      (∀ p, filledDoublingA d<p.1.val →
        filledWeightedEndJacobi δ C U p=Real.exp (-δ*p.1.val)*values f p) ∧
      (∀ θ, filledWeightedEndRobin (filledDoublingC d) δ C U θ=0) ∧
      |C|+‖U‖≤filledCylinderCompleteC2Constant α δ*(1+|d|⁻¹)*‖f‖ := by
  obtain ⟨C,U,hv,heq,hr,hn,hclassic,hunique⟩ := exists_filledCylinder_complete_inverse
    hα hα1 (filledDoublingC_lower hd) (filledDoublingC_upper hd0.le) hd hd0.ne'
    (filledDoublingA_nonneg hd) hδ hδ1 (zeroField_filledDoublingA hd0.le hd)
    (filledDoubling_critical_relation hd) f
  refine ⟨C,U,?_,heq,hr,?_⟩
  · intro p
    rw [hv p,filledDoublingCandidate_eq_green_strip_integral hd0 hd hδ hα f hb hsupp p]
  · exact hn


end Steklov.Realization.Analytic

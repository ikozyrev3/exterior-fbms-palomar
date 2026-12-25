module

public import SteklovLean.Realization.Finite.GreenSineTests
public import SteklovLean.Realization.Finite.RobinGreenDistributionTests
public import SteklovLean.Realization.Finite.ZeroModeWeakTests

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology Distributions
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)

/-- Actual native-cylinder field off its pole, assigned zero at the single
pole solely for integration. No finite singular limit is asserted. -/
def interiorCylinderPoleFieldExtension (c : ℝ) (p : InteriorCylinderPole c)
    (q : HalfCylinder (Real.artanh c)) : ℝ := by
  classical
  exact if h : q = p.1 then 0 else interiorCylinderPoleField c p ⟨q, h⟩

/-- Angular pullback of that ACTUAL field, based at its native pole angle.
Outside the physical half-cylinder it is assigned zero. -/
def interiorCylinderPolePullback (c : ℝ) (p : InteriorCylinderPole c) (t φ : ℝ) : ℝ := by
  classical
  exact if ht : Real.artanh c ≤ t then
    interiorCylinderPoleFieldExtension c p (⟨t, ht⟩, p.1.2 + (φ : AddCircle (2 * Real.pi))) else 0

theorem interiorCylinderPolePullback_eq_slice {c : ℝ} (p : InteriorCylinderPole c)
    {t : ℝ} (ht : Real.artanh c ≤ t) (hne : t ≠ p.1.1) (φ : ℝ) :
    interiorCylinderPolePullback c p t φ =
      interiorCylinderPoleField c p (poleAngularSlice p.1 ⟨t, ht⟩ hne φ) := by
  have hq : (⟨t, ht⟩, p.1.2 + (φ : AddCircle (2 * Real.pi))) ≠ p.1 := by
    intro he
    exact hne (congrArg (fun q : HalfCylinder (Real.artanh c) => (q.1 : ℝ)) he)
  rw [interiorCylinderPolePullback, dite_eq_left ht, interiorCylinderPoleFieldExtension, dite_eq_right hq]
  rfl

theorem interiorCylinderPolePullback_periodic {c : ℝ} (p : InteriorCylinderPole c) (t : ℝ) :
    Function.Periodic (interiorCylinderPolePullback c p t) (2 * Real.pi) := by
  intro φ
  have hcircle : ((φ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (φ : AddCircle (2 * Real.pi)) := by
    change ((φ + 2 * Real.pi : ℝ) : Real.Angle) = (φ : Real.Angle)
    rw [Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  unfold interiorCylinderPolePullback
  split_ifs <;> simp only [hcircle]


/-- On each nonsingular physical circle the actual pullback is continuous;
its integrability is not inferred solely from a totalized integral. -/
theorem interiorCylinderPolePullback_continuous_angle {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) {t : ℝ} (ht : Real.artanh c ≤ t) (hne : t ≠ p.1.1) :
    Continuous (interiorCylinderPolePullback c p t) := by
  have he : interiorCylinderPolePullback c p t = fun φ : ℝ => interiorPoleZeroMode c p.1.1 t +
      greenAngleNonzeroSum c t p.1.1 (φ : Real.Angle) := by
    funext φ
    rw [interiorCylinderPolePullback_eq_slice p ht hne φ]
    dsimp only [interiorCylinderPoleField, poleAngularSlice, interiorPoleZeroMode]
    congr 1
    congr 1
    change (p.1.2 : AddCircle (2 * Real.pi)) + (φ : AddCircle (2 * Real.pi)) - p.1.2 = (φ : Real.Angle)
    abel
  rw [he]
  exact continuous_const.add (greenAngleNonzeroSum_continuous_real hc hc1 ht p.1.1.2 hne)

/-- The complete ACTUAL I_p, not just its coefficient or nonzero portion,
has the correct mass on every native separated positive cosine test. -/
theorem interiorCylinderPolePullback_cosine_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c) (n : ℕ)
    (ψ : 𝓓(⟨Ioi (Real.artanh c), isOpen_Ioi⟩, ℝ)) :
    IntegrableOn (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ *
        cylinderJacobi (fun r θ => ψ r * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) t φ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ *
        cylinderJacobi (fun r θ => ψ r * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) t φ) =
      2 * Real.pi * ψ p.1.1 := by
  have hneae : ∀ᵐ t : ℝ ∂volume, t ≠ (p.1.1 : ℝ) := by rw [ae_iff]; simp
  have he : (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ *
        cylinderJacobi (fun r θ => ψ r * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) t φ) =ᵐ[volume.restrict (Ioi (Real.artanh c))]
      (fun t : ℝ => (2 * Real.pi) * (robinGreenCoefficient c (n + 1) t p.1.1 *
        fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hneae] with t ht hne
    have ht0 : Real.artanh c ≤ t := ht.le
    calc
      _ = ∫ φ : ℝ in 0..2 * Real.pi,
          interiorCylinderPoleField c p (poleAngularSlice p.1 ⟨t, ht0⟩ hne φ) *
            cylinderJacobi (fun r θ => ψ r * Real.cos (((n + 1 : ℕ) : ℝ) * θ)) t φ := by
        apply intervalIntegral.integral_congr
        intro φ hφ
        exact congrArg₂ (fun a b : ℝ => a * b)
          (interiorCylinderPolePullback_eq_slice p ht0 hne φ) rfl
      _ = _ := interiorCylinderPoleField_cosine_operator_pairing hc hc1 p ⟨t, ht0⟩ hne n ψ
  have hi := ((robinGreenCoefficient_testFunction_integrable c (n + 1) p.1.1 ψ).const_mul
    (2 * Real.pi)).restrict (s := Ioi (Real.artanh c))
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  have hw := robinGreenCoefficient_testFunction_set_delta hc hc1 hd (n + 1) p.1.1 ψ
  rw [Distribution.delta_apply] at hw
  change (∫ t in Ioi (Real.artanh c), robinGreenCoefficient c (n + 1) t p.1.1 *
    fourierJacobi ((n + 1 : ℕ) : ℝ) ψ t) = ψ p.1.1 at hw
  rw [hw]

/-- Correct zero mass for every centered sine test of the actual full field. -/
theorem interiorCylinderPolePullback_sine_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (n : ℕ)
    (ψ : 𝓓(⟨Ioi (Real.artanh c), isOpen_Ioi⟩, ℝ)) :
    IntegrableOn (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ *
        cylinderJacobi (fun r θ => ψ r * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) t φ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ *
        cylinderJacobi (fun r θ => ψ r * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) t φ) = 0 := by
  have hneae : ∀ᵐ t : ℝ ∂volume, t ≠ (p.1.1 : ℝ) := by rw [ae_iff]; simp
  have he : (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ *
        cylinderJacobi (fun r θ => ψ r * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) t φ) =ᵐ[volume.restrict (Ioi (Real.artanh c))]
      (fun _ : ℝ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hneae] with t ht hne
    have ht0 : Real.artanh c ≤ t := ht.le
    calc
      _ = ∫ φ : ℝ in 0..2 * Real.pi,
          interiorCylinderPoleField c p (poleAngularSlice p.1 ⟨t, ht0⟩ hne φ) *
            cylinderJacobi (fun r θ => ψ r * Real.sin (((n + 1 : ℕ) : ℝ) * θ)) t φ := by
        apply intervalIntegral.integral_congr
        intro φ hφ
        exact congrArg₂ (fun a b : ℝ => a * b)
          (interiorCylinderPolePullback_eq_slice p ht0 hne φ) rfl
      _ = 0 := interiorCylinderPoleField_sine_operator_pairing hc hc1 p ⟨t, ht0⟩ hne n ψ
  have hi : Integrable (fun _ : ℝ => (0 : ℝ)) (volume.restrict (Ioi (Real.artanh c))) := integrable_zero _ _ _
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_zero]

/-- The radial test mass is 2πψ(p), including the actual homogeneous
subtraction in the COMPLETE source field. -/
theorem interiorCylinderPolePullback_zero_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (ψ : 𝓓(⟨Ioi (Real.artanh c), isOpen_Ioi⟩, ℝ)) :
    IntegrableOn (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ * cylinderJacobi (fun r _ => ψ r) t φ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ * cylinderJacobi (fun r _ => ψ r) t φ) =
      2 * Real.pi * ψ p.1.1 := by
  have hneae : ∀ᵐ t : ℝ ∂volume, t ≠ (p.1.1 : ℝ) := by rw [ae_iff]; simp
  have he : (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ * cylinderJacobi (fun r _ => ψ r) t φ) =ᵐ[volume.restrict (Ioi (Real.artanh c))]
      (fun t : ℝ => (2 * Real.pi) * (interiorPoleZeroMode c p.1.1 t * fourierJacobi 0 ψ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hneae] with t ht hne
    have ht0 : Real.artanh c ≤ t := ht.le
    calc
      _ = ∫ φ : ℝ in 0..2 * Real.pi,
          interiorCylinderPoleField c p (poleAngularSlice p.1 ⟨t, ht0⟩ hne φ) *
            cylinderJacobi (fun r _ => ψ r) t φ := by
        apply intervalIntegral.integral_congr
        intro φ hφ
        exact congrArg₂ (fun a b : ℝ => a * b)
          (interiorCylinderPolePullback_eq_slice p ht0 hne φ) rfl
      _ = _ := interiorCylinderPoleField_zero_operator_pairing hc hc1 p ⟨t, ht0⟩ hne ψ
  obtain ⟨hi, hw⟩ := interiorPoleZeroMode_test_delta hc hc1 hd p.1.1 ψ
  refine ⟨((hi.const_mul (2 * Real.pi)).restrict (s := Ioi (Real.artanh c))).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_const_mul]
  rw [Distribution.delta_apply] at hw
  change (∫ t in Ioi (Real.artanh c), interiorPoleZeroMode c p.1.1 t * fourierJacobi 0 ψ t) = ψ p.1.1 at hw
  rw [hw]

end SteklovLean.Realization.Finite



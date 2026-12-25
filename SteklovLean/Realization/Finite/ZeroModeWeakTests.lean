module

public import SteklovLean.Realization.Finite.CylinderJacobiTests

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory TopologicalSpace
open scoped Topology Distributions ContDiff
namespace SteklovLean.Realization.Finite

/-- Every actual smooth homogeneous solution annihilates all compact
radial tests. Compact support derives the boundary terms, rather than
requiring them as extra data from the caller. -/
theorem fourierJacobi_homogeneous_weak_zero (a : ℝ) {f ψ : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hODE : ∀ t, fourierJacobi a f t = 0)
    (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ) :
    (∫ t : ℝ, f t * fourierJacobi a ψ t) = 0 := by
  obtain ⟨R, hR, hsub⟩ := hcompact.isBounded.subset_ball_lt 1 (0 : ℝ)
  rw [Real.ball_eq_Ioo] at hsub
  simp only [zero_sub, zero_add] at hsub
  have hzero (t : ℝ) (ht : t ∉ Ioo (-R) R) : ψ t = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => ht (hsub h))
  have hdZero (t : ℝ) (ht : t ∉ Ioo (-R) R) : deriv ψ t = 0 :=
    deriv_of_notMem_tsupport (fun h => ht (hsub h))
  have hglobal : (∫ t : ℝ, f t * fourierJacobi a ψ t) =
      ∫ t in (-R)..R, f t * fourierJacobi a ψ t := by
    symm
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro t ht
    have hop : t ∈ support (fourierJacobi a ψ) := by
      intro he
      exact ht (by change f t * fourierJacobi a ψ t = 0; rw [he, mul_zero])
    have hs := hsub (fourierJacobi_support_subset a ψ hop)
    exact ⟨hs.1, hs.2.le⟩
  rw [hglobal, fourierJacobi_lagrange_integral a hf hψ hODE,
    hzero _ (by simp), hzero _ (by simp), hdZero _ (by simp), hdZero _ (by simp)]
  ring

/-- Exact zero-mode term of the original I_p, with the homogeneous
subtraction retained. -/
def interiorPoleZeroMode (c s t : ℝ) : ℝ :=
  robinGreenCoefficient c 0 t s - radialW s * upsilon c t / criticality c

theorem interiorPoleZeroMode_continuous (c s : ℝ) : Continuous (interiorPoleZeroMode c s) :=
  (robinGreenCoefficient_continuous_section c 0 s).sub
    ((continuous_const.mul (upsilon_contDiff c).continuous).div_const _)

theorem upsilon_compact_test_integral_zero (c : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ) :
    (∫ t : ℝ, upsilon c t * fourierJacobi 0 ψ t) = 0 := by
  apply fourierJacobi_homogeneous_weak_zero 0 (upsilon_contDiff c) _ hψ hcompact
  intro t
  simpa only [fourierJacobi, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] using upsilon_equation c t

/-- The actual homogeneous subtraction makes no change to the delta mass. -/
theorem interiorPoleZeroMode_weak_global {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (s : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ) :
    (∫ t : ℝ, interiorPoleZeroMode c s t * fourierJacobi 0 ψ t) = ψ s := by
  have hG := robinGreenCoefficient_test_integrable c 0 s hψ hcompact
  simp only [Nat.cast_zero] at hG
  have hU := fourierJacobi_testPair_integrable 0 (upsilon_contDiff c).continuous hψ hcompact
  have he : (fun t : ℝ => interiorPoleZeroMode c s t * fourierJacobi 0 ψ t) = fun t : ℝ =>
      robinGreenCoefficient c 0 t s * fourierJacobi 0 ψ t -
        (radialW s / criticality c) * (upsilon c t * fourierJacobi 0 ψ t) := by
    funext t
    dsimp only [interiorPoleZeroMode]
    ring
  rw [he, integral_sub hG (hU.const_mul _), integral_const_mul,
    upsilon_compact_test_integral_zero c hψ hcompact, mul_zero, sub_zero]
  simpa only [Nat.cast_zero] using robinGreenCoefficient_weak_global hc hc1 hd 0 s hψ hcompact

/-- Native test functions on ANY open radial domain, with the actual
restricted Lebesgue integral and pairing integrability. -/
theorem interiorPoleZeroMode_test_delta {Ω : Opens ℝ} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (s : ℝ) (ψ : 𝓓(Ω, ℝ)) :
    Integrable (fun t : ℝ => interiorPoleZeroMode c s t * fourierJacobi 0 ψ t) ∧
    (∫ t in (Ω : Set ℝ), interiorPoleZeroMode c s t * fourierJacobi 0 ψ t) =
      (Distribution.delta s : 𝓓'(Ω, ℝ)) ψ := by
  refine ⟨fourierJacobi_testPair_integrable 0 (interiorPoleZeroMode_continuous c s)
    ψ.contDiff ψ.hasCompactSupport, ?_⟩
  have hsupp : support (fun t : ℝ => interiorPoleZeroMode c s t * fourierJacobi 0 ψ t) ⊆ (Ω : Set ℝ) := by
    intro t ht
    apply ψ.tsupport_subset
    apply fourierJacobi_support_subset 0 ψ
    intro he
    exact ht (by change interiorPoleZeroMode c s t * fourierJacobi 0 ψ t = 0; rw [he, mul_zero])
  rw [← integral_indicator Ω.isOpen.measurableSet, Set.indicator_eq_self.2 hsupp, Distribution.delta_apply]
  exact interiorPoleZeroMode_weak_global hc hc1 hd s ψ.contDiff ψ.hasCompactSupport

theorem cylinderJacobi_radial_test (ψ : ℝ → ℝ) (t θ : ℝ) :
    cylinderJacobi (fun r _ => ψ r) t θ = fourierJacobi 0 ψ t := by
  simpa only [zero_mul, Real.cos_zero, mul_one] using cylinderJacobi_cosine_separation 0 ψ t θ

/-- The COMPLETE actual field has this zero angular projection; no zero
mode is substituted for the field by definition. -/
theorem interiorCylinderPoleField_zero_projection {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (t : Ici (Real.artanh c)) (hne : (t : ℝ) ≠ p.1.1) :
    (∫ φ : ℝ in 0..2 * Real.pi, interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ)) =
      (2 * Real.pi) * interiorPoleZeroMode c p.1.1 t := by
  have h := interiorCylinderPoleRotationalMean_eq_zero_mode hc hc1 p t hne
  unfold interiorCylinderPoleRotationalMean at h
  change (2 * Real.pi)⁻¹ * (∫ φ : ℝ in 0..2 * Real.pi,
    interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ)) = interiorPoleZeroMode c p.1.1 t at h
  have he := congrArg (fun x : ℝ => (2 * Real.pi) * x) h
  simpa only [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero),
    one_mul] using he

/-- Actual complete-field angular pairing with L applied to a radial test. -/
theorem interiorCylinderPoleField_zero_operator_pairing {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (t : Ici (Real.artanh c)) (hne : (t : ℝ) ≠ p.1.1) (ψ : ℝ → ℝ) :
    (∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPoleField c p (poleAngularSlice p.1 t hne φ) *
        cylinderJacobi (fun r _ => ψ r) t φ) =
      (2 * Real.pi) * (interiorPoleZeroMode c p.1.1 t * fourierJacobi 0 ψ t) := by
  simp_rw [cylinderJacobi_radial_test]
  rw [intervalIntegral.integral_mul_const, interiorCylinderPoleField_zero_projection hc hc1]
  ring

end SteklovLean.Realization.Finite



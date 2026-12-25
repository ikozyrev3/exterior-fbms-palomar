module

public import SteklovLean.Realization.Analytic.Holder.CirclePoissonUniform

@[expose] public section

/-! # The semigroup law for the actual Poisson operators, including radius one -/
noncomputable section
open scoped ComplexConjugate
namespace Steklov.Realization.Analytic.Holder
local instance localInstance_13bd4e2c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

@[simp] theorem circlePoissonFamily_one :
    circlePoissonFamily 1 = ContinuousLinearMap.id ℝ C(AddCircle (2 * Real.pi), ℝ) := by
  simp [circlePoissonFamily]

theorem circlePoissonFamily_pair {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (n : ℕ) (a b : ℝ) :
    circlePoissonFamily r
      ⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair _ _ _ _⟩ =
      (r^n) • (⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair _ _ _ _⟩ :
        C(AddCircle (2 * Real.pi), ℝ)) := by
  by_cases hr : r < 1
  · rw [circlePoissonFamily_eq hr0 hr]
    exact circlePoissonContinuousCLM_pair hr0 hr n a b
  · have he : r = 1 := le_antisymm hr1 (le_of_not_gt hr)
    simp [he]

/-- A real-linear continuous projection from complex continuous functions. -/
def circleComplexRealPartCLM :
    C(AddCircle (2 * Real.pi), ℂ) →L[ℝ] C(AddCircle (2 * Real.pi), ℝ) :=
  ({ toFun := circleComplexRealPart
     map_add' := by intro F G; ext θ; rfl
     map_smul' := by intro c F; ext θ; simp [circleComplexRealPart] } :
    C(AddCircle (2 * Real.pi), ℂ) →ₗ[ℝ] C(AddCircle (2 * Real.pi), ℝ)).mkContinuous 1
      (fun F => by simpa only [one_mul, LinearMap.coe_mk, AddHom.coe_mk] using! norm_circleComplexRealPart_le F)

theorem realPart_fourier_pair (c : ℂ) (n : ℕ) :
    circleComplexRealPart (c • (fourier (n : ℤ) : C(AddCircle (2 * Real.pi), ℂ))) =
      ⟨realCirclePair (2 * Real.pi) n c.re (-c.im), continuous_realCirclePair _ _ _ _⟩ := by
  ext θ
  change (c * fourier (n : ℤ) θ).re = realCirclePair (2 * Real.pi) n c.re (-c.im) θ
  simp only [Complex.mul_re, realCirclePair, circleCosine, circleSine]
  ring

theorem realPart_fourier_neg_pair (c : ℂ) (n : ℕ) :
    circleComplexRealPart (c • (fourier (-(n : ℤ)) : C(AddCircle (2 * Real.pi), ℂ))) =
      ⟨realCirclePair (2 * Real.pi) n c.re c.im, continuous_realCirclePair _ _ _ _⟩ := by
  ext θ
  change (c * fourier (-(n : ℤ)) θ).re = realCirclePair (2 * Real.pi) n c.re c.im θ
  rw [fourier_neg]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, realCirclePair, circleCosine, circleSine]
  ring

theorem semigroup_pair {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (n : ℕ) (a b : ℝ) :
    circlePoissonFamily r (circlePoissonFamily s
      ⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair _ _ _ _⟩) =
    circlePoissonFamily (r*s)
      ⟨realCirclePair (2 * Real.pi) n a b, continuous_realCirclePair _ _ _ _⟩ := by
  rw [circlePoissonFamily_pair hs0 hs1, map_smul, circlePoissonFamily_pair hr0 hr1,
    circlePoissonFamily_pair (mul_nonneg hr0 hs0) (by nlinarith), smul_smul, mul_pow]
  congr 1
  ring

theorem semigroup_polynomial {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (F : C(AddCircle (2 * Real.pi), ℂ))
    (hF : F ∈ Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))) (c : ℂ) :
    circlePoissonFamily r (circlePoissonFamily s (circleComplexRealPart (c • F))) =
      circlePoissonFamily (r*s) (circleComplexRealPart (c • F)) := by
  induction hF using Submodule.span_induction generalizing c with
  | mem F hF =>
      obtain ⟨n, rfl⟩ := hF
      obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [realPart_fourier_pair]
        exact semigroup_pair hr0 hr1 hs0 hs1 n c.re (-c.im)
      · rw [realPart_fourier_neg_pair]
        exact semigroup_pair hr0 hr1 hs0 hs1 n c.re c.im
  | zero =>
      have hz : circleComplexRealPart (c • (0 : C(AddCircle (2 * Real.pi), ℂ))) = 0 := by
        ext θ
        simp [circleComplexRealPart]
      simp only [hz, map_zero]
  | add F G hF hG ihF ihG =>
      have he : circleComplexRealPart (c • (F+G)) =
          circleComplexRealPart (c • F) + circleComplexRealPart (c • G) := by
        ext θ
        simp [circleComplexRealPart]
      rw [he, map_add, map_add, map_add, ihF c, ihG c]
  | smul a F hF ih =>
      simpa only [smul_smul] using ih (c*a)

/-- The genuine Poisson integrals compose by multiplication of radii for
every continuous input, with the actual boundary identity at radius one.
The extension from Fourier polynomials uses their proved density. -/
theorem circlePoissonFamily_semigroup {r s : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (F : C(AddCircle (2 * Real.pi), ℝ)) :
    circlePoissonFamily r (circlePoissonFamily s F) = circlePoissonFamily (r*s) F := by
  have hd : Dense (↑(Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))) :
      Set C(AddCircle (2 * Real.pi), ℂ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    rfl
  have hL : Continuous (fun G : C(AddCircle (2 * Real.pi), ℂ) =>
      circlePoissonFamily r (circlePoissonFamily s (circleComplexRealPartCLM G))) :=
    (circlePoissonFamily r).continuous.comp
      ((circlePoissonFamily s).continuous.comp circleComplexRealPartCLM.continuous)
  have hR : Continuous (fun G : C(AddCircle (2 * Real.pi), ℂ) =>
      circlePoissonFamily (r*s) (circleComplexRealPartCLM G)) :=
    (circlePoissonFamily (r*s)).continuous.comp circleComplexRealPartCLM.continuous
  have he : (fun G : C(AddCircle (2 * Real.pi), ℂ) =>
      circlePoissonFamily r (circlePoissonFamily s (circleComplexRealPartCLM G))) =
      (fun G : C(AddCircle (2 * Real.pi), ℂ) =>
      circlePoissonFamily (r*s) (circleComplexRealPartCLM G)) := by
    apply Continuous.ext_on hd hL hR
    intro G hG
    simpa only [one_smul] using! semigroup_polynomial hr0 hr1 hs0 hs1 G hG 1
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun θ => (F θ : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  exact congrFun he G

end Steklov.Realization.Analytic.Holder

module

public import SteklovLean.Realization.Finite.InteriorPolePullback

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology Distributions ContDiff
namespace SteklovLean.Realization.Finite

/-- Actual second derivatives commute with a finite smooth sum. -/
theorem second_deriv_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, ContDiff ℝ ∞ (f i)) (x : ℝ) :
    deriv (deriv (fun r => ∑ i ∈ S, f i r)) x = ∑ i ∈ S, deriv (deriv (f i)) x := by
  have hD : deriv (fun r => ∑ i ∈ S, f i r) = fun r => ∑ i ∈ S, deriv (f i) r := by
    funext r
    exact deriv_fun_sum (fun i hi => ((hf i hi).differentiable (by simp)) r)
  rw [hD]
  exact deriv_fun_sum (fun i hi =>
    (((contDiff_infty_iff_deriv.mp (hf i hi)).2).differentiable (by simp)) x)

theorem cylinderJacobi_finset_sum {ι : Type*} (S : Finset ι) (u : ι → ℝ → ℝ → ℝ)
    (hr : ∀ i ∈ S, ∀ θ, ContDiff ℝ ∞ (fun t => u i t θ))
    (hθ : ∀ i ∈ S, ∀ t, ContDiff ℝ ∞ (u i t)) (t θ : ℝ) :
    cylinderJacobi (fun r φ => ∑ i ∈ S, u i r φ) t θ = ∑ i ∈ S, cylinderJacobi (u i) t θ := by
  dsimp only [cylinderJacobi]
  rw [second_deriv_finset_sum S _ (fun i hi => hr i hi θ),
    second_deriv_finset_sum S _ (fun i hi => hθ i hi t)]
  simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- none means the radial mode; some(false,n) and some(true,n) are the
positive cosine and sine modes. Values are actual scalar functions. -/
def cylinderSeparatedTest (ψ : ℝ → ℝ) : Option (Bool × ℕ) → ℝ → ℝ → ℝ
  | none => fun t _ => ψ t
  | some (false, n) => fun t θ => ψ t * Real.cos (((n + 1 : ℕ) : ℝ) * θ)
  | some (true, n) => fun t θ => ψ t * Real.sin (((n + 1 : ℕ) : ℝ) * θ)

theorem cylinderSeparatedTest_radial_smooth {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (kind : Option (Bool × ℕ)) (θ : ℝ) :
    ContDiff ℝ ∞ (fun t => cylinderSeparatedTest ψ kind t θ) := by
  cases kind with
  | none => exact hψ
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b <;> exact hψ.mul contDiff_const

theorem cylinderSeparatedTest_angular_smooth (ψ : ℝ → ℝ)
    (kind : Option (Bool × ℕ)) (t : ℝ) :
    ContDiff ℝ ∞ (cylinderSeparatedTest ψ kind t) := by
  cases kind with
  | none => exact contDiff_const
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Every genuine separated native radial test has its actual complete
field pairing, outer integrability and the right point-mass normalization. -/
theorem interiorPole_separatedTest_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (ψ : 𝓓(⟨Ioi (Real.artanh c), isOpen_Ioi⟩, ℝ)) (kind : Option (Bool × ℕ)) :
    IntegrableOn (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ * cylinderJacobi (cylinderSeparatedTest ψ kind) t φ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ * cylinderJacobi (cylinderSeparatedTest ψ kind) t φ) =
        2 * Real.pi * cylinderSeparatedTest ψ kind p.1.1 0 := by
  cases kind with
  | none => exact interiorCylinderPolePullback_zero_delta hc hc1 hd p ψ
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b
    · simpa only [cylinderSeparatedTest, mul_zero, Real.cos_zero, mul_one] using
        interiorCylinderPolePullback_cosine_delta hc hc1 hd p n ψ
    · simpa only [cylinderSeparatedTest, mul_zero, Real.sin_zero] using
        interiorCylinderPolePullback_sine_delta hc hc1 p n ψ


theorem cylinderSeparatedTest_operator_continuous_angle (ψ : ℝ → ℝ)
    (kind : Option (Bool × ℕ)) (t : ℝ) :
    Continuous (fun θ => cylinderJacobi (cylinderSeparatedTest ψ kind) t θ) := by
  cases kind with
  | none =>
    change Continuous (fun θ => cylinderJacobi (fun r _ => ψ r) t θ)
    simp_rw [cylinderJacobi_radial_test]
    exact continuous_const
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b
    · change Continuous (fun θ => cylinderJacobi (fun r φ => ψ r * Real.cos (((n + 1 : ℕ) : ℝ) * φ)) t θ)
      simp_rw [cylinderJacobi_cosine_separation]
      exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    · change Continuous (fun θ => cylinderJacobi (fun r φ => ψ r * Real.sin (((n + 1 : ℕ) : ℝ) * φ)) t θ)
      simp_rw [cylinderJacobi_sine_separation]
      exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- Actual finite Fourier test, with independent radial functions in all modes. -/
def finiteCylinderTest {ι : Type*} (S : Finset ι) (ψ : ι → ℝ → ℝ)
    (kind : ι → Option (Bool × ℕ)) (t θ : ℝ) : ℝ :=
  ∑ i ∈ S, cylinderSeparatedTest (ψ i) (kind i) t θ

/-- The COMPLETE actual field obeys the expected point-mass identity on
EVERY finite Fourier test with native compact radial coefficients.
No assertion of density or arbitrary 2D tests is built into this theorem. -/
theorem interiorPole_finiteFourierTest_delta {ι : Type*} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c) (S : Finset ι)
    (ψ : ι → 𝓓(⟨Ioi (Real.artanh c), isOpen_Ioi⟩, ℝ)) (kind : ι → Option (Bool × ℕ)) :
    IntegrableOn (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ *
        cylinderJacobi (finiteCylinderTest S (fun i => (ψ i : ℝ → ℝ)) kind) t φ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ *
        cylinderJacobi (finiteCylinderTest S (fun i => (ψ i : ℝ → ℝ)) kind) t φ) =
      2 * Real.pi * finiteCylinderTest S (fun i => (ψ i : ℝ → ℝ)) kind p.1.1 0 := by
  let u : ι → ℝ → ℝ → ℝ := fun i => cylinderSeparatedTest (ψ i) (kind i)
  let F : ι → ℝ → ℝ := fun i t => ∫ φ : ℝ in 0..2 * Real.pi,
    interiorCylinderPolePullback c p t φ * cylinderJacobi (u i) t φ
  have hmass (i : ι) := interiorPole_separatedTest_delta hc hc1 hd p (ψ i) (kind i)
  have hr : ∀ i ∈ S, ∀ θ, ContDiff ℝ ∞ (fun t => u i t θ) :=
    fun i _ θ => cylinderSeparatedTest_radial_smooth (ψ i).contDiff (kind i) θ
  have hθ : ∀ i ∈ S, ∀ t, ContDiff ℝ ∞ (u i t) :=
    fun i _ t => cylinderSeparatedTest_angular_smooth (ψ i) (kind i) t
  have hneAE : ∀ᵐ t : ℝ ∂volume, t ≠ (p.1.1 : ℝ) := by rw [ae_iff]; simp
  have he : (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ *
        cylinderJacobi (finiteCylinderTest S (fun i => (ψ i : ℝ → ℝ)) kind) t φ) =ᵐ[volume.restrict (Ioi (Real.artanh c))]
      (fun t : ℝ => ∑ i ∈ S, F i t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hneAE] with t ht hne
    have hI : ∀ i ∈ S, IntervalIntegrable (fun φ =>
        interiorCylinderPolePullback c p t φ * cylinderJacobi (u i) t φ) volume 0 (2 * Real.pi) := by
      intro i hi
      exact ((interiorCylinderPolePullback_continuous_angle hc hc1 p ht.le hne).mul
        (cylinderSeparatedTest_operator_continuous_angle (ψ i) (kind i) t)).intervalIntegrable _ _
    have hint : (fun φ : ℝ => interiorCylinderPolePullback c p t φ *
        cylinderJacobi (finiteCylinderTest S (fun i => (ψ i : ℝ → ℝ)) kind) t φ) = fun φ : ℝ =>
          ∑ i ∈ S, interiorCylinderPolePullback c p t φ * cylinderJacobi (u i) t φ := by
      funext φ
      change interiorCylinderPolePullback c p t φ * cylinderJacobi (fun r θ => ∑ i ∈ S, u i r θ) t φ = _
      rw [cylinderJacobi_finset_sum S u hr hθ]
      exact Finset.mul_sum _ _ _
    rw [hint]
    exact intervalIntegral.integral_finsetSum hI
  have hi : Integrable (fun t : ℝ => ∑ i ∈ S, F i t) (volume.restrict (Ioi (Real.artanh c))) :=
    integrable_finsetSum S (fun i _ => (hmass i).1)
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_finsetSum S (fun i _ => (hmass i).1)]
  calc
    _ = ∑ i ∈ S, 2 * Real.pi * u i p.1.1 0 := Finset.sum_congr rfl (fun i _ => (hmass i).2)
    _ = _ := (Finset.mul_sum _ _ _).symm


theorem cylinderSeparatedTest_joint_smooth {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (kind : Option (Bool × ℕ)) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => cylinderSeparatedTest ψ kind x.1 x.2) := by
  cases kind with
  | none => exact hψ.comp contDiff_fst
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b
    · exact (hψ.comp contDiff_fst).mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))
    · exact (hψ.comp contDiff_fst).mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))


theorem finiteCylinderTest_joint_smooth {ι : Type*} (S : Finset ι) (ψ : ι → ℝ → ℝ)
    (kind : ι → Option (Bool × ℕ)) (hψ : ∀ i ∈ S, ContDiff ℝ ∞ (ψ i)) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => finiteCylinderTest S ψ kind x.1 x.2) := by
  exact ContDiff.sum (fun i hi => cylinderSeparatedTest_joint_smooth (hψ i hi) (kind i))


end SteklovLean.Realization.Finite



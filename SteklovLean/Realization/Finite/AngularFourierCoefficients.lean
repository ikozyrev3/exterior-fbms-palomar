module

public import SteklovLean.Realization.Finite.FiniteFourierTests
public import SteklovLean.Realization.Finite.SmoothAngularIntegral

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology Distributions ContDiff
namespace SteklovLean.Realization.Finite

/-- Exact source Fourier normalizations: mean 1/(2π), positive modes 1/π. -/
def angularFourierWeight : Option (Bool × ℕ) → ℝ → ℝ
  | none => fun _ => (2 * Real.pi)⁻¹
  | some (false, n) => fun θ => Real.pi⁻¹ * Real.cos (((n + 1 : ℕ) : ℝ) * θ)
  | some (true, n) => fun θ => Real.pi⁻¹ * Real.sin (((n + 1 : ℕ) : ℝ) * θ)

theorem angularFourierWeight_contDiff (kind : Option (Bool × ℕ)) :
    ContDiff ℝ ∞ (angularFourierWeight kind) := by
  cases kind with
  | none => exact contDiff_const
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b
    · exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
    · exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

/-- Actual Fourier coefficient, integrated over a full angular turn. -/
def angularFourierCoefficient (f : ℝ × ℝ → ℝ) (kind : Option (Bool × ℕ)) (t : ℝ) : ℝ :=
  ∫ θ in Icc 0 (2 * Real.pi), f (t, θ) * angularFourierWeight kind θ

theorem angularFourierCoefficient_contDiff {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (kind : Option (Bool × ℕ)) : ContDiff ℝ ∞ (angularFourierCoefficient f kind) :=
  smoothAngularIntegral_contDiff (hf.mul ((angularFourierWeight_contDiff kind).comp contDiff_snd)) _ _

/-- The actual coefficient cannot gain radial support under integration. -/
theorem angularFourierCoefficient_tsupport_subset (f : ℝ × ℝ → ℝ) (kind : Option (Bool × ℕ))
    {K : Set ℝ} (hK : IsClosed K) (hzero : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) :
    tsupport (angularFourierCoefficient f kind) ⊆ K := by
  apply closure_minimal _ hK
  intro t ht
  by_contra hnot
  have he : (fun θ : ℝ => f (t, θ) * angularFourierWeight kind θ) = fun _ : ℝ => 0 := by
    funext θ
    rw [hzero t hnot θ, zero_mul]
  apply ht
  unfold angularFourierCoefficient
  rw [he, integral_zero]

/-- Every Fourier coefficient is an ACTUAL native radial test; smoothness,
compactness and support containment are proved from the original test data. -/
def nativeAngularFourierCoefficient {T : ℝ} (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi T)
    (hzero : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) (kind : Option (Bool × ℕ)) :
    𝓓(⟨Ioi T, isOpen_Ioi⟩, ℝ) where
  toFun := angularFourierCoefficient f kind
  contDiff' := angularFourierCoefficient_contDiff hf kind
  hasCompactSupport' := hK.of_isClosed_subset (isClosed_tsupport _)
    (angularFourierCoefficient_tsupport_subset f kind hK.isClosed hzero)
  tsupport_subset' := (angularFourierCoefficient_tsupport_subset f kind hK.isClosed hzero).trans hKT

@[simp] theorem nativeAngularFourierCoefficient_apply {T : ℝ} (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi T)
    (hzero : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) (kind : Option (Bool × ℕ)) (t : ℝ) :
    nativeAngularFourierCoefficient f hf K hK hKT hzero kind t = angularFourierCoefficient f kind t := rfl

/-- A concrete finite set of modes, including the mean and both positive
harmonics through n=N. No approximating sequence is chosen by existence. -/
def angularFourierModes (N : ℕ) : Finset (Option (Bool × ℕ)) :=
  {none} ∪ ((Finset.range N).image (fun n => some (false, n)) ∪
    (Finset.range N).image (fun n => some (true, n)))

/-- The ACTUAL Fourier partial sum from the ACTUAL coefficient integrals. -/
def angularFourierPartialSum (f : ℝ × ℝ → ℝ) (N : ℕ) (t θ : ℝ) : ℝ :=
  finiteCylinderTest (angularFourierModes N) (angularFourierCoefficient f) id t θ

theorem angularFourierPartialSum_joint_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (N : ℕ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => angularFourierPartialSum f N x.1 x.2) :=
  finiteCylinderTest_joint_smooth _ _ _ (fun kind _ => angularFourierCoefficient_contDiff hf kind)


/-- Every concrete partial sum obeys the full actual field test identity.
Convergence of these sums to an arbitrary smooth test remains to be proved. -/
theorem interiorPole_angularFourierPartialSum_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (K : Set ℝ) (hK : IsCompact K)
    (hKT : K ⊆ Ioi (Real.artanh c)) (hzero : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) (N : ℕ) :
    IntegrableOn (fun t : ℝ => ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ * cylinderJacobi (angularFourierPartialSum f N) t φ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ φ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t φ * cylinderJacobi (angularFourierPartialSum f N) t φ) =
      2 * Real.pi * angularFourierPartialSum f N p.1.1 0 := by
  exact interiorPole_finiteFourierTest_delta hc hc1 hd p (angularFourierModes N)
    (nativeAngularFourierCoefficient f hf K hK hKT hzero) id


/-- Radial differentiation commutes with the ACTUAL Fourier coefficient
integral; no differentiability of the coefficient is assumed. -/
theorem angularFourierCoefficient_hasDerivAt {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (kind : Option (Bool × ℕ)) (t : ℝ) :
    HasDerivAt (angularFourierCoefficient f kind)
      (angularFourierCoefficient (radialPartial f) kind t) t := by
  let g : ℝ × ℝ → ℝ := fun x => f x * angularFourierWeight kind x.2
  have hg : ContDiff ℝ ∞ g := hf.mul ((angularFourierWeight_contDiff kind).comp contDiff_snd)
  have he : (fun θ : ℝ => radialPartial g (t, θ)) =
      fun θ : ℝ => radialPartial f (t, θ) * angularFourierWeight kind θ := by
    funext θ
    exact (radialPartial_hasDerivAt hg t θ).unique
      ((radialPartial_hasDerivAt hf t θ).mul_const (angularFourierWeight kind θ))
  have h := smoothAngularIntegral_hasDerivAt hg 0 (2 * Real.pi) t
  rw [he] at h
  exact h

theorem angularFourierCoefficient_deriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (kind : Option (Bool × ℕ)) :
    deriv (angularFourierCoefficient f kind) = angularFourierCoefficient (radialPartial f) kind := by
  funext t
  exact (angularFourierCoefficient_hasDerivAt hf kind t).deriv

theorem angularFourierCoefficient_second_deriv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (kind : Option (Bool × ℕ)) :
    deriv (deriv (angularFourierCoefficient f kind)) =
      angularFourierCoefficient (radialPartial (radialPartial f)) kind := by
  rw [angularFourierCoefficient_deriv hf kind,
    angularFourierCoefficient_deriv (radialPartial_contDiff hf) kind]

/-- ALL actual partial sums retain the SAME original radial compact
support, independently of the truncation order. -/
theorem angularFourierPartialSum_vanishes_outside (f : ℝ × ℝ → ℝ) {K : Set ℝ}
    (hK : IsClosed K) (hzero : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) :
    ∀ N : ℕ, ∀ t ∉ K, ∀ θ, angularFourierPartialSum f N t θ = 0 := by
  intro N t ht θ
  have hz (kind : Option (Bool × ℕ)) : angularFourierCoefficient f kind t = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h => ht (angularFourierCoefficient_tsupport_subset f kind hK hzero h))
  unfold angularFourierPartialSum finiteCylinderTest
  apply Finset.sum_eq_zero
  intro kind hkind
  cases kind with
  | none => exact hz none
  | some kind =>
    rcases kind with ⟨b, n⟩
    cases b <;> simp only [id_eq, cylinderSeparatedTest, hz, zero_mul]

end SteklovLean.Realization.Finite



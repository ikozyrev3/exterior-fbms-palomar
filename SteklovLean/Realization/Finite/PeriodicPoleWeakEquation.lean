module

public import SteklovLean.Realization.Finite.CircleFourierBridge

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- The actual local differential operator cannot enlarge a closed radial support.
No smoothness or operator-support premise is needed. -/
theorem cylinderJacobi_vanishes_outside {u : ℝ → ℝ → ℝ} {K : Set ℝ}
    (hK : IsClosed K) (hz : ∀ t ∉ K, ∀ θ, u t θ = 0) {t : ℝ} (ht : t ∉ K) (θ : ℝ) :
    cylinderJacobi u t θ = 0 := by
  have he : (fun r => u r θ) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [hK.isOpen_compl.mem_nhds ht] with r hr
    exact hz r hr θ
  have hr := he.deriv.deriv_eq
  have ha : u t = fun _ => (0 : ℝ) := funext (hz t ht)
  simp only [cylinderJacobi, hr, ha, deriv_const', deriv_const, zero_add, mul_zero]

/-- Compact radial support permits the SAME exact truncation of the iterated
full-field pairing for every test, independently of integrability conventions. -/
theorem interiorPole_pairing_truncate {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (R : ℝ) (hR : Real.artanh c ≤ R)
    {u : ℝ → ℝ → ℝ} (hu : Continuous (fun x : ℝ × ℝ => cylinderJacobi u x.1 x.2))
    {K : Set ℝ} (hK : IsClosed K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hKR : K ⊆ Icc (Real.artanh c) R) (hz : ∀ t ∉ K, ∀ θ, u t θ = 0) :
    interiorPoleRectanglePairing c p R 0 (2 * Real.pi)
      (fun x => cylinderJacobi u x.1 x.2) =
    ∫ t in Ioi (Real.artanh c), ∫ θ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t θ * cylinderJacobi u t θ := by
  let q : ℝ → ℝ := fun t => ∫ θ : ℝ in 0..2 * Real.pi,
    interiorCylinderPolePullback c p t θ * cylinderJacobi u t θ
  have hq (t : ℝ) (ht : t ∉ K) : q t = 0 := by
    dsimp only [q]
    simp only [cylinderJacobi_vanishes_outside hK hz ht, mul_zero,
      intervalIntegral.integral_zero]
  have h1 : (∫ t in Icc (Real.artanh c) R, q t) = ∫ t in K, q t :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hKR
      (fun t ht => hq t ht.2)
  have h2 : (∫ t in Ioi (Real.artanh c), q t) = ∫ t in K, q t :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hKT
      (fun t ht => hq t ht.2)
  unfold interiorPoleRectanglePairing
  rw [(interiorCylinderPolePullback_weighted_fubini hc hc1 p R 0 (2 * Real.pi) hR hu).1]
  simp only [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simpa only [integral_Icc_eq_integral_Ioc] using h1.trans h2.symm

/-- Exact actual product-measure identity for each concrete Fourier truncation,
on any rectangle containing the ORIGINAL radial support. -/
theorem interiorPole_partialSum_rectangle_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (K : Set ℝ) (hK : IsCompact K)
    (hKT : K ⊆ Ioi (Real.artanh c)) (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0)
    (R : ℝ) (hR : Real.artanh c ≤ R) (hKR : K ⊆ Icc (Real.artanh c) R) (N : ℕ) :
    interiorPoleRectanglePairing c p R 0 (2 * Real.pi)
      (fun x => cylinderJacobi (angularFourierPartialSum f N) x.1 x.2) =
      2 * Real.pi * angularFourierPartialSum f N p.1.1 0 := by
  rw [interiorPole_pairing_truncate hc hc1 p R hR
    (cylinderJacobi_continuous_of_joint_smooth (angularFourierPartialSum_joint_smooth hf N))
    hK.isClosed hKT hKR (angularFourierPartialSum_vanishes_outside f hK.isClosed hz N)]
  exact (interiorPole_angularFourierPartialSum_delta hc hc1 hd p f hf K hK hKT hz N).2

/-- The COMPLETE interior field satisfies the weak equation against EVERY
jointly smooth periodic real test with compact radial support in the open
half-cylinder. The measure is the actual flat product Lebesgue measure;
the operator and point value are those of the ORIGINAL test. -/
theorem interiorPole_periodic_rectangle_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0)
    (R : ℝ) (hsR : (p.1.1 : ℝ) ≤ R) (hKR : K ⊆ Icc (Real.artanh c) R) :
    interiorPoleRectanglePairing c p R 0 (2 * Real.pi)
      (fun x => cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2) =
      2 * Real.pi * f (p.1.1, 0) := by
  have hR : Real.artanh c ≤ R := p.2.le.trans hsR
  have hU (N : ℕ) : Continuous (fun x : ℝ × ℝ =>
      cylinderJacobi (angularFourierPartialSum f N) x.1 x.2) :=
    cylinderJacobi_continuous_of_joint_smooth (angularFourierPartialSum_joint_smooth hf N)
  have hL := (angularFourierPartialSum_cylinderJacobi_uniform hf hp (Real.artanh c) R).mono
    (show Icc (Real.artanh c) R ×ˢ Icc 0 (2 * Real.pi) ⊆
      {x : ℝ × ℝ | x.1 ∈ Icc (Real.artanh c) R} from fun _ hx => hx.1)
  have hx : (p.1.1 : ℝ) ∈ Icc (Real.artanh c) R := ⟨p.2.le, hsR⟩
  have heval := (angularFourierPartialSum_uniform_original hf hp (Real.artanh c) R).tendsto_at
    (show ((p.1.1 : ℝ), (0 : ℝ)) ∈ {x : ℝ × ℝ | x.1 ∈ Icc (Real.artanh c) R} from hx)
  have hlim := interiorPoleRectangle_residual_tendsto hc hc1 p R 0 (2 * Real.pi) hR
    hU (cylinderJacobi_continuous_of_joint_smooth hf) hL heval
  have hseq : (fun N => interiorPoleRectanglePairing c p R 0 (2 * Real.pi)
      (fun x => cylinderJacobi (angularFourierPartialSum f N) x.1 x.2) -
      2 * Real.pi * angularFourierPartialSum f N p.1.1 0) = fun _ : ℕ => (0 : ℝ) := by
    funext N
    exact sub_eq_zero.mpr (interiorPole_partialSum_rectangle_delta hc hc1 hd p f hf K hK hKT hz
      R hR hKR N)
  rw [hseq] at hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim tendsto_const_nhds)

/-- Iterated-integral form of the arbitrary periodic compact-radial-test
interior weak equation, on the original open radial domain. -/
theorem interiorPole_periodic_weak_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0)
    (R : ℝ) (hsR : (p.1.1 : ℝ) ≤ R) (hKR : K ⊆ Icc (Real.artanh c) R) :
    (∫ t in Ioi (Real.artanh c), ∫ θ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ) =
      2 * Real.pi * f (p.1.1, 0) := by
  rw [← interiorPole_pairing_truncate hc hc1 p R (p.2.le.trans hsR)
    (cylinderJacobi_continuous_of_joint_smooth hf) hK.isClosed hKT hKR hz]
  exact interiorPole_periodic_rectangle_delta hc hc1 hd p f hf hp K hK hKT hz R hsR hKR

/-- The auxiliary outer rectangle is CONSTRUCTED from compactness; the
arbitrary-test weak equation has no extra bound or truncation hypothesis. -/
theorem interiorPole_smooth_periodic_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) :
    (∫ t in Ioi (Real.artanh c), ∫ θ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ) =
      2 * Real.pi * f (p.1.1, 0) := by
  obtain ⟨B, hB⟩ := hK.bddAbove
  let R := max B (p.1.1 : ℝ)
  apply interiorPole_periodic_weak_delta hc hc1 hd p f hf hp K hK hKT hz R (le_max_right _ _)
  intro t ht
  exact ⟨(hKT ht).le, (hB ht).trans (le_max_left _ _)⟩

/-- Absolute integrability of the actual iterated Jacobi pairing follows
from the full two-dimensional L1 field estimate and compact support.
This does not rely on the value assigned by a totalized integral. -/
theorem interiorPole_smooth_pairing_integrable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) :
    IntegrableOn (fun t => ∫ θ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ)
      (Ioi (Real.artanh c)) := by
  obtain ⟨B, hB⟩ := hK.bddAbove
  let R := max B (p.1.1 : ℝ)
  have hR : Real.artanh c ≤ R := p.2.le.trans (le_max_right _ _)
  have hKR : K ⊆ Icc (Real.artanh c) R := fun t ht =>
    ⟨(hKT ht).le, (hB ht).trans (le_max_left _ _)⟩
  let q : ℝ → ℝ := fun t => ∫ θ : ℝ in 0..2 * Real.pi,
    interiorCylinderPolePullback c p t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ
  have hsupport : support q ⊆ Icc (Real.artanh c) R := by
    intro t ht
    by_contra hnot
    have htK : t ∉ K := fun h => hnot (hKR h)
    have hq : q t = 0 := by
      dsimp only [q]
      simp only [cylinderJacobi_vanishes_outside hK.isClosed hz htK, mul_zero,
        intervalIntegral.integral_zero]
    exact ht hq
  have hi := (interiorCylinderPolePullback_integrable_continuous_weight hc hc1 p R 0
    (2 * Real.pi) hR (cylinderJacobi_continuous_of_joint_smooth hf)).integral_prod_left
  have hiq : IntegrableOn q (Icc (Real.artanh c) R) := by
    dsimp only [q]
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← integral_Icc_eq_integral_Ioc]
    exact hi
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp hiq).integrableOn

/-- Full weak-test statement on the flat angular pullback: actual
integrability AND mass 2π at the interior pole, for every smooth periodic
test supported in a compact radial subset of the open half-cylinder. -/
theorem interiorPole_smooth_periodic_weak_equation {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) :
    IntegrableOn (fun t => ∫ θ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ θ : ℝ in 0..2 * Real.pi,
      interiorCylinderPolePullback c p t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ) =
      2 * Real.pi * f (p.1.1, 0) :=
  ⟨interiorPole_smooth_pairing_integrable hc hc1 p f hf K hK hKT hz,
    interiorPole_smooth_periodic_delta hc hc1 hd p f hf hp K hK hKT hz⟩

end SteklovLean.Realization.Finite



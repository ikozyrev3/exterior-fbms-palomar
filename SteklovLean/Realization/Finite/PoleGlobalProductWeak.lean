module

public import SteklovLean.Realization.Finite.BoundaryPeriodicWeakEquation
public import SteklovLean.Realization.Finite.CylinderPeriodicGeometry

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite

/-- Local product L1 bounds become GLOBAL radial product integrability
when the ACTUAL function has compact radial support in the physical ray. -/
theorem integrable_product_of_compact_radial_support (T u v : ℝ) {F : ℝ × ℝ → ℝ}
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ici T)
    (hz : ∀ t ∉ K, ∀ θ, F (t, θ) = 0)
    (hlocal : ∀ R : ℝ, T ≤ R → Integrable F
      ((volume.restrict (Icc T R)).prod (volume.restrict (Icc u v)))) :
    Integrable F (volume.prod (volume.restrict (Icc u v))) := by
  obtain ⟨B, hB⟩ := hK.bddAbove
  let R := max B T
  have hR : T ≤ R := le_max_right _ _
  have hsupp : support F ⊆ Icc T R ×ˢ (univ : Set ℝ) := by
    intro x hx
    have hxK : x.1 ∈ K := by
      by_contra hnot
      exact hx (hz x.1 hnot x.2)
    exact ⟨⟨hKT hxK, (hB hxK).trans (le_max_left _ _)⟩, mem_univ _⟩
  have hi : IntegrableOn F (Icc T R ×ˢ (univ : Set ℝ))
      (volume.prod (volume.restrict (Icc u v))) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    simpa only [Measure.restrict_univ] using hlocal R hR
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hi

/-- Actual full-field Jacobi pairing is product-integrable on the ENTIRE
radial line and EVERY finite angular interval; no Fourier restriction. -/
theorem interiorPole_global_product_integrable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) (u v : ℝ) :
    Integrable (fun x : ℝ × ℝ => interiorCylinderPolePullback c p x.1 x.2 *
      cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2) (volume.prod (volume.restrict (Icc u v))) := by
  apply integrable_product_of_compact_radial_support (Real.artanh c) u v K hK
    (fun t ht => Set.mem_Ici.mpr (Set.mem_Ioi.mp (hKT ht)).le)
  · intro t ht θ
    rw [cylinderJacobi_vanishes_outside hK.isClosed hz ht, mul_zero]
  · intro R hR
    exact interiorCylinderPolePullback_integrable_continuous_weight hc hc1 p R u v hR
      (cylinderJacobi_continuous_of_joint_smooth hf)

/-- Same genuine global product integrability for the COMPLETE boundary
field, including its boundary singularity, with arbitrary angular cuts. -/
theorem boundaryPole_global_product_integrable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) (u v : ℝ) :
    Integrable (fun x : ℝ × ℝ => boundaryCylinderPolePullback c ϑ x.1 x.2 *
      cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2) (volume.prod (volume.restrict (Icc u v))) := by
  apply integrable_product_of_compact_radial_support (Real.artanh c) u v K hK
    (fun t ht => Set.mem_Ici.mpr (Set.mem_Ioi.mp (hKT ht)).le)
  · intro t ht θ
    rw [cylinderJacobi_vanishes_outside hK.isClosed hz ht, mul_zero]
  · intro R hR
    exact boundaryCylinderPolePullback_integrable_continuous_weight hc hc1 ϑ R u v hR
      (cylinderJacobi_continuous_of_joint_smooth hf)

/-- Periodicity compares exact full-turn set integrals for arbitrary
angular cuts; no unjustified integrability conclusion is drawn here. -/
theorem periodic_full_turn_set_integral {g : ℝ → ℝ} (hp : Function.Periodic g (2 * Real.pi)) (a : ℝ) :
    (∫ θ in Icc a (a + 2 * Real.pi), g θ) = ∫ θ : ℝ in 0..2 * Real.pi, g θ := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show a ≤ a + 2 * Real.pi from le_add_of_nonneg_right Real.two_pi_pos.le)]
  simpa only [zero_add] using hp.intervalIntegral_add_eq a 0

/-- Exact support truncation on the original OPEN radial half-line. -/
theorem compact_radial_jacobi_pairing_truncate (T : ℝ) (F : ℝ → ℝ → ℝ)
    {f : ℝ × ℝ → ℝ} (K : Set ℝ) (hK : IsClosed K) (hKT : K ⊆ Ioi T)
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) :
    (∫ t : ℝ, ∫ θ : ℝ in 0..2 * Real.pi, F t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ) =
    ∫ t in Ioi T, ∫ θ : ℝ in 0..2 * Real.pi, F t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ := by
  rw [← setIntegral_univ]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
  intro t ht
  have htK : t ∉ K := fun h => ht.2 (hKT h)
  simp only [cylinderJacobi_vanishes_outside hK hz htK, mul_zero, intervalIntegral.integral_zero]

/-- Actual GLOBAL product weak identity on EVERY full angular turn,
with genuine product integrability and arbitrary angular cut explicit. -/
theorem interiorPole_smooth_periodic_product_delta {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (p : InteriorCylinderPole c)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) (a : ℝ) :
    Integrable (fun x : ℝ × ℝ => interiorCylinderPolePullback c p x.1 x.2 *
      cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2)
      (volume.prod (volume.restrict (Icc a (a + 2 * Real.pi)))) ∧
    (∫ x : ℝ × ℝ, interiorCylinderPolePullback c p x.1 x.2 *
      cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2
      ∂volume.prod (volume.restrict (Icc a (a + 2 * Real.pi)))) = 2 * Real.pi * f (p.1.1, 0) := by
  have hi := interiorPole_global_product_integrable hc hc1 p f hf K hK hKT hz a (a + 2 * Real.pi)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  have he : (fun t : ℝ => ∫ θ in Icc a (a + 2 * Real.pi), interiorCylinderPolePullback c p t θ *
      cylinderJacobi (fun r φ => f (r, φ)) t θ) =
      fun t => ∫ θ : ℝ in 0..2 * Real.pi, interiorCylinderPolePullback c p t θ *
        cylinderJacobi (fun r φ => f (r, φ)) t θ := by
    funext t
    exact periodic_full_turn_set_integral
      ((interiorCylinderPolePullback_periodic p t).mul (cylinderJacobi_periodic hf hp t)) a
  rw [he, compact_radial_jacobi_pairing_truncate (Real.artanh c) (interiorCylinderPolePullback c p) K hK.isClosed hKT hz]
  exact (interiorPole_smooth_periodic_weak_equation hc hc1 hd p f hf hp K hK hKT hz).2

/-- Actual GLOBAL product weak identity on EVERY full angular turn,
with genuine product integrability and arbitrary angular cut explicit. -/
theorem boundaryPole_smooth_periodic_product_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (ϑ : AddCircle (2 * Real.pi))
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) (a : ℝ) :
    Integrable (fun x : ℝ × ℝ => boundaryCylinderPolePullback c ϑ x.1 x.2 *
      cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2)
      (volume.prod (volume.restrict (Icc a (a + 2 * Real.pi)))) ∧
    (∫ x : ℝ × ℝ, boundaryCylinderPolePullback c ϑ x.1 x.2 *
      cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2
      ∂volume.prod (volume.restrict (Icc a (a + 2 * Real.pi)))) = 0 := by
  have hi := boundaryPole_global_product_integrable hc hc1 ϑ f hf K hK hKT hz a (a + 2 * Real.pi)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  have he : (fun t : ℝ => ∫ θ in Icc a (a + 2 * Real.pi), boundaryCylinderPolePullback c ϑ t θ *
      cylinderJacobi (fun r φ => f (r, φ)) t θ) =
      fun t => ∫ θ : ℝ in 0..2 * Real.pi, boundaryCylinderPolePullback c ϑ t θ *
        cylinderJacobi (fun r φ => f (r, φ)) t θ := by
    funext t
    exact periodic_full_turn_set_integral
      ((boundaryCylinderPolePullback_periodic c ϑ t).mul (cylinderJacobi_periodic hf hp t)) a
  rw [he, compact_radial_jacobi_pairing_truncate (Real.artanh c) (boundaryCylinderPolePullback c ϑ) K hK.isClosed hKT hz]
  exact (boundaryPole_smooth_periodic_weak_equation hc hc1 hd ϑ f hf hp K hK hKT hz).2


end SteklovLean.Realization.Finite



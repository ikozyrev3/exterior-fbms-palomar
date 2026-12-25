module

public import SteklovLean.Realization.Finite.BoundaryPolePullback
public import SteklovLean.Realization.Finite.PeriodicPoleWeakEquation

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Actual product integral of the COMPLETE source field against a weight. -/
def boundaryPoleRectanglePairing (c : ℝ) (ϑ : AddCircle (2 * Real.pi)) (R u v : ℝ)
    (w : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, boundaryCylinderPolePullback c ϑ x.1 x.2 * w x
    ∂((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v)))

/-- Actual finite L1 mass, used as the continuity constant. -/
def boundaryPoleRectangleL1 (c : ℝ) (ϑ : AddCircle (2 * Real.pi)) (R u v : ℝ) : ℝ :=
  ∫ x : ℝ × ℝ, ‖boundaryCylinderPolePullback c ϑ x.1 x.2‖
    ∂((volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v)))

theorem boundaryPoleRectangleL1_nonneg (c : ℝ) (ϑ : AddCircle (2 * Real.pi)) (R u v : ℝ) :
    0 ≤ boundaryPoleRectangleL1 c ϑ R u v := integral_nonneg (fun _ => norm_nonneg _)

/-- Quantitative continuity against the true product measure and true L1
mass: no bound on the field or continuity constant is an input. -/
theorem boundaryPoleRectanglePairing_error_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) (R u v : ℝ) (hR : Real.artanh c ≤ R)
    {w z : ℝ × ℝ → ℝ} (hw : Continuous w) (hz : Continuous z) {ε : ℝ}
    (hε : ∀ x ∈ Icc (Real.artanh c) R ×ˢ Icc u v, |w x - z x| ≤ ε) :
    |boundaryPoleRectanglePairing c ϑ R u v w - boundaryPoleRectanglePairing c ϑ R u v z| ≤
      ε * boundaryPoleRectangleL1 c ϑ R u v := by
  let μ := (volume.restrict (Icc (Real.artanh c) R)).prod (volume.restrict (Icc u v))
  have hfield := boundaryCylinderPolePullback_integrable_rectangle hc hc1 ϑ R u v hR
  have hiw := boundaryCylinderPolePullback_integrable_continuous_weight hc hc1 ϑ R u v hR hw
  have hiz := boundaryCylinderPolePullback_integrable_continuous_weight hc hc1 ϑ R u v hR hz
  have hxAE : ∀ᵐ x : ℝ × ℝ ∂μ, x ∈ Icc (Real.artanh c) R ×ˢ Icc u v := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hb : ∀ᵐ x : ℝ × ℝ ∂μ,
      ‖boundaryCylinderPolePullback c ϑ x.1 x.2 * (w x - z x)‖ ≤
        ε * ‖boundaryCylinderPolePullback c ϑ x.1 x.2‖ := by
    filter_upwards [hxAE] with x hx
    rw [norm_mul, Real.norm_eq_abs (w x - z x), mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hε x hx) (norm_nonneg _)
  have hnorm := norm_integral_le_of_norm_le (hfield.norm.const_mul ε) hb
  rw [integral_const_mul] at hnorm
  have he : (fun x : ℝ × ℝ => boundaryCylinderPolePullback c ϑ x.1 x.2 * w x -
      boundaryCylinderPolePullback c ϑ x.1 x.2 * z x) = fun x : ℝ × ℝ =>
        boundaryCylinderPolePullback c ϑ x.1 x.2 * (w x - z x) := by
    funext x
    ring
  unfold boundaryPoleRectanglePairing
  rw [← integral_sub hiw hiz, he]
  exact hnorm

/-- Uniform convergence of continuous weights on the physical rectangle
implies convergence of the actual COMPLETE-field product integrals. -/
theorem boundaryPoleRectanglePairing_tendsto_uniformly {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) (R u v : ℝ) (hR : Real.artanh c ≤ R)
    {W : ℕ → ℝ × ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hW : ∀ n, Continuous (W n)) (hw : Continuous w)
    (hlim : TendstoUniformlyOn W w atTop (Icc (Real.artanh c) R ×ˢ Icc u v)) :
    Tendsto (fun n => boundaryPoleRectanglePairing c ϑ R u v (W n)) atTop
      (𝓝 (boundaryPoleRectanglePairing c ϑ R u v w)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := boundaryPoleRectangleL1 c ϑ R u v
  have hA : 0 ≤ A := boundaryPoleRectangleL1_nonneg c ϑ R u v
  let δ := ε / (A + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hδeq : δ * (A + 1) = ε := div_mul_cancel₀ ε (by linarith)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) δ hδ] with n hn
  have hb : ∀ x ∈ Icc (Real.artanh c) R ×ˢ Icc u v, |W n x - w x| ≤ δ := by
    intro x hx
    have h := (hn x hx).le
    simpa only [Real.dist_eq, abs_sub_comm] using h
  have hp := boundaryPoleRectanglePairing_error_bound hc hc1 ϑ R u v hR (hW n) hw hb
  rw [Real.dist_eq]
  exact hp.trans_lt (by change δ * A < ε; nlinarith)

/-- Compact radial support permits the SAME exact truncation of the iterated
full-field pairing for every test, independently of integrability conventions. -/
theorem boundaryPole_pairing_truncate {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) (R : ℝ) (hR : Real.artanh c ≤ R)
    {u : ℝ → ℝ → ℝ} (hu : Continuous (fun x : ℝ × ℝ => cylinderJacobi u x.1 x.2))
    {K : Set ℝ} (hK : IsClosed K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hKR : K ⊆ Icc (Real.artanh c) R) (hz : ∀ t ∉ K, ∀ θ, u t θ = 0) :
    boundaryPoleRectanglePairing c ϑ R 0 (2 * Real.pi)
      (fun x => cylinderJacobi u x.1 x.2) =
    ∫ t in Ioi (Real.artanh c), ∫ θ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t θ * cylinderJacobi u t θ := by
  let q : ℝ → ℝ := fun t => ∫ θ : ℝ in 0..2 * Real.pi,
    boundaryCylinderPolePullback c ϑ t θ * cylinderJacobi u t θ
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
  unfold boundaryPoleRectanglePairing
  rw [(boundaryCylinderPolePullback_weighted_fubini hc hc1 ϑ R 0 (2 * Real.pi) hR hu).1]
  simp only [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simpa only [integral_Icc_eq_integral_Ioc] using h1.trans h2.symm


/-- Each actual Fourier truncation has zero product-measure pairing, on
any rectangle containing the ORIGINAL test's radial support. -/
theorem boundaryPole_partialSum_rectangle_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (ϑ : AddCircle (2 * Real.pi))
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (K : Set ℝ) (hK : IsCompact K)
    (hKT : K ⊆ Ioi (Real.artanh c)) (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0)
    (R : ℝ) (hR : Real.artanh c ≤ R) (hKR : K ⊆ Icc (Real.artanh c) R) (N : ℕ) :
    boundaryPoleRectanglePairing c ϑ R 0 (2 * Real.pi)
      (fun x => cylinderJacobi (angularFourierPartialSum f N) x.1 x.2) = 0 := by
  rw [boundaryPole_pairing_truncate hc hc1 ϑ R hR
    (cylinderJacobi_continuous_of_joint_smooth (angularFourierPartialSum_joint_smooth hf N))
    hK.isClosed hKT hKR (angularFourierPartialSum_vanishes_outside f hK.isClosed hz N)]
  exact (boundaryPole_angularFourierPartialSum_weak_zero hc hc1 hd ϑ f hf K hK hKT hz N).2

/-- L P=0 against EVERY original smooth periodic test with compact radial
support. The actual product integral limit is proved using the true L1
mass of the source field, without assuming any test approximation. -/
theorem boundaryPole_periodic_rectangle_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (ϑ : AddCircle (2 * Real.pi))
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0)
    (R : ℝ) (hR : Real.artanh c ≤ R) (hKR : K ⊆ Icc (Real.artanh c) R) :
    boundaryPoleRectanglePairing c ϑ R 0 (2 * Real.pi)
      (fun x => cylinderJacobi (fun t θ => f (t, θ)) x.1 x.2) = 0 := by
  have hU (N : ℕ) : Continuous (fun x : ℝ × ℝ =>
      cylinderJacobi (angularFourierPartialSum f N) x.1 x.2) :=
    cylinderJacobi_continuous_of_joint_smooth (angularFourierPartialSum_joint_smooth hf N)
  have hL := (angularFourierPartialSum_cylinderJacobi_uniform hf hp (Real.artanh c) R).mono
    (show Icc (Real.artanh c) R ×ˢ Icc 0 (2 * Real.pi) ⊆
      {x : ℝ × ℝ | x.1 ∈ Icc (Real.artanh c) R} from fun _ hx => hx.1)
  have hlim := boundaryPoleRectanglePairing_tendsto_uniformly hc hc1 ϑ R 0 (2 * Real.pi)
    hR hU (cylinderJacobi_continuous_of_joint_smooth hf) hL
  have he : (fun N => boundaryPoleRectanglePairing c ϑ R 0 (2 * Real.pi)
      (fun x => cylinderJacobi (angularFourierPartialSum f N) x.1 x.2)) = fun _ : ℕ => (0 : ℝ) := by
    funext N
    exact boundaryPole_partialSum_rectangle_zero hc hc1 hd ϑ f hf K hK hKT hz R hR hKR N
  rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Compactness constructs the outer rectangle, removing every auxiliary
radial bound from the final arbitrary-periodic-test weak equation. -/
theorem boundaryPole_smooth_periodic_zero {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (ϑ : AddCircle (2 * Real.pi))
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) :
    (∫ t in Ioi (Real.artanh c), ∫ θ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ) = 0 := by
  obtain ⟨B, hB⟩ := hK.bddAbove
  let R := max B (Real.artanh c)
  have hR : Real.artanh c ≤ R := le_max_right _ _
  have hKR : K ⊆ Icc (Real.artanh c) R := fun t ht =>
    ⟨(hKT ht).le, (hB ht).trans (le_max_left _ _)⟩
  rw [← boundaryPole_pairing_truncate hc hc1 ϑ R hR
    (cylinderJacobi_continuous_of_joint_smooth hf) hK.isClosed hKT hKR hz]
  exact boundaryPole_periodic_rectangle_zero hc hc1 hd ϑ f hf hp K hK hKT hz R hR hKR
/-- Absolute integrability of the actual iterated Jacobi pairing follows
from the full two-dimensional L1 field estimate and compact support.
This does not rely on the value assigned by a totalized integral. -/
theorem boundaryPole_smooth_pairing_integrable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ϑ : AddCircle (2 * Real.pi)) (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) :
    IntegrableOn (fun t => ∫ θ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ)
      (Ioi (Real.artanh c)) := by
  obtain ⟨B, hB⟩ := hK.bddAbove
  let R := max B (Real.artanh c)
  have hR : Real.artanh c ≤ R := le_max_right _ _
  have hKR : K ⊆ Icc (Real.artanh c) R := fun t ht =>
    ⟨(hKT ht).le, (hB ht).trans (le_max_left _ _)⟩
  let q : ℝ → ℝ := fun t => ∫ θ : ℝ in 0..2 * Real.pi,
    boundaryCylinderPolePullback c ϑ t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ
  have hsupport : support q ⊆ Icc (Real.artanh c) R := by
    intro t ht
    by_contra hnot
    have htK : t ∉ K := fun h => hnot (hKR h)
    have hq : q t = 0 := by
      dsimp only [q]
      simp only [cylinderJacobi_vanishes_outside hK.isClosed hz htK, mul_zero,
        intervalIntegral.integral_zero]
    exact ht hq
  have hi := (boundaryCylinderPolePullback_integrable_continuous_weight hc hc1 ϑ R 0
    (2 * Real.pi) hR (cylinderJacobi_continuous_of_joint_smooth hf)).integral_prod_left
  have hiq : IntegrableOn q (Icc (Real.artanh c) R) := by
    dsimp only [q]
    simp only [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← integral_Icc_eq_integral_Ioc]
    exact hi
  exact ((integrableOn_iff_integrable_of_support_subset hsupport).mp hiq).integrableOn


/-- Actual integrability AND L P=0 for every original jointly smooth
periodic real test compactly supported in the open radial half-line.
All measures, domains and source-field pullbacks remain explicit. -/
theorem boundaryPole_smooth_periodic_weak_equation {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hd : criticality c ≠ 0) (ϑ : AddCircle (2 * Real.pi))
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ t, Function.Periodic (fun θ => f (t, θ)) (2 * Real.pi))
    (K : Set ℝ) (hK : IsCompact K) (hKT : K ⊆ Ioi (Real.artanh c))
    (hz : ∀ t ∉ K, ∀ θ, f (t, θ) = 0) :
    IntegrableOn (fun t => ∫ θ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ)
      (Ioi (Real.artanh c)) ∧
    (∫ t in Ioi (Real.artanh c), ∫ θ : ℝ in 0..2 * Real.pi,
      boundaryCylinderPolePullback c ϑ t θ * cylinderJacobi (fun r φ => f (r, φ)) t θ) = 0 :=
  ⟨boundaryPole_smooth_pairing_integrable hc hc1 ϑ f hf K hK hKT hz,
    boundaryPole_smooth_periodic_zero hc hc1 hd ϑ f hf hp K hK hKT hz⟩

end SteklovLean.Realization.Finite



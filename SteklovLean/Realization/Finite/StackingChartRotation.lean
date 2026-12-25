module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import SteklovLean.Realization.Finite.BoundaryPhysicalPoissonChain
public import SteklovLean.Realization.Finite.NativeFiniteBoundaryQuadratic

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Rotating the annulus and the marked frame by the same angle leaves
the full chart unchanged, also for a nonzero recentering slope. -/
theorem articleActualAnnulusChart_rotate (c θ p t φ : ℝ) :
    articleActualAnnulusChart c θ p t (θ+φ) = articleActualAnnulusChart c 0 p t φ := by
  have hrot (a : ℝ) :
      (articleAnnulusAzimuthRotationLinearIsometryEquiv (a : Real.Angle)).symm
        (annulusPosition c t (a+φ)) = annulusPosition c t φ := by
    apply LinearIsometryEquiv.injective (articleAnnulusAzimuthRotationLinearIsometryEquiv (a : Real.Angle))
    rw [LinearIsometryEquiv.apply_symm_apply]
    ext j
    fin_cases j <;>
      simp [articleAnnulusAzimuthRotationLinearIsometryEquiv,
        articleAnnulusAzimuthRotationLinearIsometry,articleAnnulusAzimuthRotationLinearMap,
        articleAnnulusAzimuthRotation,annulusPosition,annulusCoordinates,Real.cos_add,Real.sin_add] <;> ring
  let Q := articleHalfRecenteringQTransposeLinearIsometryEquiv
    (articleAnnulusBoundaryChartDisplacement c) p
  change sphereChartInverse (Q ((articleAnnulusAzimuthRotationLinearIsometryEquiv
    (θ : Real.Angle)).symm (annulusPosition c t (θ+φ)))) =
    sphereChartInverse (Q ((articleAnnulusAzimuthRotationLinearIsometryEquiv
      ((0 : ℝ) : Real.Angle)).symm (annulusPosition c t φ)))
  have hzero := hrot 0
  rw [zero_add] at hzero
  rw [hrot,hzero]

theorem nativeBoundaryHorizontal_rotate (c θ : ℝ) :
    nativeBoundaryHorizontal c θ = nativeBoundaryHorizontal c 0 := by
  funext w
  simp only [nativeBoundaryHorizontal,articleHorizontalProjection,articleAnnulusVerticalParam,
    articleActualAnnulusChart_rotate,zero_add]

theorem nativeBoundaryVerticalDenom_rotate (c θ : ℝ) :
    nativeBoundaryVerticalDenom c θ = nativeBoundaryVerticalDenom c 0 := by
  funext w
  simp only [nativeBoundaryVerticalDenom,articleActualAnnulusChart_rotate,zero_add]

/-- One physical inverse for all marked angles at fixed c. The local
chart preserves the straight edge and the open half-plane. -/
theorem fixedAnnulus_physical_inverse {c : ℝ} (hc : 1/2 ≤ c) (hc1 : c < 1) :
    ∃ (W : ℝ × ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧ ContDiffAt ℝ ∞ W 0 ∧ W 0 = 0 ∧
      HasFDerivAt W (c⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 ∧
      ∀ θ : ℝ, ∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) δ,
        nativeBoundaryHorizontal c θ (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧
        (0 ≤ (W x).1 ↔ 0 ≤ x.1) ∧ (0 < (W x).1 ↔ 0 < x.1) := by
  have hc0 : 0 < c := by linarith
  obtain ⟨g,hg,hg0,hgeo⟩ := nativeBoundaryPhysicalInverse_exists hc0 hc1 0
  let W := nativeBoundaryPhysicalInverse c 0 g
  have hd := nativeBoundaryPhysicalInverse_hasFDerivAt_center hc0 hc1 0 g
    (hg.of_le (by simp)) hg0 (hgeo.mono (fun _ h => h.1))
  have hnorm : ∀ᶠ x in 𝓝 (0:ℝ × ℝ), ‖W x‖ ≤ 4*‖x‖ := by
    filter_upwards [hd.isLittleO.def (by norm_num : (0:ℝ) < 1)] with x hx
    simp only [hg0,sub_zero,smul_apply,ContinuousLinearMap.id_apply,one_mul] at hx
    have h := norm_sub_norm_le (W x) (c⁻¹ • x)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc0)] at h
    have hci : c⁻¹ ≤ 2 := by rw [inv_eq_one_div,div_le_iff₀ hc0]; linarith
    change ‖W x - c⁻¹ • x‖ ≤ ‖x‖ at hx
    linarith [mul_le_mul_of_nonneg_right hci (norm_nonneg x),norm_nonneg x]
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hgeo.and hnorm)
  refine ⟨W,δ,hδ,hg,hg0,hd,?_⟩
  intro θ x hx
  rw [nativeBoundaryHorizontal_rotate]
  exact ⟨(hsub hx).1.1,(hsub hx).2,(hsub hx).1.2⟩

/-- The smooth denominator is common to all rotated charts. -/
theorem nativeBoundaryVerticalDenom_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (nativeBoundaryVerticalDenom c θ) 0 := by
  have hq : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ => (Real.artanh c+w.1,θ+w.2)) 0 := by fun_prop
  have hchart : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => articleActualAnnulusChart c θ 0 q.1 q.2)
      ((fun w : ℝ × ℝ => (Real.artanh c+w.1,θ+w.2)) 0) := by
    simpa using articleActualAnnulusChart_contDiffAt_center hc hc1 θ 0
  have h := (sphereChartDenom_contDiff.of_le (show (∞:ℕ∞ω) ≤ ω by simp)).contDiffAt.comp 0 (hchart.comp 0 hq)
  exact h


end SteklovLean.Realization.Finite

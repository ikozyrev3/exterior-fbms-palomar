module

public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Realization.Finite.AnnulusGraphExp
public import SteklovLean.Realization.Finite.ArticleExactAuxiliaryNormalTube

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ForceBallField
end SteklovLean.Realization.Finite.ForceBallField
namespace SteklovLean.Realization.Finite.RegularField
end SteklovLean.Realization.Finite.RegularField

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ForceBallField RegularField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {I J : Type*} [Fintype I] [Fintype J] {d t θ : ℝ}


theorem sphere_endpoint :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c θ h : ℝ}, 0 < c → c < 1 → |h| < ε →
      ‖endpoint (normalPhase c (Real.artanh c,θ),h)‖ = 1 := by
  obtain ⟨η,V,β,hη,_,hK,_,h0,hflow⟩ :=
    articleSectionTwoAuxiliaryAmbientGeodesicSpray_gluedCompactPhaseFlow
  refine ⟨η/2,half_pos hη,?_⟩
  intro c θ h hc hc1 hh
  let z := normalPhase c (Real.artanh c,θ)
  have hunit : inner ℝ z.1 z.1 = 1 := annulus_boundary_norm_sq hc hc1 θ
  have ht : inner ℝ z.1 z.2 = 0 := by
    have he := congrArg (fun p => inner ℝ (annulusNormal (Real.artanh c) θ) p)
      (annulus_boundary_conormal hc hc1 θ)
    rw [real_inner_comm]
    simpa [real_inner_smul_right,annulusNormal_inner_time hc hc1,z,normalPhase] using he.symm
  have hp : ‖z.1‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hunit
    nlinarith [norm_nonneg z.1]
  have hn : ‖z.2‖ ≤ 1 := by
    have he : inner ℝ z.2 z.2 = 1 := annulusNormal_unit _ _
    rw [real_inner_self_eq_norm_sq] at he
    nlinarith
  have hz := hK (phase_ball (p := z) hp.ge (by linarith) hn
    (subset_closure (mem_ball_self (by norm_num))))
  have he := (flow_endpoint (z := (z,h)) (g := fun s => β (z,s)) (h0 z hz) (by
    intro s hs
    apply hflow z hz
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_mul]
    change |h| * |s| < η
    linarith [mul_le_mul_of_nonneg_left (abs_lt.mpr hs).le (abs_nonneg h)])).1
  have hs := (articleSectionTwoAuxiliaryAmbientGeodesicSpray_preserves_unitSphere
    η V β hη h0 hflow z hz hunit ht h
      (by rw [mem_ball,dist_zero_right,Real.norm_eq_abs]; linarith)).1
  change ‖endpoint (z,h)‖ = 1
  rw [he]
  rw [real_inner_self_eq_norm_sq] at hs
  nlinarith [norm_nonneg (β (z,h)).1]



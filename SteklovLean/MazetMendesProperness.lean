module

public import SteklovLean.MazetMendesExteriorLocus

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.MazetMendesLocalThickening
end SteklovLean.MazetMendesLocalThickening

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Manifold
open scoped Manifold RealInnerProductSpace
namespace SteklovLean.MazetMendesProperness
open MazetMendesProfiles MazetMendesParametrization MazetMendesHalfCylinder
open MazetMendesExteriorLocus MazetMendesLocalThickening
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)

theorem time_le_norm_position {α t : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2)
    (ht : 0 ≤ t) (θ : ℝ) : t ≤ ‖position α t θ‖ / Real.cos α ^ 2 := by
  have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hα1⟩
  have hr := radius_pos hα hα1 ht
  have hn := position_norm_sq α t θ
  have hrad : radius α t ≤ ‖position α t θ‖ := by
    nlinarith [sq_nonneg (height α t), norm_nonneg (position α t θ)]
  have hs := mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr ht) (sq_nonneg (Real.cos α))
  have hcosh := mul_nonneg hc.le (Real.cosh_pos t).le
  have hlinear : t * Real.cos α ^ 2 ≤ radius α t := by
    dsimp [radius]
    nlinarith
  exact (le_div_iff₀ (sq_pos_of_pos hc)).mpr (hlinear.trans hrad)

theorem isCompact_preimage {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2)
    (K : Set Ambient) (hK : IsCompact K) : IsCompact (exteriorPosition α ⁻¹' K) := by
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hbound : exteriorPosition α ⁻¹' K ⊆
      {q : HalfCylinder 0 | (q.1 : ℝ) ≤ B / Real.cos α ^ 2} := by
    intro q hq
    have ht := time_le_norm_position hα hα1 q.1.property (extChartAt (𝓡∂ 2) q q 1)
    rw [← MazetMendesBoundaryGeometry.position_extChartCentre] at ht
    exact ht.trans (div_le_div_of_nonneg_right (hB _ hq) (sq_nonneg _))
  exact (isCompact_time_truncation 0 _).of_isClosed_subset
    (hK.isClosed.preimage (continuous_position α)) hbound

theorem isProperMap {α : ℝ} (hα : 0 ≤ α) (hα1 : α < Real.pi / 2) :
    IsProperMap (exteriorPosition α) :=
  isProperMap_iff_isCompact_preimage.mpr
    ⟨continuous_position α, fun {_} hK ↦ isCompact_preimage hα hα1 _ hK⟩


end SteklovLean.MazetMendesProperness



module

public import SteklovLean.FraserSargentProperEmbedding
public import SteklovLean.Realization.Finite.ArticleSeamDescent
public import SteklovLean.Realization.Finite.CircleRadialExtension

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.FinitePunctureCompactness
end SteklovLean.FinitePunctureCompactness
namespace SteklovLean.FinitePunctureHausdorff
end SteklovLean.FinitePunctureHausdorff
namespace SteklovLean.FinitePunctureOpenCharts
end SteklovLean.FinitePunctureOpenCharts
namespace SteklovLean.FinitePunctureTopology
end SteklovLean.FinitePunctureTopology
namespace SteklovLean.FinitePunctureValueGluing
end SteklovLean.FinitePunctureValueGluing

@[expose] public section

noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts

open NormedSpace

def diskStrip (p : seamHalf × Circle) : BoundaryCapDisk :=
  ⟨(1-p.1.val) • (p.2 : ℂ),by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one,
      abs_of_pos (sub_pos.mpr p.1.property.2)]
    linarith [p.1.property.1]⟩

theorem diskStrip_norm (p : seamHalf × Circle) :
    ‖(diskStrip p).val‖ = 1 - p.1.val := by
  unfold diskStrip
  simp only [norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one,
    abs_of_pos (sub_pos.mpr p.1.property.2)]

theorem diskStrip_open : IsOpenEmbedding diskStrip := by
  let D := {x : BoundaryCapDisk | x.val ≠ 0}
  have ho : IsOpen D := isOpen_ne_fun continuous_subtype_val continuous_const
  let f (x : seamHalf × Circle) : ↥D := ⟨diskStrip x,by
    intro h
    have hn := diskStrip_norm x
    rw [h,norm_zero] at hn
    linarith [x.1.property.2]⟩
  let g (x : ↥D) : seamHalf × Circle :=
    (⟨1-‖x.val.val‖,by
      have h := x.val.property
      rw [Metric.mem_closedBall,dist_zero_right] at h
      exact ⟨sub_nonneg.mpr h,sub_lt_self _ (norm_pos_iff.mpr x.property)⟩⟩,
      nonzeroCircleDirection ⟨x.val.val,x.property⟩)
  have cf : Continuous f := by
    unfold f diskStrip
    fun_prop
  have cg : Continuous g := by
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val).norm).subtype_mk
      _ |>.prodMk (nonzeroCircleDirection_continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  have l : Function.LeftInverse g f := by
    intro x
    apply Prod.ext
    · apply Subtype.ext
      change 1-‖(diskStrip x).val‖ = x.1.val
      rw [diskStrip_norm,sub_sub_cancel]
    apply Subtype.ext
    change NormedSpace.normalize (diskStrip x).val = (x.2 : ℂ)
    rw [NormedSpace.normalize,diskStrip_norm]
    exact inv_smul_smul₀ (sub_pos.mpr x.1.property.2).ne' _
  have r : Function.RightInverse g f := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (1-(1-‖x.val.val‖)) • NormedSpace.normalize x.val.val = x.val.val
    rw [sub_sub_cancel,norm_smul_normalize]
  let e : seamHalf × Circle ≃ₜ ↥D := ⟨⟨f,g,l,r⟩,cf,cg⟩
  exact ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

def capStrip (b : ℕ) (p : seamHalf × (Fin b × Circle)) :=
  (p.2.1,diskStrip (p.1,p.2.2))

theorem capStrip_open (b : ℕ) : IsOpenEmbedding (capStrip b) := by
  let e : seamHalf × (Fin b × Circle) ≃ₜ Fin b × (seamHalf × Circle) :=
    (Homeomorph.prodAssoc _ _ _).symm.trans
      (((Homeomorph.prodComm _ _).prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodAssoc _ _ _))
  exact (IsOpenEmbedding.id.prodMap diskStrip_open).comp e.isOpenEmbedding

theorem capStrip_zero (b : ℕ) (x : Fin b × Circle) :
    capStrip b (seamOrigin,x) = finiteCapBoundary b x := by
  exact Prod.ext rfl (Subtype.ext (by simp [capStrip,diskStrip,finiteCapBoundary,capDiskBoundary]))

end SteklovLean.Realization.Finite.BridgeScale

module

public import Mathlib.Analysis.Normed.Module.Normalize
public import SteklovLean.Realization.Finite.ArticleHalfSpaceAtlas
public import SteklovLean.Realization.Finite.ArticleSeamDescent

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

open FraserSargentHalfCylinderCharts

def capCollarScale {δ : ℝ} (hδ : 0 < δ) (t : seamHalf) : Ici (0:ℝ) :=
  ⟨δ*t.val,mul_nonneg hδ.le t.property.1⟩

theorem capCollarScale_open {δ : ℝ} (hδ : 0 < δ) : IsOpenEmbedding (capCollarScale hδ) := by
  have eg : Continuous (fun y : Ici (0:ℝ) => y.val / δ) := continuous_subtype_val.div_const _
  have he : IsEmbedding (capCollarScale hδ) := by
    apply IsEmbedding.of_comp _ eg
    · rw [show (fun y : Ici (0:ℝ) => y.val / δ) ∘ capCollarScale hδ = Subtype.val from
        funext fun t => mul_div_cancel_left₀ _ hδ.ne']
      exact IsEmbedding.subtypeVal
    unfold capCollarScale
    fun_prop
  refine ⟨he,?_⟩
  have eq : range (capCollarScale hδ) = {x : Ici (0:ℝ) | x.val < δ} := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact mul_lt_of_lt_one_right hδ t.property.2
    intro hx
    exact ⟨⟨x.val/δ,div_nonneg x.property hδ.le,(div_lt_one hδ).mpr hx⟩,
      Subtype.ext (mul_div_cancel₀ _ hδ.ne')⟩
  rw [eq]
  exact isOpen_lt continuous_subtype_val continuous_const

variable {N : Type} [TopologicalSpace N] {D : Set N}

theorem rimChartAt.collar {x : N} (hx : x ∈ D) (he : rimChartAt (fun y => y ∈ D) x) :
    ∃ (V : Set ℝ) (_ : IsOpen V) (y : ↥V) (f : seamHalf × ↥V → N),
      IsOpenEmbedding f ∧ f (seamOrigin,y) = x ∧
      ∀ t z, f (t,z) ∈ D ↔ t = seamOrigin := by
  obtain ⟨e,hx',mark⟩ := he
  let u := halfSpaceCoordinates 0
  let y := (u (e x)).2
  have ex : u (e x) = (⟨0,by simp⟩,y) := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change 0 + (e x).val 0 = 0
    rw [(mark x hx').mpr hx,zero_add]
  have hU := (e.open_target.preimage u.symm.continuous).mem_nhds
    (show (⟨0,by simp⟩,y) ∈ u.symm ⁻¹' e.target by
      rw [← ex,mem_preimage,u.symm_apply_apply]; exact e.map_source hx')
  obtain ⟨I,hI,W,hW,sub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V,hV,op,hy⟩ := mem_nhds_iff.mp hW
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hI
  let k := Prod.map (capCollarScale hδ) (Subtype.val : ↥V → ℝ)
  have hk := (capCollarScale_open hδ).prodMap op.isOpenEmbedding_subtypeVal
  have mem (p : seamHalf × ↥V) : u.symm (k p) ∈ e.target := by
    apply sub
    refine ⟨hball ?_,hV p.2.property⟩
    rw [Metric.mem_ball,Subtype.dist_eq]
    change dist (δ*p.1.val) (0:ℝ) < δ
    rw [Real.dist_0_eq_abs,abs_of_nonneg (mul_nonneg hδ.le p.1.property.1)]
    exact mul_lt_of_lt_one_right hδ p.1.property.2
  let g (p : seamHalf × ↥V) : e.target := ⟨u.symm (k p),mem p⟩
  have hg : IsOpenEmbedding g := IsOpenEmbedding.of_comp g e.open_target.isOpenEmbedding_subtypeVal
    (u.symm.isOpenEmbedding.comp hk)
  refine ⟨V,op,⟨y,hy⟩,_,e.symm.isOpenEmbedding_restrict.comp hg,?_,?_⟩
  · change e.symm (u.symm (k (seamOrigin,⟨y,hy⟩))) = x
    have ek : k (seamOrigin,⟨y,hy⟩) = u (e x) := by
      rw [ex]
      exact Prod.ext (Subtype.ext (mul_zero δ)) rfl
    rw [ek,u.symm_apply_apply,e.left_inv hx']
  intro t z
  change e.symm (u.symm (k (t,z))) ∈ D ↔ _
  refine (mark _ (e.map_target (mem (t,z)))).symm.trans ?_
  rw [e.right_inv (mem (t,z))]
  change δ*t.val-0 = 0 ↔ t = seamOrigin
  rw [sub_zero,mul_eq_zero,or_iff_right hδ.ne']
  exact ⟨fun h => Subtype.ext h,by rintro rfl; rfl⟩

end SteklovLean.Realization.Finite.BridgeScale

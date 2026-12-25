module

public import SteklovLean.Realization.Finite.ArticlePolygonIntervals
public import SteklovLean.Realization.Finite.ArticlePolygonSectors

@[expose] public section

/-! Cyclic decomposition of the retained rim in the parameter cylinder. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField

variable {c τ d r : ℝ} {U V : Type} [Fintype U] [Fintype V]
variable {A : FiniteDoublingData c U V} {b : ℕ} [NeZero b]

theorem collarAtlas.corner_angle_bound (h : collarAtlas A τ d r) (hn : 1/4 ≤ neckScale c)
    (ht : 0 < τ) (i : Fin 2) (j : V) (a : Bool) {x : ℝ} (hx : x ∈ Ioc (-Real.pi) Real.pi)
    (he : h.source i j (collarRay (Real.sqrt τ) (sideAngle a)) =
      angularRay (seamPole A (.inr j)) x) : |x| ≤ 360 * Real.sqrt τ := by
  let θ : Real.Angle := A.boundaryAngle j
  let q := angularRay (seamPole A (.inr j)) x
  have hd := (h.source_spec i j (collarRay_mem (Real.sqrt_pos.mpr ht) (sideAngle a))).2.1
  rw [he] at hd
  have H := (norm_snd_le _).trans (collarLift_le_distance hn θ q)
  have e : (collarLift θ q).2 = x := by
    change Real.Angle.toReal ((θ + (x : Real.Angle)) - θ) = x
    rw [add_sub_cancel_left,Real.Angle.toReal_coe_eq_self_iff]
    exact hx
  rw [e,Real.norm_eq_abs] at H
  exact H.trans (by change centreDistance (boundaryCylinderPoint c θ) q ≤ _ at hd; linarith)

def parameterRim (A : FiniteDoublingData c U V) (τ d : ℝ) (i : Fin 2) : Set Real.Angle :=
  {θ | boundaryCylinderPoint c θ ∈ verticalSheets A τ d i}

theorem polygonRay_cut (j : ZMod b) {s t : ℝ} (hs : -Real.pi < s) (ht : t < Real.pi)
    (θ : Real.Angle) :
    θ ∈ polygonRay j '' Ioo s t ↔
      (θ - (regularPolygonPhase b j : Real.Angle)).toReal ∈ Ioo s t := by
  have e (x : ℝ) : polygonRay j x = (regularPolygonPhase b j : Real.Angle) + (x : Real.Angle) := by
    unfold polygonRay
    rw [← regularPolygonPhase_coe]
    rfl
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [e,add_sub_cancel_left,Real.Angle.toReal_coe_eq_self_iff.mpr
      ⟨hs.trans hx.1,(hx.2.trans ht).le⟩]
    exact hx
  · intro h
    exact ⟨_,h,by rw [e,Real.Angle.coe_toReal,add_comm,sub_add_cancel]⟩

def orderedRim (h : collarAtlas (genusZeroNativeData b d) τ d r) (i : Fin 2) :=
  ∃ s t : ZMod b → ℝ, smallPolygonCuts s t ∧
    parameterRim (genusZeroNativeData b d) τ d i = ⋃ j, polygonGap s t j ∧
    ∀ j, h.source i j (collarRay (Real.sqrt τ) (sideAngle true)) =
      boundaryCylinderPoint (realizationCriticalParameter d) (polygonRay j (t j)) ∧
      h.source i (j+1) (collarRay (Real.sqrt τ) (sideAngle false)) =
      boundaryCylinderPoint (realizationCriticalParameter d) (polygonRay j (polygonStep b + s (j+1)))

theorem genusZero_orderedRim (b : ℕ) [NeZero b] {r : ℝ} (hr : 0 < r) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ h : collarAtlas (genusZeroNativeData b d)
      (genusZeroWaist b d) d r, ∀ i, orderedRim h i := by
  have hp := polygonStep_pos b
  filter_upwards [genusZero_rimIntervals b hr,genusZero_window_height b
    (show 0 < polygonStep b/1440 by positivity) one_pos,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d he hw hd hd1 h i
  have hn := critical_neck_lower hd hd1
  have ht := genusZeroWaist_pos b d
  obtain ⟨s,t,H,E⟩ := (he h).retained ht i
  have small : smallPolygonCuts s t := by
    intro j
    obtain ⟨⟨hs,hs'⟩,⟨ht₁,ht₂⟩,es,et⟩ := H j
    have L := h.corner_angle_bound hn ht i j false ⟨hs,by linarith⟩ es
    have R := h.corner_angle_bound hn ht i j true ⟨by linarith,ht₂.le⟩ et
    exact ⟨by linarith [(abs_le.mp L).1,hw.1],hs',ht₁,by linarith [(abs_le.mp R).2,hw.1]⟩
  refine ⟨s,t,small,?_,?_⟩
  · ext θ
    rw [small.cover,show θ ∈ parameterRim _ _ _ _ ↔ _ from E θ]
    exact forall_congr' fun k => not_congr
      (polygonRay_cut k (H k).1.1 (H k).2.1.2 θ).symm
  intro j
  have eq (k : ZMod b) (x : ℝ) :
      angularRay (seamPole (genusZeroNativeData b d) (.inr k)) x =
      boundaryCylinderPoint (realizationCriticalParameter d) (polygonRay k x) := by
    unfold polygonRay
    rw [← regularPolygonPhase_coe]
    rfl
  rw [← polygonRay_next]
  exact ⟨(H j).2.2.2.trans (eq j _),(H (j+1)).2.2.1.trans (eq _ _)⟩


end SteklovLean.Realization.Finite.BridgeScale

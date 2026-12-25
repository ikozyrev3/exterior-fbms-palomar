module

public import SteklovLean.Realization.Finite.InitialStackShift
public import SteklovLean.Realization.Finite.StackLiftedBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Smoothness near a mark of the stacking, on a ball of uniform size
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

theorem verticalFactor_smooth {B : Plane → ℝ} {x : Plane} (hB : ContDiffAt ℝ ∞ B x) :
    ContDiffAt ℝ ∞ (verticalFactor B) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ B) x := hB.fderiv_right (by simp)
  have e (v : Plane) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ B x v) x := hd.clm_apply contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (stackGraphArea B) x :=
    ((contDiffAt_const.add ((e _).pow 2)).add ((e _).pow 2)).sqrt (by positivity)
  have hc : ContDiff ℝ ∞ sphereChartDenom := sphereChartDenom_contDiff.of_le le_top
  have hg : ContDiffAt ℝ ∞ (stackGraphDenom B) x := hc.contDiffAt.comp x
    (articleVerticalProductCLM.contDiff.contDiffAt.comp x (contDiffAt_id.prodMk hB))
  exact hg.mul hs

/-- On one ball around the mark the inverse chart and the midpoint heights are smooth, for all pole
positions in a compact range, and the inverse chart is close to its linear part. -/
theorem stack_local {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) {l u : ℝ} (hl : 0 < l)
    (hu : u < 2*Real.pi) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : Plane, ‖x‖ < η →
      ContDiffAt ℝ ∞ (markBase W) x ∧ ‖(4/5:ℝ) • W x-x‖ ≤ 1/50*‖x‖ ∧
      ∀ (J : Type) [Fintype J] (β : ℝ) (w ψ : J → ℝ), (∀ j, ψ j ∈ Icc l u) →
        (∀ j, ψ j+(W x).2 ∈ Ioo (0:ℝ) (2*Real.pi)) ∧
        ContDiffAt ℝ ∞ (fun y => middleHeight W ((β,(w,ψ)),y)) x := by
  let f : Plane → ℝ := fun q => BoundaryCollar.field (4/5) q.1 q.2
  let K : Set Plane := (fun φ : ℝ => (stackTime,φ)) '' Icc l u
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have sub : K ⊆ interior {z | ContDiffAt ℝ ∞ f z} := by
    rintro _ ⟨φ,hφ,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (collar_field_near ⟨hl.trans_le hφ.1,hφ.2.trans_lt hu⟩)
  obtain ⟨ζ,hζ,H⟩ := hK.exists_thickening_subset_open isOpen_interior sub
  have dn : HasFDerivAt (nativeBoundaryHorizontal (4/5) 0)
      ((4/5:ℝ) • ContinuousLinearMap.id ℝ Plane) 0 := by
    let q : Plane := (Real.artanh (4/5),0)
    let H := articleHorizontalProjection (articleAnnulusVerticalParam (4/5) 0)
    have hT : HasFDerivAt (fun w : Plane => q+w) (ContinuousLinearMap.id ℝ Plane) 0 := by
      simpa using (hasFDerivAt_id (0:Plane)).const_add q
    have hH : HasFDerivAt H ((4/5:ℝ) • ContinuousLinearMap.id ℝ Plane) (q+0) := by
      simpa [H,q] using articleAnnulusVerticalParam_horizontal_hasFDerivAt
        (c := 4/5) (by norm_num) (by norm_num) 0
    have hh := hH.comp 0 hT
    change HasFDerivAt (fun w => H (q+w)) _ 0 at hh
    have he : (fun w => H (q+w)) = nativeBoundaryHorizontal (4/5) 0 := by
      funext w
      cases w
      rfl
    rw [he] at hh
    simpa only [ContinuousLinearMap.comp_id] using hh
  have ln := (hasFDerivAt_iff_isLittleO_nhds_zero.mp dn).def (show (0:ℝ) < 1/200 by norm_num)
  obtain ⟨ε,hε,lin⟩ := Metric.eventually_nhds_iff_ball.mp ln
  obtain ⟨ε',hε',near⟩ := Metric.eventually_nhds_iff_ball.mp hW.near
  let g := min (min ζ ε) (min l (2*Real.pi-u))
  have hg : 0 < g := lt_min (lt_min hζ hε) (lt_min hl (by linarith))
  refine ⟨min (min δ ε') (g/8),lt_min (lt_min hW.pos hε') (by positivity),fun x hx => ?_⟩
  simp only [lt_min_iff] at hx
  obtain ⟨⟨x1,x2⟩,x3⟩ := hx
  obtain ⟨sW,sB⟩ := near x (mem_ball_zero_iff.mpr x2)
  obtain ⟨i₁,i₂,_⟩ := hW.inverse 0 x (mem_closedBall_zero_iff.mpr x1.le)
  have nW : ‖W x‖ < g := by linarith
  have g1 : g ≤ ζ := (min_le_left _ _).trans (min_le_left _ _)
  have g2 : g ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have g3 : g ≤ l := (min_le_right _ _).trans (min_le_left _ _)
  have g4 : g ≤ 2*Real.pi-u := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨sB,?_,fun J _ β w ψ hψ => ?_⟩
  · have h := lin (W x) (mem_ball_zero_iff.mpr (nW.trans_le g2))
    have z : nativeBoundaryHorizontal (4/5) 0 0 = 0 := native_zero hW
    rw [zero_add,z,sub_zero,i₁] at h
    change ‖x-(4/5:ℝ) • W x‖ ≤ _ at h
    rw [norm_sub_rev]
    linarith
  have w2 : |(W x).2| < g := (norm_snd_le (W x)).trans_lt nW
  rw [abs_lt] at w2
  refine ⟨fun j => ⟨by linarith [(hψ j).1],by linarith [(hψ j).2]⟩,?_⟩
  refine (verticalFactor_smooth sB).mul ?_
  unfold middleField
  have h1 : ContDiffAt ℝ ∞ (fun y : Plane => β*upsilon (4/5) (stackTime+(W y).1)) x := by fun_prop
  refine h1.add (ContDiffAt.sum fun j _ => contDiffAt_const.mul ?_)
  have hf : ContDiffAt ℝ ∞ f (stackTime+(W x).1,ψ j+(W x).2) := by
    refine interior_subset (H (mem_thickening_iff.mpr ⟨(stackTime,ψ j),⟨ψ j,hψ j,rfl⟩,?_⟩))
    rw [dist_eq_norm,show ((stackTime+(W x).1,ψ j+(W x).2) : Plane)-(stackTime,ψ j) = W x by
      ext <;> simp]
    exact nW.trans_le g1
  exact ContDiffAt.comp (g := f) (f := fun y : Plane => (stackTime+(W y).1,ψ j+(W y).2)) x hf
    (by fun_prop)

end SteklovLean.Realization.Finite.InitialError

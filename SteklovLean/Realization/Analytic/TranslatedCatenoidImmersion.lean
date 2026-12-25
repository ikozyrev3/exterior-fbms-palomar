module

public import SteklovLean.Realization.Analytic.NeckCatenoidNativeGeometry

@[expose] public section

/-! Actual translated catenoid immersion charts, using explicit translated
local charts. The translation is retained in the map itself. -/
noncomputable section
open Manifold
open scoped ContDiff Manifold
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.ImmersionCoordinates (Ambient3 C2Immersion)
open Set

def translatedCatenoidChart {a : ℝ} (ha : 0<a) (p : ℝ × ℝ)
    (W : Set Ambient3) (hW : IsOpen W) (z : Ambient3) :
    OpenPartialHomeomorph Ambient3 Ambient3 :=
  (Homeomorph.addRight z).toOpenPartialHomeomorph.trans (catenoidAmbientChart ha p W hW)

theorem translatedCatenoidChart_mem_maximalAtlas {a : ℝ} (ha : 0<a) (p : ℝ × ℝ)
    (W : Set Ambient3) (hW : IsOpen W)
    (hd : ContDiffOn ℝ 2 (catenoidLocalTubeChart ha p).symm W) (z : Ambient3) :
    translatedCatenoidChart ha p W hW z ∈
      IsManifold.maximalAtlas 𝓘(ℝ, Ambient3) 2 Ambient3 := by
  rw [IsManifold.mem_maximalAtlas_iff]
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · have h := (catenoidAmbientChart_contDiffOn ha p W hW hd).comp
      ((contDiff_id.add contDiff_const).contDiffOn (s :=
        (translatedCatenoidChart ha p W hW z).source))
      (by intro x hx; exact hx.2)
    simpa [translatedCatenoidChart,contDiffPregroupoid,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,Function.comp] using! h
  · have hh : ContDiff ℝ 2 (fun x => (catenoidAmbientChart ha p W hW).symm x - z) :=
      (catenoidAmbientChart_symm_contDiff ha p W hW).sub contDiff_const
    have h := hh.contDiffOn (s := (translatedCatenoidChart ha p W hW z).target)
    simpa [translatedCatenoidChart,contDiffPregroupoid,modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm,Function.comp,sub_eq_add_neg] using! h

theorem translatedCatenoid_isImmersion {a : ℝ} (ha : 0<a) (z : Ambient3) :
    IsImmersion 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Ambient3) 2 (fun p => euclideanCatenoid a p-z) := by
  refine IsImmersionOfComplement.isImmersion (F := ℝ) (fun p => ?_)
  obtain ⟨W,hW,hpW,hWt,hd⟩ := catenoidLocalTubeChart_smooth_neighborhood ha p
  let V := catenoidStraighteningDomain ha p
  let dom := OpenPartialHomeomorph.ofSet V (isOpen_catenoidStraighteningDomain ha p)
  have hdom : dom ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) 2 (ℝ × ℝ) := by
    rw [IsManifold.mem_maximalAtlas_iff]
    apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor <;>
      simpa [contDiffPregroupoid,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
        Function.comp] using! (contDiff_id : ContDiff ℝ 2 (id : (ℝ × ℝ) → ℝ × ℝ)).contDiffOn (s := V)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    ((contDiff_euclideanCatenoid a).continuous.sub continuous_const).continuousAt
    (catenoidTransverseFrameEquiv ha p) dom (translatedCatenoidChart ha p W hW z)
    (mem_catenoidStraighteningDomain ha p) ?_ hdom
    (translatedCatenoidChart_mem_maximalAtlas ha p W hW hd z) ?_
  · change euclideanCatenoid a p-z ∈ Set.univ ∩
      (fun x => x+z) ⁻¹' (catenoidAmbientChart ha p W hW).source
    simp only [mem_inter_iff,mem_univ,true_and,mem_preimage,sub_add_cancel]
    rw [catenoidAmbientChart_source]
    exact ⟨hWt hpW,hpW⟩
  · intro v hv
    have hv' : v ∈ catenoidStraighteningDomain ha p := by
      simpa [OpenPartialHomeomorph.extend_target,modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm,dom,V] using hv
    change (catenoidAmbientChart ha p W hW) ((euclideanCatenoid a v-z)+z)=_
    rw [sub_add_cancel]
    exact catenoidLocalTubeChart_straightens ha p v hv' |> congrArg (catenoidTransverseFrameEquiv ha p)

def translatedCatenoidImmersion {a : ℝ} (ha : 0<a) (z : Ambient3) :
    C2Immersion 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) where
  toFun := fun p => euclideanCatenoid a p-z
  isImmersion := translatedCatenoid_isImmersion ha z

theorem translatedCatenoidImmersion_ambientDifferential {a : ℝ} (ha : 0<a)
    (z : Ambient3) (p : ℝ × ℝ) :
    SteklovLean.ImmersionInducedMetric.ambientDifferential (translatedCatenoidImmersion ha z) p =
      SteklovLean.ImmersionInducedMetric.ambientDifferential (euclideanCatenoidImmersion ha) p := by
  rw [euclideanCatenoidImmersion_ambientDifferential]
  unfold SteklovLean.ImmersionInducedMetric.ambientDifferential mvfderiv
  simp only [mfderiv_eq_fderiv]
  exact ((hasStrictFDerivAt_euclideanCatenoid a p).hasFDerivAt.sub_const z).fderiv

end Steklov.Realization.Analytic.Neck

module

public import SteklovLean.Realization.Analytic.NeckCatenoidLocalTube

@[expose] public section

/-! Restrict the inverse-function chart to a genuine open C² neighborhood.
The center-dependent transverse frame identifies the product with Ambient3. -/
noncomputable section
open Manifold
open scoped ContDiff Manifold
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.ImmersionCoordinates (Ambient3)
open Set

theorem catenoidLocalTubeChart_smooth_neighborhood {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    ∃ W : Set Ambient3, IsOpen W ∧ euclideanCatenoid a p ∈ W ∧
      W ⊆ (catenoidLocalTubeChart ha p).target ∧
      ContDiffOn ℝ 2 (catenoidLocalTubeChart ha p).symm W := by
  have h : ContDiffWithinAt ℝ 2 (catenoidLocalTubeChart ha p).symm
      Set.univ (euclideanCatenoid a p) :=
    ((contDiffAt_catenoidLocalTubeChart_symm ha p).of_le (by norm_num)).contDiffWithinAt
  obtain ⟨U, hU, hd⟩ := (contDiffWithinAt_iff_contDiffOn_nhds (by norm_num)).mp h
  simp only [Set.insert_eq_of_mem (Set.mem_univ _), nhdsWithin_univ] at hU
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
  refine ⟨V ∩ (catenoidLocalTubeChart ha p).target,
    hV.inter (catenoidLocalTubeChart ha p).open_target,
    ⟨hpV,catenoidLocalTubeChart_image_mem_target ha p⟩, inter_subset_right, ?_⟩
  exact hd.mono (inter_subset_left.trans hVU)

/-- An ambient straightening chart, restricted where its inverse-function map is C². -/
def catenoidAmbientChart {a : ℝ} (ha : 0<a) (p : ℝ × ℝ)
    (W : Set Ambient3) (hW : IsOpen W) : OpenPartialHomeomorph Ambient3 Ambient3 :=
  ((catenoidLocalTubeChart ha p).symm.restrOpen W hW).trans
    (catenoidTransverseFrameEquiv ha p).toHomeomorph.toOpenPartialHomeomorph

theorem catenoidAmbientChart_source {a : ℝ} (ha : 0<a) (p : ℝ × ℝ)
    (W : Set Ambient3) (hW : IsOpen W) :
    (catenoidAmbientChart ha p W hW).source = (catenoidLocalTubeChart ha p).target ∩ W := by
  simp [catenoidAmbientChart]

theorem catenoidAmbientChart_contDiffOn {a : ℝ} (ha : 0<a) (p : ℝ × ℝ)
    (W : Set Ambient3) (hW : IsOpen W)
    (hd : ContDiffOn ℝ 2 (catenoidLocalTubeChart ha p).symm W) :
    ContDiffOn ℝ 2 (catenoidAmbientChart ha p W hW)
      (catenoidAmbientChart ha p W hW).source := by
  rw [catenoidAmbientChart_source]
  exact (catenoidTransverseFrameEquiv ha p).contDiff.comp_contDiffOn
    (hd.mono inter_subset_right)

theorem catenoidAmbientChart_symm_contDiff {a : ℝ} (ha : 0<a) (p : ℝ × ℝ)
    (W : Set Ambient3) (hW : IsOpen W) :
    ContDiff ℝ 2 (catenoidAmbientChart ha p W hW).symm := by
  exact ((contDiff_catenoidLocalTube a p).of_le (by norm_num)).comp
    (catenoidTransverseFrameEquiv ha p).symm.contDiff

theorem catenoidAmbientChart_mem_maximalAtlas {a : ℝ} (ha : 0<a) (p : ℝ × ℝ)
    (W : Set Ambient3) (hW : IsOpen W)
    (hd : ContDiffOn ℝ 2 (catenoidLocalTubeChart ha p).symm W) :
    catenoidAmbientChart ha p W hW ∈ IsManifold.maximalAtlas 𝓘(ℝ, Ambient3) 2 Ambient3 := by
  rw [IsManifold.mem_maximalAtlas_iff]
  apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  constructor
  · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp] using catenoidAmbientChart_contDiffOn ha p W hW hd
  · simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp] using (catenoidAmbientChart_symm_contDiff ha p W hW).contDiffOn

/-- The actual catenoid on its real covering plane, with native manifold immersion charts. -/
theorem euclideanCatenoid_isImmersion {a : ℝ} (ha : 0<a) :
    IsImmersion 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Ambient3) 2 (euclideanCatenoid a) := by
  refine IsImmersionOfComplement.isImmersion (F := ℝ) (fun p => ?_)
  obtain ⟨W,hW,hpW,hWt,hd⟩ := catenoidLocalTubeChart_smooth_neighborhood ha p
  let V := catenoidStraighteningDomain ha p
  let dom := OpenPartialHomeomorph.ofSet V (isOpen_catenoidStraighteningDomain ha p)
  have hdom : dom ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) 2 (ℝ × ℝ) := by
    rw [IsManifold.mem_maximalAtlas_iff]
    apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor <;>
      simpa [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.comp] using! (contDiff_id : ContDiff ℝ 2 (id : (ℝ × ℝ) → ℝ × ℝ)).contDiffOn
          (s := V)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (contDiff_euclideanCatenoid a).continuous.continuousAt
    (catenoidTransverseFrameEquiv ha p) dom (catenoidAmbientChart ha p W hW)
    (mem_catenoidStraighteningDomain ha p) ?_ hdom
    (catenoidAmbientChart_mem_maximalAtlas ha p W hW hd) ?_
  · rw [catenoidAmbientChart_source]
    exact ⟨hWt hpW,hpW⟩
  · intro v hv
    have hv' : v ∈ catenoidStraighteningDomain ha p := by
      simpa [OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, dom, V] using hv
    change (catenoidTransverseFrameEquiv ha p)
      ((catenoidLocalTubeChart ha p).symm (euclideanCatenoid a v)) =
      (catenoidTransverseFrameEquiv ha p) (v,0)
    rw [catenoidLocalTubeChart_straightens ha p v hv']

def euclideanCatenoidImmersion {a : ℝ} (ha : 0<a) :
    SteklovLean.ImmersionCoordinates.C2Immersion 𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) where
  toFun := euclideanCatenoid a
  isImmersion := euclideanCatenoid_isImmersion ha

end Steklov.Realization.Analytic.Neck

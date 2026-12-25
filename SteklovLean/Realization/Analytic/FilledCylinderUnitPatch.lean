module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.Realization.Analytic.FilledCylinderSource
public import SteklovLean.Realization.Analytic.Holder.CircleDifferenceLift

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! Literal unit-width cylinder charts on the closed infinite end.
The lower radial chart edge is allowed to equal the end boundary. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Set Holder Neck
local instance localInstance_56b16c9d_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev FilledUnitPatch (t : ℝ) := Icc t (t+1) × Icc (0 : ℝ) 1

def filledUnitPatchMap {a : ℝ} (t : Ici a) (θ : ℝ) (p : FilledUnitPatch t.val) :
    FilledCylinder a :=
  (⟨p.1.val,t.property.trans p.1.property.1⟩,((θ+p.2.val : ℝ) : AddCircle (2*Real.pi)))

theorem filledUnitPatchMap_dist {a : ℝ} (t : Ici a) (θ : ℝ)
    (p q : FilledUnitPatch t.val) :
    dist (filledUnitPatchMap t θ p) (filledUnitPatchMap t θ q)=dist p q := by
  have hang : |(θ+p.2.val)-(θ+q.2.val)|≤|2*Real.pi|/2 := by
    rw [abs_of_pos (by positivity : 0<2*Real.pi),abs_le]
    constructor <;> linarith [p.2.property.1,p.2.property.2,q.2.property.1,q.2.property.2,Real.pi_gt_three]
  have hc : dist (((θ+p.2.val : ℝ) : AddCircle (2*Real.pi)))
      (((θ+q.2.val : ℝ) : AddCircle (2*Real.pi)))=|(θ+p.2.val)-(θ+q.2.val)| := by
    rw [dist_eq_norm,← AddCircle.coe_sub]
    exact (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity : 2*Real.pi≠0)).mpr hang
  change max |p.1.val-q.1.val| (dist _ _)=max |p.1.val-q.1.val| |p.2.val-q.2.val|
  dsimp only [filledUnitPatchMap]
  rw [hc,show (θ+p.2.val)-(θ+q.2.val)=p.2.val-q.2.val by ring]

theorem isometry_filledUnitPatchMap {a : ℝ} (t : Ici a) (θ : ℝ) :
    Isometry (filledUnitPatchMap t θ) :=
  Isometry.of_dist_eq (filledUnitPatchMap_dist t θ)

theorem filledUnitPatches_cover {a : ℝ} (p : FilledCylinder a) :
    ∃ (t : Ici a) (θ : ℝ) (x : FilledUnitPatch t.val), filledUnitPatchMap t θ x=p := by
  obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective p.2
  refine ⟨p.1,θ,(⟨p.1.val,⟨le_rfl,by linarith⟩⟩,⟨0,by constructor <;> norm_num⟩),?_⟩
  apply Prod.ext
  · apply Subtype.ext; rfl
  · simpa only [filledUnitPatchMap,add_zero] using hθ

theorem filledUnitPatches_cover_near_pair {a : ℝ} (p q : FilledCylinder a)
    (hpq : dist p q≤1) :
    ∃ (t : Ici a) (θ : ℝ) (x y : FilledUnitPatch t.val),
      filledUnitPatchMap t θ x=p ∧ filledUnitPatchMap t θ y=q := by
  obtain ⟨u,hu⟩ := QuotientAddGroup.mk_surjective p.2
  obtain ⟨h,hh,hd⟩ := exists_circle_difference_lift p.2 q.2
  have hrad : |p.1.val-q.1.val|≤1 :=
    (le_max_left _ _).trans hpq
  have hang : |h|≤1 := hd.le.trans ((le_max_right _ _).trans hpq)
  have hr := abs_le.mp hrad
  have ha := abs_le.mp hang
  let t : Ici a := ⟨min p.1.val q.1.val,(show a≤min p.1.val q.1.val from le_min p.1.property q.1.property)⟩
  let θ := min u (u-h)
  have hpt : p.1.val∈Icc t.val (t.val+1) := by
    refine ⟨min_le_left _ _,?_⟩
    have hm : p.1.val-1≤min p.1.val q.1.val := le_min (by linarith) (by linarith [hr.2])
    change p.1.val≤min p.1.val q.1.val+1
    linarith
  have hqt : q.1.val∈Icc t.val (t.val+1) := by
    refine ⟨min_le_right _ _,?_⟩
    have hm : q.1.val-1≤min p.1.val q.1.val := le_min (by linarith [hr.1]) (by linarith)
    change q.1.val≤min p.1.val q.1.val+1
    linarith
  have hpu : u-θ∈Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.mpr (min_le_left _ _),?_⟩
    have hm : u-1≤min u (u-h) := le_min (by linarith) (by linarith [ha.2])
    change u-min u (u-h)≤1
    linarith
  have hqu : (u-h)-θ∈Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.mpr (min_le_right _ _),?_⟩
    have hm : (u-h)-1≤min u (u-h) := le_min (by linarith [ha.1]) (by linarith)
    change (u-h)-min u (u-h)≤1
    linarith
  refine ⟨t,θ,(⟨p.1.val,hpt⟩,⟨u-θ,hpu⟩),(⟨q.1.val,hqt⟩,⟨(u-h)-θ,hqu⟩),?_,?_⟩
  · apply Prod.ext
    · apply Subtype.ext; rfl
    · change ((θ+(u-θ) : ℝ) : AddCircle (2*Real.pi))=p.2
      simpa only [add_sub_cancel] using hu
  · apply Prod.ext
    · apply Subtype.ext; rfl
    · change ((θ+((u-h)-θ) : ℝ) : AddCircle (2*Real.pi))=q.2
      rw [add_sub_cancel,AddCircle.coe_sub,hu]
      exact hh

end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Assembly.SmoothSurface

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.FreeBoundary
end SteklovLean.Realization.Finite.FreeBoundary
namespace SteklovLean.Realization.Finite.StackOuter
end SteklovLean.Realization.Finite.StackOuter

@[expose] public section

/-! # The derivatives of the inclusion in the charts of the patches

In the chart of a patch the inclusion of the surface is the parametrization `F` of the patch. The one-sided derivatives of the model
statement are therefore the derivatives of `F`. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary

local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Set E3} {X : E3}

/-- The coordinates of the plane as a linear equivalence. -/
def planeCoord : (ℝ × ℝ) ≃L[ℝ] E2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => WithLp.toLp 2 ![z.1,z.2]
      invFun := fun x => (x 0,x 1)
      map_add' := fun z w => by ext i; fin_cases i <;> rfl
      map_smul' := fun c z => by ext i; fin_cases i <;> rfl
      left_inv := fun z => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }

theorem planeCoord_zero (z : ℝ × ℝ) : planeCoord z 0 = z.1 := rfl

theorem planeCoord_e₁ : planeCoord (1,0) = WithLp.toLp 2 ![(1:ℝ),0] := rfl

theorem planeCoord_e₂ : planeCoord (0,1) = WithLp.toLp 2 ![0,(1:ℝ)] := rfl

/-- The parametrization of a patch on `ℝ × ℝ`. -/
def SmoothPatch.param (P : SmoothPatch S X) (z : ℝ × ℝ) : E3 := P.F (planeCoord z)

/-- The parameter of the centre. -/
def SmoothPatch.centre (P : SmoothPatch S X) : ℝ × ℝ := planeCoord.symm (P.G X)

theorem SmoothPatch.param_centre (P : SmoothPatch S X) (hX : X ∈ S) : P.param P.centre = X := by
  unfold SmoothPatch.param SmoothPatch.centre
  rw [planeCoord.apply_symm_apply,(P.back X ⟨hX,P.mem⟩).2.2]

theorem SmoothPatch.smoothAt (P : SmoothPatch S X) {x : E2} (hx : x ∈ P.O) : ContDiffAt ℝ ∞ P.F x :=
  P.smoothF.contDiffAt (P.openO.mem_nhds hx)

theorem SmoothPatch.injective_fderiv (P : SmoothPatch S X) (hX : X ∈ S) : Injective (fderiv ℝ P.F (P.G X)) := by
  have b := P.back X ⟨hX,P.mem⟩
  have dF : HasFDerivAt P.F (fderiv ℝ P.F (P.G X)) (P.G X) := ((P.smoothAt b.1).differentiableAt (by simp)).hasFDerivAt
  have dG : HasFDerivAt P.G (fderiv ℝ P.G X) (P.F (P.G X)) := by
    rw [b.2.2]
    exact ((P.smoothG.contDiffAt (P.openW.mem_nhds P.mem)).differentiableAt (by simp)).hasFDerivAt
  have e := (dG.comp (P.G X) dF).unique ((hasFDerivAt_id (P.G X)).congr_of_eventuallyEq
    (by filter_upwards [P.openO.mem_nhds b.1] with x hx; exact P.left x hx))
  exact LeftInverse.injective (g := fderiv ℝ P.G X) fun v => congrArg (fun T : E2 →L[ℝ] E2 => T v) e

theorem SmoothPatch.fderiv_param (P : SmoothPatch S X) {z : ℝ × ℝ} (hz : planeCoord z ∈ P.O) :
    fderiv ℝ P.param z = (fderiv ℝ P.F (planeCoord z)).comp (planeCoord : (ℝ × ℝ) →L[ℝ] E2) :=
  (((P.smoothAt hz).differentiableAt (by simp)).hasFDerivAt.comp z planeCoord.hasFDerivAt).fderiv

theorem SmoothPatch.fderiv2_param (P : SmoothPatch S X) (hX : X ∈ S) (v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ P.param) P.centre v w = fderiv ℝ (fderiv ℝ P.F) (P.G X) (planeCoord v) (planeCoord w) := by
  have b := P.back X ⟨hX,P.mem⟩
  have c : planeCoord P.centre = P.G X := planeCoord.apply_symm_apply _
  have ev : fderiv ℝ P.param =ᶠ[𝓝 P.centre] fun z => (fderiv ℝ P.F (planeCoord z)).comp (planeCoord : (ℝ × ℝ) →L[ℝ] E2) := by
    have : ∀ᶠ z in 𝓝 P.centre, planeCoord z ∈ P.O :=
      planeCoord.continuous.continuousAt.eventually (P.openO.mem_nhds (by rw [c]; exact b.1))
    exact this.mono fun z hz => P.fderiv_param hz
  have d : HasFDerivAt (fderiv ℝ P.F) (fderiv ℝ (fderiv ℝ P.F) (P.G X)) (planeCoord P.centre) := by
    rw [c]
    exact (((P.smoothAt b.1).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e := ((d.comp P.centre planeCoord.hasFDerivAt).clm_comp (hasFDerivAt_const (planeCoord : (ℝ × ℝ) →L[ℝ] E2) P.centre)).fderiv
  rw [ev.fderiv_eq]
  have e' := congrArg (fun T => T v w) e
  refine e'.trans ?_
  simp

/-- A patch is a chart in the sense of the geometric theorems. -/
theorem SmoothPatch.surfaceChart (P : SmoothPatch S X) (hX : X ∈ S) : surfaceChart S P.param {z | 0 ≤ z.1} P.centre := by
  have b := P.back X ⟨hX,P.mem⟩
  have c : planeCoord P.centre = P.G X := planeCoord.apply_symm_apply _
  have o : planeCoord P.centre ∈ P.O := by rw [c]; exact b.1
  have sm : ContDiffAt ℝ ∞ P.param P.centre := (P.smoothAt o).comp P.centre planeCoord.contDiff.contDiffAt
  have nO : ∀ᶠ z in 𝓝 P.centre, planeCoord z ∈ P.O := planeCoord.continuous.continuousAt.eventually (P.openO.mem_nhds o)
  refine ⟨sm.of_le (by simp),?_,?_,?_,?_,le_antisymm ?_ ?_⟩
  · rw [P.fderiv_param o,c]
    exact (P.injective_fderiv hX).comp planeCoord.injective
  · exact convex_halfSpace_ge (f := fun z : ℝ × ℝ => z.1) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0
  · refine ⟨(1,0),mem_interior_iff_mem_nhds.mpr ?_⟩
    exact (continuous_fst.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < ((1,0) : ℝ × ℝ).1 by norm_num))).mono fun _ h => le_of_lt h
  · change 0 ≤ P.centre.1
    rw [← planeCoord_zero,c]
    exact b.2.1
  · refine tendsto_nhdsWithin_iff.mpr ⟨sm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [nO.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h₁ h₂
    exact (P.maps _ h₁ h₂).1
  · intro A hA
    rw [P.param_centre hX]
    have t : Tendsto (fun Z => planeCoord.symm (P.G Z)) (𝓝[S] X) (𝓝[{z | 0 ≤ z.1}] P.centre) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · exact (planeCoord.symm.continuous.continuousAt.comp
          (P.smoothG.contDiffAt (P.openW.mem_nhds P.mem)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (P.openW.mem_nhds P.mem)] with Z h₁ h₂
        rw [← planeCoord_zero,planeCoord.apply_symm_apply]
        exact (P.back Z ⟨h₁,h₂⟩).2.1
    filter_upwards [t.eventually (mem_map.mp hA),self_mem_nhdsWithin,nhdsWithin_le_nhds (P.openW.mem_nhds P.mem)] with Z h₁ h₂ h₃
    change P.F (planeCoord (planeCoord.symm (P.G Z))) ∈ A at h₁
    rwa [planeCoord.apply_symm_apply,(P.back Z ⟨h₂,h₃⟩).2.2] at h₁

/-! ### The manifold charts -/

variable (P : (X : ↥S) → SmoothPatch S X) (X : ↥S)

theorem chart_centre : letI := surfaceCharts P; extChartAt (𝓡∂ 2) X X = (P X).G X := (P X).chart_val X (P X).mem

theorem chart_inclusion {y : E2} (o : y ∈ (P X).O) (r : y ∈ range (𝓡∂ 2)) :
    letI := surfaceCharts P; ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm) y = (P X).F y := by
  letI := surfaceCharts P
  rw [range_modelWithCornersEuclideanHalfSpace] at r
  have o' : ((𝓡∂ 2).symm y).val ∈ (P X).O := by rwa [model_symm r]
  change (((P X).chart X).symm ((𝓡∂ 2).symm y)).val = _
  rw [(P X).chart_symm X o',model_symm r]

theorem centre_mem : (P X).G X ∈ (P X).O ∧ (P X).G X ∈ range (𝓡∂ 2) := by
  have b := (P X).back X ⟨X.2,(P X).mem⟩
  exact ⟨b.1,by rw [range_modelWithCornersEuclideanHalfSpace]; exact b.2.1⟩

theorem chart_fderiv {y : E2} (o : y ∈ (P X).O) (r : y ∈ range (𝓡∂ 2)) :
    letI := surfaceCharts P
    fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm) (range (𝓡∂ 2)) y = fderiv ℝ (P X).F y := by
  letI := surfaceCharts P
  have ev : (Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm =ᶠ[𝓝[range (𝓡∂ 2)] y] (P X).F := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ((P X).openO.mem_nhds o)] with z h₁ h₂ using chart_inclusion P X h₂ h₁
  rw [ev.fderivWithin_eq (chart_inclusion P X o r)]
  exact (((P X).smoothAt o).differentiableAt (by simp)).fderivWithin ((𝓡∂ 2).uniqueDiffOn y r)

theorem chart_fderiv2 (v w : E2) :
    letI := surfaceCharts P
    fderivWithin ℝ (fun y => fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm) (range (𝓡∂ 2)) y v)
      (range (𝓡∂ 2)) ((P X).G X) w = fderiv ℝ (fderiv ℝ (P X).F) ((P X).G X) w v := by
  letI := surfaceCharts P
  obtain ⟨o,r⟩ := centre_mem P X
  have ev : (fun y => fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm) (range (𝓡∂ 2)) y v)
      =ᶠ[𝓝[range (𝓡∂ 2)] (P X).G X] fun y => fderiv ℝ (P X).F y v := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds ((P X).openO.mem_nhds o)] with z h₁ h₂
    rw [chart_fderiv P X h₂ h₁]
  have d : HasFDerivAt (fderiv ℝ (P X).F) (fderiv ℝ (fderiv ℝ (P X).F) ((P X).G X)) ((P X).G X) :=
    ((((P X).smoothAt o).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have d' := d.clm_apply (hasFDerivAt_const v ((P X).G X))
  rw [ev.fderivWithin_eq (by rw [chart_fderiv P X o r]),d'.hasFDerivWithinAt.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ r)]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The differential of the inclusion is the derivative of the parametrization. -/
theorem chart_mvfderiv (v : E2) :
    letI := surfaceCharts P
    mvfderiv (𝓡∂ 2) (Subtype.val : ↥S → E3) X v = fderiv ℝ (P X).F ((P X).G X) v := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  obtain ⟨o,r⟩ := centre_mem P X
  have md : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ,E3) (Subtype.val : ↥S → E3) X :=
    (surface_immersion P le_rfl).contMDiff.mdifferentiable (by simp) X
  have e : mfderiv (𝓡∂ 2) 𝓘(ℝ,E3) (Subtype.val : ↥S → E3) X = fderiv ℝ (P X).F ((P X).G X) := by
    rw [mfderiv,ite_eq_left md,← chart_fderiv P X o r,chart_centre P X]
    exact ContinuousLinearMap.ext fun w => rfl
  change mfderiv (𝓡∂ 2) 𝓘(ℝ,E3) (Subtype.val : ↥S → E3) X v = _
  exact congrArg (fun T : E2 →L[ℝ] E3 => T v) e


end SteklovLean.Realization.Assembly

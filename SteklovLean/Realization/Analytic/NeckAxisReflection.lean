module

public import SteklovLean.Realization.Analytic.NeckC2AngularReflection

@[expose] public section

/-! The reflection `φ ↦ -φ` of a neck, the symmetry of the doubling at a centre on the axis. The construction is the one of
`NeckAngularReflection` and `NeckC2AngularReflection` (reflection `φ ↦ π - φ`). -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set

def neckAxisReflectionPoint (S : ℝ) (p : AngularCylinder S) : AngularCylinder S :=
  (p.1,-p.2)

theorem neckAxisReflectionPoint_involution (S : ℝ) (p : AngularCylinder S) :
    neckAxisReflectionPoint S (neckAxisReflectionPoint S p) = p := by
  apply Prod.ext
  · rfl
  · exact neg_neg p.2

theorem neckAxisReflectionPoint_isometry (S : ℝ) : Isometry (neckAxisReflectionPoint S) := by
  apply Isometry.of_dist_eq
  intro p q
  change max (dist p.1 q.1) (dist (-p.2) (-q.2)) = _
  rw [dist_neg_neg]
  rfl

def neckAxisReflectionMap (S : ℝ) : C(AngularCylinder S,AngularCylinder S) :=
  ⟨neckAxisReflectionPoint S,(neckAxisReflectionPoint_isometry S).continuous⟩

def neckAxisReflectionCLM (S : ℝ) (α : ℝ≥0) : AngularSource S α →L[ℝ] AngularSource S α :=
  nonexpandingSourcePullbackCLM α (neckAxisReflectionMap S) (neckAxisReflectionPoint_isometry S).lipschitzWith

theorem neckAxisReflectionCLM_values (S : ℝ) (α : ℝ≥0) (q : AngularSource S α) (p : AngularCylinder S) :
    values (neckAxisReflectionCLM S α q) p = values q (neckAxisReflectionPoint S p) := rfl

theorem neckAxisReflectionCLM_involution (S : ℝ) (α : ℝ≥0) (q : AngularSource S α) :
    neckAxisReflectionCLM S α (neckAxisReflectionCLM S α q) = q := by
  apply source_ext
  intro p
  simp only [neckAxisReflectionCLM_values,neckAxisReflectionPoint_involution]

theorem norm_neckAxisReflectionCLM_apply (S : ℝ) (α : ℝ≥0) (q : AngularSource S α) :
    ‖neckAxisReflectionCLM S α q‖ = ‖q‖ := by
  have h (f : AngularSource S α) : ‖neckAxisReflectionCLM S α f‖ ≤ ‖f‖ :=
    norm_nonexpandingSourcePullback_le (neckAxisReflectionMap S) (neckAxisReflectionPoint_isometry S).lipschitzWith f
  apply le_antisymm (h q)
  simpa only [neckAxisReflectionCLM_involution] using h (neckAxisReflectionCLM S α q)

theorem neckRadialCompatible_axisReflection {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u v : AngularSource S α) (h : (u,v) ∈ neckRadialCompatibleSubmodule hS α) :
    (neckAxisReflectionCLM S α u,neckAxisReflectionCLM S α v) ∈ neckRadialCompatibleSubmodule hS α := by
  apply (mem_neckRadialCompatibleSubmodule_iff hS _).mpr
  intro θ s t
  exact (mem_neckRadialCompatibleSubmodule_iff hS _).mp h (-θ) s t

theorem neckAngularCompatible_axisReflection (S : ℝ) {α : ℝ≥0}
    (u v : AngularSource S α) (h : (u,v) ∈ neckAngularCompatibleSubmodule S α) :
    (neckAxisReflectionCLM S α u,-neckAxisReflectionCLM S α v) ∈ neckAngularCompatibleSubmodule S α := by
  apply neckAngularCompatible_of_hasDerivAt
  intro t θ
  have hd := (neckAngularCompatible_hasDerivAt S u v h t (-θ)).comp θ (hasDerivAt_neg θ)
  have hf : (fun x : ℝ => values (neckAxisReflectionCLM S α u) (t,(x : AddCircle (2*Real.pi)))) =
      (fun x : ℝ => values u (t,((-x : ℝ) : AddCircle (2*Real.pi)))) := by
    funext x
    change values u (t,-(x : AddCircle (2*Real.pi))) = _
    rw [AddCircle.coe_neg]
  rw [hf]
  change HasDerivAt _ (-(values v (t,-(θ : AddCircle (2*Real.pi))))) θ
  simpa only [Function.comp_def,mul_neg_one,AddCircle.coe_neg] using! hd

def neckC2AxisReflectionAmbient (S : ℝ) (α : ℝ≥0) : NeckC2HolderAmbient S α →L[ℝ] NeckC2HolderAmbient S α :=
  let R := neckAxisReflectionCLM S α
  R.prodMap (R.prodMap ((-R).prodMap (R.prodMap ((-R).prodMap R))))

theorem neckC2AxisReflectionAmbient_apply (S : ℝ) (α : ℝ≥0) (U : NeckC2HolderAmbient S α) :
    neckC2AxisReflectionAmbient S α U =
      (neckAxisReflectionCLM S α U.1,neckAxisReflectionCLM S α U.2.1,
        -(neckAxisReflectionCLM S α U.2.2.1),neckAxisReflectionCLM S α U.2.2.2.1,
        -(neckAxisReflectionCLM S α U.2.2.2.2.1),neckAxisReflectionCLM S α U.2.2.2.2.2) := rfl


theorem neckC2AxisReflectionAmbient_mem {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (U : NeckC2HolderAmbient S α) (hU : U ∈ neckC2JetSubmodule hS α) :
    neckC2AxisReflectionAmbient S α U ∈ neckC2JetSubmodule hS α := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := (mem_neckC2JetSubmodule_iff hS U).mp hU
  rw [neckC2AxisReflectionAmbient_apply]
  apply (mem_neckC2JetSubmodule_iff hS _).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact neckRadialCompatible_axisReflection hS _ _ h0
  · exact neckRadialCompatible_axisReflection hS _ _ h1
  · exact (neckRadialCompatibleSubmodule hS α).neg_mem (neckRadialCompatible_axisReflection hS _ _ h2)
  · exact neckAngularCompatible_axisReflection S _ _ h3
  · exact neckAngularCompatible_axisReflection S _ _ h4
  · have h := (neckAngularCompatibleSubmodule S α).neg_mem (neckAngularCompatible_axisReflection S _ _ h5)
    change (-(neckAxisReflectionCLM S α U.2.2.1),-(-(neckAxisReflectionCLM S α U.2.2.2.2.2))) ∈ _ at h
    simpa only [neg_neg] using! h

def neckC2AxisReflectionCLM {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    NeckC2HolderJet hS α →L[ℝ] NeckC2HolderJet hS α :=
  ((neckC2AxisReflectionAmbient S α).domRestrict (neckC2JetSubmodule hS α)).codRestrict
    (neckC2JetSubmodule hS α) (fun U => neckC2AxisReflectionAmbient_mem hS U.val U.property)


theorem neckClosedC2JacobiCLM_axisReflection {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (hα1 : (α : ℝ) ≤ 1) (U : NeckC2HolderJet hS α) :
    neckClosedC2JacobiCLM hS hα1 (neckC2AxisReflectionCLM hS α U) =
      neckAxisReflectionCLM S α (neckClosedC2JacobiCLM hS hα1 U) := by
  apply source_ext
  intro p
  rfl

/-- The two reflections commute. -/
theorem neckC2AxisReflectionCLM_comm {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) (U : NeckC2HolderJet hS α) :
    neckC2AngularReflectionCLM hS α (neckC2AxisReflectionCLM hS α U) =
      neckC2AxisReflectionCLM hS α (neckC2AngularReflectionCLM hS α U) := by
  have hp (p : AngularCylinder S) : neckAxisReflectionPoint S (neckAngularReflectionPoint S p) =
      neckAngularReflectionPoint S (neckAxisReflectionPoint S p) := by
    have h2 : (Real.pi : AddCircle (2*Real.pi))+(Real.pi : AddCircle (2*Real.pi)) = 0 := by
      rw [← AddCircle.coe_add,← two_mul]
      exact AddCircle.coe_period _
    refine Prod.ext rfl ?_
    change -((Real.pi : AddCircle (2*Real.pi))-p.2) = (Real.pi : AddCircle (2*Real.pi))-(-p.2)
    rw [neg_sub,sub_neg_eq_add,sub_eq_iff_eq_add,add_right_comm,h2,zero_add]
  have hs (q : AngularSource S α) : neckAngularReflectionCLM S α (neckAxisReflectionCLM S α q) =
      neckAxisReflectionCLM S α (neckAngularReflectionCLM S α q) := by
    apply source_ext
    intro p
    rw [neckAngularReflectionCLM_values,neckAxisReflectionCLM_values,neckAxisReflectionCLM_values,
      neckAngularReflectionCLM_values,hp]
  apply Subtype.ext
  change neckC2AngularReflectionAmbient S α (neckC2AxisReflectionAmbient S α U.val) =
    neckC2AxisReflectionAmbient S α (neckC2AngularReflectionAmbient S α U.val)
  simp only [neckC2AngularReflectionAmbient_apply,neckC2AxisReflectionAmbient_apply,map_neg,hs]


end Steklov.Realization.Analytic.Neck

module

public import SteklovLean.Realization.Analytic.FilledCylinderHolderReadings

@[expose] public section

/-! Closed integral compatibility for genuine coordinate derivatives on
the noncompact closed half-cylinder. Both directions are proved. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory
local instance localInstance_5e14de06_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def filledRadialCompatibleSubmodule (a : ℝ) (α : ℝ≥0) : Submodule ℝ (FilledHolderPair a α) :=
  ⨅ θ : AddCircle (2*Real.pi), ⨅ x : Ici a, ⨅ y : Ici a, (filledRadialDefectCLM a α θ x y).ker

def filledAngularCompatibleSubmodule (a : ℝ) (α : ℝ≥0) : Submodule ℝ (FilledHolderPair a α) :=
  ⨅ t : Ici a, ⨅ x : ℝ, (filledAngularDefectCLM a α t x).ker

theorem mem_filledRadialCompatible_iff {a : ℝ} {α : ℝ≥0} (q : FilledHolderPair a α) :
    q∈filledRadialCompatibleSubmodule a α ↔ ∀ θ (x y : Ici a),
      values q.1 (y,θ)-values q.1 (x,θ)=∫ s in x.val..y.val, values q.2 (halfLineRetraction a s,θ) := by
  simp only [filledRadialCompatibleSubmodule,Submodule.mem_iInf,LinearMap.mem_ker]
  change (∀ θ x y, values q.1 (y,θ)-values q.1 (x,θ)-
    (∫ s in x.val..y.val, values q.2 (halfLineRetraction a s,θ))=0)↔_
  simp only [sub_eq_zero]

theorem mem_filledAngularCompatible_iff {a : ℝ} {α : ℝ≥0} (q : FilledHolderPair a α) :
    q∈filledAngularCompatibleSubmodule a α ↔ ∀ (t : Ici a) (x : ℝ),
      values q.1 (t,(x : AddCircle (2*Real.pi)))-values q.1 (t,0)=circleLiftIntegralCLM x (filledSourceAngularSliceCLM α t q.2) := by
  simp only [filledAngularCompatibleSubmodule,Submodule.mem_iInf,LinearMap.mem_ker]
  change (∀ (t : Ici a) (x : ℝ), values q.1 (t,(x : AddCircle (2*Real.pi)))-values q.1 (t,0)-
    circleLiftIntegralCLM x (filledSourceAngularSliceCLM α t q.2)=0)↔_
  simp only [sub_eq_zero]


theorem filledRadialCompatible_of_hasDerivWithinAt {a : ℝ} {α : ℝ≥0} (u v : FilledCylinderSource a α)
    (hd : ∀ t (ht : a≤t) θ, HasDerivWithinAt (fun s => values u (halfLineRetraction a s,θ))
      (values v ((⟨t,ht⟩ : Ici a),θ)) (Ici a) t) : (u,v)∈filledRadialCompatibleSubmodule a α := by
  apply (mem_filledRadialCompatible_iff (u,v)).mpr
  intro θ x y
  have hx : halfLineRetraction a x.val=x := Subtype.ext (halfLineRetraction_eq x.property)
  have hy : halfLineRetraction a y.val=y := Subtype.ext (halfLineRetraction_eq y.property)
  have hmin : a≤min x.val y.val := le_min x.property y.property
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (continuous_filledSourceRadialExtension u θ).continuousOn
    (by
      intro s hs
      have ha : a≤s := hmin.trans hs.1.le
      have hr : halfLineRetraction a s=(⟨s,ha⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq ha)
      rw [hr]
      exact (hd s ha θ).mono (fun z hz => ha.trans hz.le))
    ((continuous_filledSourceRadialExtension v θ).intervalIntegrable x.val y.val)
  rw [hx,hy] at h
  exact h.symm

theorem filledAngularCompatible_of_hasDerivAt {a : ℝ} {α : ℝ≥0} (u v : FilledCylinderSource a α)
    (hd : ∀ (t : Ici a) (x : ℝ), HasDerivAt (fun y : ℝ => values u (t,(y : AddCircle (2*Real.pi))))
      (values v (t,(x : AddCircle (2*Real.pi)))) x) : (u,v)∈filledAngularCompatibleSubmodule a α := by
  apply (mem_filledAngularCompatible_iff (u,v)).mpr
  intro t x
  exact circle_integral_of_hasDerivAt (filledSourceAngularSliceCLM α t u)
    (filledSourceAngularSliceCLM α t v) (hd t) x

theorem filledRadialCompatible_hasDerivWithinAt {a : ℝ} {α : ℝ≥0} (u v : FilledCylinderSource a α)
    (h : (u,v)∈filledRadialCompatibleSubmodule a α) (t : Ici a) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun s => values u (halfLineRetraction a s,θ)) (values v (t,θ)) (Ici a) t.val := by
  let x : Ici a := ⟨a,le_refl a⟩
  have hc := continuous_filledSourceRadialExtension v θ
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t.val)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (values u (x,θ))
  have ht : halfLineRetraction a t.val=t := Subtype.ext (halfLineRetraction_eq t.property)
  rw [ht] at hd
  apply hd.hasDerivWithinAt.congr_of_mem
  · intro s hs
    have he := (mem_filledRadialCompatible_iff (u,v)).mp h θ x ⟨s,hs⟩
    have hr : halfLineRetraction a s=(⟨s,hs⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hs)
    rw [hr]
    change values u (⟨s,hs⟩,θ)=values u (x,θ)+(∫ r in a..s, values v (halfLineRetraction a r,θ))
    change values u (⟨s,hs⟩,θ)-values u (x,θ)=(∫ r in a..s, values v (halfLineRetraction a r,θ)) at he
    linarith
  · exact t.property

theorem filledAngularCompatible_hasDerivAt {a : ℝ} {α : ℝ≥0} (u v : FilledCylinderSource a α)
    (h : (u,v)∈filledAngularCompatibleSubmodule a α) (t : Ici a) (x : ℝ) :
    HasDerivAt (fun y : ℝ => values u (t,(y : AddCircle (2*Real.pi)))) (values v (t,(x : AddCircle (2*Real.pi)))) x :=
  hasDerivAt_circle_of_integral (filledSourceAngularSliceCLM α t u) (filledSourceAngularSliceCLM α t v)
    ((mem_filledAngularCompatible_iff (u,v)).mp h t) x
end Steklov.Realization.Analytic

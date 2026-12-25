module

public import SteklovLean.Realization.Analytic.Holder.IntervalJetOfFunction
public import SteklovLean.Realization.Analytic.NeckHolderSliceReadings

@[expose] public section

/-! # Closed integral compatibility and genuine derivatives of joint Hölder pairs -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Neck
open Holder Set MeasureTheory
local instance localInstance_7feaa3d1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def neckRadialCompatibleSubmodule {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) : Submodule ℝ (NeckHolderPair S α) :=
  ⨅ θ : AddCircle (2 * Real.pi), ⨅ x : Icc (-S) S, ⨅ y : Icc (-S) S, (neckRadialDefectCLM hS α θ x y).ker

def neckAngularCompatibleSubmodule (S : ℝ) (α : ℝ≥0) : Submodule ℝ (NeckHolderPair S α) :=
  ⨅ t : Icc (-S) S, ⨅ θ : ℝ, (neckAngularDefectCLM S α t θ).ker

theorem mem_neckRadialCompatibleSubmodule_iff {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (q : NeckHolderPair S α) : q ∈ neckRadialCompatibleSubmodule hS α ↔
    ∀ (θ : AddCircle (2 * Real.pi)) (x y : Icc (-S) S),
      values q.1 (y, θ)-values q.1 (x, θ) =
        intervalIntegralCLM (by linarith : -S ≤ S) x.val y.val (neckSourceHeightSliceCLM S α θ q.2) := by
  simp only [neckRadialCompatibleSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ θ x y, values q.1 (y, θ)-values q.1 (x, θ)-
    intervalIntegralCLM (by linarith : -S ≤ S) x.val y.val (neckSourceHeightSliceCLM S α θ q.2) = 0) ↔ _
  simp only [sub_eq_zero]

theorem mem_neckAngularCompatibleSubmodule_iff (S : ℝ) {α : ℝ≥0} (q : NeckHolderPair S α) :
    q ∈ neckAngularCompatibleSubmodule S α ↔ ∀ (t : Icc (-S) S) (θ : ℝ),
      values q.1 (t, (θ : AddCircle (2 * Real.pi)))-values q.1 (t, 0) =
        circleLiftIntegralCLM θ (neckSourceAngularSliceCLM α t q.2) := by
  simp only [neckAngularCompatibleSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ (t : Icc (-S) S) (θ : ℝ), values q.1 (t, (θ : AddCircle (2 * Real.pi)))-values q.1 (t, 0)-
    circleLiftIntegralCLM θ (neckSourceAngularSliceCLM α t q.2) = 0) ↔ _
  simp only [sub_eq_zero]

theorem isClosed_neckRadialCompatibleSubmodule {S : ℝ} (hS : 0 ≤ S) (α : ℝ≥0) :
    IsClosed (neckRadialCompatibleSubmodule hS α : Set (NeckHolderPair S α)) := by
  simp only [neckRadialCompatibleSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter (fun θ => isClosed_iInter (fun x => isClosed_iInter (fun y =>
    (neckRadialDefectCLM hS α θ x y).isClosed_ker)))

theorem isClosed_neckAngularCompatibleSubmodule (S : ℝ) (α : ℝ≥0) :
    IsClosed (neckAngularCompatibleSubmodule S α : Set (NeckHolderPair S α)) := by
  simp only [neckAngularCompatibleSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter (fun t => isClosed_iInter (fun θ => (neckAngularDefectCLM S α t θ).isClosed_ker))

/-- The hypotheses concern actual global functions and their derivatives;
closed radial integral compatibility follows from FTC. -/
theorem neckRadialCompatible_of_global {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α)
    (h : ∀ θ : AddCircle (2 * Real.pi), ∃ F G : C(ℝ, ℝ),
      (∀ x : Icc (-S) S, values u (x, θ) = F x.val) ∧
      (∀ x : Icc (-S) S, values v (x, θ) = G x.val) ∧
      (∀ x : ℝ, HasDerivAt F (G x) x)) :
    (u,v) ∈ neckRadialCompatibleSubmodule hS α := by
  apply (mem_neckRadialCompatibleSubmodule_iff hS _).mpr
  intro θ x y
  obtain ⟨F,G,hF,hG,hd⟩ := h θ
  have he : neckSourceHeightSliceCLM S α θ v = restrictContinuous (-S) S G G.continuous := by
    ext t
    exact hG t
  rw [hF y, hF x, he, intervalIntegral_restrictContinuous]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (G.continuous.intervalIntegrable x.val y.val)).symm

theorem neckAngularCompatible_of_hasDerivAt (S : ℝ) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α)
    (hd : ∀ (t : Icc (-S) S) (θ : ℝ),
      HasDerivAt (fun x : ℝ => values u (t, (x : AddCircle (2 * Real.pi))))
        (values v (t, (θ : AddCircle (2 * Real.pi)))) θ) :
    (u,v) ∈ neckAngularCompatibleSubmodule S α := by
  apply (mem_neckAngularCompatibleSubmodule_iff S _).mpr
  intro t θ
  exact circle_integral_of_hasDerivAt (neckSourceAngularSliceCLM α t u)
    (neckSourceAngularSliceCLM α t v) (hd t) θ

def neckRadialExtension {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u : Source (AngularCylinder S) α) (θ : AddCircle (2 * Real.pi)) : ℝ → ℝ :=
  intervalExtension (by linarith : -S ≤ S) (neckSourceHeightSliceCLM S α θ u)

/-- Closed integral compatibility implies the genuine within derivative
at every point, including both interval endpoints. -/
theorem neckRadialCompatible_hasDerivWithinAt {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α) (h : (u,v) ∈ neckRadialCompatibleSubmodule hS α)
    (t : Icc (-S) S) (θ : AddCircle (2 * Real.pi)) :
    HasDerivWithinAt (neckRadialExtension hS u θ) (values v (t,θ)) (Icc (-S) S) t.val := by
  let z : Icc (-S) S := ⟨0, by constructor <;> linarith⟩
  let G := neckSourceHeightSliceCLM S α θ v
  have hc := continuous_intervalExtension (show -S ≤ S by linarith) G
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t.val)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (values u (z,θ))
  have hv : intervalExtension (show -S ≤ S by linarith) G t.val = values v (t,θ) := by
    exact intervalExtension_on_interval _ G t
  rw [hv] at hd
  apply hd.hasDerivWithinAt.congr_of_mem
  · intro x hx
    have he := (mem_neckRadialCompatibleSubmodule_iff hS (u,v)).mp h θ z ⟨x,hx⟩
    have hu := intervalExtension_on_interval (show -S ≤ S by linarith)
      (neckSourceHeightSliceCLM S α θ u) ⟨x,hx⟩
    change neckRadialExtension hS u θ x = values u (z,θ) +
      ∫ s in (0 : ℝ)..x, intervalExtension (show -S ≤ S by linarith) G s
    change values u (⟨x,hx⟩,θ)-values u (z,θ) =
      ∫ s in (0 : ℝ)..x, intervalExtension (show -S ≤ S by linarith) G s at he
    change neckRadialExtension hS u θ x = values u (⟨x,hx⟩,θ) at hu
    rw [hu]
    linarith
  · exact t.property

theorem neckAngularCompatible_hasDerivAt (S : ℝ) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α) (h : (u,v) ∈ neckAngularCompatibleSubmodule S α)
    (t : Icc (-S) S) (θ : ℝ) :
    HasDerivAt (fun x : ℝ => values u (t, (x : AddCircle (2 * Real.pi))))
      (values v (t, (θ : AddCircle (2 * Real.pi)))) θ :=
  hasDerivAt_circle_of_integral (neckSourceAngularSliceCLM α t u) (neckSourceAngularSliceCLM α t v)
    ((mem_neckAngularCompatibleSubmodule_iff S (u,v)).mp h t) θ

end Steklov.Realization.Analytic.Neck

module

public import SteklovLean.Realization.Analytic.NeckHolderPairCompatibility
public import SteklovLean.Realization.Analytic.NeckPoissonCorrectionJet

@[expose] public section

/-! # Exact derivative adapters for genuine first-harmonic Holder coordinates -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_ef1cb554_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem neckRadialCompatible_firstMode {S : ℝ} (hS : 0 ≤ S) {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α) (F G : C(ℝ,ℝ)) (c : ℝ) (sine : Bool)
    (hd : ∀ x, HasDerivAt F (G x) x)
    (hu : ∀ p : AngularCylinder S, values u p = c*(F p.1.val*realAngularMode (2 * Real.pi) sine 1 p.2))
    (hv : ∀ p : AngularCylinder S, values v p = c*(G p.1.val*realAngularMode (2 * Real.pi) sine 1 p.2)) :
    (u,v) ∈ neckRadialCompatibleSubmodule hS α := by
  apply neckRadialCompatible_of_global hS u v
  intro θ
  let m := realAngularMode (2 * Real.pi) sine 1 θ
  refine ⟨⟨fun x => c*(F x*m), (F.continuous.mul_const m).const_mul c⟩,
    ⟨fun x => c*(G x*m), (G.continuous.mul_const m).const_mul c⟩,?_,?_,?_⟩
  · intro x; exact hu (x,θ)
  · intro x; exact hv (x,θ)
  · intro x; exact ((hd x).mul_const m).const_mul c

theorem neckAngularCompatible_firstMode {S : ℝ} {α : ℝ≥0}
    (u v : Source (AngularCylinder S) α) (F : C(ℝ,ℝ)) (c : ℝ) (sine : Bool)
    (hu : ∀ p : AngularCylinder S, values u p = c*(F p.1.val*realAngularMode (2 * Real.pi) sine 1 p.2))
    (hv : ∀ p : AngularCylinder S, values v p = c*correctionAngularSign sine*
      (F p.1.val*realAngularMode (2 * Real.pi) (!sine) 1 p.2)) :
    (u,v) ∈ neckAngularCompatibleSubmodule S α := by
  apply neckAngularCompatible_of_hasDerivAt S u v
  intro t θ
  have he : (fun x : ℝ => values u (t,(x : AddCircle (2 * Real.pi)))) =
      (fun x : ℝ => c*(F t.val*realAngularMode (2 * Real.pi) sine 1 (x : AddCircle (2 * Real.pi)))) :=
    funext fun x => hu _
  rw [he,hv]
  have hd := hasDerivAt_realAngularMode sine 1 θ
  norm_num only [Nat.cast_one] at hd
  convert! (hd.const_mul (F t.val)).const_mul c using 1
  cases sine <;> simp only [correctionAngularSign,Bool.false_eq_true,ite_false,ite_true] <;> ring

end Steklov.Realization.Analytic.Neck

module

public import SteklovLean.Realization.Analytic.FilledJacobiLocalization

@[expose] public section

/-! Actual boundary compatibility and radial twice differentiable reflection.
These are derivative statements, not a reflected Schauder estimate. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledRobin_boundary_mixed_identity {a : ℝ} {α : ℝ≥0}
    (c : ℝ) (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue c U θ=0)
    (θ : AddCircle (2*Real.pi)) :
    values (U.val 4) ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ) =
      c*values (U.val 2) ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ) := by
  let t : Ici a := ⟨a, (show a ≤ a from le_rfl)⟩
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective θ
  have hd := (filledC2HolderJet_angular_derivative U 1 t x).sub
    ((filledC2HolderJet_angular_derivative U 0 t x).const_mul c)
  have he : (fun y : ℝ => values (U.val 1) (t,(y : AddCircle (2*Real.pi)))-
      c*values (U.val 0) (t,(y : AddCircle (2*Real.pi)))) = (fun _ : ℝ => (0 : ℝ)) := by
    funext y
    exact hB (y : AddCircle (2*Real.pi))
  change HasDerivAt (fun y : ℝ => values (U.val 1) (t,(y : AddCircle (2*Real.pi)))-
      c*values (U.val 0) (t,(y : AddCircle (2*Real.pi))))
    (values (U.val 4) (t,(x : AddCircle (2*Real.pi)))-c*values (U.val 2) (t,(x : AddCircle (2*Real.pi)))) x at hd
  rw [he] at hd
  have hz := hd.unique (hasDerivAt_const x (0 : ℝ))
  rw [hx] at hz
  exact sub_eq_zero.mp hz

theorem filledNeumann_boundary_mixed_zero {a : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0)
    (θ : AddCircle (2*Real.pi)) :
    values (U.val 4) ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0 := by
  simpa only [zero_mul] using filledRobin_boundary_mixed_identity 0 U hB θ

def filledRadialCoordinateLift {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (θ : AddCircle (2*Real.pi)) (i : Fin 6) (x : ℝ) : ℝ :=
  values (U.val i) (halfLineRetraction a x,θ)

theorem filledRadialCoordinateLift_hasDerivWithinAt {a : ℝ} {α : ℝ≥0}
    (U : FilledC2HolderJet a α) (θ : AddCircle (2*Real.pi)) (i : Fin 3)
    (x : ℝ) (hx : a ≤ x) :
    HasDerivWithinAt (filledRadialCoordinateLift U θ (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1)
      (filledRadialCoordinateLift U θ (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2 x)
      (Ici a) x := by
  have hr : halfLineRetraction a x=(⟨x,hx⟩ : Ici a) := Subtype.ext (halfLineRetraction_eq hx)
  simpa only [filledRadialCoordinateLift,hr] using!
    filledC2HolderJet_radial_derivative U i ⟨x,hx⟩ θ


end Steklov.Realization.Analytic

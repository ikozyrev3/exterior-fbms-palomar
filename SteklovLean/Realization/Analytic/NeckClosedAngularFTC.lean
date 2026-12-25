module

public import Mathlib.Analysis.Real.Pi.Bounds
public import SteklovLean.Realization.Analytic.Holder.CircleIntegral
public import SteklovLean.Realization.Analytic.NeckAngularC0

@[expose] public section

/-! Angular compatibility extends to radial endpoints by genuine closed continuity. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Holder Set
local instance localInstance_d23f9599_1 : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem closedCylinder_angular_integral_of_interior {S : ℝ} (hS : 0 < S)
    (F G : C(AngularCylinder S,ℝ))
    (hd : ∀ (r : Icc (-S) S), r.val ∈ Ioo (-S) S → ∀ θ : ℝ,
      HasDerivAt (fun x : ℝ => F (r,(x : AddCircle (2*Real.pi)) ))
        (G (r,(θ : AddCircle (2*Real.pi)))) θ)
    (r : Icc (-S) S) (θ : ℝ) :
    F (r,(θ : AddCircle (2*Real.pi)))-F (r,0) = circleLiftIntegralCLM θ (G.curry r) := by
  let P : ℝ → Icc (-S) S := projIcc (-S) S (by linarith)
  have hP : Continuous P := continuous_projIcc
  have hf : Continuous (fun s : ℝ => F (P s,(θ : AddCircle (2*Real.pi)))-F (P s,0)) :=
    (F.continuous.comp (hP.prodMk continuous_const)).sub
      (F.continuous.comp (hP.prodMk continuous_const))
  have hg : Continuous (fun s : ℝ => circleLiftIntegralCLM θ (G.curry (P s))) :=
    (circleLiftIntegralCLM θ).continuous.comp (G.curry.continuous.comp hP)
  have he : EqOn (fun s : ℝ => F (P s,(θ : AddCircle (2*Real.pi)))-F (P s,0))
      (fun s : ℝ => circleLiftIntegralCLM θ (G.curry (P s))) (Ioo (-S) S) := by
    intro s hs
    exact circle_integral_of_hasDerivAt (F.curry (P s)) (G.curry (P s))
      (hd (P s) (by simpa only [P,projIcc_of_mem _ ⟨hs.1.le,hs.2.le⟩] using hs)) θ
  have hm : r.val ∈ closure (Ioo (-S) S) := by
    rw [closure_Ioo (show -S ≠ S by linarith)]; exact r.property
  have h := he.closure hf hg hm
  simpa only [P,projIcc_of_mem _ r.property] using h

end Steklov.Realization.Analytic.Neck

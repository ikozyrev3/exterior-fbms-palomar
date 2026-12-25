module

public import SteklovLean.Realization.Analytic.FilledNeumannReflectedCoordinates
public import SteklovLean.Realization.Analytic.Holder.HalfLineReflection

@[expose] public section

/-! All six genuine derivative edges of the joint reflected coordinate fields,
including radial derivatives on the seam. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

theorem filledEvenReflectedSource_radial_reading {a : ℝ} {α : ℝ≥0}
    (f : FilledCylinderSource a α) (θ : AddCircle (2*Real.pi)) (s : ℝ) :
    values (filledEvenReflectedSource f) (s,θ) =
      halfLineEvenExtension a (fun x => values f (halfLineRetraction a x,θ)) s := by
  rw [halfLineEvenExtension_eq_abs]
  have hr : halfLineRetraction a (a+|s-a|) =
      (⟨a+|s-a|,(show a ≤ a+|s-a| from le_add_of_nonneg_right (abs_nonneg _))⟩ : Ici a) :=
    Subtype.ext (halfLineRetraction_eq (le_add_of_nonneg_right (abs_nonneg _)))
  rw [hr]
  rfl

theorem filledOddReflectedSource_radial_reading {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (f : FilledCylinderSource a α)
    (hz : ∀ θ, values f ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0)
    (θ : AddCircle (2*Real.pi)) (s : ℝ) :
    values (filledOddReflectedSource hα f hz) (s,θ) =
      halfLineOddExtension a (fun x => values f (halfLineRetraction a x,θ)) s := by
  have he := filledEvenReflectedSource_radial_reading f θ s
  change values f (filledCylinderFold a (s,θ)) = _ at he
  change (if a ≤ s then values f (filledCylinderFold a (s,θ)) else -values f (filledCylinderFold a (s,θ))) = _
  rw [he]
  by_cases hs : a ≤ s <;> simp [halfLineEvenExtension,halfLineOddExtension,hs]

theorem filledEvenReflectedSource_radial_hasDerivAt {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (f g : FilledCylinderSource a α)
    (hg0 : ∀ θ, values g ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0)
    (hd : ∀ (θ : AddCircle (2*Real.pi)) (s : ℝ), a ≤ s →
      HasDerivWithinAt (fun x => values f (halfLineRetraction a x,θ))
        (values g (halfLineRetraction a s,θ)) (Ici a) s)
    (θ : AddCircle (2*Real.pi)) (s : ℝ) :
    HasDerivAt (fun x => values (filledEvenReflectedSource f) (x,θ))
      (values (filledOddReflectedSource hα g hg0) (s,θ)) s := by
  have hr : halfLineRetraction a a=(⟨a, (show a ≤ a from le_rfl)⟩ : Ici a) :=
    Subtype.ext (halfLineRetraction_eq (le_refl a))
  have he := halfLineEvenExtension_hasDerivAt (hd θ) (by simpa only [hr] using hg0 θ) s
  simpa only [filledEvenReflectedSource_radial_reading,filledOddReflectedSource_radial_reading] using! he

theorem filledOddReflectedSource_radial_hasDerivAt {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (f g : FilledCylinderSource a α)
    (hf0 : ∀ θ, values f ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0)
    (hd : ∀ (θ : AddCircle (2*Real.pi)) (s : ℝ), a ≤ s →
      HasDerivWithinAt (fun x => values f (halfLineRetraction a x,θ))
        (values g (halfLineRetraction a s,θ)) (Ici a) s)
    (θ : AddCircle (2*Real.pi)) (s : ℝ) :
    HasDerivAt (fun x => values (filledOddReflectedSource hα f hf0) (x,θ))
      (values (filledEvenReflectedSource g) (s,θ)) s := by
  have hr : halfLineRetraction a a=(⟨a, (show a ≤ a from le_rfl)⟩ : Ici a) :=
    Subtype.ext (halfLineRetraction_eq (le_refl a))
  have he := halfLineOddExtension_hasDerivAt (hd θ) (by simpa only [hr] using hf0 θ) s
  simpa only [filledEvenReflectedSource_radial_reading,filledOddReflectedSource_radial_reading] using! he

theorem filledNeumannReflectedCoordinates_radial_derivative {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0)
    (i : Fin 3) (θ : AddCircle (2*Real.pi)) (s : ℝ) :
    HasDerivAt (fun x => values (filledNeumannReflectedCoordinates hα U hB
      (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1) (x,θ))
      (values (filledNeumannReflectedCoordinates hα U hB
        (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (s,θ)) s := by
  have hd (j : Fin 3) (φ : AddCircle (2*Real.pi)) (x : ℝ) (hx : a ≤ x) :=
    filledRadialCoordinateLift_hasDerivWithinAt U φ j x hx
  fin_cases i
  · exact filledEvenReflectedSource_radial_hasDerivAt hα (U.val 0) (U.val 1)
      (filledNeumann_boundary_radial_zero U hB) (hd 0) θ s
  · exact filledOddReflectedSource_radial_hasDerivAt hα (U.val 1) (U.val 3)
      (filledNeumann_boundary_radial_zero U hB) (hd 1) θ s
  · exact filledEvenReflectedSource_radial_hasDerivAt hα (U.val 2) (U.val 4)
      (filledNeumann_boundary_mixed_zero U hB) (hd 2) θ s

theorem filledEvenReflectedSource_angular_hasDerivAt {a : ℝ} {α : ℝ≥0}
    (f g : FilledCylinderSource a α)
    (hd : ∀ (t : Ici a) (x : ℝ),
      HasDerivAt (fun y : ℝ => values f (t,(y : AddCircle (2*Real.pi))))
        (values g (t,(x : AddCircle (2*Real.pi)))) x)
    (s x : ℝ) :
    HasDerivAt (fun y : ℝ => values (filledEvenReflectedSource f) (s,(y : AddCircle (2*Real.pi))))
      (values (filledEvenReflectedSource g) (s,(x : AddCircle (2*Real.pi)))) x := by
  exact hd ((filledCylinderFold a (s,(x : AddCircle (2*Real.pi)))).1) x

theorem filledOddReflectedSource_angular_hasDerivAt {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (f g : FilledCylinderSource a α)
    (hf0 : ∀ θ, values f ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0)
    (hg0 : ∀ θ, values g ((⟨a, (show a ≤ a from le_rfl)⟩ : Ici a),θ)=0)
    (hd : ∀ (t : Ici a) (x : ℝ),
      HasDerivAt (fun y : ℝ => values f (t,(y : AddCircle (2*Real.pi))))
        (values g (t,(x : AddCircle (2*Real.pi)))) x)
    (s x : ℝ) :
    HasDerivAt (fun y : ℝ => values (filledOddReflectedSource hα f hf0) (s,(y : AddCircle (2*Real.pi))))
      (values (filledOddReflectedSource hα g hg0) (s,(x : AddCircle (2*Real.pi)))) x := by
  have he := hd ((filledCylinderFold a (s,(x : AddCircle (2*Real.pi)))).1) x
  by_cases hs : a ≤ s
  · simpa only [filledOddReflectedSource_values,filledOddReflectedValue,if_pos hs] using! he
  · simpa only [filledOddReflectedSource_values,filledOddReflectedValue,if_neg hs] using! he.neg

theorem filledNeumannReflectedCoordinates_angular_derivative {a : ℝ} {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0)
    (i : Fin 3) (s x : ℝ) :
    HasDerivAt (fun y : ℝ => values (filledNeumannReflectedCoordinates hα U hB
      (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1) (s,(y : AddCircle (2*Real.pi))))
      (values (filledNeumannReflectedCoordinates hα U hB
        (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2) (s,(x : AddCircle (2*Real.pi)))) x := by
  fin_cases i
  · exact filledEvenReflectedSource_angular_hasDerivAt (U.val 0) (U.val 2)
      (filledC2HolderJet_angular_derivative U 0) s x
  · exact filledOddReflectedSource_angular_hasDerivAt hα (U.val 1) (U.val 4)
      (filledNeumann_boundary_radial_zero U hB) (filledNeumann_boundary_mixed_zero U hB)
      (filledC2HolderJet_angular_derivative U 1) s x
  · exact filledEvenReflectedSource_angular_hasDerivAt (U.val 2) (U.val 5)
      (filledC2HolderJet_angular_derivative U 2) s x

end Steklov.Realization.Analytic

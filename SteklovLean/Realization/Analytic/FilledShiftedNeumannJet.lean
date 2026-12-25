module

public import SteklovLean.Realization.Analytic.FilledReflectedDerivativeCompatibility

@[expose] public section

/-! A genuine compatible closed-cylinder jet of a translated Neumann
reflection. Translation moves the seam into the interior without changing
coordinate scales or assuming new derivative compatibility. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

def filledShiftedEndInclusion (a ℓ : ℝ) : C(FilledCylinder a,FilledDoubledCylinder) :=
  ⟨fun p => (p.1.val-ℓ,p.2),by fun_prop⟩

theorem filledShiftedEndInclusion_isometry (a ℓ : ℝ) : Isometry (filledShiftedEndInclusion a ℓ) := by
  apply Isometry.of_dist_eq
  intro p q
  change max |(p.1.val-ℓ)-(q.1.val-ℓ)| (dist p.2 q.2)=max |p.1.val-q.1.val| (dist p.2 q.2)
  rw [show (p.1.val-ℓ)-(q.1.val-ℓ)=p.1.val-q.1.val by ring]

def filledShiftedNeumannCoordinates {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (ℓ : ℝ) : FilledC2HolderAmbient a α :=
  fun i => nonexpandingSourcePullback (filledShiftedEndInclusion a ℓ)
    (filledShiftedEndInclusion_isometry a ℓ).lipschitzWith (filledNeumannReflectedCoordinates hα U hB i)


def filledShiftedNeumannJet {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (ℓ : ℝ) : FilledC2HolderJet a α := by
  apply filledC2JetOfCoordinateDerivatives (filledShiftedNeumannCoordinates hα U hB ℓ)
  · intro i hi t θ
    let j : Fin 3 := ⟨i.val,hi⟩
    have hj : j.castSucc.castSucc.castSucc=i := Fin.ext rfl
    have he := (filledNeumannReflectedCoordinates_radial_derivative hα U hB j θ (t.val-ℓ)).comp t.val
      ((hasDerivAt_id t.val).sub_const ℓ)
    rw [hj] at he
    have hr : halfLineRetraction a t.val=t := Subtype.ext (halfLineRetraction_eq t.property)
    have hd := he.hasDerivWithinAt (s := Ici a)
    simp only [one_mul,mul_one] at hd
    apply hd.congr
    · intro s hs
      change values (filledNeumannReflectedCoordinates hα U hB (filledC2EdgeIndices i).1)
        ((halfLineRetraction a s).val-ℓ,θ)=_
      rw [halfLineRetraction_eq hs]
      rfl
    · change values (filledNeumannReflectedCoordinates hα U hB (filledC2EdgeIndices i).1)
        ((halfLineRetraction a t.val).val-ℓ,θ)=_
      rw [halfLineRetraction_eq t.property]
      rfl
  · intro i hi t x
    let j : Fin 3 := ⟨i.val-3,by omega⟩
    have hj : (⟨j.val+3,by omega⟩ : Fin 6)=i := Fin.ext (by dsimp only [j]; omega)
    have he := filledNeumannReflectedCoordinates_angular_derivative hα U hB j (t.val-ℓ) x
    rw [hj] at he
    exact he

theorem filledShiftedNeumannJet_values {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (ℓ : ℝ)
    (i : Fin 6) (p : FilledCylinder a) :
    values ((filledShiftedNeumannJet hα U hB ℓ).val i) p=
      values (filledNeumannReflectedCoordinates hα U hB i) (p.1.val-ℓ,p.2) := rfl

theorem norm_filledShiftedNeumannJet_le {a : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (ℓ : ℝ) :
    ‖filledShiftedNeumannJet hα U hB ℓ‖≤2*‖U‖ := by
  apply norm_filledC2HolderJet_le _ (by positivity)
  intro i
  exact (norm_nonexpandingSourcePullback_le (filledShiftedEndInclusion a ℓ)
    (filledShiftedEndInclusion_isometry a ℓ).lipschitzWith (filledNeumannReflectedCoordinates hα U hB i)).trans
    ((norm_le_pi_norm (filledNeumannReflectedCoordinates hα U hB) i).trans
      (norm_filledNeumannReflectedCoordinates_le hα U hB))

theorem filledShiftedNeumannJet_restrict {a ℓ : ℝ} {α : ℝ≥0} (hα : 0<(α : ℝ))
    (U : FilledC2HolderJet a α) (hB : ∀ θ, filledJetRobinValue 0 U θ=0) (hℓ : 0≤ℓ)
    (i : Fin 6) (t : Ici a) (θ : AddCircle (2*Real.pi)) :
    values ((filledShiftedNeumannJet hα U hB ℓ).val i)
      ((⟨t.val+ℓ,by change a≤t.val+ℓ; exact (show a≤t.val from t.property).trans (le_add_of_nonneg_right hℓ)⟩ : Ici a),θ)=values (U.val i) (t,θ) := by
  rw [filledShiftedNeumannJet_values]
  simp only [add_sub_cancel_right]
  exact filledNeumannReflectedCoordinates_restrict hα U hB i t θ

end Steklov.Realization.Analytic

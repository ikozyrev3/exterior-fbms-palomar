module

public import SteklovLean.Realization.Analytic.FilledCylinderHolderCompatibility

@[expose] public section

/-! A complete compatible C2,alpha carrier on the entire closed end.
The six derivative coordinates satisfy closed integral equations. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set

abbrev FilledC2HolderAmbient (a : ℝ) (α : ℝ≥0) := Fin 6→FilledCylinderSource a α

def filledC2CoordinateCLM (a : ℝ) (α : ℝ≥0) (i : Fin 6) :
    FilledC2HolderAmbient a α →L[ℝ] FilledCylinderSource a α := ContinuousLinearMap.proj i

def filledC2EdgeIndices (i : Fin 6) : Fin 6×Fin 6 :=
  ![(0,1),(1,3),(2,4),(0,2),(1,4),(2,5)] i

def filledC2EdgeCLM (a : ℝ) (α : ℝ≥0) (i : Fin 6) :
    FilledC2HolderAmbient a α →L[ℝ] FilledHolderPair a α :=
  (filledC2CoordinateCLM a α (filledC2EdgeIndices i).1).prod
    (filledC2CoordinateCLM a α (filledC2EdgeIndices i).2)

def filledC2JetSubmodule (a : ℝ) (α : ℝ≥0) : Submodule ℝ (FilledC2HolderAmbient a α) :=
  ⨅ i : Fin 6, (if i.val<3 then filledRadialCompatibleSubmodule a α else
    filledAngularCompatibleSubmodule a α).comap (filledC2EdgeCLM a α i).toLinearMap


theorem mem_filledC2JetSubmodule_iff {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderAmbient a α) :
    U∈filledC2JetSubmodule a α ↔
      (U 0,U 1)∈filledRadialCompatibleSubmodule a α ∧
      (U 1,U 3)∈filledRadialCompatibleSubmodule a α ∧
      (U 2,U 4)∈filledRadialCompatibleSubmodule a α ∧
      (U 0,U 2)∈filledAngularCompatibleSubmodule a α ∧
      (U 1,U 4)∈filledAngularCompatibleSubmodule a α ∧
      (U 2,U 5)∈filledAngularCompatibleSubmodule a α := by
  simp only [filledC2JetSubmodule,Submodule.mem_iInf,Submodule.mem_comap]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3,h 4,h 5⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

def FilledC2HolderJet (a : ℝ) (α : ℝ≥0) : Type := filledC2JetSubmodule a α

instance (priority := 2000) filledC2HolderJetNormedAddCommGroup (a : ℝ) (α : ℝ≥0) : NormedAddCommGroup (FilledC2HolderJet a α) :=
  Submodule.normedAddCommGroup _
instance (priority := 2000) filledC2HolderJetNormedSpace (a : ℝ) (α : ℝ≥0) : NormedSpace ℝ (FilledC2HolderJet a α) :=
  Submodule.normedSpace _

theorem norm_filledC2HolderJet_coordinate_le {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α) (i : Fin 6) :
    ‖U.val i‖≤‖U‖ := norm_le_pi_norm U.val i

theorem filledC2HolderJet_radial_derivative {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (i : Fin 3) (t : Ici a) (θ : AddCircle (2*Real.pi)) :
    HasDerivWithinAt (fun s => values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).1)
      (halfLineRetraction a s,θ))
      (values (U.val (filledC2EdgeIndices i.castSucc.castSucc.castSucc).2) (t,θ)) (Ici a) t.val := by
  have h := U.property
  have he := (mem_filledC2JetSubmodule_iff U.val).mp h
  fin_cases i
  · exact filledRadialCompatible_hasDerivWithinAt _ _ he.1 t θ
  · exact filledRadialCompatible_hasDerivWithinAt _ _ he.2.1 t θ
  · exact filledRadialCompatible_hasDerivWithinAt _ _ he.2.2.1 t θ
theorem norm_filledC2HolderJet_le {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    {C : ℝ} (hC : 0≤C) (h : ∀ i, ‖U.val i‖≤C) : ‖U‖≤C :=
  (pi_norm_le_iff_of_nonneg hC).mpr h

theorem filledC2HolderJet_angular_derivative {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (i : Fin 3) (t : Ici a) (x : ℝ) :
    HasDerivAt (fun y : ℝ => values (U.val (filledC2EdgeIndices ⟨i.val+3,by omega⟩).1)
      (t,(y : AddCircle (2*Real.pi))))
      (values (U.val (filledC2EdgeIndices ⟨i.val+3,by omega⟩).2) (t,(x : AddCircle (2*Real.pi)))) x := by
  have he := (mem_filledC2JetSubmodule_iff U.val).mp U.property
  fin_cases i
  · exact filledAngularCompatible_hasDerivAt _ _ he.2.2.2.1 t x
  · exact filledAngularCompatible_hasDerivAt _ _ he.2.2.2.2.1 t x
  · exact filledAngularCompatible_hasDerivAt _ _ he.2.2.2.2.2 t x

def filledC2JetOfCoordinateDerivatives {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderAmbient a α)
    (hr : ∀ (i : Fin 6), i.val<3 → ∀ (t : Ici a) (θ : AddCircle (2*Real.pi)),
      HasDerivWithinAt (fun s => values (U (filledC2EdgeIndices i).1) (halfLineRetraction a s,θ))
        (values (U (filledC2EdgeIndices i).2) (t,θ)) (Ici a) t.val)
    (ha : ∀ (i : Fin 6), (3 ≤ i.val) → ∀ (t : Ici a) (x : ℝ),
      HasDerivAt (fun y : ℝ => values (U (filledC2EdgeIndices i).1) (t,(y : AddCircle (2*Real.pi))))
        (values (U (filledC2EdgeIndices i).2) (t,(x : AddCircle (2*Real.pi)))) x) :
    FilledC2HolderJet a α := by
  refine ⟨U,?_⟩
  apply (mem_filledC2JetSubmodule_iff U).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact filledRadialCompatible_of_hasDerivWithinAt _ _ (fun t ht θ => hr 0 (by norm_num) ⟨t,ht⟩ θ)
  · exact filledRadialCompatible_of_hasDerivWithinAt _ _ (fun t ht θ => hr 1 (by norm_num) ⟨t,ht⟩ θ)
  · exact filledRadialCompatible_of_hasDerivWithinAt _ _ (fun t ht θ => hr 2 (by norm_num) ⟨t,ht⟩ θ)
  · exact filledAngularCompatible_of_hasDerivAt _ _ (ha 3 (by norm_num))
  · exact filledAngularCompatible_of_hasDerivAt _ _ (ha 4 (by norm_num))
  · exact filledAngularCompatible_of_hasDerivAt _ _ (ha 5 (by norm_num))


theorem filledC2HolderJet_angular_second {a : ℝ} {α : ℝ≥0} (U : FilledC2HolderJet a α)
    (t : Ici a) (x : ℝ) :
    deriv (deriv (fun y : ℝ => values (U.val 0) (t,(y : AddCircle (2*Real.pi))))) x=
      values (U.val 5) (t,(x : AddCircle (2*Real.pi))) := by
  have he : deriv (fun y : ℝ => values (U.val 0) (t,(y : AddCircle (2*Real.pi))))=
      fun y : ℝ => values (U.val 2) (t,(y : AddCircle (2*Real.pi))) :=
    funext (fun y => (filledC2HolderJet_angular_derivative U 0 t y).deriv)
  rw [he]
  exact (filledC2HolderJet_angular_derivative U 2 t x).deriv


end Steklov.Realization.Analytic

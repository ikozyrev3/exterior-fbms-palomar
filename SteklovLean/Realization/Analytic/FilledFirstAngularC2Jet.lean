module

public import SteklovLean.Realization.Analytic.FilledCylinderC2HolderJet
public import SteklovLean.Realization.Analytic.Holder.CircleHolder
public import SteklovLean.Realization.Analytic.Holder.NoncompactProductWeight

@[expose] public section

/-! Genuine separable first harmonics in the complete closed-cylinder jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set

def firstAngularSign (sine : Bool) : ℝ := if sine then 1 else -1

theorem hasDerivAt_filledFirstAngularWeight (sine : Bool) (x : ℝ) :
    HasDerivAt (fun y : ℝ => filledCircleWeight sine 1 (y : AddCircle (2*Real.pi)))
      (firstAngularSign sine*filledCircleWeight (!sine) 1 (x : AddCircle (2*Real.pi))) x := by
  cases sine
  · simpa [filledCircleWeight,firstAngularSign] using hasDerivAt_unitCircleCosine 1 x
  · simpa [filledCircleWeight,firstAngularSign] using hasDerivAt_unitCircleSine 1 x

def filledFirstAngularProductSource {a : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (sine : Bool) (q : Source (Ici a) α) : FilledCylinderSource a α :=
  noncompactProductWeightSource (filledCircleWeight sine 1) (continuous_filledCircleWeight sine 1)
    2 (by norm_num) (abs_filledCircleWeight_le_one sine 1) (by
      intro x y
      cases sine
      · exact unitCircleCosine_holder α hα1 x y
      · exact unitCircleSine_holder α hα1 x y) q

theorem norm_filledFirstAngularProductSource_le {a : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    (sine : Bool) (q : Source (Ici a) α) :
    ‖filledFirstAngularProductSource hα1 sine q‖≤3*‖q‖ :=
by
  unfold filledFirstAngularProductSource
  calc
    _ ≤ (1+2)*‖q‖ := norm_noncompactProductWeightSource_le _ _ 2 _ _ _ q
    _ = _ := by ring

theorem separable_radial {a : ℝ} {α : ℝ≥0}
    (F G : FilledCylinderSource a α) (v r : ℝ → ℝ)
    (k : AddCircle (2*Real.pi) → ℝ)
    (hf : ∀ p, values F p=v p.1.val*k p.2)
    (hg : ∀ p, values G p=r p.1.val*k p.2)
    (hd : ∀ t, a≤t → HasDerivWithinAt v (r t) (Ici a) t) :
    (F,G)∈filledRadialCompatibleSubmodule a α := by
  apply filledRadialCompatible_of_hasDerivWithinAt
  intro t ht θ
  rw [hg]
  apply ((hd t ht).mul_const (k θ)).congr
  · intro s hs
    rw [hf,halfLineRetraction_eq hs]
  · rw [hf,halfLineRetraction_eq ht]

theorem separable_angular {a : ℝ} {α : ℝ≥0}
    (F G : FilledCylinderSource a α) (v : Ici a → ℝ)
    (k l : AddCircle (2*Real.pi) → ℝ)
    (hf : ∀ p, values F p=v p.1*k p.2)
    (hg : ∀ p, values G p=v p.1*l p.2)
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => k (y : AddCircle (2*Real.pi)))
      (l (x : AddCircle (2*Real.pi))) x) :
    (F,G)∈filledAngularCompatibleSubmodule a α := by
  apply filledAngularCompatible_of_hasDerivAt
  intro t x
  simp only [hf,hg]
  exact (hd x).const_mul (v t)

section
variable {a : ℝ} {α : ℝ≥0} (hα1 : (α : ℝ)≤1) (sine : Bool)
    (V R RR : Source (Ici a) α)
    (v r rr : ℝ → ℝ)
    (hv : ∀ t, values V t=v t.val) (hr : ∀ t, values R t=r t.val)
    (hrr : ∀ t, values RR t=rr t.val)
    (dv : ∀ t, a≤t → HasDerivWithinAt v (r t) (Ici a) t)
    (dr : ∀ t, a≤t → HasDerivWithinAt r (rr t) (Ici a) t)

def filledFirstAngularC2Coordinates : FilledC2HolderAmbient a α :=
  ![filledFirstAngularProductSource hα1 sine V,
    filledFirstAngularProductSource hα1 sine R,
    firstAngularSign sine • filledFirstAngularProductSource hα1 (!sine) V,
    filledFirstAngularProductSource hα1 sine RR,
    firstAngularSign sine • filledFirstAngularProductSource hα1 (!sine) R,
    -filledFirstAngularProductSource hα1 sine V]

def filledFirstAngularC2Jet : FilledC2HolderJet a α := by
  refine ⟨filledFirstAngularC2Coordinates hα1 sine V R RR,?_⟩
  apply (mem_filledC2JetSubmodule_iff _).mpr
  change (_,_)∈_ ∧ (_,_)∈_ ∧ (_,_)∈_ ∧ (_,_)∈_ ∧ (_,_)∈_ ∧ (_,_)∈_
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact separable_radial _ _ v r (filledCircleWeight sine 1) (fun p => congrArg (fun z => z*_) (hv p.1)) (fun p => congrArg (fun z => z*_) (hr p.1)) dv
  · exact separable_radial _ _ r rr (filledCircleWeight sine 1) (fun p => congrArg (fun z => z*_) (hr p.1)) (fun p => congrArg (fun z => z*_) (hrr p.1)) dr
  · apply separable_radial _ _ v r (fun θ => firstAngularSign sine*filledCircleWeight (!sine) 1 θ)
    · intro p
      change firstAngularSign sine*(values V p.1*_)=_
      rw [hv]; ring
    · intro p
      change firstAngularSign sine*(values R p.1*_)=_
      rw [hr]; ring
    · exact dv
  · apply separable_angular _ _ (values V) (filledCircleWeight sine 1)
      (fun θ => firstAngularSign sine*filledCircleWeight (!sine) 1 θ)
    · intro p; rfl
    · intro p; change firstAngularSign sine*(values V p.1*_)=_; ring
    · exact hasDerivAt_filledFirstAngularWeight sine
  · apply separable_angular _ _ (values R) (filledCircleWeight sine 1)
      (fun θ => firstAngularSign sine*filledCircleWeight (!sine) 1 θ)
    · intro p; rfl
    · intro p; change firstAngularSign sine*(values R p.1*_)=_; ring
    · exact hasDerivAt_filledFirstAngularWeight sine
  · apply separable_angular _ _ (values V)
      (fun θ => firstAngularSign sine*filledCircleWeight (!sine) 1 θ)
      (fun θ => -filledCircleWeight sine 1 θ)
    · intro p; change firstAngularSign sine*(values V p.1*_)=_; ring
    · intro p; change -(values V p.1*_) = _; ring
    · intro x
      have h := (hasDerivAt_filledFirstAngularWeight (!sine) x).const_mul (firstAngularSign sine)
      cases sine <;> simpa [firstAngularSign] using h

theorem filledFirstAngularC2Jet_value (p : FilledCylinder a) :
    values ((filledFirstAngularC2Jet hα1 sine V R RR v r rr hv hr hrr dv dr).val 0) p=
      v p.1.val*filledCircleWeight sine 1 p.2 := congrArg (fun z => z*_) (hv p.1)

theorem norm_filledFirstAngularC2Jet_le {B : ℝ} (hB : 0≤B)
    (hV : ‖V‖≤B) (hR : ‖R‖≤B) (hRR : ‖RR‖≤B) :
    ‖filledFirstAngularC2Jet hα1 sine V R RR v r rr hv hr hrr dv dr‖≤3*B := by
  apply norm_filledC2HolderJet_le _ (by positivity)
  intro i
  have hb (s : Bool) (q : Source (Ici a) α) (hq : ‖q‖≤B) :
      ‖filledFirstAngularProductSource hα1 s q‖≤3*B :=
    (norm_filledFirstAngularProductSource_le hα1 s q).trans (by linarith)
  have hsign : ‖firstAngularSign sine‖=1 := by cases sine <;> norm_num [firstAngularSign]
  fin_cases i
  · exact hb sine V hV
  · exact hb sine R hR
  · change ‖firstAngularSign sine • filledFirstAngularProductSource hα1 (!sine) V‖≤_
    rw [norm_smul,hsign,one_mul]
    exact hb (!sine) V hV
  · exact hb sine RR hRR
  · change ‖firstAngularSign sine • filledFirstAngularProductSource hα1 (!sine) R‖≤_
    rw [norm_smul,hsign,one_mul]
    exact hb (!sine) R hR
  · change ‖-filledFirstAngularProductSource hα1 sine V‖≤_
    simpa only [norm_neg] using hb sine V hV
end
end Steklov.Realization.Analytic

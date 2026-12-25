module

public import SteklovLean.Realization.Analytic.Holder.IntervalClosedDerivatives

@[expose] public section

/-! Complete first-order interval jets defined by actual integral compatibility. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic.Holder
open Set

abbrev IntervalC1Ambient (a b : ℝ) (α : ℝ≥0) := (Interval a b →ᵇ ℝ) × Source (Interval a b) α

def intervalC1Submodule {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) : Submodule ℝ (IntervalC1Ambient a b α) where
  carrier := {f | ∀ x y : Interval a b, f.1 y-f.1 x = intervalIntegralCLM hab x y (values f.2)}
  zero_mem' := by
    intro x y
    change (0 : ℝ)-0 = intervalIntegralCLM hab x y 0
    simp only [sub_self,map_zero]
  add_mem' := by
    intro f g hf hg x y
    change (f.1 y+g.1 y)-(f.1 x+g.1 x) = intervalIntegralCLM hab x y (values f.2+values g.2)
    rw [map_add,← hf x y,← hg x y]
    ring
  smul_mem' := by
    intro c f hf x y
    change c*f.1 y-c*f.1 x = intervalIntegralCLM hab x y (c • values f.2)
    rw [map_smul,← hf x y]
    change c*f.1 y-c*f.1 x = c*(f.1 y-f.1 x)
    ring

theorem isClosed_intervalC1Submodule {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) :
    IsClosed (intervalC1Submodule hab α : Set (IntervalC1Ambient a b α)) := by
  change IsClosed {f : IntervalC1Ambient a b α | ∀ x y : Interval a b,
    f.1 y-f.1 x = intervalIntegralCLM hab x y (values f.2)}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro y
  apply isClosed_eq
  · exact ((BoundedContinuousFunction.evalCLM ℝ y).continuous.comp continuous_fst).sub
      ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp continuous_fst)
  · have hv : Continuous (fun f : Source (Interval a b) α => values f) :=
      continuous_fst.comp continuous_subtype_val
    exact (intervalIntegralCLM hab x y).continuous.comp (hv.comp continuous_snd)

abbrev IntervalC1Jet {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) := intervalC1Submodule hab α

instance intervalC1JetNormedAddCommGroup {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) :
    NormedAddCommGroup (IntervalC1Jet hab α) := Submodule.normedAddCommGroup _
instance intervalC1JetNormedSpace {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) :
    NormedSpace ℝ (IntervalC1Jet hab α) := Submodule.normedSpace _
instance intervalC1JetCompleteSpace {a b : ℝ} (hab : a ≤ b) (α : ℝ≥0) :
    CompleteSpace (IntervalC1Jet hab α) := (isClosed_intervalC1Submodule hab α).completeSpace_coe

def intervalC1JetFunction {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0} (f : IntervalC1Jet hab α) : ℝ → ℝ :=
  intervalExtension hab f.val.1

theorem intervalC1Jet_hasDerivWithinAt {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0}
    (f : IntervalC1Jet hab α) (t : Interval a b) :
    HasDerivWithinAt (intervalC1JetFunction f) (values f.val.2 t) (Icc a b) t.val :=
  hasDerivWithinAt_of_closed_interval_compat hab _ _ f.property t

end Steklov.Realization.Analytic.Holder

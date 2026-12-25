module

public import SteklovLean.Realization.Analytic.Holder.IntervalJet

@[expose] public section

/-! # Derivative meaning of compatible interval jets
The integral equations imply actual classical derivatives in the open interval.
No derivative relationship is assumed. Boundary traces are component values;
full C²,α carrier equivalence and endpoint uniqueness are separate obligations.
-/

open scoped BoundedContinuousFunction NNReal Topology
noncomputable section
namespace Steklov.Realization.Analytic.Holder

theorem hasDerivAt_of_interval_compat {a b : ℝ} (hab : a ≤ b)
    (f g : Interval a b →ᵇ ℝ)
    (hcompat : ∀ x y : Interval a b, f y - f x = intervalIntegralCLM hab x y g)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (intervalExtension hab f) (intervalExtension hab g t) t := by
  let base : Interval a b := ⟨a, le_rfl, hab⟩
  have hc := continuous_intervalExtension hab g
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add (f base)
  have heq : intervalExtension hab f =ᶠ[𝓝 t]
      (fun y => f base + ∫ x in a..y, intervalExtension hab g x) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    let p : Interval a b := ⟨y, hy.1.le, hy.2.le⟩
    have h := hcompat base p
    change f p - f base = ∫ x in a..y, intervalExtension hab g x at h
    have hp : intervalExtension hab f y = f p := intervalExtension_on_interval hab f p
    rw [hp]
    linarith
  exact hd.congr_of_eventuallyEq heq

def jetFunction {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0} (f : IntervalJet hab α) : ℝ → ℝ :=
  intervalExtension hab f.val.1

def jetFirst {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0} (f : IntervalJet hab α) : ℝ → ℝ :=
  intervalExtension hab f.val.2.1

def jetSecond {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0} (f : IntervalJet hab α) : ℝ → ℝ :=
  intervalExtension hab (values f.val.2.2)

theorem hasDerivAt_jetFunction {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0} (f : IntervalJet hab α)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) : HasDerivAt (jetFunction f) (jetFirst f t) t :=
  hasDerivAt_of_interval_compat hab _ _ (fun x y => (f.property x y).1) ht

theorem hasDerivAt_jetFirst {a b : ℝ} {hab : a ≤ b} {α : ℝ≥0} (f : IntervalJet hab α)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) : HasDerivAt (jetFirst f) (jetSecond f t) t :=
  hasDerivAt_of_interval_compat hab _ _ (fun x y => (f.property x y).2) ht


end Steklov.Realization.Analytic.Holder

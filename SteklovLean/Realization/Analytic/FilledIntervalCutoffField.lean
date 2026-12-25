module

public import SteklovLean.Realization.Analytic.FilledCutoffLocalization
public import SteklovLean.Realization.Analytic.FilledScaledRadialCutoff

@[expose] public section

/-! Smooth radial cutoff fields retaining an arbitrary interval. The
transition widths are independent of the length of the retained interval. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Set Filter

theorem filledScaledCutoffField_plateau (k s : ℝ) (n : ℕ) (t : ℝ)
    (ht : |k*(t-s)|<1) : filledScaledCutoffField k s n t=if n=0 then 1 else 0 := by
  by_cases hn : n=0
  · subst n
    simp only [filledScaledCutoffField,pow_zero,one_mul,filledRadialCutoffDerivative,iteratedDeriv_zero,ite_true]
    apply filledRadialCutoffProfile.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,filledRadialCutoffProfile] using ht.le
  · rw [if_neg hn,filledScaledCutoffField,filledRadialCutoffDerivative_zero_inside ht n (Nat.pos_of_ne_zero hn),mul_zero]

def filledIntervalCutoffField (k l r : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if t<l then filledScaledCutoffField k l n t
  else if r<t then filledScaledCutoffField k r n t else if n=0 then 1 else 0

theorem filledIntervalCutoffField_left {k l r t : ℝ} (n : ℕ) (ht : t<l) :
    filledIntervalCutoffField k l r n t=filledScaledCutoffField k l n t := if_pos ht

theorem filledIntervalCutoffField_right {k l r t : ℝ} (hlr : l≤r) (n : ℕ) (ht : r<t) :
    filledIntervalCutoffField k l r n t=filledScaledCutoffField k r n t := by
  rw [filledIntervalCutoffField,if_neg (by linarith),if_pos ht]

theorem filledIntervalCutoffField_inside {k l r t : ℝ} (n : ℕ) (hl : l≤t) (hr : t≤r) :
    filledIntervalCutoffField k l r n t=if n=0 then 1 else 0 := by
  rw [filledIntervalCutoffField,if_neg (not_lt.mpr hl),if_neg (not_lt.mpr hr)]

theorem filledIntervalCutoffField_eventually_plateau (k : ℝ) {l r : ℝ} (hlr : l≤r)
    (n : ℕ) (t : ℝ) (ht : t∈Icc l r) :
    filledIntervalCutoffField k l r n =ᶠ[𝓝 t] (fun _ => if n=0 then 1 else 0) := by
  have hleft : ∀ᶠ y in 𝓝 t, y<l → |k*(y-l)|<1 := by
    by_cases he : t=l
    · subst t
      have h : ∀ᶠ y in 𝓝 l, |k*(y-l)|<1 :=
        (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const)).abs continuous_const).mem_nhds (by simp)
      exact h.mono (fun y hy _ => hy)
    · have h : ∀ᶠ y in 𝓝 t, l<y := Ioi_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm he))
      exact h.mono (fun y hy hyl => False.elim (by linarith))
  have hright : ∀ᶠ y in 𝓝 t, r<y → |k*(y-r)|<1 := by
    by_cases he : t=r
    · subst t
      have h : ∀ᶠ y in 𝓝 r, |k*(y-r)|<1 :=
        (isOpen_lt (continuous_const.mul (continuous_id.sub continuous_const)).abs continuous_const).mem_nhds (by simp)
      exact h.mono (fun y hy _ => hy)
    · have h : ∀ᶠ y in 𝓝 t, y<r := Iio_mem_nhds (lt_of_le_of_ne ht.2 he)
      exact h.mono (fun y hy hyr => False.elim (by linarith))
  filter_upwards [hleft,hright] with y hyl hyr
  by_cases hy : y<l
  · rw [filledIntervalCutoffField_left n hy]
    exact filledScaledCutoffField_plateau k l n y (hyl hy)
  · by_cases hy' : r<y
    · rw [filledIntervalCutoffField_right hlr n hy']
      exact filledScaledCutoffField_plateau k r n y (hyr hy')
    · exact filledIntervalCutoffField_inside n (le_of_not_gt hy) (le_of_not_gt hy')

theorem filledIntervalCutoffField_hasDerivAt (k : ℝ) {l r : ℝ} (hlr : l≤r) (n : ℕ) (t : ℝ) :
    HasDerivAt (filledIntervalCutoffField k l r n) (filledIntervalCutoffField k l r (n+1) t) t := by
  by_cases hl : t<l
  · rw [filledIntervalCutoffField_left (n+1) hl]
    apply (filledScaledCutoffField_hasDerivAt k l n t).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hl] with y hy
    exact filledIntervalCutoffField_left n hy
  · by_cases hr : r<t
    · rw [filledIntervalCutoffField_right hlr (n+1) hr]
      apply (filledScaledCutoffField_hasDerivAt k r n t).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact filledIntervalCutoffField_right hlr n hy
    · have ht : t∈Icc l r := ⟨le_of_not_gt hl,le_of_not_gt hr⟩
      rw [filledIntervalCutoffField_inside (n+1) ht.1 ht.2,if_neg (by omega)]
      exact (hasDerivAt_const t (if n=0 then (1 : ℝ) else 0)).congr_of_eventuallyEq
        (filledIntervalCutoffField_eventually_plateau k hlr n t ht)

end Steklov.Realization.Analytic

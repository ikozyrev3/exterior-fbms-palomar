module

public import SteklovLean.Realization.Finite.FourierJacobiWeakIdentity
public import SteklovLean.Realization.Finite.RobinGreenFirstKernel
public import SteklovLean.Realization.Finite.RobinGreenSmoothModes
public import SteklovLean.Realization.Finite.RobinGreenZeroKernel

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Interval
end SteklovLean.Interval

@[expose] public section

/-! Genuine weak interval evaluation identities for both low Green modes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency true
open Set Filter Topology MeasureTheory
open scoped Interval ContDiff
namespace SteklovLean.Realization.Finite

theorem greenZeroKernel_weak_interval {c : ℝ} (hd : criticality c ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {l s r : ℝ} (hl : l ≤ s) (hr : s ≤ r)
    (hφl : φ l = 0) (hφr : φ r = 0) (hdφl : deriv φ l = 0) (hdφr : deriv φ r = 0) :
    (∫ t in l..r, greenZeroKernel c t s * fourierJacobi 0 φ t) = φ s := by
  let L : ℝ → ℝ := fun t => (radialW s / criticality c) * upsilon c t
  let R : ℝ → ℝ := fun t => (upsilon c s / criticality c) * radialW t
  have hL : ContDiff ℝ ∞ L := contDiff_const.mul (upsilon_contDiff c)
  have hR : ContDiff ℝ ∞ R := contDiff_const.mul radialW_contDiff
  have hLODE (t : ℝ) : fourierJacobi 0 L t = 0 := by
    change fourierJacobi 0 (fun x => (radialW s / criticality c) * upsilon c x) t = 0
    rw [fourierJacobi_const_mul]
    have he : fourierJacobi 0 (upsilon c) t = 0 := by
      simpa only [fourierJacobi, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] using upsilon_equation c t
    rw [he, mul_zero]
  have hRODE (t : ℝ) : fourierJacobi 0 R t = 0 := by
    change fourierJacobi 0 (fun x => (upsilon c s / criticality c) * radialW x) t = 0
    rw [fourierJacobi_const_mul]
    have he : fourierJacobi 0 radialW t = 0 := by
      simpa only [fourierJacobi, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] using radialW_equation t
    rw [he, mul_zero]
  have hK : Continuous (fun t => greenZeroKernel c t s) :=
    (greenZeroKernel_continuous c).comp (continuous_id.prodMk continuous_const)
  apply fourierJacobi_patched_weak_integral 0
    (K := fun t => greenZeroKernel c t s) (L := L) (R := R) (φ := φ)
    (l := l) (s := s) (r := r) hK hL hR hφ hLODE hRODE hl hr
    _ _ (greenZeroKernel_derivative_jump hd s) hφl hφr hdφl hdφr
  · intro t ht
    rw [greenZeroKernel_left c ht]
    dsimp only [L]
    ring
  · intro t ht
    rw [greenZeroKernel_right c ht]
    dsimp only [R]
    ring

theorem greenFirstKernel_weak_interval {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {l s r : ℝ} (hl : l ≤ s) (hr : s ≤ r)
    (hφl : φ l = 0) (hφr : φ r = 0) (hdφl : deriv φ l = 0) (hdφr : deriv φ r = 0) :
    (∫ t in l..r, greenFirstKernel c t s * fourierJacobi 1 φ t) = φ s := by
  let L : ℝ → ℝ := fun t => (greenDecayingMode c 1 s / (-greenModeNu c 1)) * greenFirstRobin c t
  let R : ℝ → ℝ := fun t => (greenFirstRobin c s / (-greenModeNu c 1)) * greenDecayingMode c 1 t
  have hL : ContDiff ℝ ∞ L := by
    exact (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ =>
      greenDecayingMode c 1 s / (-greenModeNu c 1))).mul (greenFirstRobin_contDiff c)
  have hR : ContDiff ℝ ∞ R := by
    exact (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ =>
      greenFirstRobin c s / (-greenModeNu c 1))).mul (greenDecayingMode_contDiff c 1)
  have hLODE (t : ℝ) : fourierJacobi 1 L t = 0 := by
    change fourierJacobi 1 (fun x => (greenDecayingMode c 1 s / (-greenModeNu c 1)) * greenFirstRobin c x) t = 0
    rw [fourierJacobi_const_mul, greenFirstRobin_equation, mul_zero]
  have hRODE (t : ℝ) : fourierJacobi 1 R t = 0 := by
    change fourierJacobi 1 (fun x => (greenFirstRobin c s / (-greenModeNu c 1)) * greenDecayingMode c 1 x) t = 0
    rw [fourierJacobi_const_mul]
    have he : fourierJacobi 1 (greenDecayingMode c 1) t = 0 := by
      simpa only [Nat.cast_one] using greenDecayingMode_equation c 1 t
    rw [he, mul_zero]
  have hK : Continuous (fun t => greenFirstKernel c t s) := by
    change Continuous (fun t : ℝ => greenFirstRobin c (min t s) *
      greenDecayingMode c 1 (max t s) / (-greenModeNu c 1))
    have hu : Continuous (fun t : ℝ => greenFirstRobin c (min t s)) :=
      Continuous.comp (g := greenFirstRobin c) (f := fun t : ℝ => min t s)
        (greenFirstRobin_contDiff c).continuous (continuous_id.min continuous_const)
    have hv : Continuous (fun t : ℝ => greenDecayingMode c 1 (max t s)) :=
      Continuous.comp (g := greenDecayingMode c 1) (f := fun t : ℝ => max t s)
        (greenDecayingMode_contDiff c 1).continuous (continuous_id.max continuous_const)
    exact (hu.mul hv).div_const _
  apply fourierJacobi_patched_weak_integral 1
    (K := fun t => greenFirstKernel c t s) (L := L) (R := R) (φ := φ)
    (l := l) (s := s) (r := r) hK hL hR hφ hLODE hRODE hl hr
    _ _ (greenFirstKernel_derivative_jump hc hc1 s) hφl hφr hdφl hdφr
  · intro t ht
    rw [greenFirstKernel_left c ht]
    dsimp only [L]
    ring
  · intro t ht
    rw [greenFirstKernel_right c ht]
    dsimp only [R]
    ring

end SteklovLean.Realization.Finite



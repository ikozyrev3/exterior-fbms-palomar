module

public import SteklovLean.Realization.Finite.RobinGreenFirstMode

@[expose] public section

/-! The literal exceptional Green coefficient G_1 from §4. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite

def greenFirstKernel (c t s : ℝ) : ℝ :=
  greenFirstRobin c (min t s) * greenDecayingMode c 1 (max t s) / (-greenModeNu c 1)


theorem greenFirstKernel_symm (c t s : ℝ) :
    greenFirstKernel c t s = greenFirstKernel c s t := by
  simp only [greenFirstKernel, min_comm t s, max_comm t s]

theorem greenFirstKernel_left (c : ℝ) {t s : ℝ} (h : t ≤ s) :
    greenFirstKernel c t s = greenFirstRobin c t * greenDecayingMode c 1 s / (-greenModeNu c 1) := by
  simp only [greenFirstKernel, min_eq_left h, max_eq_right h]

theorem greenFirstKernel_right (c : ℝ) {t s : ℝ} (h : s ≤ t) :
    greenFirstKernel c t s = greenFirstRobin c s * greenDecayingMode c 1 t / (-greenModeNu c 1) := by
  simp only [greenFirstKernel, min_eq_right h, max_eq_left h]

theorem greenFirstKernel_continuous (c : ℝ) :
    Continuous (fun p : ℝ × ℝ => greenFirstKernel c p.1 p.2) := by
  have hu : Continuous (greenFirstRobin c) := continuous_iff_continuousAt.mpr
    (fun t => (greenFirstRobin_derivative c t).continuousAt)
  have hv : Continuous (greenDecayingMode c 1) := continuous_iff_continuousAt.mpr
    (fun t => (greenDecayingMode_derivative c 1 t).continuousAt)
  exact ((hu.comp (continuous_fst.min continuous_snd)).mul
    (hv.comp (continuous_fst.max continuous_snd))).div_const _

theorem greenFirstKernel_hasDeriv_left (c s : ℝ) :
    HasDerivWithinAt (fun t => greenFirstKernel c t s)
      (deriv (greenFirstRobin c) s * greenDecayingMode c 1 s / (-greenModeNu c 1)) (Iic s) s := by
  rw [(greenFirstRobin_derivative c s).deriv]
  have h := ((greenFirstRobin_derivative c s).mul_const (greenDecayingMode c 1 s)).div_const (-greenModeNu c 1)
  apply (h.hasDerivWithinAt (s := Iic s)).congr
  · intro t ht; exact greenFirstKernel_left c ht
  · exact greenFirstKernel_left c le_rfl

theorem greenFirstKernel_hasDeriv_right (c s : ℝ) :
    HasDerivWithinAt (fun t => greenFirstKernel c t s)
      (greenFirstRobin c s * deriv (greenDecayingMode c 1) s / (-greenModeNu c 1)) (Ici s) s := by
  rw [(greenDecayingMode_derivative c 1 s).deriv]
  have h := ((greenDecayingMode_derivative c 1 s).const_mul (greenFirstRobin c s)).div_const (-greenModeNu c 1)
  apply (h.hasDerivWithinAt (s := Ici s)).congr
  · intro t ht; exact greenFirstKernel_right c ht
  · exact greenFirstKernel_right c le_rfl

theorem greenFirstKernel_derivative_jump {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (s : ℝ) :
    derivWithin (fun t => greenFirstKernel c t s) (Ici s) s -
      derivWithin (fun t => greenFirstKernel c t s) (Iic s) s = 1 := by
  rw [(greenFirstKernel_hasDeriv_right c s).derivWithin (uniqueDiffWithinAt_Ici s),
    (greenFirstKernel_hasDeriv_left c s).derivWithin (uniqueDiffWithinAt_Iic s),
    ← sub_div, greenFirstRobin_wronskian hc hc1,
    div_self (neg_ne_zero.mpr (greenModeNu_pos hc (by decide : 1 ≤ 1)).ne')]

theorem greenFirstKernel_left_germ (c : ℝ) {t s : ℝ} (h : t < s) :
    (fun x => greenFirstKernel c x s) =ᶠ[𝓝 t]
      (fun x => (greenDecayingMode c 1 s / (-greenModeNu c 1)) * greenFirstRobin c x) := by
  filter_upwards [Iio_mem_nhds h] with x hx
  rw [greenFirstKernel_left c hx.le]
  ring


theorem greenFirstKernel_robin {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) : radialRobin c (fun t => greenFirstKernel c t s) = 0 := by
  have he := greenFirstKernel_left_germ c hs
  have hR := greenFirstRobin_robin hc hc1
  dsimp only [radialRobin] at hR ⊢
  rw [he.deriv_eq, he.eq_of_nhds, deriv_const_mul_field]
  calc
    _ = (greenDecayingMode c 1 s / (-greenModeNu c 1)) *
      (deriv (greenFirstRobin c) (Real.artanh c) - c * greenFirstRobin c (Real.artanh c)) := by ring
    _ = 0 := by rw [hR, mul_zero]

theorem greenFirstKernel_boundary_trace {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    derivWithin (fun t => greenFirstKernel c t s) (Ici (Real.artanh c)) (Real.artanh c) -
      c * greenFirstKernel c (Real.artanh c) s = 0 := by
  have he := greenFirstKernel_left_germ c hs
  have hd := ((greenFirstRobin_derivative c (Real.artanh c)).const_mul
    (greenDecayingMode c 1 s / (-greenModeNu c 1))).congr_of_eventuallyEq he
  have hwithin := hd.differentiableAt.hasDerivAt.hasDerivWithinAt (s := Ici (Real.artanh c))
  rw [hwithin.derivWithin (uniqueDiffWithinAt_Ici _)]
  exact greenFirstKernel_robin hc hc1 hs

theorem greenFirstKernel_tendsto_zero (c s : ℝ) :
    Tendsto (fun t => greenFirstKernel c t s) atTop (𝓝 0) := by
  have he : (fun t => greenFirstKernel c t s) =ᶠ[atTop]
      (fun t => (greenFirstRobin c s / (-greenModeNu c 1)) * greenDecayingMode c 1 t) := by
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [greenFirstKernel_right c ht]
    ring
  apply Tendsto.congr' he.symm
  simpa only [mul_zero] using (greenDecayingMode_tendsto_zero c (by decide : 1 ≤ 1)).const_mul
    (greenFirstRobin c s / (-greenModeNu c 1))


end SteklovLean.Realization.Finite



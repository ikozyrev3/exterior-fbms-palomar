module

public import SteklovLean.Realization.Finite.RobinGreenModes

@[expose] public section

/-! The literal zero-mode Green coefficient of §4, with exact trace and jump.
The distributional interpretation is not assumed or proved here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite

def greenZeroKernel (c t s : ℝ) : ℝ :=
  upsilon c (min t s) * radialW (max t s) / criticality c

theorem greenZeroKernel_symm (c t s : ℝ) :
    greenZeroKernel c t s = greenZeroKernel c s t := by
  simp only [greenZeroKernel, min_comm t s, max_comm t s]

theorem greenZeroKernel_left (c : ℝ) {t s : ℝ} (h : t ≤ s) :
    greenZeroKernel c t s = upsilon c t * radialW s / criticality c := by
  simp only [greenZeroKernel, min_eq_left h, max_eq_right h]

theorem greenZeroKernel_right (c : ℝ) {t s : ℝ} (h : s ≤ t) :
    greenZeroKernel c t s = upsilon c s * radialW t / criticality c := by
  simp only [greenZeroKernel, min_eq_right h, max_eq_left h]

theorem greenZeroKernel_continuous (c : ℝ) :
    Continuous (fun p : ℝ × ℝ => greenZeroKernel c p.1 p.2) := by
  have hu : Continuous (upsilon c) := continuous_iff_continuousAt.mpr
    (fun t => (upsilon_derivative c t).continuousAt)
  have hw : Continuous radialW := continuous_iff_continuousAt.mpr
    (fun t => (radialW_derivative t).continuousAt)
  exact ((hu.comp (continuous_fst.min continuous_snd)).mul
    (hw.comp (continuous_fst.max continuous_snd))).div_const _

theorem greenZeroKernel_hasDeriv_left (c s : ℝ) :
    HasDerivWithinAt (fun t => greenZeroKernel c t s)
      (deriv (upsilon c) s * radialW s / criticality c) (Iic s) s := by
  rw [(upsilon_derivative c s).deriv]
  have h := ((upsilon_derivative c s).mul_const (radialW s)).div_const (criticality c)
  apply (h.hasDerivWithinAt (s := Iic s)).congr
  · intro t ht; exact greenZeroKernel_left c ht
  · exact greenZeroKernel_left c le_rfl

theorem greenZeroKernel_hasDeriv_right (c s : ℝ) :
    HasDerivWithinAt (fun t => greenZeroKernel c t s)
      (upsilon c s * deriv radialW s / criticality c) (Ici s) s := by
  rw [(radialW_derivative s).deriv]
  have h := ((radialW_derivative s).const_mul (upsilon c s)).div_const (criticality c)
  apply (h.hasDerivWithinAt (s := Ici s)).congr
  · intro t ht; exact greenZeroKernel_right c ht
  · exact greenZeroKernel_right c le_rfl

theorem greenZeroKernel_derivative_jump {c : ℝ} (hd : criticality c ≠ 0) (s : ℝ) :
    derivWithin (fun t => greenZeroKernel c t s) (Ici s) s -
      derivWithin (fun t => greenZeroKernel c t s) (Iic s) s = 1 := by
  rw [(greenZeroKernel_hasDeriv_right c s).derivWithin (uniqueDiffWithinAt_Ici s),
    (greenZeroKernel_hasDeriv_left c s).derivWithin (uniqueDiffWithinAt_Iic s),
    ← sub_div, radial_wronskian_w, div_self hd]

theorem greenZeroKernel_left_germ (c : ℝ) {t s : ℝ} (h : t < s) :
    (fun x => greenZeroKernel c x s) =ᶠ[𝓝 t]
      (fun x => (radialW s / criticality c) * upsilon c x) := by
  filter_upwards [Iio_mem_nhds h] with x hx
  rw [greenZeroKernel_left c hx.le]
  ring


theorem greenZeroKernel_robin {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    radialRobin c (fun t => greenZeroKernel c t s) = 0 := by
  have he := greenZeroKernel_left_germ c hs
  have hR := upsilon_robin hc hc1
  dsimp only [radialRobin] at hR ⊢
  rw [he.deriv_eq, he.eq_of_nhds, deriv_const_mul_field]
  calc
    _ = (radialW s / criticality c) *
      (deriv (upsilon c) (Real.artanh c) - c * upsilon c (Real.artanh c)) := by ring
    _ = 0 := by rw [hR, mul_zero]

theorem greenZeroKernel_boundary_trace {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {s : ℝ} (hs : Real.artanh c < s) :
    derivWithin (fun t => greenZeroKernel c t s) (Ici (Real.artanh c)) (Real.artanh c) -
      c * greenZeroKernel c (Real.artanh c) s = 0 := by
  have he := greenZeroKernel_left_germ c hs
  have hd := ((upsilon_derivative c (Real.artanh c)).const_mul
    (radialW s / criticality c)).congr_of_eventuallyEq he
  have hwithin := hd.differentiableAt.hasDerivAt.hasDerivWithinAt (s := Ici (Real.artanh c))
  rw [hwithin.derivWithin (uniqueDiffWithinAt_Ici _)]
  exact greenZeroKernel_robin hc hc1 hs

/-- An explicit bound on the entire tail, for each fixed actual pole. -/
theorem greenZeroKernel_tail_bound (c : ℝ) {t s : ℝ} (ht : s ≤ t) :
    |greenZeroKernel c t s| ≤ |upsilon c s / criticality c| := by
  rw [greenZeroKernel_right c ht]
  have he : upsilon c s * radialW t / criticality c =
      (upsilon c s / criticality c) * radialW t := by ring
  rw [he, abs_mul]
  calc
    _ ≤ |upsilon c s / criticality c| * 1 :=
      mul_le_mul_of_nonneg_left (radialW_abs_le_one t) (abs_nonneg _)
    _ = _ := mul_one _

/-- The actual zero-mode subtraction used in I_p vanishes below the pole. -/
theorem greenZeroKernel_subtracted_left (c : ℝ) {t s : ℝ} (ht : t ≤ s) :
    greenZeroKernel c t s - radialW s * upsilon c t / criticality c = 0 := by
  rw [greenZeroKernel_left c ht]
  ring

/-- Above the pole the SAME zero-mode subtraction has the source's exact
linearly growing expression. This does not assume a pole-field expansion. -/
theorem greenZeroKernel_subtracted_right {c : ℝ} (hd : criticality c ≠ 0)
    {t s : ℝ} (ht : s ≤ t) :
    greenZeroKernel c t s - radialW s * upsilon c t / criticality c =
      radialW t - radialW s + (t - s) * radialW t * radialW s := by
  rw [greenZeroKernel_right c ht, ← sub_div, radial_difference_identity]
  field_simp [hd]

theorem greenZeroKernel_boundedAtTop (c s : ℝ) :
    IsBoundedUnder (· ≤ ·) atTop (fun t => |greenZeroKernel c t s|) := by
  apply isBoundedUnder_of_eventually_le
  filter_upwards [eventually_ge_atTop s] with t ht
  exact greenZeroKernel_tail_bound c ht


end SteklovLean.Realization.Finite



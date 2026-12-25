module

public import SteklovLean.Realization.Finite.NonreflectedJointJets
public import SteklovLean.Realization.Finite.UniformGeometryRadialField

@[expose] public section

/-! Uniform all-order jets for the actual radial background term in the
finite-doubling chart. The chart is the article's height `H(d) + x.1`; its
unit-patch hypothesis is kept explicit. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- On every unit-height target patch, the original background term of the
normalized finite-doubling field has a uniform all-order two-coordinate jet
bound. The scalar background coefficient and the article's inverse-parameter
loss remain explicit. -/
theorem eventually_finiteDoublingBackgroundField_chart_iteratedFDeriv_bound_outer
    (n : ℕ) {K : Set (ℝ × ℝ)}
    (hK : ∀ x ∈ K, |x.1| ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      d < 1 / 2 ∧
      ∀ background : ℝ, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ n
          (fun y : ℝ × ℝ => background / d *
            upsilon (realizationCriticalParameter d)
              (realizationCriticalHeight d + y.1)) x‖ ≤
          |background| / d * C := by
  obtain ⟨C, hC, hscalar⟩ :=
    finiteDoublingUpsilon_iteratedDeriv_window_bound_through_last_patch n
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      3 ≤ 10 * Real.log (1 / d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot
      (-(3 : ℝ) / 10)] with d hd
    rw [one_div, Real.log_inv]
    linarith
  have hhalf : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
      nhdsWithin_le_nhds
  refine ⟨C, hC, ?_⟩
  filter_upwards [hlog, hhalf, self_mem_nhdsWithin] with d hlogD hhalfD hdpos
  refine ⟨hhalfD, ?_⟩
  intro background x hx
  have hd : 0 < d := by simpa using hdpos
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let f : ℝ → ℝ := fun t => background / d * upsilon c t
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    simpa [L] using norm_fst_le y
  have hoff : 0 ≤ 10 * Real.log (1 / d) + x.1 := by
    have hxlow : -3 ≤ x.1 := (abs_le.mp (hK x hx)).1
    linarith
  have hoff_upper : 10 * Real.log (1 / d) + x.1 ≤
      10 * Real.log (1 / d) + 3 := by
    have hxupper : x.1 ≤ 3 := (abs_le.mp (hK x hx)).2
    linarith
  have hscalarD := hscalar d hd
    (le_of_lt hhalfD) (10 * Real.log (1 / d) + x.1) hoff hoff_upper
  have hpoint : T + L x = Real.artanh c +
      (10 * Real.log (1 / d) + x.1) := by
    simp [L, T, c, realizationCriticalHeight]
    ring
  have hf : ContDiffAt ℝ ∞ f (T + L x) := by
    dsimp [f]
    fun_prop
  have hpull := affineLinearPullback_iteratedFDeriv_norm_bound_at
    L T (n := n) (x := x) hf
  have hnorm : ‖iteratedFDeriv ℝ n f (T + L x)‖ =
      |iteratedDeriv n f (Real.artanh c +
        (10 * Real.log (1 / d) + x.1))| := by
    rw [hpoint, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  have hjet : ‖iteratedFDeriv ℝ n f (T + L x)‖ ≤
      |background| / d * C := by
    rw [hnorm]
    unfold f
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_div, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hscalarD (by positivity)
  have hpow : ‖L‖ ^ n ≤ 1 := by
    exact pow_le_one₀ (norm_nonneg L) hL
  change ‖iteratedFDeriv ℝ n (fun y : ℝ × ℝ =>
    background / d * upsilon c (T + y.1)) x‖ ≤ _
  calc
    _ ≤ ‖iteratedFDeriv ℝ n f (T + L x)‖ * ‖L‖ ^ n := by
      simpa [f, L] using hpull
    _ ≤ (|background| / d * C) * ‖L‖ ^ n :=
      mul_le_mul_of_nonneg_right hjet (pow_nonneg (norm_nonneg L) n)
    _ ≤ (|background| / d * C) * 1 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = |background| / d * C := by ring


end SteklovLean.Realization.Finite



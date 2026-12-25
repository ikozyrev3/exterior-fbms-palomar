module

public import SteklovLean.Realization.Finite.BridgeRadiusUniformQuartic
public import SteklovLean.Realization.Finite.PhysicalRadiusLogarithm

@[expose] public section

noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The actual relative squared-radius error is uniformly quadratic at
all source heights, including its removable value at zero. -/
theorem physicalRadiusRelativeError_uniform_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ × ℝ in 𝓝 (0,0), ∀ t : ℝ,
      |physicalRadiusRelativeError t h| ≤ C*‖h‖^2 := by
  obtain ⟨C,hC,hquartic⟩ := physicalRadiusNormalized_squared_uniform_quartic
  refine ⟨C,hC,?_⟩
  filter_upwards [hquartic] with h hh t
  by_cases hz : h = (0,0)
  · subst h
    simp [physicalRadiusRelativeError,physicalRadiusNormalizedCoordinates_zero,
      physicalRadiusFlatDisplacement]
  have hflat : 0 < physicalRadiusFlatDisplacement h := physicalRadiusFlatDisplacement_pos hz
  have hnorm : ‖h‖^2 ≤ physicalRadiusFlatDisplacement h^2 :=
    pow_le_pow_left₀ (norm_nonneg h) (physicalRadiusFlatDisplacement_norm_bounds h).1 2
  have hnum := hh t
  unfold physicalRadiusRelativeError
  rw [abs_div,abs_of_pos (sq_pos_of_pos hflat)]
  apply (div_le_iff₀ (sq_pos_of_pos hflat)).2
  calc
    _ ≤ C*‖h‖^4 := hnum
    _ = (C*‖h‖^2)*‖h‖^2 := by ring
    _ ≤ (C*‖h‖^2)*physicalRadiusFlatDisplacement h^2 :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)

/-- A single quadratic logarithmic correction bound holds for the actual
projected radius at every height, uniformly in both displacement coordinates. -/
theorem physicalRadius_relative_log_uniform_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ × ℝ in 𝓝 (0,0), ∀ t : ℝ,
      |Real.log (1+physicalRadiusLogIncrement t h)-Real.tanh t*h.1| ≤ C*‖h‖^2 ∧
      |physicalRadiusLogIncrement t h| ≤ 1/2 := by
  obtain ⟨B,hB,herr⟩ := physicalRadiusRelativeError_uniform_quadratic
  let δ := 1/(4*(B+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hδB : (B+1)*δ ≤ 1/4 := by dsimp [δ]; field_simp; norm_num
  let C := 2*(B+1)^2+B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [herr,Metric.ball_mem_nhds ((0,0):ℝ × ℝ) hδ] with h he hb t
  have hn : ‖h‖ ≤ δ := by
    have hh : ‖h‖ < δ := by simpa [Metric.mem_ball,show ((0,0):ℝ × ℝ) = 0 from rfl,dist_zero_right] using hb
    exact hh.le
  have hn1 : ‖h‖ ≤ 1 := hn.trans hδ1
  have hx : |h.1| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_fst_le h
  have ht : |Real.tanh t| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have hrel := he t
  have hinc : |physicalRadiusLogIncrement t h| ≤ (B+1)*‖h‖ := by
    unfold physicalRadiusLogIncrement
    calc
      _ ≤ |Real.tanh t*h.1|+|physicalRadiusRelativeError t h| := abs_add_le _ _
      _ ≤ ‖h‖+B*‖h‖^2 := by
        have hm : |Real.tanh t*h.1| ≤ ‖h‖ := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hx
        exact add_le_add hm hrel
      _ ≤ ‖h‖+B*‖h‖ := by
        nlinarith [mul_nonneg hB.le (mul_nonneg (norm_nonneg h) (sub_nonneg.mpr hn1))]
      _ = (B+1)*‖h‖ := by ring
  have hsmall : |physicalRadiusLogIncrement t h| ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_left hn (show 0 ≤ B+1 by positivity)
    linarith
  refine ⟨?_,hsmall⟩
  have hlog := physicalRadius_log_one_add_bound hsmall
  have hinc2 : (physicalRadiusLogIncrement t h)^2 ≤ (B+1)^2*‖h‖^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ (B+1)*‖h‖ by positivity)).2 hinc
    simpa [sq_abs,mul_pow] using hh
  have heq : Real.log (1+physicalRadiusLogIncrement t h)-Real.tanh t*h.1 =
      (Real.log (1+physicalRadiusLogIncrement t h)-physicalRadiusLogIncrement t h)+
        physicalRadiusRelativeError t h := by unfold physicalRadiusLogIncrement; ring
  rw [heq]
  calc
    _ ≤ |Real.log (1+physicalRadiusLogIncrement t h)-physicalRadiusLogIncrement t h|+
        |physicalRadiusRelativeError t h| := abs_add_le _ _
    _ ≤ 2*(physicalRadiusLogIncrement t h)^2+B*‖h‖^2 := add_le_add hlog hrel
    _ ≤ C*‖h‖^2 := by dsimp [C]; nlinarith


/-- Uniform nonvanishing and quadratic logarithmic expansion for the
actual projected radius, independently of pole height and angle. -/
theorem annulusPhysicalPoleRadius_uniform_log_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ × ℝ in 𝓝 (0,0),
      ∀ c t θ : ℝ, 0 < c → c < 1 → h ≠ (0,0) →
        0 < annulusPhysicalPoleRadius c t θ h ∧
        |Real.log (annulusPhysicalPoleRadius c t θ h)-Real.log (physicalRadiusFlatDisplacement h)-
          Real.log (annulusRadius c t)-Real.tanh t/2*h.1| ≤ C*‖h‖^2 := by
  obtain ⟨C,hC,hlog⟩ := physicalRadius_relative_log_uniform_quadratic
  refine ⟨C,hC,?_⟩
  filter_upwards [hlog] with h hh c t θ hc hc1 hne
  have hflat : 0 < physicalRadiusFlatDisplacement h := physicalRadiusFlatDisplacement_pos hne
  have harg : 0 < 1+physicalRadiusLogIncrement t h := by
    have hu := abs_le.mp (hh t).2
    linarith
  let N := (physicalRadiusNormalizedCoordinates t h).1^2+
    (physicalRadiusNormalizedCoordinates t h).2^2
  have heq : N = (1+physicalRadiusLogIncrement t h)*physicalRadiusFlatDisplacement h^2 := by
    dsimp [N]
    unfold physicalRadiusLogIncrement physicalRadiusRelativeError
    field_simp [hflat.ne']
    ring
  have hN : 0 < N := by rw [heq]; positivity
  have hsq : 0 < annulusPhysicalPoleRadius c t θ h^2 := by
    rw [annulusPhysicalPoleRadius_sq_normalized hc hc1]
    change 0 < annulusRadius c t^2 * N
    exact mul_pos (sq_pos_of_pos (annulusRadius_pos hc hc1 t)) hN
  have hr : 0 < annulusPhysicalPoleRadius c t θ h := by
    have hn : 0 ≤ annulusPhysicalPoleRadius c t θ h := norm_nonneg _
    nlinarith
  refine ⟨hr,?_⟩
  have hid := annulusPhysicalPoleRadius_log_identity hc hc1 t θ hne hr
  have hbound := (hh t).1
  have he : Real.log (annulusPhysicalPoleRadius c t θ h)-Real.log (physicalRadiusFlatDisplacement h)-
      Real.log (annulusRadius c t)-Real.tanh t/2*h.1 =
      (Real.log (1+physicalRadiusLogIncrement t h)-Real.tanh t*h.1)/2 := by linarith
  rw [he,abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith [sq_nonneg ‖h‖]

end SteklovLean.Realization.Finite.BridgeScale



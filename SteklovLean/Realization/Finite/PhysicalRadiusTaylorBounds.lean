module

public import SteklovLean.Realization.Finite.PhysicalRadiusFirstOrder

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- Cubic Taylor bound for the actual exponential, used to bound the
original hyperbolic and circular coordinate functions uniformly. -/
theorem physicalRadius_complex_exp_cubic :
    (fun z : ℂ => Complex.exp z - (1 + z + z ^ 2 / 2)) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ 3) := by
  have hh := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ) (𝔸 := ℂ)).isBigO_sub_partialSum_pow 3
  have hc (n : ℕ) : (NormedSpace.expSeries ℂ ℂ).coeff n = ((n.factorial : ℂ))⁻¹ := by
    change (NormedSpace.expSeries ℂ ℂ n (fun _ => 1)) = _
    rw [NormedSpace.expSeries_apply_eq_div]
    simp
  have hp (z : ℂ) : (NormedSpace.expSeries ℂ ℂ).partialSum 3 z = 1 + z + z ^ 2 / 2 := by
    unfold FormalMultilinearSeries.partialSum
    norm_num [Finset.sum_range_succ, NormedSpace.expSeries_apply_eq_div, hc]
    ring
  simpa only [← Complex.exp_eq_exp_ℂ, zero_add, hp] using hh

/-- Actual hyperbolic cosine has a cubic bound after its quadratic Taylor polynomial. -/
theorem physicalRadius_complex_cosh_cubic :
    (fun z : ℂ => Complex.cosh z - (1 + z ^ 2 / 2)) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ 3) := by
  have ht : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.continuousAt.tendsto (x := (0 : ℂ))
  have hn := physicalRadius_complex_exp_cubic.comp_tendsto ht
  have hn' : (fun z : ℂ => Complex.exp (-z) - (1 + -z + (-z) ^ 2 / 2)) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ 3) := by
    simpa only [Function.comp_def, norm_neg] using hn
  have hh := (physicalRadius_complex_exp_cubic.add hn').const_mul_left (1 / 2 : ℂ)
  apply hh.congr_left
  intro z
  unfold Complex.cosh
  ring

/-- Actual hyperbolic sine has a cubic bound after its linear Taylor polynomial. -/
theorem physicalRadius_complex_sinh_cubic :
    (fun z : ℂ => Complex.sinh z - z) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ 3) := by
  have ht : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.continuousAt.tendsto (x := (0 : ℂ))
  have hn := physicalRadius_complex_exp_cubic.comp_tendsto ht
  have hn' : (fun z : ℂ => Complex.exp (-z) - (1 + -z + (-z) ^ 2 / 2)) =O[𝓝 0] (fun z : ℂ => ‖z‖ ^ 3) := by
    simpa only [Function.comp_def, norm_neg] using hn
  have hh := (physicalRadius_complex_exp_cubic.sub hn').const_mul_left (1 / 2 : ℂ)
  apply hh.congr_left
  intro z
  unfold Complex.sinh
  ring

/-- Real hyperbolic Taylor estimates with uniform cubic remainders. -/
theorem physicalRadius_real_hyperbolic_cubic :
    ((fun x : ℝ => Real.cosh x - (1 + x ^ 2 / 2)) =O[𝓝 0] (fun x : ℝ => ‖x‖ ^ 3)) ∧
    ((fun x : ℝ => Real.sinh x - x) =O[𝓝 0] (fun x : ℝ => ‖x‖ ^ 3)) := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ => (x : ℂ)) by fun_prop).continuousAt.tendsto (x := (0 : ℝ))
  have hc := physicalRadius_complex_cosh_cubic.comp_tendsto ht
  have hs := physicalRadius_complex_sinh_cubic.comp_tendsto ht
  have hcr := (Complex.reCLM.isBigO_comp (fun x : ℝ => Complex.cosh (x : ℂ) - (1 + (x : ℂ) ^ 2 / 2)) (𝓝 0)).trans hc
  have hsr := (Complex.reCLM.isBigO_comp (fun x : ℝ => Complex.sinh (x : ℂ) - (x : ℂ)) (𝓝 0)).trans hs
  constructor
  · simpa [Function.comp_def, ← Complex.ofReal_cosh, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      ← Complex.ofReal_add] using hcr
  · simpa [Function.comp_def, ← Complex.ofReal_sinh] using hsr

/-- Real circular Taylor estimates obtained from the ACTUAL complex exponential. -/
theorem physicalRadius_real_circular_cubic :
    ((fun x : ℝ => Real.cos x - (1 - x ^ 2 / 2)) =O[𝓝 0] (fun x : ℝ => ‖x‖ ^ 3)) ∧
    ((fun x : ℝ => Real.sin x - x) =O[𝓝 0] (fun x : ℝ => ‖x‖ ^ 3)) := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ) * Complex.I) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : ℝ => (x : ℂ) * Complex.I) by fun_prop).continuousAt.tendsto (x := (0 : ℝ))
  have hh := physicalRadius_complex_exp_cubic.comp_tendsto ht
  have hR := (Complex.reCLM.isBigO_comp (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) -
    (1 + (x : ℂ) * Complex.I + ((x : ℂ) * Complex.I) ^ 2 / 2)) (𝓝 0)).trans hh
  have hI := (Complex.imCLM.isBigO_comp (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) -
    (1 + (x : ℂ) * Complex.I + ((x : ℂ) * Complex.I) ^ 2 / 2)) (𝓝 0)).trans hh
  constructor
  · simpa [Function.comp_def, Complex.exp_re, Complex.exp_im, pow_two, neg_div, sub_eq_add_neg] using hR
  · simpa [Function.comp_def, Complex.exp_re, Complex.exp_im, pow_two] using hI

/-- Cubic scalar bounds pulled back through a proved contractive
coordinate projection retain a UNIFORM cubic displacement majorant. -/
theorem physicalRadius_cubic_pullback {f : ℝ → ℝ}
    (hf : f =O[𝓝 0] (fun x : ℝ => ‖x‖ ^ 3))
    (q : (ℝ × ℝ) →L[ℝ] ℝ) (hq : ∀ h, ‖q h‖ ≤ ‖h‖) :
    (fun h : ℝ × ℝ => f (q h)) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 3) := by
  have ht : Tendsto q (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 0) := by
    simpa only [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, map_zero] using
      q.continuous.continuousAt.tendsto (x := ((0 : ℝ), (0 : ℝ)))
  have hh := hf.comp_tendsto ht
  apply hh.trans_le
  intro h
  simp only [Function.comp_def, norm_pow, norm_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) (hq h) 3

/-- The quadratic Taylor polynomial of the ACTUAL normalized tangent
projection, retaining its full mixed radial/angular terms. -/
def physicalRadiusQuadraticCoordinates (t : ℝ) (h : ℝ × ℝ) : ℝ × ℝ :=
  (h.1 + Real.tanh t / 2 * (h.1 ^ 2 - h.2 ^ 2),
    h.2 + Real.tanh t * h.1 * h.2)

/-- UNIFORM cubic remainders of BOTH original projected coordinates after
their explicit quadratic polynomial. All scalar Taylor inputs are proved. -/
theorem physicalRadiusNormalizedCoordinates_quadratic_remainders (t : ℝ) :
    ((fun h : ℝ × ℝ => (physicalRadiusNormalizedCoordinates t h).1 -
      (physicalRadiusQuadraticCoordinates t h).1) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 3)) ∧
    ((fun h : ℝ × ℝ => (physicalRadiusNormalizedCoordinates t h).2 -
      (physicalRadiusQuadraticCoordinates t h).2) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 3)) := by
  have hC := physicalRadius_cubic_pullback physicalRadius_real_hyperbolic_cubic.1
    (ContinuousLinearMap.fst ℝ ℝ ℝ) norm_fst_le
  have hS := physicalRadius_cubic_pullback physicalRadius_real_hyperbolic_cubic.2
    (ContinuousLinearMap.fst ℝ ℝ ℝ) norm_fst_le
  have hcos := physicalRadius_cubic_pullback physicalRadius_real_circular_cubic.1
    (ContinuousLinearMap.snd ℝ ℝ ℝ) norm_snd_le
  have hsin := physicalRadius_cubic_pullback physicalRadius_real_circular_cubic.2
    (ContinuousLinearMap.snd ℝ ℝ ℝ) norm_snd_le
  have hR := hC.add (hS.const_mul_left (Real.tanh t))
  have hcosB : (fun h : ℝ × ℝ => Real.cos h.2) =O[𝓝 (0, 0)] (fun _ => (1 : ℝ)) :=
    (show ContinuousAt (fun h : ℝ × ℝ => Real.cos h.2) (0, 0) by fun_prop).isBigO
  have hsinB : (fun h : ℝ × ℝ => Real.sin h.2) =O[𝓝 (0, 0)] (fun _ => (1 : ℝ)) :=
    (show ContinuousAt (fun h : ℝ × ℝ => Real.sin h.2) (0, 0) by fun_prop).isBigO
  have hPB : (fun h : ℝ × ℝ => 1 + Real.tanh t * h.1 + h.1 ^ 2 / 2) =O[𝓝 (0, 0)] (fun _ => (1 : ℝ)) :=
    (show ContinuousAt (fun h : ℝ × ℝ => 1 + Real.tanh t * h.1 + h.1 ^ 2 / 2) (0, 0) by fun_prop).isBigO
  have hx : (fun h : ℝ × ℝ => h.1) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖) :=
    isBigO_of_le _ (fun h => by simpa only [norm_norm] using norm_fst_le h)
  have hy : (fun h : ℝ × ℝ => h.2) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖) :=
    isBigO_of_le _ (fun h => by simpa only [norm_norm] using norm_snd_le h)
  have hyB : (fun h : ℝ × ℝ => h.2) =O[𝓝 (0, 0)] (fun _ => (1 : ℝ)) := continuous_snd.continuousAt.isBigO
  have hxy2 : (fun h : ℝ × ℝ => h.1 * h.2 ^ 2) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 3) := by
    convert hx.mul (hy.pow 2) using 1 <;> first | rfl | (funext h; ring)
  have hx2y : (fun h : ℝ × ℝ => h.1 ^ 2 * h.2) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 3) := by
    convert (hx.pow 2).mul hy using 1 <;> rfl
  have hx2y2 : (fun h : ℝ × ℝ => h.1 ^ 2 * h.2 ^ 2) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 3) := by
    convert hx2y.mul hyB using 1 <;> first | rfl | (funext h; ring)
  have hRC : (fun h : ℝ × ℝ =>
      (Real.cosh h.1 - (1 + h.1 ^ 2 / 2) + Real.tanh t * (Real.sinh h.1 - h.1)) * Real.cos h.2) =O[𝓝 (0, 0)]
        (fun h : ℝ × ℝ => ‖h‖ ^ 3) := by
    convert hR.mul hcosB using 1 <;> first | rfl | (funext h; simp)
  have hRS : (fun h : ℝ × ℝ =>
      (Real.cosh h.1 - (1 + h.1 ^ 2 / 2) + Real.tanh t * (Real.sinh h.1 - h.1)) * Real.sin h.2) =O[𝓝 (0, 0)]
        (fun h : ℝ × ℝ => ‖h‖ ^ 3) := by
    convert hR.mul hsinB using 1 <;> first | rfl | (funext h; simp)
  have hPC : (fun h : ℝ × ℝ => (1 + Real.tanh t * h.1 + h.1 ^ 2 / 2) *
      (Real.cos h.2 - (1 - h.2 ^ 2 / 2))) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 3) := by
    convert hPB.mul hcos using 1 <;> first | rfl | (funext h; simp)
  have hPS : (fun h : ℝ × ℝ => (1 + Real.tanh t * h.1 + h.1 ^ 2 / 2) *
      (Real.sin h.2 - h.2)) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 3) := by
    convert hPB.mul hsin using 1 <;> first | rfl | (funext h; simp)
  have hi : (Real.cosh t ^ 2)⁻¹ = 1 - Real.tanh t ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  constructor
  · have hh := (((hRC.add hPC).sub (hxy2.const_mul_left (Real.tanh t / 2))).sub
      (hx2y2.const_mul_left (1 / 4 : ℝ))).const_mul_left (Real.tanh t)
    apply hh.congr_left
    intro h
    unfold physicalRadiusNormalizedCoordinates physicalRadiusQuadraticCoordinates
    simp only [div_eq_mul_inv]
    rw [hi]
    ring
  · have hh := (hRS.add hPS).add (hx2y.const_mul_left (1 / 2 : ℝ))
    apply hh.congr_left
    intro h
    unfold physicalRadiusNormalizedCoordinates physicalRadiusQuadraticCoordinates
    ring


/-- Quartic remainder of the ACTUAL normalized projected radius SQUARED.
Its cubic term is exactly tanh(t)*h_t*|h|², uniformly in both coordinates. -/
theorem physicalRadiusNormalized_squared_quartic (t : ℝ) :
    (fun h : ℝ × ℝ => (physicalRadiusNormalizedCoordinates t h).1 ^ 2 +
      (physicalRadiusNormalizedCoordinates t h).2 ^ 2 -
      (h.1 ^ 2 + h.2 ^ 2) * (1 + Real.tanh t * h.1))
        =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 4) := by
  have hF : physicalRadiusNormalizedCoordinates t =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖) := by
    have hz : physicalRadiusNormalizedCoordinates t (0 : ℝ × ℝ) = 0 := physicalRadiusNormalizedCoordinates_zero t
    simpa only [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, hz, sub_zero] using
      (physicalRadiusNormalizedCoordinates_hasFDerivAt_zero t).isBigO_sub.norm_right
  have hP : physicalRadiusQuadraticCoordinates t =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖) := by
    have hd : DifferentiableAt ℝ (physicalRadiusQuadraticCoordinates t) (0, 0) := by
      unfold physicalRadiusQuadraticCoordinates
      fun_prop
    have hz : physicalRadiusQuadraticCoordinates t (0 : ℝ × ℝ) = 0 := by simp [physicalRadiusQuadraticCoordinates]
    simpa only [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, hz, sub_zero] using hd.isBigO_sub.norm_right
  have h1 : (fun h : ℝ × ℝ => (physicalRadiusNormalizedCoordinates t h).1 +
      (physicalRadiusQuadraticCoordinates t h).1) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖) := by
    convert ((ContinuousLinearMap.fst ℝ ℝ ℝ).isBigO_comp
      (fun h => physicalRadiusNormalizedCoordinates t h + physicalRadiusQuadraticCoordinates t h) (𝓝 (0, 0))).trans
      (hF.add hP) using 1 <;> rfl
  have h2 : (fun h : ℝ × ℝ => (physicalRadiusNormalizedCoordinates t h).2 +
      (physicalRadiusQuadraticCoordinates t h).2) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖) := by
    convert ((ContinuousLinearMap.snd ℝ ℝ ℝ).isBigO_comp
      (fun h => physicalRadiusNormalizedCoordinates t h + physicalRadiusQuadraticCoordinates t h) (𝓝 (0, 0))).trans
      (hF.add hP) using 1 <;> rfl
  have he := physicalRadiusNormalizedCoordinates_quadratic_remainders t
  have hD : (fun h : ℝ × ℝ =>
      ((physicalRadiusNormalizedCoordinates t h).1 - (physicalRadiusQuadraticCoordinates t h).1) *
        ((physicalRadiusNormalizedCoordinates t h).1 + (physicalRadiusQuadraticCoordinates t h).1) +
      ((physicalRadiusNormalizedCoordinates t h).2 - (physicalRadiusQuadraticCoordinates t h).2) *
        ((physicalRadiusNormalizedCoordinates t h).2 + (physicalRadiusQuadraticCoordinates t h).2))
        =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 4) := by
    convert (he.1.mul h1).add (he.2.mul h2) using 1 <;> rfl
  have hx : (fun h : ℝ × ℝ => h.1) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖) :=
    isBigO_of_le _ (fun h => by simpa only [norm_norm] using norm_fst_le h)
  have hy : (fun h : ℝ × ℝ => h.2) =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖) :=
    isBigO_of_le _ (fun h => by simpa only [norm_norm] using norm_snd_le h)
  have hQ : (fun h : ℝ × ℝ => (Real.tanh t ^ 2 / 4) * (h.1 ^ 2 + h.2 ^ 2) ^ 2)
      =O[𝓝 (0, 0)] (fun h : ℝ × ℝ => ‖h‖ ^ 4) := by
    convert (((hx.pow 2).add (hy.pow 2)).pow 2).const_mul_left (Real.tanh t ^ 2 / 4)
      using 1 <;> first | rfl | (funext h; ring)
  apply (hD.add hQ).congr_left
  intro h
  unfold physicalRadiusQuadraticCoordinates
  ring


end SteklovLean.Realization.Finite



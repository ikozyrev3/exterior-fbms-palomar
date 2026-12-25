module

public import SteklovLean.Realization.Finite.PoleAwayBound

@[expose] public section

/-! Quantitative comparison between the actual local flat cylinder
coordinates at a pole and the intrinsic radial-plus-angular chord separation.
This is the metric conversion needed before a physical pole disk can be used
in the uniform Green-field estimates. -/

noncomputable section
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
namespace SteklovLean.Realization.Finite

/-- On the canonical angular lift in `(-π,π]`, unit-circle chord length
controls angular coordinate distance with a uniform constant. -/
theorem angleChord_lower_bound_toReal (θ : Real.Angle) :
    |θ.toReal| / 3 ≤ angleChord θ := by
  let x : ℝ := |θ.toReal| / 2
  have hx0 : 0 ≤ x := by positivity
  have hxpi : x ≤ Real.pi / 2 := by
    dsimp [x]
    nlinarith [Real.Angle.abs_toReal_le_pi θ]
  have hx2 : x ^ 2 ≤ 4 := by
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    nlinarith
  have hsin : x - x ^ 3 / 6 ≤ Real.sin x := Real.sin_ge_sub_cube hx0
  have hlinear : x / 3 ≤ Real.sin x := by
    nlinarith
  have harg : |θ.toReal / 2| ≤ Real.pi := by
    calc
      |θ.toReal / 2| = x := by simp [x, abs_div]
      _ ≤ Real.pi / 2 := hxpi
      _ ≤ Real.pi := by linarith [Real.pi_pos]
  have hsinAbs : |Real.sin (θ.toReal / 2)| = Real.sin x := by
    calc
      |Real.sin (θ.toReal / 2)| = Real.sin |θ.toReal / 2| :=
        Real.abs_sin_eq_sin_abs_of_abs_le_pi harg
      _ = Real.sin x := by congr 1; simp [x, abs_div]
  have hchord : angleChord θ = 2 * |Real.sin (θ.toReal / 2)| := by
    have hangle : (θ.toReal : Real.Angle) = θ := Real.Angle.coe_toReal θ
    rw [← hangle, angleChord_coe]
    have hexp : Complex.exp ((θ.toReal : ℂ) * Complex.I) =
        Complex.exp (Complex.I * θ.toReal) := by
      congr 1
      ring
    rw [hexp, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
    simp [Real.norm_eq_abs]
  rw [hchord, hsinAbs]
  have hxabs : |θ.toReal| = 2 * x := by
    dsimp [x]
    ring
  rw [hxabs]
  nlinarith [hlinear]

/-- A chord on the unit circle is no longer than any chosen real lift of
its angular displacement. -/
theorem angleChord_coe_le_abs (φ : ℝ) :
    angleChord (φ : Real.Angle) ≤ |φ| := by
  rw [angleChord_coe]
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) =
      Complex.exp (Complex.I * φ) := by
    congr 1
    ring
  rw [hexp, norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs]
  calc
    |2 * Real.sin (φ / 2)| = 2 * |Real.sin (φ / 2)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |φ / 2| := by
      exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := φ / 2)) (by norm_num)
    _ = |φ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- The chord bound with the canonical real representative of an angle. -/
theorem angleChord_le_toReal_abs (θ : Real.Angle) :
    angleChord θ ≤ |θ.toReal| := by
  simpa only [Real.Angle.coe_toReal] using angleChord_coe_le_abs θ.toReal

/-- Radial distance plus the chord of an arbitrary real angular lift is
controlled by the norm of the corresponding complex pole displacement. -/
theorem radialChord_le_sqrt_two_mul_complex_displacement_norm (x φ : ℝ) :
    |x| + angleChord (φ : Real.Angle) ≤
      Real.sqrt 2 * ‖(x : ℂ) + (φ : ℂ) * Complex.I‖ := by
  have hφ := angleChord_coe_le_abs φ
  have hsum : |x| + |φ| ≤ Real.sqrt 2 * Real.sqrt (x ^ 2 + φ ^ 2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (|x| + |φ|) ^ 2 ≤ 2 * (x ^ 2 + φ ^ 2) := by
        have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
        have hφ2 : |φ| ^ 2 = φ ^ 2 := sq_abs φ
        nlinarith [sq_nonneg (|x| - |φ|), hx2, hφ2]
      _ = (Real.sqrt 2 * Real.sqrt (x ^ 2 + φ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg φ))]
  have hnorm : ‖(x : ℂ) + (φ : ℂ) * Complex.I‖ =
      Real.sqrt (x ^ 2 + φ ^ 2) := by
    rw [Complex.norm_def]
    simp [Complex.normSq_apply]
    ring_nf
  calc
    |x| + angleChord (φ : Real.Angle) ≤ |x| + |φ| := by
      have hadd := add_le_add_right hφ |x|
      simpa only [add_comm |x|] using hadd
    _ ≤ Real.sqrt 2 * Real.sqrt (x ^ 2 + φ ^ 2) := hsum
    _ = Real.sqrt 2 * ‖(x : ℂ) + (φ : ℂ) * Complex.I‖ := by rw [hnorm]

/-- The actual radial-plus-angular chord separation dominates one third of
the Euclidean radius in the article's local flat cylinder coordinates. -/
theorem cylinderPoleChordSeparation_ge_flatRadius_div_three {T : ℝ}
    (p q : HalfCylinder T) :
    cylinderFlatPoleRadius p q / 3 ≤ cylinderPoleChordSeparation p q := by
  let r : ℝ := (q.1 : ℝ) - p.1
  let θ : ℝ := Real.Angle.toReal ((q.2 : Real.Angle) - (p.2 : Real.Angle))
  have hθ : |θ| / 3 ≤ angleChord ((q.2 : Real.Angle) - (p.2 : Real.Angle)) :=
    angleChord_lower_bound_toReal _
  have htriangle : Real.sqrt (r ^ 2 + θ ^ 2) ≤ |r| + |θ| := by
    have hsquare : r ^ 2 + θ ^ 2 ≤ (|r| + |θ|) ^ 2 := by
      have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
      have hθ2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
      nlinarith [mul_nonneg (abs_nonneg r) (abs_nonneg θ)]
    calc
      Real.sqrt (r ^ 2 + θ ^ 2) ≤ Real.sqrt ((|r| + |θ|) ^ 2) :=
        Real.sqrt_le_sqrt hsquare
      _ = |r| + |θ| := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hflat : cylinderFlatPoleRadius p q = Real.sqrt (r ^ 2 + θ ^ 2) := by
    simp [cylinderFlatPoleRadius, cylinderPoleCoordinates, r, θ]
  rw [hflat]
  change Real.sqrt (r ^ 2 + θ ^ 2) / 3 ≤ |r| +
    angleChord ((q.2 : Real.Angle) - (p.2 : Real.Angle))
  calc
    Real.sqrt (r ^ 2 + θ ^ 2) / 3 ≤ (|r| + |θ|) / 3 := by
      exact div_le_div_of_nonneg_right htriangle (by norm_num)
    _ ≤ |r| + angleChord ((q.2 : Real.Angle) - (p.2 : Real.Angle)) := by
      nlinarith [hθ, abs_nonneg r]

/-- The native radial-plus-chord separation is bounded above by the
Euclidean norm of the actual flat cylinder coordinates, up to `sqrt 2`.
This direction converts pole-separation lower bounds into lower bounds for
the complex displacement used in joint jet estimates. -/
theorem cylinderPoleChordSeparation_le_sqrt_two_mul_flatRadius {T : ℝ}
    (p q : HalfCylinder T) :
    cylinderPoleChordSeparation p q ≤
      Real.sqrt 2 * cylinderFlatPoleRadius p q := by
  let r : ℝ := (q.1 : ℝ) - p.1
  let θ : ℝ := Real.Angle.toReal ((q.2 : Real.Angle) - (p.2 : Real.Angle))
  have hθ : angleChord ((q.2 : Real.Angle) - (p.2 : Real.Angle)) ≤ |θ| := by
    exact angleChord_le_toReal_abs _
  have hflat : cylinderFlatPoleRadius p q = Real.sqrt (r ^ 2 + θ ^ 2) := by
    simp [cylinderFlatPoleRadius, cylinderPoleCoordinates, r, θ]
  have hsum : |r| + |θ| ≤ Real.sqrt 2 * Real.sqrt (r ^ 2 + θ ^ 2) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      (|r| + |θ|) ^ 2 ≤ 2 * (r ^ 2 + θ ^ 2) := by
        have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
        have hθ2 : |θ| ^ 2 = θ ^ 2 := sq_abs θ
        nlinarith [sq_nonneg (|r| - |θ|), hr2, hθ2]
      _ = (Real.sqrt 2 * Real.sqrt (r ^ 2 + θ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (add_nonneg (sq_nonneg r) (sq_nonneg θ))]
  rw [hflat]
  change |r| + angleChord ((q.2 : Real.Angle) - (p.2 : Real.Angle)) ≤
    Real.sqrt 2 * Real.sqrt (r ^ 2 + θ ^ 2)
  have hadd := add_le_add_right hθ |r|
  simpa only [add_comm |r|, add_comm |θ|] using hadd.trans hsum

end SteklovLean.Realization.Finite



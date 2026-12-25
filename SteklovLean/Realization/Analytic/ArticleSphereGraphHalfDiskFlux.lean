module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import SteklovLean.Realization.Analytic.ArticleSphereGraphPolarCurrent
public import SteklovLean.Realization.Analytic.HalfDiskPolarFluxBalance

@[expose] public section

/-! Integrate the actual Xi-chart Killing current on a regular half disk. -/

noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory
open SteklovLean.CatenoidHarmonicEndData (dot3)
open scoped NNReal

def articleSphereGraphChartPolarRadialWeightedDerivative
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ) : ℝ :=
  deriv (fun s => s * articleSphereGraphChartPolarRadialCurrent
    a₀ a₁ a₂ f s θ) r

def articleSphereGraphChartPolarAngularDerivative
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ) : ℝ :=
  deriv (fun φ => articleSphereGraphChartPolarAngularCurrent'
    a₀ a₁ a₂ f r φ) θ

theorem continuousOn_firstPartial_of_contDiffAt
    {G : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hG : ∀ p ∈ S, ContDiffAt ℝ 1 G p) :
    ContinuousOn (fun p => deriv (fun s => G (s, p.2)) p.1) S := by
  have hFderiv : ContinuousOn (fun p => fderiv ℝ G p (1, 0)) S := by
    intro p hp
    have h := (hG p hp).fderiv_right (m := (0 : WithTop ℕ∞))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
    exact (h.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  apply hFderiv.congr
  intro p hp
  have hdiff := (hG p hp).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 := by
    simpa using (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv

theorem continuousOn_secondPartial_of_contDiffAt
    {G : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hG : ∀ p ∈ S, ContDiffAt ℝ 1 G p) :
    ContinuousOn (fun p => deriv (fun t => G (p.1, t)) p.2) S := by
  have hFderiv : ContinuousOn (fun p => fderiv ℝ G p (0, 1)) S := by
    intro p hp
    have h := (hG p hp).fderiv_right (m := (0 : WithTop ℕ∞))
      (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)
    exact (h.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  apply hFderiv.congr
  intro p hp
  have hdiff := (hG p hp).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 := by
    simpa using (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv

def clampClosedInterval (a b x : ℝ) : ℝ := min (max x a) b

theorem clampClosedInterval_mem {a b x : ℝ} (hab : a ≤ b) :
    clampClosedInterval a b x ∈ Set.Icc a b := by
  constructor
  · exact le_min (le_max_right x a) hab
  · exact min_le_right _ _

theorem clampClosedInterval_eq {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampClosedInterval a b x = x := by
  simp [clampClosedInterval, max_eq_left hx.1, min_eq_left hx.2]

/-- Continuity of derivative fields on a compact rectangle implies the
iterated interval integrability required by the polar flux theorem. The fields
are extended outside the rectangle by clamping both coordinates, so the
parameter integral is continuous on the whole real line. -/
theorem intervalIntegrable_outer_of_continuousOn_rect
    {R α β : ℝ} (hR : 0 ≤ R) (hαβ : α ≤ β)
    (A : ℝ → ℝ → ℝ)
    (hA : ContinuousOn (fun p : ℝ × ℝ => A p.1 p.2)
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β)) :
    IntervalIntegrable (fun θ => ∫ r in (0 : ℝ)..R, A r θ) volume α β := by
  let clampPair : ℝ × ℝ → ℝ × ℝ := fun p =>
    (clampClosedInterval 0 R p.1, clampClosedInterval α β p.2)
  let Aext : ℝ × ℝ → ℝ := fun p => A (clampPair p).1 (clampPair p).2
  have hclampCont : Continuous clampPair := by
    dsimp [clampPair, clampClosedInterval]
    fun_prop
  have hAext : Continuous Aext := by
    have hmap : ∀ p, clampPair p ∈
        Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β := by
      intro p
      exact ⟨clampClosedInterval_mem hR, clampClosedInterval_mem hαβ⟩
    have h := hA.comp_continuous hclampCont hmap
    simpa [Aext, clampPair, Function.comp_def] using h
  have hparam : Continuous (fun θ => ∫ r in (0 : ℝ)..R, Aext (r, θ)) := by
    have huncurry : Continuous (fun p : ℝ × ℝ => Aext (p.2, p.1)) := by
      exact hAext.comp (by fun_prop)
    simpa using
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun θ r => Aext (r, θ)) huncurry (0 : ℝ) R)
  have hinner (θ : ℝ) (hθ : θ ∈ Set.Icc α β) :
      (∫ r in (0 : ℝ)..R, Aext (r, θ)) =
        ∫ r in (0 : ℝ)..R, A r θ := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) R := by
      rw [Set.uIcc_of_le hR] at hr
      exact hr
    change A (clampClosedInterval 0 R r)
      (clampClosedInterval α β θ) = A r θ
    rw [clampClosedInterval_eq hr', clampClosedInterval_eq hθ]
  have hcont : ContinuousOn
      (fun θ => ∫ r in (0 : ℝ)..R, A r θ) (Set.Icc α β) :=
    hparam.continuousOn.congr fun θ hθ => (hinner θ hθ).symm
  have hcontU : ContinuousOn
      (fun θ => ∫ r in (0 : ℝ)..R, A r θ) (Set.uIcc α β) := by
    rw [Set.uIcc_of_le hαβ]
    exact hcont
  exact hcontU.intervalIntegrable

/-- The pinned Xi denominator is strictly positive on a polar half disk of
radius less than one: there `x=r cos θ<1`, while the remaining terms are
squares. Thus chart regularity there follows from the actual chart formula. -/
theorem articleSphereGraphChartDenominator_ne_zero_on_polar_halfDisk
    (f : ArticleSphereGraphDomain → ℝ) (R r θ : ℝ)
    (hRlt : R < 1) (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    articleSphereDenominatorCoord
      (realPolarPoint r θ).1 (realPolarPoint r θ).2
      (f (realPolarPoint r θ)) ≠ 0 := by
  let p := realPolarPoint r θ
  have hxR : p.1 ≤ R := by
    dsimp [p, realPolarPoint]
    calc
      r * Real.cos θ ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr0
      _ = r := mul_one r
      _ ≤ R := hrR
  have hxlt : p.1 < 1 := lt_of_le_of_lt hxR hRlt
  have hsq : 0 ≤ (p.1 ^ 2 + p.2 ^ 2 + (f p) ^ 2) / 4 := by positivity
  have hpos : 0 < 1 - p.1 + (p.1 ^ 2 + p.2 ^ 2 + (f p) ^ 2) / 4 := by
    linarith
  change 1 - p.1 + (p.1 ^ 2 + p.2 ^ 2 + (f p) ^ 2) / 4 ≠ 0
  exact ne_of_gt hpos

/-- The Xi density has an explicit uniform bound on every polar disk with
radius below one. It uses only the chart radius: the graph height contributes
a nonnegative square to the denominator. -/
theorem articleSphereGraphChartDensity_bounds_on_polar_halfDisk
    (f : ArticleSphereGraphDomain → ℝ) (R r θ : ℝ)
    (hRlt : R < 1) (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    0 ≤ articleSphereGraphChartDensity f (realPolarPoint r θ) ∧
      articleSphereGraphChartDensity f (realPolarPoint r θ) ≤ (1 - R)⁻¹ ^ 2 := by
  let p := realPolarPoint r θ
  have hxR : p.1 ≤ R := by
    dsimp [p, realPolarPoint]
    calc
      r * Real.cos θ ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr0
      _ = r := mul_one r
      _ ≤ R := hrR
  have hsq : 0 ≤ (p.1 ^ 2 + p.2 ^ 2 + (f p) ^ 2) / 4 := by positivity
  have hdenLower : 1 - R ≤ articleSphereDenominatorCoord p.1 p.2 (f p) := by
    unfold articleSphereDenominatorCoord
    nlinarith
  have hbase : 0 < 1 - R := by linarith
  have hden : 0 < articleSphereDenominatorCoord p.1 p.2 (f p) :=
    lt_of_lt_of_le hbase hdenLower
  have hinv : (articleSphereDenominatorCoord p.1 p.2 (f p))⁻¹ ≤ (1 - R)⁻¹ :=
    (inv_le_inv₀ hden hbase).mpr hdenLower
  have hsqInv :
      (articleSphereDenominatorCoord p.1 p.2 (f p))⁻¹ ^ 2 ≤ (1 - R)⁻¹ ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hinv
  unfold articleSphereGraphChartDensity articleSphereConformalDensityCoord
  exact ⟨sq_nonneg _, hsqInv⟩

theorem articleSphereGraphChartPolarRadialWeightedField_contDiffAt
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ) (hf : ContDiffAt ℝ 2 f (realPolarPoint r θ))
    (hD : articleSphereDenominatorCoord
      (realPolarPoint r θ).1 (realPolarPoint r θ).2
      (f (realPolarPoint r θ)) ≠ 0) :
    ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => q.1 * articleSphereGraphChartPolarRadialCurrent
        a₀ a₁ a₂ f q.1 q.2) (r, θ) := by
  let Jx := articleSphereGraphChartCurrentX a₀ a₁ a₂ f
  let Jy := articleSphereGraphChartCurrentY a₀ a₁ a₂ f
  have hJx := articleSphereGraphChartCurrentX_contDiffAt_of_c2
    a₀ a₁ a₂ f (realPolarPoint r θ) hf hD
  have hJy := articleSphereGraphChartCurrentY_contDiffAt_of_c2
    a₀ a₁ a₂ f (realPolarPoint r θ) hf hD
  have hpolarMap : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => realPolarPoint q.1 q.2) (r, θ) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) (r, θ)
    fun_prop
  have hJxPolar : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Jx (realPolarPoint q.1 q.2))
      (r, θ) := by
    change ContDiffAt ℝ 1
      (articleSphereGraphChartCurrentX a₀ a₁ a₂ f ∘
        (fun q : ℝ × ℝ => realPolarPoint q.1 q.2)) (r, θ)
    exact ContDiffAt.comp (r, θ) hJx hpolarMap
  have hJyPolar : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Jy (realPolarPoint q.1 q.2))
      (r, θ) := by
    change ContDiffAt ℝ 1
      (articleSphereGraphChartCurrentY a₀ a₁ a₂ f ∘
        (fun q : ℝ × ℝ => realPolarPoint q.1 q.2)) (r, θ)
    exact ContDiffAt.comp (r, θ) hJy hpolarMap
  change ContDiffAt ℝ 1
    (fun q : ℝ × ℝ => q.1 *
      (Real.cos q.2 * Jx (realPolarPoint q.1 q.2) +
        Real.sin q.2 * Jy (realPolarPoint q.1 q.2))) (r, θ)
  fun_prop

theorem articleSphereGraphChartPolarAngularField_contDiffAt
    (a₀ a₁ a₂ : ℝ) (f : ArticleSphereGraphDomain → ℝ)
    (r θ : ℝ) (hf : ContDiffAt ℝ 2 f (realPolarPoint r θ))
    (hD : articleSphereDenominatorCoord
      (realPolarPoint r θ).1 (realPolarPoint r θ).2
      (f (realPolarPoint r θ)) ≠ 0) :
    ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => articleSphereGraphChartPolarAngularCurrent'
        a₀ a₁ a₂ f q.1 q.2) (r, θ) := by
  let Jx := articleSphereGraphChartCurrentX a₀ a₁ a₂ f
  let Jy := articleSphereGraphChartCurrentY a₀ a₁ a₂ f
  have hJx := articleSphereGraphChartCurrentX_contDiffAt_of_c2
    a₀ a₁ a₂ f (realPolarPoint r θ) hf hD
  have hJy := articleSphereGraphChartCurrentY_contDiffAt_of_c2
    a₀ a₁ a₂ f (realPolarPoint r θ) hf hD
  have hpolarMap : ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => realPolarPoint q.1 q.2) (r, θ) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × ℝ => (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) (r, θ)
    fun_prop
  have hJxPolar : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Jx (realPolarPoint q.1 q.2))
      (r, θ) := by
    change ContDiffAt ℝ 1
      (articleSphereGraphChartCurrentX a₀ a₁ a₂ f ∘
        (fun q : ℝ × ℝ => realPolarPoint q.1 q.2)) (r, θ)
    exact ContDiffAt.comp (r, θ) hJx hpolarMap
  have hJyPolar : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Jy (realPolarPoint q.1 q.2))
      (r, θ) := by
    change ContDiffAt ℝ 1
      (articleSphereGraphChartCurrentY a₀ a₁ a₂ f ∘
        (fun q : ℝ × ℝ => realPolarPoint q.1 q.2)) (r, θ)
    exact ContDiffAt.comp (r, θ) hJy hpolarMap
  change ContDiffAt ℝ 1
    (fun q : ℝ × ℝ => -Real.sin q.2 * Jx (realPolarPoint q.1 q.2) +
      Real.cos q.2 * Jy (realPolarPoint q.1 q.2)) (r, θ)
  fun_prop

/-- A pointwise bound on the actual chart-gradient norm gives the exact graph
area-weight bound used by the current, with its natural square-root constant. -/
theorem articleSphereGraphChartAreaWeight_bounds_of_gradient_norm
    (f : ArticleSphereGraphDomain → ℝ) (p : ArticleSphereGraphDomain)
    (CG CW : ℝ) (hCG : 0 ≤ CG)
    (hCW : Real.sqrt (1 + CG ^ 2) ≤ CW)
    (hGrad : ‖flatGraphPlaneLift
      (articleSphereGraphChartSlopeX f p, articleSphereGraphChartSlopeY f p)‖ ≤ CG) :
    0 ≤ articleSphereGraphChartAreaWeight f p ∧
      articleSphereGraphChartAreaWeight f p ≤ CW := by
  have hWPos : 0 < articleSphereGraphChartAreaWeight f p := by
    exact flatGraphW_pos
      (articleSphereGraphChartSlopeX f p, articleSphereGraphChartSlopeY f p)
  have hWBound : articleSphereGraphChartAreaWeight f p ≤
      Real.sqrt (1 + CG ^ 2) := by
    simpa [articleSphereGraphChartAreaWeight, flatGraphKillingHeightW,
      articleSphereGraphChartSlopeX, articleSphereGraphChartSlopeY] using
      flatGraphW_le_sqrt_one_add_of_plane_norm_bound
        (articleSphereGraphChartSlopeX f p, articleSphereGraphChartSlopeY f p)
        CG hCG hGrad
  exact ⟨le_of_lt hWPos, hWBound.trans hCW⟩

/-- The sum of the absolute components of the actual pulled-back axial rotation
is bounded directly from coordinate bounds on its Xi-chart point. -/
theorem articleSphereAxisRotationPullbackCoord_componentSum_le
    (a₀ a₁ a₂ x y z X Y Z : ℝ)
    (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |(articleSphereAxisRotationPullbackCoord a₀ a₁ a₂ x y z).1| +
      |(articleSphereAxisRotationPullbackCoord a₀ a₁ a₂ x y z).2.1| +
      |(articleSphereAxisRotationPullbackCoord a₀ a₁ a₂ x y z).2.2| ≤
      |a₁| * X * Z / 2 + |a₂| * X * Y / 2 +
        (|a₂| * (1 + (Y ^ 2 + X ^ 2 + Z ^ 2) / 4) +
          |a₀| * Z + |a₁| * Y * Z / 2) +
        (|a₀| * Y + |a₁| * (1 + (Z ^ 2 + X ^ 2 + Y ^ 2) / 4) +
          |a₂| * Y * Z / 2) := by
  have hx2 : |x ^ 2| ≤ X ^ 2 := by
    calc
      |x ^ 2| = |x| ^ 2 := abs_pow x 2
      _ ≤ X ^ 2 := by gcongr
  have hy2 : |y ^ 2| ≤ Y ^ 2 := by
    calc
      |y ^ 2| = |y| ^ 2 := abs_pow y 2
      _ ≤ Y ^ 2 := by gcongr
  have hz2 : |z ^ 2| ≤ Z ^ 2 := by
    calc
      |z ^ 2| = |z| ^ 2 := abs_pow z 2
      _ ≤ Z ^ 2 := by gcongr
  have hXnon : 0 ≤ X := (abs_nonneg x).trans hx
  have hYnon : 0 ≤ Y := (abs_nonneg y).trans hy
  have hZnon : 0 ≤ Z := (abs_nonneg z).trans hz
  have hpolyY : |1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4| ≤
      1 + (Y ^ 2 + X ^ 2 + Z ^ 2) / 4 := by
    have hsum : |y ^ 2 - x ^ 2 - z ^ 2| ≤ Y ^ 2 + X ^ 2 + Z ^ 2 := by
      calc
        |y ^ 2 - x ^ 2 - z ^ 2| ≤ |y ^ 2 - x ^ 2| + |z ^ 2| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le (y ^ 2 - x ^ 2) 0 (z ^ 2))
        _ ≤ |y ^ 2| + |x ^ 2| + |z ^ 2| := by
          exact add_le_add (by simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le (y ^ 2) 0 (x ^ 2))) le_rfl
        _ ≤ Y ^ 2 + X ^ 2 + Z ^ 2 := by linarith
    have hfrac : |(y ^ 2 - x ^ 2 - z ^ 2) / 4| ≤
        (Y ^ 2 + X ^ 2 + Z ^ 2) / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right hsum (by norm_num)
    calc
      |1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4| ≤
          |(1 : ℝ)| + |(y ^ 2 - x ^ 2 - z ^ 2) / 4| := abs_add_le _ _
      _ ≤ 1 + (Y ^ 2 + X ^ 2 + Z ^ 2) / 4 := by
        simpa using add_le_add (by norm_num : |(1 : ℝ)| ≤ 1) hfrac
  have hpolyZ : |1 + (z ^ 2 - x ^ 2 - y ^ 2) / 4| ≤
      1 + (Z ^ 2 + X ^ 2 + Y ^ 2) / 4 := by
    have hsum : |z ^ 2 - x ^ 2 - y ^ 2| ≤ Z ^ 2 + X ^ 2 + Y ^ 2 := by
      calc
        |z ^ 2 - x ^ 2 - y ^ 2| ≤ |z ^ 2 - x ^ 2| + |y ^ 2| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le (z ^ 2 - x ^ 2) 0 (y ^ 2))
        _ ≤ |z ^ 2| + |x ^ 2| + |y ^ 2| := by
          exact add_le_add (by simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le (z ^ 2) 0 (x ^ 2))) le_rfl
        _ ≤ Z ^ 2 + X ^ 2 + Y ^ 2 := by linarith
    have hfrac : |(z ^ 2 - x ^ 2 - y ^ 2) / 4| ≤
        (Z ^ 2 + X ^ 2 + Y ^ 2) / 4 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact div_le_div_of_nonneg_right hsum (by norm_num)
    calc
      |1 + (z ^ 2 - x ^ 2 - y ^ 2) / 4| ≤
          |(1 : ℝ)| + |(z ^ 2 - x ^ 2 - y ^ 2) / 4| := abs_add_le _ _
      _ ≤ 1 + (Z ^ 2 + X ^ 2 + Y ^ 2) / 4 := by
        simpa using add_le_add (by norm_num : |(1 : ℝ)| ≤ 1) hfrac
  have hV1 : |(-a₁ * x * z / 2 + a₂ * x * y / 2)| ≤
      |a₁| * X * Z / 2 + |a₂| * X * Y / 2 := by
    calc
      |(-a₁ * x * z / 2 + a₂ * x * y / 2)| ≤
          |-a₁ * x * z / 2| + |a₂ * x * y / 2| := abs_add_le _ _
      _ ≤ |a₁| * X * Z / 2 + |a₂| * X * Y / 2 := by
        have h₁ : |-a₁ * x * z / 2| ≤ |a₁| * X * Z / 2 := by
          simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_neg,
            abs_mul]
          gcongr
        have h₂ : |a₂ * x * y / 2| ≤ |a₂| * X * Y / 2 := by
          simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
          gcongr
        exact add_le_add h₁ h₂
  have hV2 : |a₂ * (1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4) - a₀ * z -
      a₁ * y * z / 2| ≤
      |a₂| * (1 + (Y ^ 2 + X ^ 2 + Z ^ 2) / 4) +
        |a₀| * Z + |a₁| * Y * Z / 2 := by
    calc
      |a₂ * (1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4) - a₀ * z -
          a₁ * y * z / 2| ≤
          |a₂ * (1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4) - a₀ * z| +
            |a₁ * y * z / 2| := by
          simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le
            (a₂ * (1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4) - a₀ * z) 0
            (a₁ * y * z / 2))
      _ ≤ |a₂ * (1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4)| + |a₀ * z| +
            |a₁ * y * z / 2| := by
          exact add_le_add (by simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le
            (a₂ * (1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4)) 0 (a₀ * z))) le_rfl
      _ ≤ |a₂| * (1 + (Y ^ 2 + X ^ 2 + Z ^ 2) / 4) +
            |a₀| * Z + |a₁| * Y * Z / 2 := by
          have h₁ : |a₂ * (1 + (y ^ 2 - x ^ 2 - z ^ 2) / 4)| ≤
              |a₂| * (1 + (Y ^ 2 + X ^ 2 + Z ^ 2) / 4) := by
            rw [abs_mul]
            gcongr
          have h₂ : |a₀ * z| ≤ |a₀| * Z := by
            rw [abs_mul]
            gcongr
          have h₃ : |a₁ * y * z / 2| ≤ |a₁| * Y * Z / 2 := by
            simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
            gcongr
          exact add_le_add (add_le_add h₁ h₂) h₃
  have hV3 : |a₀ * y - a₁ * (1 + (z ^ 2 - x ^ 2 - y ^ 2) / 4) +
      a₂ * y * z / 2| ≤
      |a₀| * Y + |a₁| * (1 + (Z ^ 2 + X ^ 2 + Y ^ 2) / 4) +
        |a₂| * Y * Z / 2 := by
    calc
      |a₀ * y - a₁ * (1 + (z ^ 2 - x ^ 2 - y ^ 2) / 4) +
          a₂ * y * z / 2| ≤
          |a₀ * y - a₁ * (1 + (z ^ 2 - x ^ 2 - y ^ 2) / 4)| +
            |a₂ * y * z / 2| := abs_add_le _ _
      _ ≤ |a₀ * y| +
            |a₁ * (1 + (z ^ 2 - x ^ 2 - y ^ 2) / 4)| +
            |a₂ * y * z / 2| := by
          exact add_le_add (by simpa only [sub_zero, zero_sub, abs_neg] using (abs_sub_le (a₀ * y) 0
            (a₁ * (1 + (z ^ 2 - x ^ 2 - y ^ 2) / 4)))) le_rfl
      _ ≤ |a₀| * Y +
            |a₁| * (1 + (Z ^ 2 + X ^ 2 + Y ^ 2) / 4) +
            |a₂| * Y * Z / 2 := by
          have h₁ : |a₀ * y| ≤ |a₀| * Y := by
            rw [abs_mul]
            gcongr
          have h₂ : |a₁ * (1 + (z ^ 2 - x ^ 2 - y ^ 2) / 4)| ≤
              |a₁| * (1 + (Z ^ 2 + X ^ 2 + Y ^ 2) / 4) := by
            rw [abs_mul]
            gcongr
          have h₃ : |a₂ * y * z / 2| ≤ |a₂| * Y * Z / 2 := by
            simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
            gcongr
          exact add_le_add (add_le_add h₁ h₂) h₃
  simpa [articleSphereAxisRotationPullbackCoord] using
    add_le_add (add_le_add hV1 hV2) hV3


/-- On a polar half disk, the two base coordinates are bounded by the radius;
an explicit graph-height bound then supplies the remaining coordinate input
to the exact Xi rotation estimate. -/
theorem articleSphereGraphChartAxisRotation_componentSum_le_on_polar_halfDisk
    (a₀ a₁ a₂ R F r θ : ℝ)
    (f : ArticleSphereGraphDomain → ℝ)
    (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (hHeight : |f (realPolarPoint r θ)| ≤ F) :
    |(articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
        (realPolarPoint r θ)).1| +
      |(articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
        (realPolarPoint r θ)).2.1| +
      |(articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
        (realPolarPoint r θ)).2.2| ≤
      |a₁| * R * F / 2 + |a₂| * R ^ 2 / 2 +
        (|a₂| * (1 + (2 * R ^ 2 + F ^ 2) / 4) +
          |a₀| * F + |a₁| * R * F / 2) +
        (|a₀| * R + |a₁| * (1 + (2 * R ^ 2 + F ^ 2) / 4) +
          |a₂| * R * F / 2) := by
  let p := realPolarPoint r θ
  have hrabs : |r| = r := abs_of_nonneg hr0
  have hx : |p.1| ≤ R := by
    dsimp [p, realPolarPoint]
    calc
      |r * Real.cos θ| = |r| * |Real.cos θ| := abs_mul _ _
      _ = r * |Real.cos θ| := by rw [hrabs]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) hr0
      _ = r := by ring
      _ ≤ R := hrR
  have hy : |p.2| ≤ R := by
    dsimp [p, realPolarPoint]
    calc
      |r * Real.sin θ| = |r| * |Real.sin θ| := abs_mul _ _
      _ = r * |Real.sin θ| := by rw [hrabs]
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one θ) hr0
      _ = r := by ring
      _ ≤ R := hrR
  have hcoord := articleSphereAxisRotationPullbackCoord_componentSum_le
    a₀ a₁ a₂ p.1 p.2 (f p) R R F hx hy hHeight
  have hcoord' :
      |(articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
          (realPolarPoint r θ)).1| +
        |(articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
          (realPolarPoint r θ)).2.1| +
        |(articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
          (realPolarPoint r θ)).2.2| ≤
        |a₁| * R * F / 2 + |a₂| * R * R / 2 +
          (|a₂| * (1 + (R ^ 2 + R ^ 2 + F ^ 2) / 4) +
            |a₀| * F + |a₁| * R * F / 2) +
          (|a₀| * R + |a₁| * (1 + (F ^ 2 + R ^ 2 + R ^ 2) / 4) +
            |a₂| * R * F / 2) := by
    simpa [p, articleSphereGraphChartAxisRotation,
      articleSphereAxisRotationPullbackCoord] using hcoord
  calc
    _ ≤ _ := hcoord'
    _ = _ := by ring

/-- Pairing with a unit graph normal is controlled by the sum of the absolute
components of the actual chart rotation. -/
theorem articleSphereDot3_abs_le_sum_abs_of_unit
    (v n : ℝ × ℝ × ℝ) (hn : dot3 n n = 1) :
    |dot3 v n| ≤ |v.1| + |v.2.1| + |v.2.2| := by
  have hn1sq : n.1 ^ 2 ≤ 1 := by
    unfold dot3 at hn
    nlinarith [sq_nonneg n.2.1, sq_nonneg n.2.2]
  have hn2sq : n.2.1 ^ 2 ≤ 1 := by
    unfold dot3 at hn
    nlinarith [sq_nonneg n.1, sq_nonneg n.2.2]
  have hn3sq : n.2.2 ^ 2 ≤ 1 := by
    unfold dot3 at hn
    nlinarith [sq_nonneg n.1, sq_nonneg n.2.1]
  have hn1 : |n.1| ≤ 1 := by
    have h : |n.1| ^ 2 ≤ 1 := by simpa [sq_abs] using hn1sq
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by nlinarith [h])
  have hn2 : |n.2.1| ≤ 1 := by
    have h : |n.2.1| ^ 2 ≤ 1 := by simpa [sq_abs] using hn2sq
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by nlinarith [h])
  have hn3 : |n.2.2| ≤ 1 := by
    have h : |n.2.2| ^ 2 ≤ 1 := by simpa [sq_abs] using hn3sq
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by nlinarith [h])
  calc
    |dot3 v n| = |v.1 * n.1 + v.2.1 * n.2.1 + v.2.2 * n.2.2| := by
      rfl
    _ ≤ |v.1 * n.1| + |v.2.1 * n.2.1| + |v.2.2 * n.2.2| := by
      calc
        _ = |(v.1 * n.1 + v.2.1 * n.2.1) + v.2.2 * n.2.2| := rfl
        _ ≤ |v.1 * n.1 + v.2.1 * n.2.1| + |v.2.2 * n.2.2| := abs_add_le _ _
        _ ≤ |v.1 * n.1| + |v.2.1 * n.2.1| + |v.2.2 * n.2.2| := by
          exact add_le_add (abs_add_le _ _) le_rfl
    _ = |v.1| * |n.1| + |v.2.1| * |n.2.1| + |v.2.2| * |n.2.2| := by
      simp [abs_mul]
    _ ≤ |v.1| * 1 + |v.2.1| * 1 + |v.2.2| * 1 := by
      gcongr
    _ = |v.1| + |v.2.1| + |v.2.2| := by ring

/-- For a C² Xi-chart graph on a half disk of radius below one, the chart
density bound follows from the radius and the area-weight bound follows from
the actual graph-gradient norm. A graph-height bound and explicit bound for
the Xi rotation polynomial provide the component-sum bound; an explicit bound
on the exact geometric source factor and Neumann data on the straight edge
then imply the area-scale bound for its outer chart flux. The rotation/normal
pairing is derived using the unit graph normal. Continuity and interval
integrability of the actual polar derivative fields follow from graph
regularity and the explicit chart formulas. -/
theorem articleSphereGraphChart_halfDisk_outerFlux_bound
    (a₀ a₁ a₂ R α β τ Cρ CW CH CV CG F : ℝ)
    (f : ArticleSphereGraphDomain → ℝ)
    (hR : 0 ≤ R) (hRlt : R < 1) (hαβ : α ≤ β)
    (hαcos : Real.cos α = 0) (hβcos : Real.cos β = 0)
    (hCρlarge : (1 - R)⁻¹ ^ 2 ≤ Cρ)
    (hCG : 0 ≤ CG) (hCWlarge : Real.sqrt (1 + CG ^ 2) ≤ CW)
    (hCH : 0 ≤ CH) (hCV : 0 ≤ CV)
    (hGraph : ∀ r θ, 0 ≤ r → r ≤ R → θ ∈ Set.Icc α β →
      ContDiffAt ℝ 2 f (realPolarPoint r θ))
    (hGradient : ∀ r θ, 0 ≤ r → r ≤ R → θ ∈ Set.Icc α β →
      ‖flatGraphPlaneLift
        (articleSphereGraphChartSlopeX f (realPolarPoint r θ),
          articleSphereGraphChartSlopeY f (realPolarPoint r θ))‖ ≤ CG)
    (hH : ∀ r θ, 0 ≤ r → r ≤ R → θ ∈ Set.Icc α β →
      |articleSphereGraphChartConformalMeanCurvatureFactor f
        (realPolarPoint r θ).1 (realPolarPoint r θ).2| ≤ CH * τ ^ 2)
    (hHeight : ∀ r θ, 0 ≤ r → r ≤ R → θ ∈ Set.Icc α β →
      |f (realPolarPoint r θ)| ≤ F)
    (hCVlarge :
      |a₁| * R * F / 2 + |a₂| * R ^ 2 / 2 +
        (|a₂| * (1 + (2 * R ^ 2 + F ^ 2) / 4) +
          |a₀| * F + |a₁| * R * F / 2) +
        (|a₀| * R + |a₁| * (1 + (2 * R ^ 2 + F ^ 2) / 4) +
          |a₂| * R * F / 2) ≤ CV)
    (hNeumann : ∀ y, flatGraphHeightPx f (0, y) = 0) :
    |R * (∫ θ in α..β,
      articleSphereGraphChartPolarRadialCurrent a₀ a₁ a₂ f R θ)| ≤
      Cρ * CW * CH * CV * τ ^ 2 * R ^ 2 * (β - α) := by
  have hVcomponents : ∀ r θ, 0 ≤ r → r ≤ R → θ ∈ Set.Icc α β →
      |(articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
          (realPolarPoint r θ)).1| +
        |(articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
          (realPolarPoint r θ)).2.1| +
        |(articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
          (realPolarPoint r θ)).2.2| ≤ CV := by
    intro r θ hr0 hrR hθ
    exact (articleSphereGraphChartAxisRotation_componentSum_le_on_polar_halfDisk
      a₀ a₁ a₂ R F r θ f hr0 hrR (hHeight r θ hr0 hrR hθ)).trans hCVlarge
  let Fr : ℝ → ℝ → ℝ := articleSphereGraphChartPolarRadialCurrent a₀ a₁ a₂ f
  let Fθ : ℝ → ℝ → ℝ := articleSphereGraphChartPolarAngularCurrent' a₀ a₁ a₂ f
  let Ar : ℝ → ℝ → ℝ :=
    articleSphereGraphChartPolarRadialWeightedDerivative a₀ a₁ a₂ f
  let Aθ : ℝ → ℝ → ℝ := articleSphereGraphChartPolarAngularDerivative a₀ a₁ a₂ f
  let GAr : ℝ × ℝ → ℝ := fun p =>
    p.1 * articleSphereGraphChartPolarRadialCurrent a₀ a₁ a₂ f p.1 p.2
  let GAθ : ℝ × ℝ → ℝ := fun p =>
    articleSphereGraphChartPolarAngularCurrent' a₀ a₁ a₂ f p.1 p.2
  have hGAr : ∀ p, p ∈ Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β →
      ContDiffAt ℝ 1 GAr p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    dsimp [GAr]
    exact articleSphereGraphChartPolarRadialWeightedField_contDiffAt
      a₀ a₁ a₂ f r θ (hGraph r θ hr.1 hr.2 hθ)
      (articleSphereGraphChartDenominator_ne_zero_on_polar_halfDisk
        f R r θ hRlt hr.1 hr.2)
  have hGAθ : ∀ p, p ∈ Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β →
      ContDiffAt ℝ 1 GAθ p := by
    rintro ⟨r, θ⟩ ⟨hr, hθ⟩
    dsimp [GAθ]
    exact articleSphereGraphChartPolarAngularField_contDiffAt
      a₀ a₁ a₂ f r θ (hGraph r θ hr.1 hr.2 hθ)
      (articleSphereGraphChartDenominator_ne_zero_on_polar_halfDisk
        f R r θ hRlt hr.1 hr.2)
  have hCρ : 0 ≤ Cρ := le_trans (by positivity) hCρlarge
  have hCW : 0 ≤ CW := le_trans (Real.sqrt_nonneg _) hCWlarge
  have hArCont : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2)
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β) := by
    simpa [Ar, articleSphereGraphChartPolarRadialWeightedDerivative, GAr] using
      (continuousOn_firstPartial_of_contDiffAt hGAr)
  have hAθCont : ContinuousOn (fun p : ℝ × ℝ => Aθ p.1 p.2)
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β) := by
    simpa [Aθ, articleSphereGraphChartPolarAngularDerivative, GAθ] using
      (continuousOn_secondPartial_of_contDiffAt hGAθ)
  have hArOuter : IntervalIntegrable
      (fun θ => ∫ r in (0 : ℝ)..R, Ar r θ) volume α β :=
    intervalIntegrable_outer_of_continuousOn_rect hR hαβ Ar hArCont
  have hAθOuter : IntervalIntegrable
      (fun θ => ∫ r in (0 : ℝ)..R, Aθ r θ) volume α β :=
    intervalIntegrable_outer_of_continuousOn_rect hR hαβ Aθ hAθCont
  have hArDeriv : ∀ r θ, r ∈ Set.Icc (0 : ℝ) R → θ ∈ Set.Icc α β →
      HasDerivAt (fun s : ℝ => s * Fr s θ) (Ar r θ) r := by
    intro r θ hr hθ
    have hf := hGraph r θ hr.1 hr.2 hθ
    have hD := articleSphereGraphChartDenominator_ne_zero_on_polar_halfDisk
      f R r θ hRlt hr.1 hr.2
    have hpolar := articleSphereGraphChartPolarRadialCurrent_differentiableAt
      a₀ a₁ a₂ f r θ hf hD
    have hmul : DifferentiableAt ℝ (fun s : ℝ => s * Fr s θ) r := by
      fun_prop
    simpa [Fr, Ar, articleSphereGraphChartPolarRadialWeightedDerivative] using
      hmul.hasDerivAt
  have hAθDeriv : ∀ r θ, r ∈ Set.Icc (0 : ℝ) R → θ ∈ Set.Icc α β →
      HasDerivAt (fun φ : ℝ => Fθ r φ) (Aθ r θ) θ := by
    intro r θ hr hθ
    have hf := hGraph r θ hr.1 hr.2 hθ
    have hD := articleSphereGraphChartDenominator_ne_zero_on_polar_halfDisk
      f R r θ hRlt hr.1 hr.2
    have hpolar := articleSphereGraphChartPolarAngularCurrent_differentiableAt
      a₀ a₁ a₂ f r θ hf hD
    have hangular : DifferentiableAt ℝ (fun φ : ℝ => Fθ r φ) θ := by
      simpa [Fθ] using hpolar
    change HasDerivAt (fun φ : ℝ => Fθ r φ)
      (deriv (fun φ : ℝ => Fθ r φ) θ) θ
    exact hangular.hasDerivAt
  have hArEq : ∀ r θ,
      deriv (fun s : ℝ => s * Fr s θ) r = Ar r θ := by
    intro r θ
    rfl
  have hAθEq : ∀ r θ,
      deriv (fun φ : ℝ => Fθ r φ) θ = Aθ r θ := by
    intro r θ
    rfl
  have hsource : ∀ r θ, 0 ≤ r → r ≤ R → θ ∈ Set.Icc α β →
      |Ar r θ + Aθ r θ| ≤ Cρ * CW * CH * CV * τ ^ 2 * r := by
    intro r θ hr0 hrR hθ
    have hf := hGraph r θ hr0 hrR hθ
    have hD := articleSphereGraphChartDenominator_ne_zero_on_polar_halfDisk
      f R r θ hRlt hr0 hrR
    have hpolar := articleSphereGraphChartPolarCurrent_weightedDivergence_eq_source
      a₀ a₁ a₂ f r θ hf hD
    have hρBound := articleSphereGraphChartDensity_bounds_on_polar_halfDisk
      f R r θ hRlt hr0 hrR
    have hρ : 0 ≤ articleSphereGraphChartDensity f (realPolarPoint r θ) ∧
        articleSphereGraphChartDensity f (realPolarPoint r θ) ≤ Cρ :=
      ⟨hρBound.1, hρBound.2.trans hCρlarge⟩
    have hW := articleSphereGraphChartAreaWeight_bounds_of_gradient_norm
      f (realPolarPoint r θ) CG CW hCG hCWlarge
      (hGradient r θ hr0 hrR hθ)
    have hWpos : 0 < articleSphereGraphChartAreaWeight f (realPolarPoint r θ) := by
      exact flatGraphW_pos
        (articleSphereGraphChartSlopeX f (realPolarPoint r θ),
          articleSphereGraphChartSlopeY f (realPolarPoint r θ))
    have hWsq : (articleSphereGraphChartAreaWeight f (realPolarPoint r θ)) ^ 2 =
        1 + (articleSphereGraphChartSlopeX f (realPolarPoint r θ)) ^ 2 +
          (articleSphereGraphChartSlopeY f (realPolarPoint r θ)) ^ 2 := by
      simpa [articleSphereGraphChartAreaWeight, flatGraphKillingHeightW,
        articleSphereGraphChartSlopeX, articleSphereGraphChartSlopeY] using
        flatGraphW_sq
          (articleSphereGraphChartSlopeX f (realPolarPoint r θ),
            articleSphereGraphChartSlopeY f (realPolarPoint r θ))
    have hNunit := flatGraphUnitNormalWithWeight_unit
      (articleSphereGraphChartSlopeX f (realPolarPoint r θ))
      (articleSphereGraphChartSlopeY f (realPolarPoint r θ))
      (articleSphereGraphChartAreaWeight f (realPolarPoint r θ)) hWsq hWpos
    have hVN : |dot3 (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
        (realPolarPoint r θ))
        (flatGraphUnitNormalWithWeight
          (articleSphereGraphChartSlopeX f (realPolarPoint r θ))
          (articleSphereGraphChartSlopeY f (realPolarPoint r θ))
          (articleSphereGraphChartAreaWeight f (realPolarPoint r θ)))| ≤ CV :=
      (articleSphereDot3_abs_le_sum_abs_of_unit _ _ hNunit).trans
        (hVcomponents r θ hr0 hrR hθ)
    have hcartSource := articleSphereGraphChartCurrent_divergence_eq_source_of_c2
      a₀ a₁ a₂ f (realPolarPoint r θ).1 (realPolarPoint r θ).2 hf hD
    have hcartBound := articleSphereGraphChartCurrent_divergence_abs_le_of_factor_bounds
      a₀ a₁ a₂ τ Cρ CW CH CV f
      (realPolarPoint r θ).1 (realPolarPoint r θ).2 hf hD
      hCρ hCW hCH hρ hW
      (hH r θ hr0 hrR hθ) hVN
    let cartDiv :=
      deriv (fun t => (articleSphereConformalGraphCurrent
        (articleSphereGraphChartDensity f)
        (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
        (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
        (articleSphereGraphChartAreaWeight f) (t, (realPolarPoint r θ).2)).1)
        (realPolarPoint r θ).1 +
      deriv (fun t => (articleSphereConformalGraphCurrent
        (articleSphereGraphChartDensity f)
        (articleSphereGraphChartSlopeX f) (articleSphereGraphChartSlopeY f)
        (articleSphereGraphChartAxisRotationX a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationY a₀ a₁ a₂ f)
        (articleSphereGraphChartAxisRotationZ a₀ a₁ a₂ f)
        (articleSphereGraphChartAreaWeight f) ((realPolarPoint r θ).1, t)).2)
        (realPolarPoint r θ).2
    have hcartIdentity :
        cartDiv = articleSphereGraphChartDensity f (realPolarPoint r θ) *
          articleSphereGraphChartAreaWeight f (realPolarPoint r θ) *
            articleSphereGraphChartConformalMeanCurvatureFactor f
              (realPolarPoint r θ).1 (realPolarPoint r θ).2 *
          dot3 (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
            (realPolarPoint r θ))
            (flatGraphUnitNormalWithWeight
              (articleSphereGraphChartSlopeX f (realPolarPoint r θ))
              (articleSphereGraphChartSlopeY f (realPolarPoint r θ))
              (articleSphereGraphChartAreaWeight f (realPolarPoint r θ))) := by
      simpa [cartDiv, articleSphereGraphChartConformalMeanCurvatureFactor,
        articleSphereGraphChartSlopeX, articleSphereGraphChartSlopeY] using
        hcartSource
    have hpolarCart : Ar r θ + Aθ r θ = r * cartDiv := by
      calc
        _ = deriv (fun s => s * Fr s θ) r + deriv (fun φ => Fθ r φ) θ := rfl
        _ = r * (articleSphereGraphChartDensity f (realPolarPoint r θ) *
              articleSphereGraphChartAreaWeight f (realPolarPoint r θ) *
                articleSphereGraphChartConformalMeanCurvatureFactor f
                  (realPolarPoint r θ).1 (realPolarPoint r θ).2 *
              dot3 (articleSphereGraphChartAxisRotation a₀ a₁ a₂ f
                (realPolarPoint r θ))
                (flatGraphUnitNormalWithWeight
                  (articleSphereGraphChartSlopeX f (realPolarPoint r θ))
                  (articleSphereGraphChartSlopeY f (realPolarPoint r θ))
                  (articleSphereGraphChartAreaWeight f (realPolarPoint r θ)))) := by
          simpa [Fr, Fθ, Ar, Aθ,
            articleSphereGraphChartPolarRadialWeightedDerivative,
            articleSphereGraphChartPolarAngularDerivative] using hpolar
        _ = r * cartDiv := congrArg (fun q : ℝ => r * q) hcartIdentity.symm
    calc
      |Ar r θ + Aθ r θ| = r * |cartDiv| := by
        rw [hpolarCart, abs_mul, abs_of_nonneg hr0]
      _ ≤ r * (Cρ * CW * CH * CV * τ ^ 2) :=
        mul_le_mul_of_nonneg_left hcartBound hr0
      _ = Cρ * CW * CH * CV * τ ^ 2 * r := by ring
  have hedge : ∀ r, r ∈ Set.Icc (0 : ℝ) R → Fθ r β = Fθ r α := by
    intro r _
    change articleSphereGraphChartPolarAngularCurrent a₀ a₁ a₂ f r β =
      articleSphereGraphChartPolarAngularCurrent a₀ a₁ a₂ f r α
    rw [articleSphereGraphChartPolarAngularCurrent_eq_zero_of_neumann_edge
          a₀ a₁ a₂ f r β hβcos hNeumann,
        articleSphereGraphChartPolarAngularCurrent_eq_zero_of_neumann_edge
          a₀ a₁ a₂ f r α hαcos hNeumann]
  have hArCont' : ContinuousOn (fun p : ℝ × ℝ => Ar p.1 p.2)
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β) := by
    simpa [Ar] using hArCont
  have hAθCont' : ContinuousOn (fun p : ℝ × ℝ => Aθ p.1 p.2)
      (Set.Icc (0 : ℝ) R ×ˢ Set.Icc α β) := by
    simpa [Aθ] using hAθCont
  have hArOuter' : IntervalIntegrable
      (fun θ => ∫ r in (0 : ℝ)..R, Ar r θ) volume α β := by
    simpa [Ar] using hArOuter
  have hAθOuter' : IntervalIntegrable
      (fun θ => ∫ r in (0 : ℝ)..R, Aθ r θ) volume α β := by
    simpa [Aθ] using hAθOuter
  exact halfDiskOuterFlux_abs_le_of_weightedDivergence hR hαβ
    (mul_nonneg (mul_nonneg (mul_nonneg hCρ hCW) hCH) hCV)
    Fr Fθ Ar Aθ hArCont' hAθCont' hArDeriv hAθDeriv hArEq hAθEq
    hArOuter' hAθOuter' hsource hedge


end Steklov.Realization.Analytic



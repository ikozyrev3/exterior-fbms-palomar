module

public import SteklovLean.Realization.Finite.AnnulusCylinder
public import SteklovLean.Realization.Finite.AnnulusNormalCurvature

@[expose] public section

/-! The actual end part of the annular normal tube used in the proof of
`prop:initialerror` (source lines 1359--1364). The circle coordinate is the
article's quotient circle, and the tube radius is measured by the actual
horizontal radial displacement. -/

noncomputable section
open Set
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
open MazetMendesParametrization (Ambient)

/-- The horizontal radius of the article's normal tube over the catenoidal
annulus. -/
def articleEndNormalTubeRadius (c : ℝ)
    (q : HalfCylinder (Real.artanh c)) (v : ℝ) : ℝ :=
  annulusRadius c (q.1 : ℝ) - v / Real.cosh (q.1 : ℝ)

/-- The normal field from `AnnulusNormalCurvature`, descended to the actual
quotient-circle annulus by its unit-circle coordinates. -/
def articleAnnulusCylinderNormal (c : ℝ)
    (q : HalfCylinder (Real.artanh c)) : Ambient :=
  WithLp.toLp 2 ![
    -(Real.cosh (q.1 : ℝ))⁻¹ *
      (((AddCircle.homeomorphCircle' q.2 : Circle) : ℂ).re),
    -(Real.cosh (q.1 : ℝ))⁻¹ *
      (((AddCircle.homeomorphCircle' q.2 : Circle) : ℂ).im),
    Real.tanh (q.1 : ℝ)]

/-- The literal normal-tube map on the actual annulus half-cylinder. Its
coordinates are the article formula
`((λ-v sech(t)) e_r(θ), h(t)+v tanh(t))`, with the angular variable retained
in `AddCircle (2π)`. -/
def articleEndNormalTubeMap (c : ℝ)
    (q : HalfCylinder (Real.artanh c)) (v : ℝ) : Ambient :=
  WithLp.toLp 2 ![
    articleEndNormalTubeRadius c q v *
      (((AddCircle.homeomorphCircle' q.2 : Circle) : ℂ).re),
    articleEndNormalTubeRadius c q v *
      (((AddCircle.homeomorphCircle' q.2 : Circle) : ℂ).im),
    annulusHeight c (q.1 : ℝ) + v * Real.tanh (q.1 : ℝ)]

/-- On every real-angle lift, the quotient-circle normal is exactly the
already established normal field of the article annulus. -/
theorem articleAnnulusCylinderNormal_coe
    {c : ℝ} (t : Set.Ici (Real.artanh c)) (θ : ℝ) :
    articleAnnulusCylinderNormal c (t, (θ : AddCircle (2 * Real.pi))) =
      annulusNormal (t : ℝ) θ := by
  unfold articleAnnulusCylinderNormal annulusNormal
  rw [AddCircle.homeomorphCircle'_apply_mk]
  simp [Circle.coe_exp, Complex.exp_mul_I, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]

/-- The descended normal is genuinely unit at every point of the actual
quotient-circle annulus. -/
theorem articleAnnulusCylinderNormal_unit
    (c : ℝ) (q : HalfCylinder (Real.artanh c)) :
    inner ℝ (articleAnnulusCylinderNormal c q)
      (articleAnnulusCylinderNormal c q) = 1 := by
  obtain ⟨θ, hθ⟩ := Quotient.exists_rep q.2
  have hq : (q.1, (θ : AddCircle (2 * Real.pi))) = q := by
    apply Prod.ext
    · rfl
    · exact hθ
  rw [← hq, articleAnnulusCylinderNormal_coe]
  exact annulusNormal_unit (q.1 : ℝ) θ


/-- The tube formula is the actual annulus position plus its descended
unit-normal displacement. -/
theorem articleEndNormalTubeMap_eq_position_add_normal
    (c : ℝ) (q : HalfCylinder (Real.artanh c)) (v : ℝ) :
    articleEndNormalTubeMap c q v =
      annulusCylinderPosition c q + v • articleAnnulusCylinderNormal c q := by
  ext i
  fin_cases i <;>
    simp [articleEndNormalTubeMap, articleEndNormalTubeRadius,
      articleAnnulusCylinderNormal, annulusCylinderPosition] <;> ring

/-- The fixed-horizontal-radius height in the end tube, after solving the
horizontal equation for the normal coordinate. -/
def articleEndTubeHeightAtRadius (c r t : ℝ) : ℝ :=
  annulusHeight c t + (annulusRadius c t - r) * Real.sinh t

theorem articleEndTubeHeightAtRadius_hasDerivAt (c r t : ℝ) :
    HasDerivAt (articleEndTubeHeightAtRadius c r)
      (Real.cosh t * (2 * annulusRadius c t - r)) t := by
  have hprod := ((annulusRadius_derivative c t).sub_const r).mul
    (Real.hasDerivAt_sinh t)
  have hsum := (annulusHeight_derivative c t).add hprod
  have hderiv : neckScale c +
      neckScale c * Real.sinh t * Real.sinh t +
        (annulusRadius c t - r) * Real.cosh t =
      Real.cosh t * (2 * annulusRadius c t - r) := by
    have hhyper : 1 + Real.sinh t ^ 2 = Real.cosh t ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq t]
    rw [annulusRadius]
    calc
      _ = neckScale c * (1 + Real.sinh t ^ 2 + Real.cosh t ^ 2) -
          r * Real.cosh t := by ring
      _ = neckScale c * (2 * Real.cosh t ^ 2) - r * Real.cosh t := by
        rw [← hhyper]
        ring
      _ = Real.cosh t * (2 * (neckScale c * Real.cosh t) - r) := by ring
  have hsum' : HasDerivAt
      (fun x => annulusHeight c x + (annulusRadius c x - r) * Real.sinh x)
      (neckScale c +
        (neckScale c * Real.sinh t * Real.sinh t +
          (annulusRadius c t - r) * Real.cosh t)) t := by
    convert hsum using 1 <;> rfl
  change HasDerivAt
    (fun x => annulusHeight c x + (annulusRadius c x - r) * Real.sinh x)
    _ t
  rw [← hderiv]
  simpa [add_assoc] using hsum'

theorem annulusRadius_strictMonoOn_physicalIcc
    {c a b : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (ha : Real.artanh c ≤ a) :
    StrictMonoOn (annulusRadius c) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    (show ContinuousOn (annulusRadius c) (Icc a b) by
      change ContinuousOn (fun t => neckScale c * Real.cosh t) (Icc a b)
      exact (show Continuous (fun t => neckScale c * Real.cosh t) by fun_prop).continuousOn)
  intro t ht
  have ht' : a < t ∧ t < b := by
    simpa only [interior_Icc, mem_Ioo] using ht
  have htpos : 0 < t := lt_of_lt_of_le
    (Real.artanh_pos ⟨hc, hc1⟩) (le_trans ha ht'.1.le)
  rw [(annulusRadius_derivative c t).deriv]
  exact mul_pos (neckScale_pos hc hc1) (Real.sinh_pos_iff.mpr htpos)

/-- On any physical end interval, the height at a fixed horizontal radius is
strictly increasing whenever that radius is within a relative `ε` of the
annulus radius at the interval's initial point. -/
theorem articleEndTubeHeightAtRadius_strictMonoOn
    {c ε r a b : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hε : 0 < ε) (hε1 : ε < 1)
    (ha : Real.artanh c ≤ a) (hab : a ≤ b)
    (hr : r < (1 + ε) * annulusRadius c a) :
    StrictMonoOn (articleEndTubeHeightAtRadius c r) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b)
    (show ContinuousOn (articleEndTubeHeightAtRadius c r) (Icc a b) by
      change ContinuousOn (fun t => annulusHeight c t +
        (annulusRadius c t - r) * Real.sinh t) (Icc a b)
      exact (show Continuous (fun t => annulusHeight c t +
        (annulusRadius c t - r) * Real.sinh t) by
          unfold annulusHeight annulusRadius neckScale
          fun_prop).continuousOn)
  intro t ht
  have ht' : a < t ∧ t < b := by
    simpa only [interior_Icc, mem_Ioo] using ht
  have hradiusMono := annulusRadius_strictMonoOn_physicalIcc
    (c := c) (a := a) (b := b) hc hc1 ha
  have hRadiusALt : annulusRadius c a < annulusRadius c t :=
    hradiusMono ⟨le_rfl, hab⟩
      ⟨le_of_lt ht'.1, le_of_lt ht'.2⟩ ht'.1
  have hRadiusALe : annulusRadius c a ≤ annulusRadius c t := le_of_lt hRadiusALt
  have hRadiusTPos := annulusRadius_pos hc hc1 t
  have hr2 : r < 2 * annulusRadius c t := by
    calc
      r < (1 + ε) * annulusRadius c a := hr
      _ ≤ (1 + ε) * annulusRadius c t :=
        mul_le_mul_of_nonneg_left hRadiusALe (by linarith)
      _ < 2 * annulusRadius c t := by nlinarith [hε1, hRadiusTPos]
  rw [(articleEndTubeHeightAtRadius_hasDerivAt c r t).deriv]
  exact mul_pos (Real.cosh_pos t) (by linarith)

theorem articleEndNormalTubeRadius_bounds
    {c ε : ℝ} (hc : 0 < c) (hc1 : c < 1) (hε1 : ε < 1)
    (q : HalfCylinder (Real.artanh c)) (v : ℝ)
    (hv : |v / Real.cosh (q.1 : ℝ)| < ε * annulusRadius c (q.1 : ℝ)) :
    0 < articleEndNormalTubeRadius c q v ∧
      articleEndNormalTubeRadius c q v <
        (1 + ε) * annulusRadius c (q.1 : ℝ) := by
  have hRadPos := annulusRadius_pos hc hc1 (q.1 : ℝ)
  have hsmall := abs_lt.mp hv
  constructor
  · dsimp [articleEndNormalTubeRadius]
    nlinarith [hRadPos, hε1]
  · dsimp [articleEndNormalTubeRadius]
    nlinarith [hRadPos]

/-- The article's annular normal tube is injective on the physical end where
the horizontal displacement is smaller than a fixed fraction of the radius.
This is the end-injectivity step in the proof of `prop:initialerror`. -/
theorem articleEndNormalTubeMap_injective
    {c ε : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hε : 0 < ε) (hε1 : ε < 1)
    {q₁ q₂ : HalfCylinder (Real.artanh c)} {v₁ v₂ : ℝ}
    (hv₁ : |v₁ / Real.cosh (q₁.1 : ℝ)| <
      ε * annulusRadius c (q₁.1 : ℝ))
    (hv₂ : |v₂ / Real.cosh (q₂.1 : ℝ)| <
      ε * annulusRadius c (q₂.1 : ℝ))
    (heq : articleEndNormalTubeMap c q₁ v₁ =
      articleEndNormalTubeMap c q₂ v₂) :
    (q₁, v₁) = (q₂, v₂) := by
  let r₁ := articleEndNormalTubeRadius c q₁ v₁
  let r₂ := articleEndNormalTubeRadius c q₂ v₂
  let z₁ : ℂ := (AddCircle.homeomorphCircle' q₁.2 : Circle)
  let z₂ : ℂ := (AddCircle.homeomorphCircle' q₂.2 : Circle)
  have hr₁ := articleEndNormalTubeRadius_bounds hc hc1 hε1 q₁ v₁ hv₁
  have hr₂ := articleEndNormalTubeRadius_bounds hc hc1 hε1 q₂ v₂ hv₂
  have hcoords := WithLp.toLp_injective 2 heq
  have hX : r₁ * z₁.re = r₂ * z₂.re := by
    have h := congrFun hcoords (0 : Fin 3)
    simpa [r₁, z₁, articleEndNormalTubeMap] using h
  have hY : r₁ * z₁.im = r₂ * z₂.im := by
    have h := congrFun hcoords (1 : Fin 3)
    simpa [r₁, z₁, articleEndNormalTubeMap] using h
  have hZ : annulusHeight c (q₁.1 : ℝ) + v₁ * Real.tanh (q₁.1 : ℝ) =
      annulusHeight c (q₂.1 : ℝ) + v₂ * Real.tanh (q₂.1 : ℝ) := by
    have h := congrFun hcoords (2 : Fin 3)
    simpa [articleEndNormalTubeMap] using h
  have hz₁ : z₁.re ^ 2 + z₁.im ^ 2 = 1 := by
    have hnorm := Circle.norm_coe (AddCircle.homeomorphCircle' q₁.2)
    have hnormsq : ‖z₁‖ ^ 2 = 1 := by dsimp [z₁]; nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at hnormsq
    nlinarith [hnormsq]
  have hz₂ : z₂.re ^ 2 + z₂.im ^ 2 = 1 := by
    have hnorm := Circle.norm_coe (AddCircle.homeomorphCircle' q₂.2)
    have hnormsq : ‖z₂‖ ^ 2 = 1 := by dsimp [z₂]; nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at hnormsq
    nlinarith [hnormsq]
  have hradiusSq : r₁ ^ 2 = r₂ ^ 2 := by
    calc
      r₁ ^ 2 = (r₁ * z₁.re) ^ 2 + (r₁ * z₁.im) ^ 2 := by
        rw [mul_pow, mul_pow]
        nlinarith [hz₁]
      _ = (r₂ * z₂.re) ^ 2 + (r₂ * z₂.im) ^ 2 := by rw [hX, hY]
      _ = r₂ ^ 2 := by
        rw [mul_pow, mul_pow]
        nlinarith [hz₂]
  have hradius : r₁ = r₂ := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hradiusSq) with h | h
    · exact h
    · have hneg : r₁ < 0 := by rw [h]; linarith [hr₂.1]
      exact False.elim ((not_lt_of_ge hr₁.1.le) hneg)
  have hX' : r₁ * z₁.re = r₁ * z₂.re := by simpa [hradius] using hX
  have hY' : r₁ * z₁.im = r₁ * z₂.im := by simpa [hradius] using hY
  have hzre : z₁.re = z₂.re := mul_left_cancel₀ (ne_of_gt hr₁.1) hX'
  have hzim : z₁.im = z₂.im := mul_left_cancel₀ (ne_of_gt hr₁.1) hY'
  have hcomplex : z₁ = z₂ := by
    apply Complex.ext <;> assumption
  have hangle : q₁.2 = q₂.2 := by
    apply (AddCircle.homeomorphCircle').injective
    exact Subtype.ext hcomplex
  have htubeHeight :
      articleEndTubeHeightAtRadius c r₁ (q₁.1 : ℝ) =
        articleEndTubeHeightAtRadius c r₁ (q₂.1 : ℝ) := by
    have hnormal₁ : v₁ * Real.tanh (q₁.1 : ℝ) =
        (annulusRadius c (q₁.1 : ℝ) - r₁) * Real.sinh (q₁.1 : ℝ) := by
      have hrad : annulusRadius c (q₁.1 : ℝ) - r₁ =
          v₁ / Real.cosh (q₁.1 : ℝ) := by
        dsimp [r₁, articleEndNormalTubeRadius]
        ring
      rw [hrad, Real.tanh_eq_sinh_div_cosh]
      field_simp [ne_of_gt (Real.cosh_pos (q₁.1 : ℝ))]
    have hnormal₂ : v₂ * Real.tanh (q₂.1 : ℝ) =
        (annulusRadius c (q₂.1 : ℝ) - r₁) * Real.sinh (q₂.1 : ℝ) := by
      have hrad : annulusRadius c (q₂.1 : ℝ) - r₁ =
          v₂ / Real.cosh (q₂.1 : ℝ) := by
        dsimp [r₁, r₂, articleEndNormalTubeRadius] at hradius ⊢
        rw [hradius]
        ring
      rw [hrad, Real.tanh_eq_sinh_div_cosh]
      field_simp [ne_of_gt (Real.cosh_pos (q₂.1 : ℝ))]
    dsimp [articleEndTubeHeightAtRadius]
    rw [← hnormal₁, ← hnormal₂, hZ]
  have hrad₁ := articleEndNormalTubeRadius_bounds hc hc1 hε1 q₁ v₁ hv₁
  have hrad₂ := articleEndNormalTubeRadius_bounds hc hc1 hε1 q₂ v₂ hv₂
  have ht : (q₁.1 : ℝ) = (q₂.1 : ℝ) := by
    rcases lt_trichotomy (q₁.1 : ℝ) (q₂.1 : ℝ) with hlt | heqT | hgt
    · have hnear : r₁ < (1 + ε) * annulusRadius c (q₁.1 : ℝ) := by
        dsimp [r₁, articleEndNormalTubeRadius]
        have hsmall := abs_lt.mp hv₁
        calc
          annulusRadius c (q₁.1 : ℝ) - v₁ / Real.cosh (q₁.1 : ℝ) <
              annulusRadius c (q₁.1 : ℝ) + ε * annulusRadius c (q₁.1 : ℝ) := by
            linarith [hsmall.1]
          _ = (1 + ε) * annulusRadius c (q₁.1 : ℝ) := by ring
      have hstrict := articleEndTubeHeightAtRadius_strictMonoOn
        (c := c) (ε := ε) (r := r₁) (a := (q₁.1 : ℝ))
        (b := (q₂.1 : ℝ)) hc hc1 hε hε1 q₁.1.2
        (le_of_lt hlt) hnear
      have hltHeight := hstrict ⟨le_rfl, le_of_lt hlt⟩
        ⟨le_of_lt hlt, le_rfl⟩ hlt
      rw [htubeHeight] at hltHeight
      exact (lt_irrefl _ hltHeight).elim
    · exact heqT
    · have hnear : r₂ < (1 + ε) * annulusRadius c (q₂.1 : ℝ) := by
        dsimp [r₂, articleEndNormalTubeRadius]
        have hsmall := abs_lt.mp hv₂
        calc
          annulusRadius c (q₂.1 : ℝ) - v₂ / Real.cosh (q₂.1 : ℝ) <
              annulusRadius c (q₂.1 : ℝ) + ε * annulusRadius c (q₂.1 : ℝ) := by
            linarith [hsmall.1]
          _ = (1 + ε) * annulusRadius c (q₂.1 : ℝ) := by ring
      have hstrict := articleEndTubeHeightAtRadius_strictMonoOn
        (c := c) (ε := ε) (r := r₂) (a := (q₂.1 : ℝ))
        (b := (q₁.1 : ℝ)) hc hc1 hε hε1 q₂.1.2
        (le_of_lt hgt) hnear
      have hltHeight := hstrict ⟨le_rfl, le_of_lt hgt⟩
        ⟨le_of_lt hgt, le_rfl⟩ hgt
      have hrev :
          articleEndTubeHeightAtRadius c r₁ (q₂.1 : ℝ) =
            articleEndTubeHeightAtRadius c r₁ (q₁.1 : ℝ) := htubeHeight.symm
      have hltHeight' :
          articleEndTubeHeightAtRadius c r₁ (q₂.1 : ℝ) <
            articleEndTubeHeightAtRadius c r₁ (q₁.1 : ℝ) := by
        simpa [hradius] using hltHeight
      rw [hrev] at hltHeight'
      exact (lt_irrefl _ hltHeight').elim
  have hv : v₁ = v₂ := by
    have hratio₁ : v₁ / Real.cosh (q₁.1 : ℝ) =
        annulusRadius c (q₁.1 : ℝ) - r₁ := by
      dsimp [r₁, articleEndNormalTubeRadius]
      ring
    have hratio₂ : v₂ / Real.cosh (q₁.1 : ℝ) =
        annulusRadius c (q₁.1 : ℝ) - r₁ := by
      dsimp [r₁, r₂, articleEndNormalTubeRadius] at hradius ⊢
      rw [← ht] at hradius
      linarith
    have hratio := hratio₁.trans hratio₂.symm
    field_simp [ne_of_gt (Real.cosh_pos (q₁.1 : ℝ))] at hratio
    linarith
  apply Prod.ext
  · apply Prod.ext
    · exact Subtype.ext ht
    · exact hangle
  · exact hv

end SteklovLean.Realization.Finite



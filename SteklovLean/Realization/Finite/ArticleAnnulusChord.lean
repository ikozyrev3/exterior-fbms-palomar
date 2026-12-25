module

public import SteklovLean.Realization.Finite.HorizontalChartFactor
public import SteklovLean.Realization.Finite.SphereChartChord
public import SteklovLean.Realization.Finite.UniformLocalHorizontalProjection

@[expose] public section

noncomputable section
open scoped RealInnerProductSpace
open scoped Topology ContDiff
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace SteklovLean.Realization.Finite

/-- In the literal annulus chart, the exact spherical chord from the
marked boundary centre is the inverse-chart displacement multiplied by
the actual sphere-chart denominator. -/
theorem articleActualAnnulusChart_marked_chord_identity
    {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1) (p t φ : ℝ)
    (hnear : ‖(articleAnnulusHalfCenterFrame c θ p).symm
      (annulusPosition c t φ) - sphereChartXAxis‖ < 1/4) :
    sphereChartDenom (articleActualAnnulusChart c θ p t φ) *
      ‖annulusPosition c t φ -
        articleAnnulusBoundaryCenter c (θ : Real.Angle)‖ ^ 2 =
      ‖articleActualAnnulusChart c θ p t φ‖ ^ 2 := by
  let X := (articleAnnulusHalfCenterFrame c θ p).symm (annulusPosition c t φ)
  let Y := articleActualAnnulusChart c θ p t φ
  have hX : X + sphereChartXAxis ≠ 0 := sphereChart_nearXAxis_add_ne_zero X hnear
  have hXi : sphereChart Y = X := by
    change sphereChart (sphereChartInverse X) = X
    exact sphereChart_rightInverse X hX
  have hcenter :
      (articleAnnulusHalfCenterFrame c θ p).symm
        (articleAnnulusBoundaryCenter c (θ : Real.Angle)) = sphereChartXAxis := by
    apply (articleAnnulusHalfCenterFrame c θ p).injective
    rw [AffineIsometryEquiv.apply_symm_apply]
    exact (articleAnnulusHalfCenterFrame_maps_chart_axis hc hc1 θ p).symm
  have hdist :
      ‖sphereChart Y - sphereChart 0‖ =
        ‖annulusPosition c t φ -
          articleAnnulusBoundaryCenter c (θ : Real.Angle)‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, hXi, sphereChart_zero, ← hcenter]
    exact (articleAnnulusHalfCenterFrame c θ p).symm.dist_map
      (annulusPosition c t φ) (articleAnnulusBoundaryCenter c (θ : Real.Angle))
  have hY : ‖Y‖ < 1 := sphereChartInverse_nearXAxis_norm_lt_one X hnear
  have hD : sphereChartDenom Y ≠ 0 :=
    (ne_of_gt (sphereChartDenom_pos_of_norm_lt_one Y hY))
  have hbase := sphereChart_marked_chord_distance_sq Y hD
  rw [hdist] at hbase
  simpa [Y] using hbase


/-- At a point in the genuine inverse chart, the exact spherical chord
from the marked annulus centre splits into horizontal displacement and the
actual vertical height. -/
theorem articleHorizontalInverse_marked_chord_identity
    {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (w : ℝ × ℝ)
    (hproj : articleJointHorizontalProjection ((c,θ),g ((c,θ),w)) = w)
    (hnear : ‖(articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (g ((c,θ),w)).1 (g ((c,θ),w)).2) -
      sphereChartXAxis‖ < 1/4) :
    articleHorizontalChartFactor g ((c,θ),w) *
      ‖annulusPosition c (g ((c,θ),w)).1 (g ((c,θ),w)).2 -
        articleAnnulusBoundaryCenter c (θ : Real.Angle)‖ ^ 2 =
      w.1 ^ 2 + w.2 ^ 2 +
        (articleActualAnnulusChart c θ 0
          (g ((c,θ),w)).1 (g ((c,θ),w)).2).ofLp 2 ^ 2 := by
  let q := g ((c,θ),w)
  let Y := articleActualAnnulusChart c θ 0 q.1 q.2
  have hchord := articleActualAnnulusChart_marked_chord_identity
    hc hc1 0 q.1 q.2 (by simpa [q] using hnear)
  have hcoords : (Y.ofLp 0,Y.ofLp 1) = w := by
    simpa [articleJointHorizontalProjection, articleHorizontalProjection,
      articleAnnulusVerticalParam, articleAnnulusVerticalCoordinates, Y, q]
      using hproj
  have hcoords0 : Y.ofLp 0 = w.1 := by
    simpa using congrArg Prod.fst hcoords
  have hcoords1 : Y.ofLp 1 = w.2 := by
    simpa using congrArg Prod.snd hcoords
  have hfactor : articleHorizontalChartFactor g ((c,θ),w) =
      sphereChartDenom Y := by
    rfl
  rw [← hfactor, sphereChart_norm_sq_coords Y, hcoords0, hcoords1] at hchord
  simpa [q,Y] using hchord


/-- The exact marked chord identity becomes an exact logarithmic
decomposition into Euclidean horizontal radius, vertical height, and the
actual spherical conformal factor. -/
theorem articleHorizontalInverse_log_chord_decomposition
    {c θ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ) (w : ℝ × ℝ)
    (hw : w ≠ 0)
    (hproj : articleJointHorizontalProjection ((c,θ),g ((c,θ),w)) = w)
    (hnear : ‖(articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c (g ((c,θ),w)).1 (g ((c,θ),w)).2) -
      sphereChartXAxis‖ < 1/4) :
    Real.log ‖annulusPosition c (g ((c,θ),w)).1 (g ((c,θ),w)).2 -
      articleAnnulusBoundaryCenter c (θ : Real.Angle)‖ =
    Real.log (Real.sqrt (w.1^2+w.2^2)) +
      (1/2 : ℝ) * Real.log (1 +
        ((articleActualAnnulusChart c θ 0
          (g ((c,θ),w)).1 (g ((c,θ),w)).2).ofLp 2 /
          Real.sqrt (w.1^2+w.2^2))^2) -
      (1/2 : ℝ) * Real.log (articleHorizontalChartFactor g ((c,θ),w)) := by
  let q := g ((c,θ),w)
  let Y := articleActualAnnulusChart c θ 0 q.1 q.2
  let ρ := Real.sqrt (w.1^2+w.2^2)
  let H := Y.ofLp 2
  let K := articleHorizontalChartFactor g ((c,θ),w)
  let R := ‖annulusPosition c q.1 q.2 -
    articleAnnulusBoundaryCenter c (θ : Real.Angle)‖
  have hsum : 0 < w.1^2+w.2^2 := by
    rcases w with ⟨x,y⟩
    have hx : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      push_neg at h
      apply hw
      ext <;> simp [h.1,h.2]
    rcases hx with hx|hy
    · positivity
    · positivity
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact Real.sqrt_pos.2 hsum
  have hρsq : ρ^2 = w.1^2+w.2^2 := by
    dsimp [ρ]
    exact Real.sq_sqrt hsum.le
  have hfactor : K = sphereChartDenom Y := by rfl
  have hXnear : ‖(articleAnnulusHalfCenterFrame c θ 0).symm
      (annulusPosition c q.1 q.2) - sphereChartXAxis‖ < 1/4 := by
    simpa [q] using hnear
  have hYnorm : ‖Y‖ < 1 :=
    sphereChartInverse_nearXAxis_norm_lt_one
      ((articleAnnulusHalfCenterFrame c θ 0).symm
        (annulusPosition c q.1 q.2)) hXnear
  have hKpos : 0 < K := by
    rw [hfactor]
    exact sphereChartDenom_pos_of_norm_lt_one Y hYnorm
  have hchord := articleHorizontalInverse_marked_chord_identity
    hc hc1 g w hproj hnear
  have hchord' : K * R^2 = ρ^2+H^2 := by
    simpa [q,Y,K,R,H,ρ,hρsq] using hchord
  have hBpos : 0 < 1+(H/ρ)^2 := by positivity
  have hB : ρ^2+H^2 = ρ^2*(1+(H/ρ)^2) := by
    field_simp [hρ.ne']
  have hR2 : R^2 = (ρ^2+H^2)/K := by
    calc
      R^2 = (K*R^2)/K := by field_simp [hKpos.ne']
      _ = _ := by rw [hchord']
  have hRpos : 0 < R := by
    have hpos := div_pos (by positivity : 0 < ρ^2+H^2) hKpos
    rw [← hR2] at hpos
    have hRn : 0 ≤ R := norm_nonneg _
    nlinarith
  have hlog := congrArg Real.log hchord'
  rw [hB, Real.log_mul hKpos.ne' (pow_ne_zero 2 hRpos.ne'),
    Real.log_pow, Real.log_mul (pow_ne_zero 2 hρ.ne') hBpos.ne',
    Real.log_pow] at hlog
  have hfinal : Real.log R =
      Real.log ρ + (1/2 : ℝ)*Real.log (1+(H/ρ)^2) -
        (1/2 : ℝ)*Real.log K := by
    linarith
  simpa [q,Y,ρ,H,K,R] using hfinal


end SteklovLean.Realization.Finite



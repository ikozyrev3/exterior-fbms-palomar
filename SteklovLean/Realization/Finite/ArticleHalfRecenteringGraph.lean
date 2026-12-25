module

public import SteklovLean.Realization.Finite.ArticleBridgeRecenteringChart
public import SteklovLean.Realization.Finite.ArticleVerticalGraphReparam
public import SteklovLean.Realization.Finite.SphereChartInverseDifferential

@[expose] public section

/-! Apply the local graph inverse-function theorem to the actual half-centre
recentring map from Section 6. -/
noncomputable section
open scoped ContDiff RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite

/-- Horizontal coordinate projection in the actual stereographic ambient
chart. -/
def articleHalfRecenteringHorizontalCLM : ExteriorAmbient →L[ℝ] (ℝ × ℝ) :=
  { toLinearMap :=
      { toFun := fun X => (X 0, X 1)
        map_add' := by intro X Y; ext <;> simp
        map_smul' := by intro a X; ext <;> simp }
    cont := by fun_prop }

/-- The actual vertical-coordinate projection of the recentered ambient map. -/
def articleHalfRecenteringVerticalCLM : ExteriorAmbient →L[ℝ] ℝ :=
  { toLinearMap :=
      { toFun := fun X => X 2
        map_add' := by intro X Y; rfl
        map_smul' := by intro a X; rfl }
    cont := by fun_prop }

/-- Product-coordinate representation of the actual recentered surface
parametrized by an ambient surface map. -/
def articleHalfRecenteringProductSurface (m p : ℝ)
    (G : (ℝ × ℝ) → ExteriorAmbient) : (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) :=
  fun q =>
    let X := articleHalfRecenteringMap m p (G q)
    ((X 0, X 1), X 2)

/-- The horizontal differential imposed by the source half-centre frame. Its
two diagonal factors are positive for every displacement and tangent slope. -/
def articleHalfRecenteringHorizontalEquiv (m p : ℝ) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (1 / (1 + m ^ 2 / 4)) (by positivity))).prodCongr
    (ContinuousLinearEquiv.smulLeft
      (Units.mk0 (Real.sqrt (1 + p ^ 2) / (1 + m ^ 2 / 4)) (by positivity)))

/-- The explicit recentering map makes the horizontal projection of any
surface with the source's marked point and tangent directions a local
diffeomorphism. The derivative is computed from the article's actual frame
differential, rather than assumed as a graph-chart hypothesis. -/
theorem articleHalfRecentering_horizontalProjection_hasFDerivAt_equiv
    (m p : ℝ) (G : (ℝ × ℝ) → ExteriorAmbient)
    (hGdiff : DifferentiableAt ℝ G (0, 0))
    (hGpoint : G (0, 0) = m • EuclideanSpace.single 2 1)
    (hGx : fderiv ℝ G (0, 0) (1, 0) = EuclideanSpace.single 0 1)
    (hGy : fderiv ℝ G (0, 0) (0, 1) =
      EuclideanSpace.single 1 1 + p • EuclideanSpace.single 2 1) :
    HasFDerivAt
      (articleHorizontalProjection (articleHalfRecenteringProductSurface m p G))
      (articleHalfRecenteringHorizontalEquiv m p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
      (0, 0) := by
  let R := articleHalfRecenteringMap m p
  let H := articleHalfRecenteringHorizontalCLM
  have hRcd : ContDiffAt ℝ ⊤ R (m • EuclideanSpace.single 2 1) :=
    articleHalfRecenteringMap_contDiffAt_markedPoint m p
  have hRdiff : DifferentiableAt ℝ R (m • EuclideanSpace.single 2 1) :=
    hRcd.differentiableAt (by simp)
  have hRderiv := hRdiff.hasFDerivAt
  have hRatG : HasFDerivAt R (fderiv ℝ R (G (0, 0))) (G (0, 0)) := by
    simpa [hGpoint, R] using hRderiv
  have hGderiv := hGdiff.hasFDerivAt
  have hcomp := hRatG.comp (0, 0) hGderiv
  have hHderiv := H.hasFDerivAt.comp (0, 0) hcomp
  have hD : H.comp ((fderiv ℝ R (G (0, 0))).comp (fderiv ℝ G (0, 0))) =
      (articleHalfRecenteringHorizontalEquiv m p :
        (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    intro v
    rcases v with ⟨x, y⟩
    have hv : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    rw [hv]
    simp only [ContinuousLinearMap.comp_apply, map_add, map_smul]
    rw [hGx, hGy]
    have hframe := articleHalfRecenteringMap_fderiv_markedPoint_horizontal m p
    rw [hGpoint, hframe.1, hframe.2]
    simp [H, articleHalfRecenteringHorizontalEquiv,
      articleHalfRecenteringHorizontalCLM,
      EuclideanSpace.single]
  have hderiv :
      H.comp ((fderiv ℝ R (G (0, 0))).comp (fderiv ℝ G (0, 0))) =
        (articleHalfRecenteringHorizontalEquiv m p :
          (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := hD
  apply hHderiv.congr_fderiv
  simpa [articleHalfRecenteringProductSurface,
    articleHorizontalProjection, H, R] using hderiv

/-- The actual chart-conjugated half-centre rotation preserves the source
edge plane `x=0`. The chart sends that plane to the unit sphere, the displayed
frame transpose preserves the Euclidean norm, and the inverse chart sends the
unit sphere back to `x=0`. -/
theorem articleHalfRecenteringMap_preserves_edge
    (m p : ℝ) (X : ExteriorAmbient) (hX : X.ofLp 0 = 0) :
    (articleHalfRecenteringMap m p X).ofLp 0 = 0 := by
  have hdenpos : 0 < sphereChartDenom X := by
    rw [sphereChartDenom, hX]
    positivity
  have hchart : ‖sphereChart X‖ ^ 2 = 1 := by
    have hnorm : ‖sphereChart X‖ ^ 2 - 1 = 0 := by
      simpa [hX] using sphereChart_norm_sq_sub_one X hdenpos.ne'
    linarith
  let Z := articleHalfRecenteringQTranspose m p (sphereChart X)
  have hZ : ‖Z‖ ^ 2 = 1 := by
    rw [articleHalfRecenteringQTranspose_norm_sq, hchart]
  change (sphereChartInverse Z).ofLp 0 = 0
  rw [sphereChartInverse_axis_coord, hZ]
  simp

/-- Away from the inverse chart's pole, the actual half-centre recentering is
conformal at every point where the forward sphere chart is defined. The scale
is computed from the two actual chart denominators and the displayed frame
rotation isometry. -/
theorem articleHalfRecenteringMap_fderiv_inner
    (m p : ℝ) (X v w : ExteriorAmbient)
    (hden : sphereChartDenom X ≠ 0)
    (hZ : articleHalfRecenteringQTranspose m p (sphereChart X) +
      sphereChartXAxis ≠ 0) :
    inner ℝ (fderiv ℝ (articleHalfRecenteringMap m p) X v)
      (fderiv ℝ (articleHalfRecenteringMap m p) X w) =
      (sphereChartDenom (sphereChartInverse
        (articleHalfRecenteringQTranspose m p (sphereChart X))) ^ 2 /
        sphereChartDenom X ^ 2) * inner ℝ v w := by
  let Q := articleHalfRecenteringQTransposeLinearIsometry m p
  let Z := articleHalfRecenteringQTranspose m p (sphereChart X)
  have hChartSmooth : ContDiffAt ℝ ⊤ sphereChart X :=
    sphereChart_contDiffAt_of_denom_ne X hden
  have hChartDiff : DifferentiableAt ℝ sphereChart X :=
    hChartSmooth.differentiableAt (by simp)
  have hChart := hChartDiff.hasFDerivAt
  have hQ : HasFDerivAt (articleHalfRecenteringQTranspose m p)
      (Q.toContinuousLinearMap) (sphereChart X) := by
    change HasFDerivAt Q.toContinuousLinearMap
      Q.toContinuousLinearMap (sphereChart X)
    exact Q.toContinuousLinearMap.hasFDerivAt
  have hmiddle := hQ.comp X hChart
  have hInvSmooth : ContDiffAt ℝ ⊤ sphereChartInverse Z :=
    sphereChartInverse_contDiffAt_of_not_southPole Z hZ
  have hInvDiff : DifferentiableAt ℝ sphereChartInverse Z :=
    hInvSmooth.differentiableAt (by simp)
  have hInv := hInvDiff.hasFDerivAt
  have hmap := hInv.comp X hmiddle
  have hmap' : HasFDerivAt (articleHalfRecenteringMap m p)
      ((fderiv ℝ sphereChartInverse Z).comp
        (Q.toContinuousLinearMap.comp (fderiv ℝ sphereChart X))) X := by
    change HasFDerivAt (fun Y => sphereChartInverse
      (articleHalfRecenteringQTranspose m p (sphereChart Y))) _ X
    exact hmap
  have hderiv := hmap'.fderiv
  rw [hderiv]
  have hInvInner := sphereChartInverse_fderiv_inner Z
    (Q.toContinuousLinearMap (fderiv ℝ sphereChart X v))
    (Q.toContinuousLinearMap (fderiv ℝ sphereChart X w)) hZ
  have hQinner : inner ℝ (Q.toContinuousLinearMap (fderiv ℝ sphereChart X v))
      (Q.toContinuousLinearMap (fderiv ℝ sphereChart X w)) =
      inner ℝ (fderiv ℝ sphereChart X v) (fderiv ℝ sphereChart X w) := by
    change inner ℝ (articleHalfRecenteringQTransposeLinearIsometryEquiv m p
        (fderiv ℝ sphereChart X v))
      (articleHalfRecenteringQTransposeLinearIsometryEquiv m p
        (fderiv ℝ sphereChart X w)) = _
    exact LinearIsometryEquiv.inner_map_map _ _ _
  simp only [ContinuousLinearMap.comp_apply]
  rw [hInvInner, hQinner, sphereChart_fderiv_inner X v w hden]
  simpa [Z] using (by field_simp [hden] :
    sphereChartDenom (sphereChartInverse Z) ^ 2 *
        (inner ℝ v w / sphereChartDenom X ^ 2) =
      (sphereChartDenom (sphereChartInverse Z) ^ 2 / sphereChartDenom X ^ 2) *
        inner ℝ v w)

/-- The differential of the actual recentering sends every tangent vector of
the edge plane into the edge plane, wherever the inverse chart is regular. -/
theorem articleHalfRecenteringMap_fderiv_preserves_edge_tangent
    (m p : ℝ) (X v : ExteriorAmbient)
    (hX : X.ofLp 0 = 0) (hv : v.ofLp 0 = 0)
    (hZ : articleHalfRecenteringQTranspose m p (sphereChart X) +
      sphereChartXAxis ≠ 0) :
    (fderiv ℝ (articleHalfRecenteringMap m p) X v).ofLp 0 = 0 := by
  have hden : sphereChartDenom X ≠ 0 := by
    apply ne_of_gt
    rw [sphereChartDenom, hX]
    positivity
  let Q := articleHalfRecenteringQTransposeLinearIsometry m p
  let Z := articleHalfRecenteringQTranspose m p (sphereChart X)
  have hChartSmooth : ContDiffAt ℝ ⊤ sphereChart X :=
    sphereChart_contDiffAt_of_denom_ne X hden
  have hChart := hChartSmooth.differentiableAt (by simp)
  have hChartF := hChart.hasFDerivAt
  have hQ : HasFDerivAt (articleHalfRecenteringQTranspose m p)
      Q.toContinuousLinearMap (sphereChart X) := by
    change HasFDerivAt Q.toContinuousLinearMap Q.toContinuousLinearMap (sphereChart X)
    exact Q.toContinuousLinearMap.hasFDerivAt
  have hmiddle := hQ.comp X hChartF
  have hInvSmooth : ContDiffAt ℝ ⊤ sphereChartInverse Z :=
    sphereChartInverse_contDiffAt_of_not_southPole Z hZ
  have hInv := (hInvSmooth.differentiableAt (by simp)).hasFDerivAt
  have hmap := hInv.comp X hmiddle
  have hmap' : HasFDerivAt (articleHalfRecenteringMap m p)
      ((fderiv ℝ sphereChartInverse Z).comp
        (Q.toContinuousLinearMap.comp (fderiv ℝ sphereChart X))) X := by
    change HasFDerivAt (fun Y => sphereChartInverse
      (articleHalfRecenteringQTranspose m p (sphereChart Y))) _ X
    exact hmap
  let γ : ℝ → ExteriorAmbient := fun t => X + t • v
  have hγ : HasFDerivAt γ (ContinuousLinearMap.toSpanSingleton ℝ v) 0 := by
    change HasFDerivAt (fun t : ℝ => X + t • v)
      (ContinuousLinearMap.toSpanSingleton ℝ v) 0
    exact (hasFDerivAt_id (0 : ℝ)).smul_const v |>.const_add X
  have hmapAtγ : HasFDerivAt (articleHalfRecenteringMap m p)
      ((fderiv ℝ sphereChartInverse Z).comp
        (Q.toContinuousLinearMap.comp (fderiv ℝ sphereChart X))) (γ 0) := by
    simpa [γ] using hmap'
  have hcurve := hmapAtγ.comp 0 hγ
  have hcoord := sphereChartFirstCoordinateCLM.hasFDerivAt.comp 0 hcurve
  have hcoord' : HasFDerivAt
      (fun t => (articleHalfRecenteringMap m p (γ t)).ofLp 0)
      (sphereChartFirstCoordinateCLM.comp
        (((fderiv ℝ sphereChartInverse Z).comp
          (Q.toContinuousLinearMap.comp (fderiv ℝ sphereChart X))).comp
            (ContinuousLinearMap.toSpanSingleton ℝ v))) 0 := by
    change HasFDerivAt
      (fun t => (articleHalfRecenteringMap m p (γ t)).ofLp 0) _ 0
    exact hcoord
  have hedge :
      (fun t => (articleHalfRecenteringMap m p (γ t)).ofLp 0) =ᶠ[𝓝 (0 : ℝ)]
        fun _ => 0 := by
    filter_upwards [Filter.Eventually.of_forall (fun _ : ℝ => True.intro)] with t _
    apply articleHalfRecenteringMap_preserves_edge
    change (X + t • v).ofLp 0 = 0
    simp [hX, hv]
  have hconstant := hcoord'.congr_of_eventuallyEq hedge.symm
  have hderivzero := hconstant.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ))
  have happly := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hderivzero
  change (fderiv ℝ (articleHalfRecenteringMap m p) X v).ofLp 0 = 0
  rw [hmap'.fderiv]
  simpa [ContinuousLinearMap.comp_apply, sphereChartFirstCoordinateCLM,
    PiLp.proj_apply] using happly

/-- In three-dimensional Euclidean space, two orthogonal vectors of equal
positive squared norm that lie in the edge plane span that plane. Any vector
orthogonal to both therefore has zero transverse coordinates. -/
theorem articleEdgePlane_orthogonal_complement
    (u v w : ExteriorAmbient) (k : ℝ) (hk : 0 < k)
    (hv0 : v.ofLp 0 = 0) (hw0 : w.ofLp 0 = 0)
    (hvv : inner ℝ v v = k) (hww : inner ℝ w w = k)
    (hvw : inner ℝ v w = 0)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) :
    u.ofLp 1 = 0 ∧ u.ofLp 2 = 0 := by
  have hvv' : v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 = k := by
    have h := hvv
    rw [PiLp.inner_apply] at h
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h
    rw [hv0] at h
    simpa [pow_two] using h
  have hww' : w.ofLp 1 ^ 2 + w.ofLp 2 ^ 2 = k := by
    have h := hww
    rw [PiLp.inner_apply] at h
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h
    rw [hw0] at h
    simpa [pow_two] using h
  have hvw' : v.ofLp 1 * w.ofLp 1 + v.ofLp 2 * w.ofLp 2 = 0 := by
    have h := hvw
    rw [PiLp.inner_apply] at h
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h
    rw [hv0] at h
    rw [hw0] at h
    nlinarith [h]
  have huv' : u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 = 0 := by
    have h := huv
    rw [PiLp.inner_apply] at h
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h
    rw [hv0] at h
    nlinarith [h]
  have huw' : u.ofLp 1 * w.ofLp 1 + u.ofLp 2 * w.ofLp 2 = 0 := by
    have h := huw
    rw [PiLp.inner_apply] at h
    simp only [Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at h
    rw [hw0] at h
    nlinarith [h]
  let Δ := v.ofLp 1 * w.ofLp 2 - v.ofLp 2 * w.ofLp 1
  have hΔsq : Δ ^ 2 = k ^ 2 := by
    dsimp [Δ]
    nlinarith [hvv', hww', hvw']
  have hΔ : Δ ≠ 0 := by
    intro hz
    rw [hz] at hΔsq
    have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
    nlinarith
  have hΔu1 : Δ * u.ofLp 1 = 0 := by
    dsimp [Δ]
    linear_combination w.ofLp 2 * huv' - v.ofLp 2 * huw'
  have hΔu2 : Δ * u.ofLp 2 = 0 := by
    dsimp [Δ]
    linear_combination v.ofLp 1 * huw' - w.ofLp 1 * huv'
  exact ⟨(mul_eq_zero.mp hΔu1).resolve_left hΔ,
    (mul_eq_zero.mp hΔu2).resolve_left hΔ⟩

/-- Along every regular point of the actual half-centre edge, the differential
maps the ambient normal line of `x=0` onto itself. The edge tangent plane is
preserved, while conformality makes its orthogonal line invariant. -/
theorem articleHalfRecenteringMap_fderiv_preserves_edge_normal
    (m p : ℝ) (X : ExteriorAmbient) (hX : X.ofLp 0 = 0)
    (hZ : articleHalfRecenteringQTranspose m p (sphereChart X) +
      sphereChartXAxis ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      fderiv ℝ (articleHalfRecenteringMap m p) X
        (EuclideanSpace.single 0 1) = c • EuclideanSpace.single 0 1 := by
  let e₀ : ExteriorAmbient := EuclideanSpace.single 0 1
  let e₁ : ExteriorAmbient := EuclideanSpace.single 1 1
  let e₂ : ExteriorAmbient := EuclideanSpace.single 2 1
  let A : ExteriorAmbient →L[ℝ] ExteriorAmbient :=
    fderiv ℝ (articleHalfRecenteringMap m p) X
  let Z := articleHalfRecenteringQTranspose m p (sphereChart X)
  let κ := sphereChartDenom (sphereChartInverse Z) ^ 2 /
    sphereChartDenom X ^ 2
  have hdenpos : 0 < sphereChartDenom X := by
    rw [sphereChartDenom, hX]
    positivity
  have hinvdenpos : 0 < sphereChartDenom (sphereChartInverse Z) := by
    rw [sphereChartDenom_sphereChartInverse Z hZ]
    positivity
  have hκ : 0 < κ := by
    positivity
  have hA : ∀ v w : ExteriorAmbient,
      inner ℝ (A v) (A w) = κ * inner ℝ v w := by
    intro v w
    simpa [A, κ, Z] using
      articleHalfRecenteringMap_fderiv_inner m p X v w hdenpos.ne' hZ
  have hA₁edge : (A e₁).ofLp 0 = 0 := by
    exact articleHalfRecenteringMap_fderiv_preserves_edge_tangent
      m p X e₁ hX (by simp [e₁]) hZ
  have hA₂edge : (A e₂).ofLp 0 = 0 := by
    exact articleHalfRecenteringMap_fderiv_preserves_edge_tangent
      m p X e₂ hX (by simp [e₂]) hZ
  have hnorm₁ : inner ℝ (A e₁) (A e₁) = κ := by
    simpa [e₁] using hA e₁ e₁
  have hnorm₂ : inner ℝ (A e₂) (A e₂) = κ := by
    simpa [e₂] using hA e₂ e₂
  have hstd₁₂ : inner ℝ e₁ e₂ = 0 := by
    rw [PiLp.inner_apply]
    simp [e₁, e₂, EuclideanSpace.single, PiLp.single_apply]
  have hstd₀₁ : inner ℝ e₀ e₁ = 0 := by
    rw [PiLp.inner_apply]
    simp [e₀, e₁, EuclideanSpace.single, PiLp.single_apply]
  have hstd₀₂ : inner ℝ e₀ e₂ = 0 := by
    rw [PiLp.inner_apply]
    simp [e₀, e₂, EuclideanSpace.single, PiLp.single_apply]
  have horth₁₂ : inner ℝ (A e₁) (A e₂) = 0 := by
    rw [hA e₁ e₂, hstd₁₂]
    simp
  have horth₀₁ : inner ℝ (A e₀) (A e₁) = 0 := by
    rw [hA e₀ e₁, hstd₀₁]
    simp
  have horth₀₂ : inner ℝ (A e₀) (A e₂) = 0 := by
    rw [hA e₀ e₂, hstd₀₂]
    simp
  have hcoords := articleEdgePlane_orthogonal_complement
    (A e₀) (A e₁) (A e₂) κ hκ hA₁edge hA₂edge
    hnorm₁ hnorm₂ horth₁₂ horth₀₁ horth₀₂
  let c := (A e₀).ofLp 0
  have hAe₀ : A e₀ = c • e₀ := by
    ext i
    fin_cases i
    · simp [c, e₀, EuclideanSpace.single]
    · simpa [e₀] using hcoords.1
    · simpa [e₀] using hcoords.2
  have hc : c ≠ 0 := by
    intro hc0
    have hzero : A e₀ = 0 := by
      rw [hAe₀, hc0]
      simp
    have hnorm₀ : inner ℝ (A e₀) (A e₀) = κ := by
      simpa [e₀] using hA e₀ e₀
    rw [hzero] at hnorm₀
    have hκzero : κ = 0 := by simpa using hnorm₀.symm
    exact (ne_of_gt hκ) hκzero
  exact ⟨c, hc, by simpa [A, e₀] using hAe₀⟩

/-- The inverse chart remains regular on an actual neighborhood of the marked
half-centre point: the intermediate rotated chart value there is `e₁`, not
the excluded south pole. -/
theorem articleHalfRecenteringMap_regular_near_markedPoint (m p : ℝ) :
    ∀ᶠ X : ExteriorAmbient in 𝓝 (m • EuclideanSpace.single 2 1),
      articleHalfRecenteringQTranspose m p (sphereChart X) +
        sphereChartXAxis ≠ 0 := by
  let P : ExteriorAmbient := m • EuclideanSpace.single 2 1
  let Q := articleHalfRecenteringQTransposeLinearIsometry m p
  let g : ExteriorAmbient → ExteriorAmbient := fun X =>
    articleHalfRecenteringQTranspose m p (sphereChart X) + sphereChartXAxis
  have hden : sphereChartDenom P ≠ 0 := by
    apply ne_of_gt
    simp [P, sphereChartDenom]
    positivity
  have hchart : ContinuousAt sphereChart P :=
    (sphereChart_contDiffAt_of_denom_ne P hden).continuousAt
  have hrot : ContinuousAt
      (fun X => articleHalfRecenteringQTranspose m p (sphereChart X)) P := by
    change ContinuousAt (fun X => Q.toContinuousLinearMap (sphereChart X)) P
    exact Q.toContinuousLinearMap.continuous.continuousAt.comp hchart
  have hg : ContinuousAt g P := by
    change ContinuousAt
      (fun X => articleHalfRecenteringQTranspose m p (sphereChart X) +
        sphereChartXAxis) P
    exact hrot.add continuousAt_const
  have hframe : articleHalfRecenteringQTranspose m p (sphereChart P) =
      sphereChartXAxis := by
    rw [articleHalfRecenteringSphereChart_markedPoint]
    exact (articleHalfRecenteringQTranspose_inverse_on_columns m p).1
  have hvalue : g P = sphereChartXAxis + sphereChartXAxis := by
    simp [g, hframe]
  have hnot : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
    intro h
    have hcoord := congrArg (fun X : ExteriorAmbient => X.ofLp 0) h
    norm_num [sphereChartXAxis] at hcoord
  have hmem : g P ∈ {Y : ExteriorAmbient | Y ≠ 0} := by
    rw [hvalue]
    exact hnot
  have hpre : g ⁻¹' {Y : ExteriorAmbient | Y ≠ 0} ∈ 𝓝 P :=
    hg.preimage_mem_nhds (isOpen_ne.mem_nhds hmem)
  filter_upwards [hpre] with X hX
  exact hX

/-- On a whole neighborhood of the marked point, the differential of the
actual recentering preserves the edge-normal line at every point of the edge.
The neighborhood is restricted only by the genuine inverse-chart domain. -/
theorem articleHalfRecenteringMap_fderiv_preserves_edge_normal_near_markedPoint
    (m p : ℝ) :
    ∀ᶠ X : ExteriorAmbient in 𝓝 (m • EuclideanSpace.single 2 1),
      X.ofLp 0 = 0 →
        ∃ c : ℝ, c ≠ 0 ∧
          fderiv ℝ (articleHalfRecenteringMap m p) X
            (EuclideanSpace.single 0 1) = c • EuclideanSpace.single 0 1 := by
  filter_upwards [articleHalfRecenteringMap_regular_near_markedPoint m p]
    with X hregular
  intro hX
  exact articleHalfRecenteringMap_fderiv_preserves_edge_normal
    m p X hX hregular


/-- Exact first-coordinate formula for the actual chart-conjugated
half-centre recentering. Wherever both sphere charts are regular, its signed
distance from the edge plane is the original signed distance multiplied by
the displayed rational factor. -/
theorem articleHalfRecenteringMap_firstCoordinate_eq_factor_mul
    (m p : ℝ) (X : ExteriorAmbient)
    (hden : sphereChartDenom X ≠ 0)
    (hregular : articleHalfRecenteringQTranspose m p (sphereChart X) +
      sphereChartXAxis ≠ 0) :
    (articleHalfRecenteringMap m p X).ofLp 0 =
      (4 / (sphereChartDenom X *
        ‖articleHalfRecenteringQTranspose m p (sphereChart X) +
          sphereChartXAxis‖ ^ 2)) * X.ofLp 0 := by
  let Z := articleHalfRecenteringQTranspose m p (sphereChart X)
  have hZnorm : ‖Z‖ ^ 2 = ‖sphereChart X‖ ^ 2 := by
    dsimp [Z]
    exact articleHalfRecenteringQTranspose_norm_sq m p (sphereChart X)
  have hZden : ‖Z + sphereChartXAxis‖ ^ 2 ≠ 0 := by
    apply ne_of_gt
    exact sq_pos_of_pos (norm_pos_iff.mpr (by simpa [Z] using hregular))
  change (sphereChartInverse Z).ofLp 0 = _
  rw [sphereChartInverse_axis_coord, hZnorm,
    sphereChart_norm_sq_sub_one X hden]
  dsimp [Z]
  field_simp [hden, hZden]
  <;> ring

/-- On the full common regularity domain of the source and recentered sphere
charts, the actual half-centre recentering preserves both the open positive
side of the physical edge and the edge itself. This is global on that domain:
the exact positive chart factor does not require the source point to be near
the marked point. -/
theorem articleHalfRecenteringMap_preserves_edge_side_on_regular_chart
    (m p : ℝ) (X : ExteriorAmbient)
    (hden : 0 < sphereChartDenom X)
    (hregular : articleHalfRecenteringQTranspose m p (sphereChart X) +
      sphereChartXAxis ≠ 0) :
    (((articleHalfRecenteringMap m p X).ofLp 0 > 0) ↔ X.ofLp 0 > 0) ∧
      (((articleHalfRecenteringMap m p X).ofLp 0 = 0) ↔ X.ofLp 0 = 0) := by
  have hfactor : 0 < 4 / (sphereChartDenom X *
      ‖articleHalfRecenteringQTranspose m p (sphereChart X) +
        sphereChartXAxis‖ ^ 2) := by
    have hnormpos : 0 < ‖articleHalfRecenteringQTranspose m p
        (sphereChart X) + sphereChartXAxis‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hregular)
    positivity
  rw [articleHalfRecenteringMap_firstCoordinate_eq_factor_mul
    m p X hden.ne' hregular]
  constructor
  · constructor
    · intro h
      by_contra hXnonpos
      have hXle : X.ofLp 0 ≤ 0 := le_of_not_gt hXnonpos
      have hprod := mul_nonpos_of_nonneg_of_nonpos hfactor.le hXle
      linarith
    · exact fun hXpos => mul_pos hfactor hXpos
  · constructor
    · intro h
      exact (mul_eq_zero_iff_left hfactor.ne').mp h
    · exact fun hXzero => (mul_eq_zero_iff_left hfactor.ne').mpr hXzero


/-- Continuous linear insertion of the two horizontal coordinates and one
vertical coordinate into the actual three-dimensional ambient chart. -/
def articleVerticalProductCLM : ((ℝ × ℝ) × ℝ) →L[ℝ] ExteriorAmbient :=
  { toLinearMap :=
      { toFun := fun z => WithLp.toLp 2 ![z.1.1, z.1.2, z.2]
        map_add' := by
          intro x y
          ext i
          fin_cases i <;> simp
        map_smul' := by
          intro a x
          ext i
          fin_cases i <;> simp }
    cont := by fun_prop }

/-- The actual vertical lift of a scalar graph into the stereographic ambient
chart. -/
def articleVerticalGraphLift (f : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ExteriorAmbient :=
  articleVerticalProductCLM (q, f q)

/-- The product-coordinate differential of the graph `q ↦ (q,f(q))`. -/
def articleVerticalGraphProductDifferential (D : (ℝ × ℝ) →L[ℝ] ℝ) :
    (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × ℝ) :=
  (ContinuousLinearMap.id ℝ (ℝ × ℝ)).prod D

/-- The derivative of the actual ambient lift of a scalar graph. -/
theorem articleVerticalGraphLift_hasFDerivAt
    (f : (ℝ × ℝ) → ℝ) (D : (ℝ × ℝ) →L[ℝ] ℝ)
    (hf : HasFDerivAt f D (0, 0)) :
    HasFDerivAt (articleVerticalGraphLift f)
      (articleVerticalProductCLM.comp (articleVerticalGraphProductDifferential D))
      (0, 0) := by
  have hpair := (hasFDerivAt_id (0, 0)).prodMk hf
  have hV : HasFDerivAt articleVerticalProductCLM articleVerticalProductCLM
      ((0, 0), f (0, 0)) := articleVerticalProductCLM.hasFDerivAt
  have h := hV.comp (0, 0) hpair
  change HasFDerivAt (articleVerticalGraphLift f)
    (articleVerticalProductCLM.comp (articleVerticalGraphProductDifferential D))
    (0, 0) at h
  exact h

/-- The value of the lifted scalar graph at its centre. -/
theorem articleVerticalGraphLift_center_value
    (f : (ℝ × ℝ) → ℝ) (m : ℝ) (hf : f (0, 0) = m) :
    articleVerticalGraphLift f (0, 0) = m • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [articleVerticalGraphLift, articleVerticalProductCLM, hf]


/-- The local scalar graph produced by the actual half-centre recentering has
zero first derivative at its marked point. Its horizontal tangent plane is a
consequence of the recentered source tangent vectors and the local inverse. -/
theorem articleHalfRecentering_scalarGraph_exists_local_vertical_graph_with_horizontal_tangent
    {n : WithTop ℕ∞} (m p : ℝ) (f : (ℝ × ℝ) → ℝ)
    (hf : ContDiffAt ℝ n f (0, 0)) (hn : n ≠ 0)
    (hf0 : f (0, 0) = m)
    (hfx : fderiv ℝ f (0, 0) (1, 0) = 0)
    (hfy : fderiv ℝ f (0, 0) (0, 1) = p) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (0, 0) ∈ e.source ∧
      articleHorizontalProjection
        (articleHalfRecenteringProductSurface m p (articleVerticalGraphLift f))
        (0, 0) ∈ e.target ∧
      ContDiffAt ℝ n
        (fun y => (articleHalfRecenteringProductSurface m p
          (articleVerticalGraphLift f) (e.symm y)).2)
        (articleHorizontalProjection
          (articleHalfRecenteringProductSurface m p (articleVerticalGraphLift f))
          (0, 0)) ∧
      (∀ y ∈ e.target,
        articleHalfRecenteringProductSurface m p
          (articleVerticalGraphLift f) (e.symm y) =
          (y, (articleHalfRecenteringProductSurface m p
            (articleVerticalGraphLift f) (e.symm y)).2)) ∧
      fderiv ℝ (fun y => (articleHalfRecenteringProductSurface m p
        (articleVerticalGraphLift f) (e.symm y)).2)
        (articleHorizontalProjection
          (articleHalfRecenteringProductSurface m p (articleVerticalGraphLift f))
          (0, 0)) = 0 := by
  let G := articleVerticalGraphLift f
  let S := articleHalfRecenteringProductSurface m p G
  let H := articleHorizontalProjection S
  have hD := (hf.differentiableAt hn).hasFDerivAt
  have hLift := articleVerticalGraphLift_hasFDerivAt f (fderiv ℝ f (0, 0)) hD
  have hGdiff : DifferentiableAt ℝ G (0, 0) := hLift.differentiableAt
  have hGpoint : G (0, 0) = m • EuclideanSpace.single 2 1 :=
    articleVerticalGraphLift_center_value f m hf0
  have hGx : fderiv ℝ G (0, 0) (1, 0) = EuclideanSpace.single 0 1 := by
    rw [hLift.fderiv]
    simp [articleVerticalGraphProductDifferential, articleVerticalProductCLM, hfx]
    ext i
    fin_cases i <;> simp
  have hGy : fderiv ℝ G (0, 0) (0, 1) =
      EuclideanSpace.single 1 1 + p • EuclideanSpace.single 2 1 := by
    rw [hLift.fderiv]
    simp [articleVerticalGraphProductDifferential, articleVerticalProductCLM, hfy]
    ext i
    fin_cases i <;> simp
  have hG : ContDiffAt ℝ n G (0, 0) := by
    have hpair : ContDiffAt ℝ n
        (fun q : ℝ × ℝ => (q, f q)) (0, 0) := contDiffAt_id.prodMk hf
    change ContDiffAt ℝ n
      (articleVerticalProductCLM ∘ fun q : ℝ × ℝ => (q, f q)) (0, 0)
    exact articleVerticalProductCLM.contDiff.contDiffAt.comp (0, 0) hpair
  have hS : ContDiffAt ℝ n S (0, 0) := by
    have hRcd := articleHalfRecenteringMap_contDiffAt_markedPoint m p
    have hRatG : ContDiffAt ℝ n
        (articleHalfRecenteringMap m p) (G (0, 0)) := by
      simpa [hGpoint] using hRcd.of_le (by simp : n ≤ ⊤)
    have hR : ContDiffAt ℝ n
        (fun q => articleHalfRecenteringMap m p (G q)) (0, 0) := hRatG.comp (0, 0) hG
    have hC : ContDiff ℝ n
        (fun X : ExteriorAmbient => ((X 0, X 1), X 2)) := by fun_prop
    change ContDiffAt ℝ n
      ((fun X : ExteriorAmbient => ((X 0, X 1), X 2)) ∘
        (fun q => articleHalfRecenteringMap m p (G q))) (0, 0)
    exact hC.contDiffAt.comp (0, 0) hR
  have hproj : HasFDerivAt H
      (articleHalfRecenteringHorizontalEquiv m p : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 0) :=
    by
      simpa [H, S] using articleHalfRecentering_horizontalProjection_hasFDerivAt_equiv
        m p G hGdiff hGpoint hGx hGy
  have hprojCD : ContDiffAt ℝ n H (0, 0) := by
    have hFirst : ContDiff ℝ n
        (fun z : ((ℝ × ℝ) × ℝ) => z.1) := by fun_prop
    change ContDiffAt ℝ n (fun q => (S q).1) (0, 0)
    exact hFirst.contDiffAt.comp (0, 0) hS
  let e := hprojCD.toOpenPartialHomeomorph H hproj hn
  have hs : (0, 0) ∈ e.source := hprojCD.mem_toOpenPartialHomeomorph_source hproj hn
  have ht : H (0, 0) ∈ e.target := hprojCD.image_mem_toOpenPartialHomeomorph_target hproj hn
  have hcenter : e.symm (H (0, 0)) = (0, 0) := e.left_inv hs
  have hInv : ContDiffAt ℝ n e.symm (H (0, 0)) :=
    hprojCD.to_localInverse hproj hn
  have hInvDiff : DifferentiableAt ℝ e.symm (H (0, 0)) := hInv.differentiableAt hn
  have hHeight : ContDiffAt ℝ n
      (fun y => (S (e.symm y)).2) (H (0, 0)) := by
    have hAt : ContDiffAt ℝ n S
        (e.symm (H (0, 0))) := by simpa [hcenter] using hS
    have hComp : ContDiffAt ℝ n
        (fun y => S (e.symm y)) (H (0, 0)) := hAt.comp (H (0, 0)) hInv
    have hSecond : ContDiff ℝ n
        (fun z : (ℝ × ℝ) × ℝ => z.2) := by fun_prop
    exact hSecond.contDiffAt.comp (H (0, 0)) hComp
  have hRcd := articleHalfRecenteringMap_contDiffAt_markedPoint m p
  have hRdiff : DifferentiableAt ℝ (articleHalfRecenteringMap m p)
      (m • EuclideanSpace.single 2 1) := hRcd.differentiableAt (by simp)
  have hRderiv : HasFDerivAt (articleHalfRecenteringMap m p)
      (fderiv ℝ (articleHalfRecenteringMap m p) (m • EuclideanSpace.single 2 1))
      (m • EuclideanSpace.single 2 1) := by
    simpa using hRdiff.hasFDerivAt
  have hRderivAtG : HasFDerivAt (articleHalfRecenteringMap m p)
      (fderiv ℝ (articleHalfRecenteringMap m p) (m • EuclideanSpace.single 2 1))
      (G (0, 0)) := by simpa [hGpoint] using hRderiv
  have hRG := hRderivAtG.comp (0, 0) hGdiff.hasFDerivAt
  have hVertical := articleHalfRecenteringVerticalCLM.hasFDerivAt.comp (0, 0) hRG
  have hframe := articleHalfRecenteringMap_fderiv_markedPoint_horizontal m p
  have hV0 : articleHalfRecenteringVerticalCLM (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
    change (EuclideanSpace.single 0 (1 : ℝ)).ofLp 2 = 0
    simp [EuclideanSpace.single]
  have hV1 : articleHalfRecenteringVerticalCLM (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
    change (EuclideanSpace.single 1 (1 : ℝ)).ofLp 2 = 0
    simp [EuclideanSpace.single]
  have hRx : articleHalfRecenteringVerticalCLM
      ((fderiv ℝ (articleHalfRecenteringMap m p)
        (m • EuclideanSpace.single 2 1)) (fderiv ℝ G (0, 0) (1, 0))) = 0 := by
    rw [hGx, hframe.1]
    rw [map_smul, hV0]
    simp
  have hRy : articleHalfRecenteringVerticalCLM
      ((fderiv ℝ (articleHalfRecenteringMap m p)
        (m • EuclideanSpace.single 2 1)) (fderiv ℝ G (0, 0) (0, 1))) = 0 := by
    rw [hGy, hframe.2]
    rw [map_smul, hV1]
    simp
  have hVerticalDeriv : articleHalfRecenteringVerticalCLM.comp
      ((fderiv ℝ (articleHalfRecenteringMap m p)
        (m • EuclideanSpace.single 2 1)).comp (fderiv ℝ G (0, 0))) = 0 := by
    apply ContinuousLinearMap.ext
    intro q
    rcases q with ⟨x, y⟩
    have hq : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    rw [hq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul]
    rw [hRx, hRy]
    simp
  have hVertical' : HasFDerivAt (fun q : ℝ × ℝ => articleHalfRecenteringVerticalCLM
      (articleHalfRecenteringMap m p (G q)))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (0, 0) := by
    apply hVertical.congr_fderiv
    simpa [hVerticalDeriv] using hVertical.fderiv
  have hVerticalAt : HasFDerivAt (fun q : ℝ × ℝ => articleHalfRecenteringVerticalCLM
      (articleHalfRecenteringMap m p (G q)))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (e.symm (H (0, 0))) := by
    simpa [hcenter] using hVertical'
  have hGraph := hVerticalAt.comp (H (0, 0)) hInvDiff.hasFDerivAt
  have hGraph' : HasFDerivAt (fun y : ℝ × ℝ => (S (e.symm y)).2)
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (H (0, 0)) := by
    convert hGraph using 1 <;> rfl
  refine ⟨e, hs, ht, hHeight, ?_, hGraph'.fderiv⟩
  intro y hy
  have hxy : H (e.symm y) = y := e.right_inv hy
  apply Prod.ext
  · simpa [H, S, articleHorizontalProjection] using hxy
  · rfl

/-- The source base-plus-displacement hypotheses derive the horizontal tangent
of the actual local graph after half-centre recentering. -/
theorem articleHalfRecentering_baseDisplacement_exists_local_vertical_graph_with_horizontal_tangent
    {n : WithTop ℕ∞} (m₀ p : ℝ) (B m : (ℝ × ℝ) → ℝ)
    (hB : ContDiffAt ℝ n B (0, 0)) (hm : ContDiffAt ℝ n m (0, 0))
    (hn : n ≠ 0)
    (hB0 : B (0, 0) = 0)
    (hBx : fderiv ℝ B (0, 0) (1, 0) = 0)
    (hBy : fderiv ℝ B (0, 0) (0, 1) = 0)
    (hm0 : m (0, 0) = m₀)
    (hmx : fderiv ℝ m (0, 0) (1, 0) = 0)
    (hmy : fderiv ℝ m (0, 0) (0, 1) = p) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (0, 0) ∈ e.source ∧
      articleHorizontalProjection
        (articleHalfRecenteringProductSurface m₀ p
          (articleVerticalGraphLift (fun q => B q + m q)))
        (0, 0) ∈ e.target ∧
      ContDiffAt ℝ n
        (fun y => (articleHalfRecenteringProductSurface m₀ p
          (articleVerticalGraphLift (fun q => B q + m q)) (e.symm y)).2)
        (articleHorizontalProjection
          (articleHalfRecenteringProductSurface m₀ p
            (articleVerticalGraphLift (fun q => B q + m q))) (0, 0)) ∧
      (∀ y ∈ e.target,
        articleHalfRecenteringProductSurface m₀ p
          (articleVerticalGraphLift (fun q => B q + m q)) (e.symm y) =
          (y, (articleHalfRecenteringProductSurface m₀ p
            (articleVerticalGraphLift (fun q => B q + m q)) (e.symm y)).2)) ∧
      fderiv ℝ (fun y => (articleHalfRecenteringProductSurface m₀ p
        (articleVerticalGraphLift (fun q => B q + m q)) (e.symm y)).2)
        (articleHorizontalProjection
          (articleHalfRecenteringProductSurface m₀ p
            (articleVerticalGraphLift (fun q => B q + m q))) (0, 0)) = 0 := by
  let f : (ℝ × ℝ) → ℝ := fun q => B q + m q
  have hf : ContDiffAt ℝ n f (0, 0) := hB.add hm
  have hf0 : f (0, 0) = m₀ := by simp [f, hB0, hm0]
  have hBd := (hB.differentiableAt hn).hasFDerivAt
  have hmd := (hm.differentiableAt hn).hasFDerivAt
  have hadd := hBd.add hmd
  have hsum : fderiv ℝ f (0, 0) =
      fderiv ℝ B (0, 0) + fderiv ℝ m (0, 0) := by
    rw [← hBd.fderiv, ← hmd.fderiv]
    exact hadd.fderiv
  have hfx : fderiv ℝ f (0, 0) (1, 0) = 0 := by
    rw [hsum]
    simp [hBx, hmx]
  have hfy : fderiv ℝ f (0, 0) (0, 1) = p := by
    rw [hsum]
    simp [hBy, hmy]
  simpa [f] using
    articleHalfRecentering_scalarGraph_exists_local_vertical_graph_with_horizontal_tangent
      m₀ p f hf hn hf0 hfx hfy

end SteklovLean.Realization.Finite



module

public import SteklovLean.RadialNormHessian
public import SteklovLean.Realization.Finite.SphereChartAlgebra
public import SteklovLean.RiemannianLocalIsometryConnection

@[expose] public section

/-! A smooth Riemannian extension of the article's auxiliary ambient tensor.

The article's radial factor is singular at the origin when continued by
`|X|⁻¹`. We flatten it smoothly below radius `1/4`; this changes nothing on
the article collar, while making the actual ambient metric smooth on all of
Euclidean three-space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Bundle Manifold VectorField Set
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite

local notation "Ambient" => ExteriorAmbient
local notation "I₃" => 𝓘(ℝ, Ambient)

/-- A smooth positive radial extension, flattened near the origin and equal
to the article's `1/r` factor throughout the unit-sphere collar. -/
def articleAuxiliaryAmbientOmegaProfile (r : ℝ) : ℝ :=
  Real.exp (-(Real.smoothTransition (4 * r - 1)) * Real.log r)

theorem articleAuxiliaryAmbientOmegaProfile_contDiffAt {r : ℝ} (hr : 0 < r) :
    ContDiffAt ℝ ∞ articleAuxiliaryAmbientOmegaProfile r := by
  have hlin : ContDiff ℝ ∞ (fun s : ℝ => 4 * s - 1) := by fun_prop
  have ht : ContDiffAt ℝ ∞ (fun s : ℝ => Real.smoothTransition (4 * s - 1)) r := by
    exact (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp r
      hlin.contDiffAt
  have hl : ContDiffAt ℝ ∞ Real.log r := Real.contDiffAt_log.mpr hr.ne'
  have he : ContDiffAt ℝ ∞
      (fun s : ℝ => -(Real.smoothTransition (4 * s - 1)) * Real.log s) r := by
    exact (ht.neg.mul hl)
  change ContDiffAt ℝ ∞
    (fun s : ℝ => Real.exp (-(Real.smoothTransition (4 * s - 1)) * Real.log s)) r
  exact Real.contDiff_exp.contDiffAt.comp r he

/-- An explicit radial profile satisfying both cutoffs in the article's
Section 2: it is `1/r` through radius two and exactly one from radius three
outward. The existing cylinder profile above is retained for the separate
radial-homogeneous spray model; it has a different outer extension. -/
def articleSectionTwoAuxiliaryOmegaProfile (r : ℝ) : ℝ :=
  Real.exp (-((1 - Real.smoothTransition (r - 2)) * Real.log r))


theorem articleSectionTwoAuxiliaryOmegaProfile_eq_inv_of_le_two {r : ℝ}
    (hr : 0 < r) (h2 : r ≤ 2) :
    articleSectionTwoAuxiliaryOmegaProfile r = r⁻¹ := by
  have htransition : Real.smoothTransition (r - 2) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    linarith
  unfold articleSectionTwoAuxiliaryOmegaProfile
  rw [htransition]
  rw [show -((1 - 0) * Real.log r) = -Real.log r by ring,
    Real.exp_neg, Real.exp_log hr]

theorem articleSectionTwoAuxiliaryOmegaProfile_eq_one_of_three_le {r : ℝ}
    (h3 : 3 ≤ r) :
    articleSectionTwoAuxiliaryOmegaProfile r = 1 := by
  have htransition : Real.smoothTransition (r - 2) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  unfold articleSectionTwoAuxiliaryOmegaProfile
  rw [htransition]
  simp

/-- The actual smooth radial factor on all of the ambient Euclidean space. -/
def articleAuxiliaryAmbientOmega (X : Ambient) : ℝ :=
  articleAuxiliaryAmbientOmegaProfile ‖X‖

theorem articleAuxiliaryAmbientOmega_pos (X : Ambient) :
    0 < articleAuxiliaryAmbientOmega X := Real.exp_pos _

theorem articleAuxiliaryAmbientOmega_eq_one_of_norm_le_quarter {X : Ambient}
    (hX : ‖X‖ ≤ (1 / 4 : ℝ)) : articleAuxiliaryAmbientOmega X = 1 := by
  have harg : 4 * ‖X‖ - 1 ≤ 0 := by nlinarith
  unfold articleAuxiliaryAmbientOmega articleAuxiliaryAmbientOmegaProfile
  rw [Real.smoothTransition.zero_of_nonpos harg]
  simp

theorem articleAuxiliaryAmbientOmega_contDiffAt (X : Ambient) :
    ContDiffAt ℝ ∞ articleAuxiliaryAmbientOmega X := by
  by_cases hX : X = 0
  · subst X
    have he : articleAuxiliaryAmbientOmega =ᶠ[𝓝 (0 : Ambient)] fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : Ambient) (by norm_num : 0 < (1 / 4 : ℝ))]
        with Y hY
      have hnorm : ‖Y‖ ≤ (1 / 4 : ℝ) := by
        have : dist Y 0 < (1 / 4 : ℝ) := hY
        simpa [dist_zero_right] using this.le
      exact articleAuxiliaryAmbientOmega_eq_one_of_norm_le_quarter hnorm
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hr : 0 < ‖X‖ := norm_pos_iff.mpr hX
    change ContDiffAt ℝ ∞
      (articleAuxiliaryAmbientOmegaProfile ∘ fun Y : Ambient => ‖Y‖) X
    exact (articleAuxiliaryAmbientOmegaProfile_contDiffAt hr).comp X
      (contDiffAt_norm ℝ hX)

theorem articleAuxiliaryAmbientOmegaProfile_eq_inv_of_half {r : ℝ}
    (hr : (1 / 2 : ℝ) ≤ r) :
    articleAuxiliaryAmbientOmegaProfile r = r⁻¹ := by
  have htransition : Real.smoothTransition (4 * r - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    nlinarith
  unfold articleAuxiliaryAmbientOmegaProfile
  rw [htransition]
  have hrpos : 0 < r := by linarith
  rw [show -(1 : ℝ) * Real.log r = -Real.log r by ring,
    Real.exp_neg, Real.exp_log hrpos]


/-- A smooth ambient extension of the exact Section 2 radial factor.  The
article only specifies `Omega` on the exterior `|X|≥1`; this extension is
flattened below radius `1/4` so that it defines a smooth metric on all of
Euclidean space.  It agrees with the article profile at every exterior point
and is exactly one for `|X|≥3`. -/
def articleSectionTwoAuxiliaryAmbientOmegaProfile (r : ℝ) : ℝ :=
  Real.exp (-((Real.smoothTransition (4 * r - 1)) *
    (1 - Real.smoothTransition (r - 2)) * Real.log r))

theorem articleSectionTwoAuxiliaryAmbientOmegaProfile_contDiffAt {r : ℝ} :
    ContDiffAt ℝ ∞ articleSectionTwoAuxiliaryAmbientOmegaProfile r := by
  by_cases hr : r = 0
  · subst r
    have he : articleSectionTwoAuxiliaryAmbientOmegaProfile =ᶠ[𝓝 (0 : ℝ)]
        fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
        (by norm_num : 0 < (1 / 4 : ℝ))] with s hs
      have hsabs : |s| < (1 / 4 : ℝ) := by
        simpa [Real.dist_eq] using hs
      have hsupper : s < (1 / 4 : ℝ) := (abs_lt.mp hsabs).2
      have htransition : Real.smoothTransition (4 * s - 1) = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        linarith
      simp [articleSectionTwoAuxiliaryAmbientOmegaProfile, htransition]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hl : ContDiffAt ℝ ∞ Real.log r := Real.contDiffAt_log.mpr hr
    have hlow : ContDiffAt ℝ ∞
        (fun s : ℝ => Real.smoothTransition (4 * s - 1)) r := by
      have hlin : ContDiff ℝ ∞ (fun s : ℝ => 4 * s - 1) := by fun_prop
      exact (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp r
        hlin.contDiffAt
    have hhigh : ContDiffAt ℝ ∞
        (fun s : ℝ => 1 - Real.smoothTransition (s - 2)) r := by
      have hlin : ContDiff ℝ ∞ (fun s : ℝ => s - 2) := by fun_prop
      have ht : ContDiffAt ℝ ∞
          (fun s : ℝ => Real.smoothTransition (s - 2)) r :=
        (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp r
          hlin.contDiffAt
      exact contDiffAt_const.sub ht
    have he : ContDiffAt ℝ ∞
        (fun s : ℝ => -((Real.smoothTransition (4 * s - 1)) *
          (1 - Real.smoothTransition (s - 2)) * Real.log s)) r :=
      ((hlow.mul hhigh).mul hl).neg
    exact Real.contDiff_exp.contDiffAt.comp r he

theorem articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_le_quarter
    {r : ℝ} (hr : r ≤ (1 / 4 : ℝ)) :
    articleSectionTwoAuxiliaryAmbientOmegaProfile r = 1 := by
  have htransition : Real.smoothTransition (4 * r - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    linarith
  simp [articleSectionTwoAuxiliaryAmbientOmegaProfile, htransition]

theorem articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_sectionTwo_of_half_le
    {r : ℝ} (hr : (1 / 2 : ℝ) ≤ r) :
    articleSectionTwoAuxiliaryAmbientOmegaProfile r =
      articleSectionTwoAuxiliaryOmegaProfile r := by
  have htransition : Real.smoothTransition (4 * r - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  simp [articleSectionTwoAuxiliaryAmbientOmegaProfile,
    articleSectionTwoAuxiliaryOmegaProfile, htransition]

theorem articleSectionTwoAuxiliaryOmegaProfile_eq_articleRadialOmegaProfile
    (r : ℝ) :
    articleSectionTwoAuxiliaryOmegaProfile r =
      articleAuxiliaryRadialOmegaProfile r := by
  unfold articleSectionTwoAuxiliaryOmegaProfile articleAuxiliaryRadialOmegaProfile
  congr 1
  ring

theorem articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_three_le
    {r : ℝ} (hr : 3 ≤ r) :
    articleSectionTwoAuxiliaryAmbientOmegaProfile r = 1 := by
  have hlow : Real.smoothTransition (4 * r - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  have hhigh : Real.smoothTransition (r - 2) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    linarith
  simp [articleSectionTwoAuxiliaryAmbientOmegaProfile, hlow, hhigh]

/-- The square of the exact radial profile is globally smooth, including the
flattened extension at the origin. -/
theorem articleSectionTwoAuxiliaryAmbientOmegaProfile_sq_contDiff :
    ContDiff ℝ ∞ (fun r : ℝ =>
      articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  exact (articleSectionTwoAuxiliaryAmbientOmegaProfile_contDiffAt (r := r)).pow 2

/-- The article's Section 2 radial multiplier, extended smoothly inside the
exterior domain solely to obtain a global ambient Riemannian metric. -/
def articleSectionTwoAuxiliaryAmbientOmega (X : Ambient) : ℝ :=
  articleSectionTwoAuxiliaryAmbientOmegaProfile ‖X‖

theorem articleSectionTwoAuxiliaryAmbientOmega_pos (X : Ambient) :
    0 < articleSectionTwoAuxiliaryAmbientOmega X := Real.exp_pos _

theorem articleSectionTwoAuxiliaryAmbientOmega_eq_sectionTwo_of_exterior
    {X : Ambient} (hX : 1 ≤ ‖X‖) :
    articleSectionTwoAuxiliaryAmbientOmega X =
      articleSectionTwoAuxiliaryOmegaProfile ‖X‖ :=
  articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_sectionTwo_of_half_le
    (by linarith [hX])


theorem articleSectionTwoAuxiliaryAmbientOmega_eq_one_of_norm_le_quarter
    {X : Ambient} (hX : ‖X‖ ≤ (1 / 4 : ℝ)) :
    articleSectionTwoAuxiliaryAmbientOmega X = 1 := by
  exact articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_le_quarter hX

theorem articleSectionTwoAuxiliaryAmbientOmega_contDiffAt (X : Ambient) :
    ContDiffAt ℝ ∞ articleSectionTwoAuxiliaryAmbientOmega X := by
  by_cases hX : X = 0
  · subst X
    have he : articleSectionTwoAuxiliaryAmbientOmega =ᶠ[𝓝 (0 : Ambient)]
        fun _ => 1 := by
      filter_upwards [Metric.ball_mem_nhds (0 : Ambient)
        (by norm_num : 0 < (1 / 4 : ℝ))] with Y hY
      have hnorm : ‖Y‖ ≤ (1 / 4 : ℝ) := by
        have : dist Y 0 < (1 / 4 : ℝ) := hY
        simpa [dist_zero_right] using this.le
      exact articleSectionTwoAuxiliaryAmbientOmega_eq_one_of_norm_le_quarter hnorm
    exact contDiffAt_const.congr_of_eventuallyEq he
  · change ContDiffAt ℝ ∞
      (articleSectionTwoAuxiliaryAmbientOmegaProfile ∘ fun Y : Ambient => ‖Y‖) X
    exact articleSectionTwoAuxiliaryAmbientOmegaProfile_contDiffAt.comp X
      (contDiffAt_norm ℝ hX)

theorem articleSectionTwoAuxiliaryAmbientOmegaProfile_sq_hasDerivAt
    {r : ℝ} (hlo : 1 ≤ r) (hhi : r < 2) :
    HasDerivAt (fun s => articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2)
      (-2 * r⁻¹ ^ 3) r := by
  have hrpos : 0 < r := by linarith
  let δ := min (r - (1 / 2 : ℝ)) (2 - r)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδlo : δ ≤ r - (1 / 2 : ℝ) := min_le_left _ _
  have hδhi : δ ≤ 2 - r := min_le_right _ _
  have heq : articleSectionTwoAuxiliaryAmbientOmegaProfile =ᶠ[𝓝 r]
      (fun s : ℝ => s⁻¹) := by
    filter_upwards [Metric.ball_mem_nhds r hδ] with s hs
    have hsrad : |s - r| < δ := by
      simpa [Real.dist_eq] using hs
    rw [abs_sub_lt_iff] at hsrad
    have hslo : (1 / 2 : ℝ) ≤ s := by linarith
    have hshi : s ≤ 2 := by linarith
    calc
      articleSectionTwoAuxiliaryAmbientOmegaProfile s =
          articleSectionTwoAuxiliaryOmegaProfile s :=
        articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_sectionTwo_of_half_le hslo
      _ = s⁻¹ := articleSectionTwoAuxiliaryOmegaProfile_eq_inv_of_le_two
        (by linarith) hshi
  have heqSq : (fun s : ℝ => s⁻¹ ^ 2) =ᶠ[𝓝 r]
      (fun s => articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2) := by
    filter_upwards [heq] with s hs
    rw [hs]
  have hd : HasDerivAt (fun s : ℝ => s⁻¹ ^ 2) (-2 * r⁻¹ ^ 3) r := by
    convert (hasDerivAt_inv hrpos.ne').pow 2 using 1
    all_goals
      first
      | rfl
      | (norm_num; field_simp [hrpos.ne'])
  exact hd.congr_of_eventuallyEq heqSq.symm


/-- The radial derivative of the exact conformal factor, valid at every
nonzero ambient point, including the transition annulus and the flat outer
region. -/
theorem articleSectionTwoAuxiliaryAmbientOmega_sq_mvfderiv_of_ne
    (p v : Ambient) (hp : p ≠ 0) :
    mvfderiv I₃ (fun q => articleSectionTwoAuxiliaryAmbientOmega q ^ 2) p v =
      (deriv (fun r : ℝ =>
        articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖ / ‖p‖) *
          inner ℝ p v := by
  have hρ := articleSectionTwoAuxiliaryAmbientOmegaProfile_sq_contDiff
  have hρ' : HasDerivAt
      (fun r : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2)
      (deriv (fun r : ℝ =>
        articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖) ‖p‖ :=
    ((hρ.contDiffAt (x := ‖p‖)).differentiableAt (by simp)).hasDerivAt
  have hFraw := RadialNormHessian.radial_derivative hp hρ'
  have hF : HasFDerivAt
      (fun q : Ambient => articleSectionTwoAuxiliaryAmbientOmega q ^ 2)
      ((deriv (fun r : ℝ =>
        articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖ / ‖p‖) •
        innerSL ℝ p) p := by
    simpa only [articleSectionTwoAuxiliaryAmbientOmega] using hFraw
  have hd := hF.differentiableAt
  rw [ChartDeriv.mvfderiv_eq_fderiv I₃ hd.mdifferentiableAt]
  simp only [mfld_simps]
  rw [hF.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- The metric constructor for a positive smooth conformal multiplier on
Euclidean three-space.  It is kept separate from the cylinder profile so the
exact outer extension from the paper can be used without changing existing
collar calculations. -/
def articleAuxiliaryAmbientContMDiffRiemannianMetricOf
    (factor : Ambient → ℝ) (hfactor : ∀ p, 0 < factor p)
    (hfactorsmooth : ∀ p, ContDiffAt ℝ ∞ factor p) :
    Bundle.ContMDiffRiemannianMetric I₃ ∞ Ambient
      (fun x : Ambient => TangentSpace I₃ x) := by
  let g := riemannianMetricVectorSpace Ambient
  refine {
    inner := fun p => factor p ^ 2 • g.inner p
    symm := ?_
    pos := ?_
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro p v w
    simp only [smul_apply]
    rw [g.symm]
  · intro p v hv
    have ha : 0 < factor p := hfactor p
    rw [smul_apply]
    exact mul_pos (sq_pos_of_pos ha) (g.pos p v hv)
  · intro p
    let a := factor p
    have ha : 0 < a := hfactor p
    have hball : Bornology.IsVonNBounded ℝ
        {w : TangentSpace I₃ p | g.inner p w w < 1} := g.isVonNBounded p
    have hscaled : Bornology.IsVonNBounded ℝ
        ((a⁻¹ • (1 : TangentSpace I₃ p →L[ℝ] TangentSpace I₃ p)) ''
          {w : TangentSpace I₃ p | g.inner p w w < 1}) := hball.image _
    have hsubset :
        {v : TangentSpace I₃ p | factor p ^ 2 * g.inner p v v < 1} ⊆
        (a⁻¹ • (1 : TangentSpace I₃ p →L[ℝ] TangentSpace I₃ p)) ''
          {w : TangentSpace I₃ p | g.inner p w w < 1} := by
      intro v hv
      have hscaleValue : g.inner p (a • v) (a • v) =
          a ^ 2 * g.inner p v v := by
        calc
          g.inner p (a • v) (a • v) = a * g.inner p v (a • v) := by simp
          _ = a * (a * g.inner p v v) := by simp
          _ = a ^ 2 * g.inner p v v := by ring
      refine ⟨a • v, ?_, ?_⟩
      · change g.inner p (a • v) (a • v) < 1
        rw [hscaleValue]
        simpa [a] using hv
      · change a⁻¹ • (a • v) = v
        rw [← mul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    exact Bornology.IsVonNBounded.subset hsubset hscaled
  · intro p₀
    rw [Bundle.contMDiffAt_section]
    let g := riemannianMetricVectorSpace Ambient
    have hbase : ContMDiffAt I₃
        𝓘(ℝ, Ambient →L[ℝ] Ambient →L[ℝ] ℝ) ∞
        (fun p => (trivializationAt (Ambient →L[ℝ] Ambient →L[ℝ] ℝ)
          (fun q : Ambient => TangentSpace I₃ q →L[ℝ]
            TangentSpace I₃ q →L[ℝ] ℝ) p₀ ⟨p, g.inner p⟩).2) p₀ := by
      exact (Bundle.contMDiffAt_section p₀).mp
        ((g.contMDiff.of_le (by norm_num)) p₀)
    have hscale : ContMDiffAt I₃ 𝓘(ℝ, ℝ) ∞
        (fun p => factor p ^ 2) p₀ := ((hfactorsmooth p₀).contMDiffAt).pow 2
    have hmul : ContMDiffAt I₃
        𝓘(ℝ, Ambient →L[ℝ] Ambient →L[ℝ] ℝ) ∞
        (fun p => factor p ^ 2 •
          (trivializationAt (Ambient →L[ℝ] Ambient →L[ℝ] ℝ)
            (fun q : Ambient => TangentSpace I₃ q →L[ℝ]
              TangentSpace I₃ q →L[ℝ] ℝ) p₀ ⟨p, g.inner p⟩).2) p₀ :=
      hscale.smul hbase
    apply hmul.congr_of_eventuallyEq
    filter_upwards [(trivializationAt (Ambient →L[ℝ] Ambient →L[ℝ] ℝ)
      (fun q : Ambient => TangentSpace I₃ q →L[ℝ]
        TangentSpace I₃ q →L[ℝ] ℝ) p₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p₀)] with p hp
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have hcoord :
        ContinuousLinearMap.inCoordinates Ambient (TangentSpace I₃)
          (Ambient →L[ℝ] ℝ) (fun x ↦ TangentSpace I₃ x →L[ℝ] ℝ)
          p₀ p p₀ p (factor p ^ 2 • g.inner p) =
        factor p ^ 2 • ContinuousLinearMap.inCoordinates Ambient (TangentSpace I₃)
          (Ambient →L[ℝ] ℝ) (fun x ↦ TangentSpace I₃ x →L[ℝ] ℝ)
          p₀ p p₀ p (g.inner p) := by
      simp [ContinuousLinearMap.inCoordinates]
    simpa only [hom_trivializationAt_apply, smul_apply] using
      congrArg (fun L : Ambient →L[ℝ] Ambient →L[ℝ] ℝ => L v w) hcoord

/-- The genuine smooth ambient Riemannian metric with the paper's exact
Section 2 outer cutoff, on the full exterior `|X|≥1`. -/
def articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric :=
  articleAuxiliaryAmbientContMDiffRiemannianMetricOf
    articleSectionTwoAuxiliaryAmbientOmega
    articleSectionTwoAuxiliaryAmbientOmega_pos
    articleSectionTwoAuxiliaryAmbientOmega_contDiffAt

theorem articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric_inner_apply
    (X v w : Ambient) :
    articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.inner X v w =
      articleSectionTwoAuxiliaryAmbientOmega X ^ 2 * inner ℝ v w := by
  change articleSectionTwoAuxiliaryAmbientOmega X ^ 2 * inner ℝ v w = _
  rfl


/-- On every point of the exterior collar, the squared smooth extension has
the derivative of `r⁻²`. The equality is local because the transition is
identically one on an open neighborhood of every radius at least one. -/
theorem articleAuxiliaryAmbientOmegaProfile_sq_hasDerivAt {r : ℝ}
    (hr : 1 ≤ r) :
    HasDerivAt (fun s => articleAuxiliaryAmbientOmegaProfile s ^ 2)
      (-2 * r⁻¹ ^ 3) r := by
  have hrpos : 0 < r := by linarith
  have hrad : 0 < r - (1 / 2 : ℝ) := by linarith
  have heq : articleAuxiliaryAmbientOmegaProfile =ᶠ[𝓝 r]
      (fun s : ℝ => s⁻¹) := by
    filter_upwards [Metric.ball_mem_nhds r hrad] with s hs
    have hsrad : |s - r| < r - (1 / 2 : ℝ) := by
      simpa [Real.dist_eq] using hs
    have hslo : (1 / 2 : ℝ) ≤ s := by
      rw [abs_sub_lt_iff] at hsrad
      linarith
    exact articleAuxiliaryAmbientOmegaProfile_eq_inv_of_half hslo
  have heqSq : (fun s : ℝ => s⁻¹ ^ 2) =ᶠ[𝓝 r]
      (fun s => articleAuxiliaryAmbientOmegaProfile s ^ 2) := by
    filter_upwards [heq] with s hs
    rw [hs]
  have hd : HasDerivAt (fun s : ℝ => s⁻¹ ^ 2) (-2 * r⁻¹ ^ 3) r := by
    convert (hasDerivAt_inv hrpos.ne').pow 2 using 1
    all_goals
      first
      | rfl
      | (norm_num; field_simp [hrpos.ne'])
  exact hd.congr_of_eventuallyEq heqSq.symm

/-- Directional derivative of the actual ambient conformal multiplier in
the source collar. -/
theorem articleAuxiliaryAmbientOmega_sq_mvfderiv (p v : Ambient)
    (hp : 1 ≤ ‖p‖) :
    mvfderiv I₃ (fun q => articleAuxiliaryAmbientOmega q ^ 2) p v =
      -2 * ‖p‖⁻¹ ^ 4 * inner ℝ p v := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    norm_num at hp
  have hrpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have hρ := articleAuxiliaryAmbientOmegaProfile_sq_hasDerivAt hp
  have hFraw := RadialNormHessian.radial_derivative hp0 hρ
  have hF : HasFDerivAt
      (fun q : Ambient => articleAuxiliaryAmbientOmega q ^ 2)
      ((-2 * ‖p‖⁻¹ ^ 3 / ‖p‖) • innerSL ℝ p) p := by
    simpa only [articleAuxiliaryAmbientOmega] using hFraw
  have hd := hF.differentiableAt
  rw [ChartDeriv.mvfderiv_eq_fderiv I₃ hd.mdifferentiableAt]
  simp only [mfld_simps]
  rw [hF.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hc : -2 * ‖p‖⁻¹ ^ 4 =
      (-2 * ‖p‖⁻¹ ^ 3 / ‖p‖) := by
    field_simp [ne_of_gt hrpos]
  rw [hc]


/-- The auxiliary conformal tensor as a genuine smooth ambient Riemannian
metric. Its carrier is all of Euclidean three-space; the coefficient agrees
with the article tensor on the full source collar. -/
def articleAuxiliaryAmbientContMDiffRiemannianMetric :
    Bundle.ContMDiffRiemannianMetric I₃ ∞ Ambient
      (fun x : Ambient => TangentSpace I₃ x) := by
  let g := riemannianMetricVectorSpace Ambient
  refine {
    inner := fun p => articleAuxiliaryAmbientOmega p ^ 2 • g.inner p
    symm := ?_
    pos := ?_
    isVonNBounded := ?_
    contMDiff := ?_ }
  · intro p v w
    simp only [smul_apply]
    rw [g.symm]
  · intro p v hv
    have ha : 0 < articleAuxiliaryAmbientOmega p :=
      articleAuxiliaryAmbientOmega_pos p
    rw [smul_apply]
    exact mul_pos (sq_pos_of_pos ha) (g.pos p v hv)
  · intro p
    let a := articleAuxiliaryAmbientOmega p
    have ha : 0 < a := articleAuxiliaryAmbientOmega_pos p
    have hball : Bornology.IsVonNBounded ℝ
        {w : TangentSpace I₃ p | g.inner p w w < 1} := g.isVonNBounded p
    have hscaled : Bornology.IsVonNBounded ℝ
        ((a⁻¹ • (1 : TangentSpace I₃ p →L[ℝ] TangentSpace I₃ p)) ''
          {w : TangentSpace I₃ p | g.inner p w w < 1}) := hball.image _
    have hsubset :
        {v : TangentSpace I₃ p | articleAuxiliaryAmbientOmega p ^ 2 *
          g.inner p v v < 1} ⊆
        (a⁻¹ • (1 : TangentSpace I₃ p →L[ℝ] TangentSpace I₃ p)) ''
          {w : TangentSpace I₃ p | g.inner p w w < 1} := by
      intro v hv
      have hscaleValue : g.inner p (a • v) (a • v) =
          a ^ 2 * g.inner p v v := by
        calc
          g.inner p (a • v) (a • v) = a * g.inner p v (a • v) := by simp
          _ = a * (a * g.inner p v v) := by simp
          _ = a ^ 2 * g.inner p v v := by ring
      refine ⟨a • v, ?_, ?_⟩
      · change g.inner p (a • v) (a • v) < 1
        rw [hscaleValue]
        simpa [a] using hv
      · change a⁻¹ • (a • v) = v
        rw [← mul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    exact Bornology.IsVonNBounded.subset hsubset hscaled
  · intro p₀
    rw [Bundle.contMDiffAt_section]
    let g := riemannianMetricVectorSpace Ambient
    have hbase : ContMDiffAt I₃
        𝓘(ℝ, Ambient →L[ℝ] Ambient →L[ℝ] ℝ) ∞
        (fun p => (trivializationAt (Ambient →L[ℝ] Ambient →L[ℝ] ℝ)
          (fun q : Ambient => TangentSpace I₃ q →L[ℝ]
            TangentSpace I₃ q →L[ℝ] ℝ) p₀ ⟨p, g.inner p⟩).2) p₀ := by
      exact (Bundle.contMDiffAt_section p₀).mp
        ((g.contMDiff.of_le (by norm_num)) p₀)
    have hscale : ContMDiffAt I₃ 𝓘(ℝ, ℝ) ∞
        (fun p => articleAuxiliaryAmbientOmega p ^ 2) p₀ :=
      ((articleAuxiliaryAmbientOmega_contDiffAt p₀).contMDiffAt).pow 2
    have hmul : ContMDiffAt I₃
        𝓘(ℝ, Ambient →L[ℝ] Ambient →L[ℝ] ℝ) ∞
        (fun p => articleAuxiliaryAmbientOmega p ^ 2 •
          (trivializationAt (Ambient →L[ℝ] Ambient →L[ℝ] ℝ)
            (fun q : Ambient => TangentSpace I₃ q →L[ℝ]
              TangentSpace I₃ q →L[ℝ] ℝ) p₀ ⟨p, g.inner p⟩).2) p₀ :=
      hscale.smul hbase
    apply hmul.congr_of_eventuallyEq
    filter_upwards [(trivializationAt (Ambient →L[ℝ] Ambient →L[ℝ] ℝ)
      (fun q : Ambient => TangentSpace I₃ q →L[ℝ]
        TangentSpace I₃ q →L[ℝ] ℝ) p₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p₀)] with p hp
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have hcoord :
        ContinuousLinearMap.inCoordinates Ambient (TangentSpace I₃)
          (Ambient →L[ℝ] ℝ) (fun x ↦ TangentSpace I₃ x →L[ℝ] ℝ)
          p₀ p p₀ p (articleAuxiliaryAmbientOmega p ^ 2 • g.inner p) =
        articleAuxiliaryAmbientOmega p ^ 2 •
          ContinuousLinearMap.inCoordinates Ambient (TangentSpace I₃)
            (Ambient →L[ℝ] ℝ) (fun x ↦ TangentSpace I₃ x →L[ℝ] ℝ)
            p₀ p p₀ p (g.inner p) := by
      simp [ContinuousLinearMap.inCoordinates]
    simpa only [hom_trivializationAt_apply, smul_apply] using
      congrArg (fun L : Ambient →L[ℝ] Ambient →L[ℝ] ℝ => L v w) hcoord

local instance localInstance_3149c5e3_1 : RiemannianBundle (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleAuxiliaryAmbientContMDiffRiemannianMetric.toRiemannianMetric⟩

local instance localInstance_3149c5e3_2 : IsContinuousRiemannianBundle Ambient
    (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff.continuous,
    fun _ _ _ => rfl⟩

local instance localInstance_3149c5e3_3 : IsContMDiffRiemannianBundle I₃ 1 Ambient
    (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff.of_le (by norm_num),
    fun _ _ _ => rfl⟩

/-- Evaluation of the genuine ambient metric, expressed in the original
Euclidean tangent vectors. -/
theorem articleAuxiliaryAmbientContMDiffRiemannianMetric_inner_apply
    (X v w : Ambient) :
    articleAuxiliaryAmbientContMDiffRiemannianMetric.inner X v w =
      articleAuxiliaryAmbientOmega X ^ 2 * inner ℝ v w := by
  change articleAuxiliaryAmbientOmega X ^ 2 * inner ℝ v w = _
  rfl


/-- A constant ambient vector, regarded as a section of the actual tangent
bundle of the Euclidean chart. -/
def articleAuxiliaryAmbientConstantField (v : Ambient) :
    ∀ q : Ambient, TangentSpace I₃ q := fun _ => v

theorem articleAuxiliaryAmbientConstantField_mdifferentiableAt
    (p v : Ambient) :
    MDifferentiableAt I₃ (𝓘(ℝ, Ambient)).tangent
      (T% (articleAuxiliaryAmbientConstantField v)) p := by
  have h : ContMDiffAt I₃ (𝓘(ℝ, Ambient)).tangent 1
      (fun q : Ambient =>
        (⟨q, v⟩ : TangentBundle I₃ Ambient)) p := by
    exact (contMDiffAt_vectorSpace_iff_contDiffAt
      (𝕜 := ℝ) (E := Ambient) (V := fun _ => v)).mpr contDiffAt_const
  have heq : (fun q : Ambient =>
      (⟨q, v⟩ : TangentBundle I₃ Ambient)) =
        T% (articleAuxiliaryAmbientConstantField v) := by
    funext q
    rfl
  rw [← heq]
  exact h.mdifferentiableAt one_ne_zero

theorem articleAuxiliaryAmbientConstantField_bracket
    (p v w : Ambient) :
    mlieBracket I₃ (articleAuxiliaryAmbientConstantField v)
      (articleAuxiliaryAmbientConstantField w) p = 0 := by
  rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
  have hflat : lieBracketWithin ℝ (fun _ : Ambient => v)
      (fun _ : Ambient => w) Set.univ = 0 := by
    ext q
    simp [lieBracketWithin]
  change lieBracketWithin ℝ (fun _ : Ambient => v)
    (fun _ : Ambient => w) Set.univ p = 0
  exact congrFun hflat p

theorem articleAuxiliaryAmbientConstantField_pairing_mvfderiv
    (p a b : Ambient) (d : TangentSpace I₃ p) (hp : 1 ≤ ‖p‖) :
    mvfderiv I₃
        (fun q => inner ℝ (articleAuxiliaryAmbientConstantField a q)
          (articleAuxiliaryAmbientConstantField b q)) p d =
      -2 * ‖p‖⁻¹ ^ 4 *
        inner ℝ p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p d) * inner ℝ a b := by
  have hΩ : MDifferentiableAt I₃ 𝓘(ℝ, ℝ)
      (fun q => articleAuxiliaryAmbientOmega q ^ 2) p := by
    exact (((articleAuxiliaryAmbientOmega_contDiffAt p).contMDiffAt).pow 2)
      |>.mdifferentiableAt (by norm_num)
  have hconst : MDifferentiableAt I₃ 𝓘(ℝ, ℝ)
      (fun _ : Ambient => inner ℝ a b) p := mdifferentiableAt_const
  have hfun : (fun q => inner ℝ
      (articleAuxiliaryAmbientConstantField a q)
      (articleAuxiliaryAmbientConstantField b q)) =
      (fun q => articleAuxiliaryAmbientOmega q ^ 2) *
        (fun _ : Ambient => inner ℝ a b) := by
    funext q
    change articleAuxiliaryAmbientContMDiffRiemannianMetric.inner q a b = _
    exact articleAuxiliaryAmbientContMDiffRiemannianMetric_inner_apply q a b
  rw [hfun]
  change mvfderiv I₃
      ((fun q => articleAuxiliaryAmbientOmega q ^ 2) *
        (fun _ : Ambient => inner ℝ a b)) p d = _
  rw [mvfderiv_mul hΩ hconst]
  simp only [mvfderiv_const, smul_zero, zero_add, smul_apply]
  have hΩd := articleAuxiliaryAmbientOmega_sq_mvfderiv p d hp
  have hΩd' : mvfderiv I₃
      (fun q => articleAuxiliaryAmbientOmega q ^ 2) p d =
      -2 * ‖p‖⁻¹ ^ 4 *
        inner ℝ p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p d) := by
    simpa [NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hΩd
  change inner ℝ a b * mvfderiv I₃
    (fun q => articleAuxiliaryAmbientOmega q ^ 2) p d = _
  rw [hΩd']
  ring

/-- The Koszul pairing formula for the actual auxiliary Levi--Civita
connection on constant ambient fields. The tangent directions and test vector
are identified with Euclidean vectors by `fromTangentSpace`; the coefficient
is derived from the genuine metric and its radial derivative. -/
theorem articleAuxiliaryAmbientConnection_constant_fields_pairing
    (p v w z : Ambient) (hp : 1 ≤ ‖p‖) :
    inner ℝ
        (RiemannianLeviCivita.connection (M := Ambient) I₃
          (articleAuxiliaryAmbientConstantField w) p
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z) =
      -‖p‖⁻¹ ^ 4 *
        (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
          inner ℝ v w * inner ℝ p z) := by
  have hv : articleAuxiliaryAmbientConstantField v p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v := by rfl
  have hw : articleAuxiliaryAmbientConstantField w p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w := by rfl
  have hz : articleAuxiliaryAmbientConstantField z p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z := by rfl
  have hK := RiemannianLocalIsometryConnection.koszul I₃
    (articleAuxiliaryAmbientConstantField v)
    (articleAuxiliaryAmbientConstantField w)
    (articleAuxiliaryAmbientConstantField z) p
    (articleAuxiliaryAmbientConstantField_mdifferentiableAt p v)
    (articleAuxiliaryAmbientConstantField_mdifferentiableAt p w)
    (articleAuxiliaryAmbientConstantField_mdifferentiableAt p z)
  rw [articleAuxiliaryAmbientConstantField_bracket,
    articleAuxiliaryAmbientConstantField_bracket,
    articleAuxiliaryAmbientConstantField_bracket,
    articleAuxiliaryAmbientConstantField_pairing_mvfderiv p w z
      (articleAuxiliaryAmbientConstantField v p) hp,
    articleAuxiliaryAmbientConstantField_pairing_mvfderiv p v z
      (articleAuxiliaryAmbientConstantField w p) hp,
    articleAuxiliaryAmbientConstantField_pairing_mvfderiv p v w
      (articleAuxiliaryAmbientConstantField z p) hp] at hK
  rw [hv, hw, hz] at hK
  simp [NormedSpace.fromTangentSpace] at hK
  have hK' : 2 * inner ℝ
      (RiemannianLeviCivita.connection (M := Ambient) I₃
        (articleAuxiliaryAmbientConstantField w) p
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z) =
        -2 * ‖p‖⁻¹ ^ 4 *
          (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
            inner ℝ v w * inner ℝ p z) := by
    calc
      2 * inner ℝ
          (RiemannianLeviCivita.connection (M := Ambient) I₃
            (articleAuxiliaryAmbientConstantField w) p
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z) = _ := hK
      _ = -2 * ‖p‖⁻¹ ^ 4 *
          (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
            inner ℝ v w * inner ℝ p z) := by ring
  nlinarith [hK']

/-- Vector-valued conformal Christoffel formula for the genuine auxiliary
Levi--Civita connection on the collar. The result is expressed through the
explicit tangent-space identification, so the vector on the right is an
ambient Euclidean vector. -/
theorem articleAuxiliaryAmbientConnection_constant_fields_vector
    (p v w : Ambient) (hp : 1 ≤ ‖p‖) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p
        (RiemannianLeviCivita.connection (M := Ambient) I₃
          (articleAuxiliaryAmbientConstantField w) p
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v)) =
      -‖p‖⁻¹ ^ 2 •
        (inner ℝ p v • w + inner ℝ p w • v - inner ℝ v w • p) := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) p
  let C : TangentSpace I₃ p := RiemannianLeviCivita.connection (M := Ambient) I₃
    (articleAuxiliaryAmbientConstantField w) p (e.symm v)
  let T : Ambient := -‖p‖⁻¹ ^ 2 •
    (inner ℝ p v • w + inner ℝ p w • v - inner ℝ v w • p)
  have hΩ : articleAuxiliaryAmbientOmega p = ‖p‖⁻¹ := by
    change articleAuxiliaryAmbientOmegaProfile ‖p‖ = ‖p‖⁻¹
    exact articleAuxiliaryAmbientOmegaProfile_eq_inv_of_half (by linarith)
  have hmetric (a b : Ambient) :
      inner ℝ (e.symm a) (e.symm b) =
        articleAuxiliaryAmbientOmega p ^ 2 * inner ℝ a b := by
    change articleAuxiliaryAmbientContMDiffRiemannianMetric.inner p
      (e.symm a) (e.symm b) = _
    rw [articleAuxiliaryAmbientContMDiffRiemannianMetric_inner_apply]
    rfl
  have hpair (z : Ambient) : inner ℝ (e C) z = inner ℝ T z := by
    have hkoszul := articleAuxiliaryAmbientConnection_constant_fields_pairing
      p v w z hp
    have hsource : articleAuxiliaryAmbientOmega p ^ 2 * inner ℝ (e C) z =
        -‖p‖⁻¹ ^ 4 *
          (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
            inner ℝ v w * inner ℝ p z) := by
      calc
        articleAuxiliaryAmbientOmega p ^ 2 * inner ℝ (e C) z =
            inner ℝ (e.symm (e C)) (e.symm z) := (hmetric (e C) z).symm
        _ = _ := by simpa [e, C] using hkoszul
    have htarget : articleAuxiliaryAmbientOmega p ^ 2 * inner ℝ T z =
        -‖p‖⁻¹ ^ 4 *
          (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
            inner ℝ v w * inner ℝ p z) := by
      rw [hΩ]
      simp only [T, inner_sub_left, inner_add_left,
        inner_smul_left, starRingEnd_apply, star_trivial]
      ring
    have hΩsq : articleAuxiliaryAmbientOmega p ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 (ne_of_gt (articleAuxiliaryAmbientOmega_pos p))
    exact (mul_left_cancel₀ hΩsq (hsource.trans htarget.symm))
  apply e.injective
  have hdiff (z : Ambient) : inner ℝ (e C - T) z = 0 := by
    rw [inner_sub_left, hpair z]
    simp
  have hself := hdiff (e C - T)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

section ExactSectionTwoAmbientConnection

local instance articleSectionTwoAmbientRiemannianBundle :
    RiemannianBundle (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.toRiemannianMetric⟩
local instance articleSectionTwoAmbientContinuousRiemannianBundle :
    IsContinuousRiemannianBundle Ambient
      (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff.continuous,
    fun _ _ _ => rfl⟩
local instance articleSectionTwoAmbientSmoothRiemannianBundle :
    IsContMDiffRiemannianBundle I₃ 1 Ambient
      (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff.of_le
      (by norm_num),
    fun _ _ _ => rfl⟩


theorem articleSectionTwoAuxiliaryAmbientConstantField_pairing_mvfderiv_of_ne
    (p a b : Ambient) (d : TangentSpace I₃ p) (hp : p ≠ 0) :
    mvfderiv I₃
        (fun q => inner ℝ (articleAuxiliaryAmbientConstantField a q)
          (articleAuxiliaryAmbientConstantField b q)) p d =
      (deriv (fun r : ℝ =>
        articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖ / ‖p‖) *
        inner ℝ p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p d) * inner ℝ a b := by
  have hOmega : MDifferentiableAt I₃ 𝓘(ℝ, ℝ)
      (fun q => articleSectionTwoAuxiliaryAmbientOmega q ^ 2) p := by
    exact (((articleSectionTwoAuxiliaryAmbientOmega_contDiffAt p).contMDiffAt).pow 2)
      |>.mdifferentiableAt (by norm_num)
  have hconst : MDifferentiableAt I₃ 𝓘(ℝ, ℝ)
      (fun _ : Ambient => inner ℝ a b) p := mdifferentiableAt_const
  have hfun : (fun q => inner ℝ
      (articleAuxiliaryAmbientConstantField a q)
      (articleAuxiliaryAmbientConstantField b q)) =
      (fun q => articleSectionTwoAuxiliaryAmbientOmega q ^ 2) *
        (fun _ : Ambient => inner ℝ a b) := by
    funext q
    change articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.inner q a b = _
    exact articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric_inner_apply q a b
  rw [hfun]
  change mvfderiv I₃
      ((fun q => articleSectionTwoAuxiliaryAmbientOmega q ^ 2) *
        (fun _ : Ambient => inner ℝ a b)) p d = _
  rw [mvfderiv_mul hOmega hconst]
  simp only [mvfderiv_const, smul_zero, zero_add, smul_apply]
  have hOmegaD := articleSectionTwoAuxiliaryAmbientOmega_sq_mvfderiv_of_ne
    p d hp
  have hOmegaD' : mvfderiv I₃
      (fun q => articleSectionTwoAuxiliaryAmbientOmega q ^ 2) p d =
      (deriv (fun r : ℝ =>
        articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖ / ‖p‖) *
        inner ℝ p (NormedSpace.fromTangentSpace (𝕜 := ℝ) p d) := by
    simpa [NormedSpace.fromTangentSpace, tangentSpaceCastModel] using hOmegaD
  change inner ℝ a b * mvfderiv I₃
    (fun q => articleSectionTwoAuxiliaryAmbientOmega q ^ 2) p d = _
  rw [hOmegaD']
  ring


/-- Koszul pairing for the exact Section 2 metric at every nonzero ambient
point. The derivative is that of the pinned profile itself, so this formula
also covers the transition annulus and the Euclidean outer region. -/
theorem articleSectionTwoAuxiliaryAmbientConnection_constant_fields_pairing_of_ne
    (p v w z : Ambient) (hp : p ≠ 0) :
    inner ℝ
        (RiemannianLeviCivita.connection (M := Ambient) I₃
          (articleAuxiliaryAmbientConstantField w) p
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z) =
      (deriv (fun r : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2)
        ‖p‖ / (2 * ‖p‖)) *
        (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
          inner ℝ v w * inner ℝ p z) := by
  have hv : articleAuxiliaryAmbientConstantField v p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v := by rfl
  have hw : articleAuxiliaryAmbientConstantField w p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm w := by rfl
  have hz : articleAuxiliaryAmbientConstantField z p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z := by rfl
  have hK := RiemannianLocalIsometryConnection.koszul I₃
    (articleAuxiliaryAmbientConstantField v)
    (articleAuxiliaryAmbientConstantField w)
    (articleAuxiliaryAmbientConstantField z) p
    (articleAuxiliaryAmbientConstantField_mdifferentiableAt p v)
    (articleAuxiliaryAmbientConstantField_mdifferentiableAt p w)
    (articleAuxiliaryAmbientConstantField_mdifferentiableAt p z)
  rw [articleAuxiliaryAmbientConstantField_bracket,
    articleAuxiliaryAmbientConstantField_bracket,
    articleAuxiliaryAmbientConstantField_bracket,
    articleSectionTwoAuxiliaryAmbientConstantField_pairing_mvfderiv_of_ne p w z
      (articleAuxiliaryAmbientConstantField v p) hp,
    articleSectionTwoAuxiliaryAmbientConstantField_pairing_mvfderiv_of_ne p v z
      (articleAuxiliaryAmbientConstantField w p) hp,
    articleSectionTwoAuxiliaryAmbientConstantField_pairing_mvfderiv_of_ne p v w
      (articleAuxiliaryAmbientConstantField z p) hp] at hK
  rw [hv, hw, hz] at hK
  simp [NormedSpace.fromTangentSpace] at hK
  let d := deriv (fun r : ℝ =>
    articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖ / ‖p‖
  have hpnorm : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hK' : 2 * inner ℝ
      (RiemannianLeviCivita.connection (M := Ambient) I₃
        (articleAuxiliaryAmbientConstantField w) p
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z) =
        d * (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
          inner ℝ v w * inner ℝ p z) := by
    calc
      2 * inner ℝ
          (RiemannianLeviCivita.connection (M := Ambient) I₃
            (articleAuxiliaryAmbientConstantField w) p
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z) = _ := hK
      _ = d * (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
          inner ℝ v w * inner ℝ p z) := by ring
  calc
    inner ℝ
        (RiemannianLeviCivita.connection (M := Ambient) I₃
          (articleAuxiliaryAmbientConstantField w) p
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z) =
      (2 * inner ℝ
        (RiemannianLeviCivita.connection (M := Ambient) I₃
          (articleAuxiliaryAmbientConstantField w) p
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z)) / 2 := by ring
    _ = (d * (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
          inner ℝ v w * inner ℝ p z)) / 2 := by rw [hK']
    _ = (deriv (fun r : ℝ =>
          articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖ /
          (2 * ‖p‖)) *
          (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
            inner ℝ v w * inner ℝ p z) := by
        dsimp [d]
        field_simp [hpnorm]

/-- The exact conformal Christoffel action for the pinned metric at every
nonzero point, obtained from its Koszul pairing and its own radial derivative. -/
theorem articleSectionTwoAuxiliaryAmbientConnection_constant_fields_vector_of_ne
    (p v w : Ambient) (hp : p ≠ 0) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) p
        (RiemannianLeviCivita.connection (M := Ambient) I₃
          (articleAuxiliaryAmbientConstantField w) p
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm v)) =
      (deriv (fun r : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2)
        ‖p‖ / (2 * articleSectionTwoAuxiliaryAmbientOmega p ^ 2 * ‖p‖)) •
        (inner ℝ p v • w + inner ℝ p w • v - inner ℝ v w • p) := by
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) p
  let C : TangentSpace I₃ p := RiemannianLeviCivita.connection (M := Ambient) I₃
    (articleAuxiliaryAmbientConstantField w) p (e.symm v)
  let coeff := deriv (fun r : ℝ =>
    articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖ /
      (2 * articleSectionTwoAuxiliaryAmbientOmega p ^ 2 * ‖p‖)
  let T : Ambient := coeff •
    (inner ℝ p v • w + inner ℝ p w • v - inner ℝ v w • p)
  have hmetric (a b : Ambient) :
      inner ℝ (e.symm a) (e.symm b) =
        articleSectionTwoAuxiliaryAmbientOmega p ^ 2 * inner ℝ a b := by
    change articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.inner p
      (e.symm a) (e.symm b) = _
    rw [articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric_inner_apply]
    rfl
  have hpair (z : Ambient) : inner ℝ (e C) z = inner ℝ T z := by
    have hkoszul :=
      articleSectionTwoAuxiliaryAmbientConnection_constant_fields_pairing_of_ne
        p v w z hp
    have hsource : articleSectionTwoAuxiliaryAmbientOmega p ^ 2 *
        inner ℝ (e C) z =
        (deriv (fun r : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2)
          ‖p‖ / (2 * ‖p‖)) *
          (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
            inner ℝ v w * inner ℝ p z) := by
      calc
        articleSectionTwoAuxiliaryAmbientOmega p ^ 2 * inner ℝ (e C) z =
            inner ℝ (e.symm (e C)) (e.symm z) := (hmetric (e C) z).symm
        _ = _ := by simpa [e, C] using hkoszul
    have htarget : articleSectionTwoAuxiliaryAmbientOmega p ^ 2 *
        inner ℝ T z =
        (deriv (fun r : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2)
          ‖p‖ / (2 * ‖p‖)) *
          (inner ℝ p v * inner ℝ w z + inner ℝ p w * inner ℝ v z -
            inner ℝ v w * inner ℝ p z) := by
      have hpnorm : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
      have hOmega : articleSectionTwoAuxiliaryAmbientOmega p ≠ 0 :=
        (articleSectionTwoAuxiliaryAmbientOmega_pos p).ne'
      simp only [T, coeff, inner_sub_left, inner_add_left,
        inner_smul_left, starRingEnd_apply, star_trivial]
      field_simp [hpnorm, hOmega]
    have hOmegaSq : articleSectionTwoAuxiliaryAmbientOmega p ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ne_of_gt (articleSectionTwoAuxiliaryAmbientOmega_pos p))
    exact (mul_left_cancel₀ hOmegaSq (hsource.trans htarget.symm))
  apply e.injective
  have hdiff (z : Ambient) : inner ℝ (e C - T) z = 0 := by
    rw [inner_sub_left, hpair z]
    simp
  have hself := hdiff (e C - T)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

end ExactSectionTwoAmbientConnection

end SteklovLean.Realization.Finite



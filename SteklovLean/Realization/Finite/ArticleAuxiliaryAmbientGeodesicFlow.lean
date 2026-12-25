module

public import SteklovLean.Realization.Finite.ArticleAuxiliaryAmbientMetric
public import SteklovLean.RiemannianSmoothChristoffel
public import SteklovLean.SmoothFieldOpenFlow

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.ClosableManifold
end SteklovLean.ClosableManifold

@[expose] public section

open Bundle Manifold Set Metric SteklovLean.ClosableManifold
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology
namespace SteklovLean.Realization.Finite
noncomputable section
local notation "Ambient" => ExteriorAmbient
local notation "I₃" => 𝓘(ℝ, Ambient)
local instance articleAuxiliaryAmbientGeodesicPhaseCompleteSpace :
    CompleteSpace (Ambient × Ambient) := FiniteDimensional.complete ℝ _

local instance articleAmbientGeodesicRiemannianBundle : RiemannianBundle (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleAuxiliaryAmbientContMDiffRiemannianMetric.toRiemannianMetric⟩
local instance articleAmbientGeodesicContinuousRiemannianBundle : IsContinuousRiemannianBundle Ambient
    (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff.continuous,
    fun _ _ _ => rfl⟩
local instance articleAmbientGeodesicSmoothRiemannianBundle : IsContMDiffRiemannianBundle I₃ ∞ Ambient
    (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff,
    fun _ _ _ => rfl⟩

def articleAuxiliaryAmbientGeodesicDomain : Set (Ambient × Ambient) :=
  {q | q.1 ≠ 0}

/-- The explicit position/velocity spray obtained by substituting the
conformal collar Christoffel symbols in the geodesic equation. -/
def articleAuxiliaryAmbientGeodesicSpray (q : Ambient × Ambient) : Ambient × Ambient :=
  (q.2, (inner ℝ q.1 q.1)⁻¹ •
    (((2 : ℝ) * inner ℝ q.1 q.2) • q.2 - inner ℝ q.2 q.2 • q.1))

theorem articleAuxiliaryAmbientGeodesicDomain_isOpen :
    IsOpen articleAuxiliaryAmbientGeodesicDomain := by
  apply isOpen_compl_singleton.preimage
  exact continuous_fst

/-- The explicit spray is smooth wherever its position component is nonzero. -/
theorem articleAuxiliaryAmbientGeodesicSpray_contDiffOn :
    ContDiffOn ℝ ∞ articleAuxiliaryAmbientGeodesicSpray
      articleAuxiliaryAmbientGeodesicDomain := by
  have hpos : ContDiff ℝ ∞ (fun q : Ambient × Ambient => inner ℝ q.1 q.1) := by
    exact contDiff_inner.comp (contDiff_fst.prodMk contDiff_fst)
  have hinv : ContDiffOn ℝ ∞
      (fun q : Ambient × Ambient => (inner ℝ q.1 q.1)⁻¹)
      articleAuxiliaryAmbientGeodesicDomain := by
    apply hpos.contDiffOn.inv
    intro q hq
    exact (real_inner_self_pos.mpr hq).ne'
  have hcross : ContDiff ℝ ∞ (fun q : Ambient × Ambient => inner ℝ q.1 q.2) :=
    contDiff_inner.comp (contDiff_fst.prodMk contDiff_snd)
  have hvel : ContDiff ℝ ∞ (fun q : Ambient × Ambient => inner ℝ q.2 q.2) :=
    contDiff_inner.comp (contDiff_snd.prodMk contDiff_snd)
  have hv1 : ContDiff ℝ ∞ (fun q : Ambient × Ambient =>
      ((2 : ℝ) * inner ℝ q.1 q.2) • q.2) :=
    (contDiff_const.mul hcross).smul contDiff_snd
  have hv2 : ContDiff ℝ ∞ (fun q : Ambient × Ambient => inner ℝ q.2 q.2 • q.1) :=
    hvel.smul contDiff_fst
  have hv : ContDiff ℝ ∞ (fun q : Ambient × Ambient =>
      ((2 : ℝ) * inner ℝ q.1 q.2) • q.2 - inner ℝ q.2 q.2 • q.1) := hv1.sub hv2
  have hsecond := hinv.smul hv.contDiffOn
  exact contDiffOn_snd.prodMk hsecond


/-- The genuine auxiliary Levi--Civita Christoffel action in any ambient
self-chart, derived from the actual metric on the exterior collar. -/
theorem articleAuxiliaryAmbientConnection_chartChristoffel (c p v : Ambient) (hp : 1 ≤ ‖p‖) :
    RiemannianSmoothChristoffel.chartConnection I₃ c p v v =
      -‖p‖⁻¹ ^ 2 • (inner ℝ p v • v + inner ℝ p v • v - inner ℝ v v • p) := by
  let τ := trivializationAt Ambient (TangentSpace I₃) c
  have hpChart : p ∈ (chartAt Ambient c).source := by simp [chartAt_self_eq]
  have hchart := InducedLeviChristoffelTransition.chartChristoffel_apply_eq_connection
    (RiemannianLeviCivita.connection (M := Ambient) I₃) c p v v hpChart
  have hfield : InducedLeviChristoffelTransition.chartConstantField
      (I := I₃) c v = articleAuxiliaryAmbientConstantField v := by
    funext q
    change SteklovLean.chartFrameFib I₃ p q v = v
    simp [SteklovLean.chartFrameFib, SteklovLean.chartFrame,
      tangentCoordChange]
    rfl
  have hlin : τ.continuousLinearMapAt ℝ p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toContinuousLinearMap := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hpChart]
    simp [chartAt_self_eq, NormedSpace.fromTangentSpace]
    ext z
    rfl
  have hsym : τ.symmL ℝ p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap := by
    ext z
    have hz := Bundle.Trivialization.symmL_continuousLinearMapAt (R := ℝ) τ hpChart
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z)
    rw [hlin] at hz
    simpa using hz
  have hpoint : (extChartAt I₃ c).symm p = p := by simp [chartAt_self_eq]
  unfold RiemannianSmoothChristoffel.chartConnection
  rw [hpoint, hchart, hfield, hlin, hsym]
  simpa [NormedSpace.fromTangentSpace] using
    (articleAuxiliaryAmbientConnection_constant_fields_vector p v v hp)

/-- On the actual collar, the explicit spray is exactly the chart spray of
the genuine auxiliary Levi--Civita connection. -/
theorem articleAuxiliaryAmbientGeodesicSpray_eq_chartSpray
    (c p v : Ambient) (hp : 1 ≤ ‖p‖) :
    articleAuxiliaryAmbientGeodesicSpray (p, v) =
      RiemannianSmoothChristoffel.spray I₃ c (p, v) := by
  change (v, (inner ℝ p p)⁻¹ •
      (((2 : ℝ) * inner ℝ p v) • v - inner ℝ v v • p)) =
    (v, -RiemannianSmoothChristoffel.chartConnection I₃ c p v v)
  rw [articleAuxiliaryAmbientConnection_chartChristoffel c p v hp]
  refine Prod.ext rfl ?_
  have hr : 0 < ‖p‖ := by linarith
  have hne : ‖p‖ ≠ 0 := ne_of_gt hr
  rw [real_inner_self_eq_norm_sq p]
  have hinv : (‖p‖ ^ 2)⁻¹ = ‖p‖⁻¹ ^ 2 := by
    rw [pow_two]
    field_simp
  rw [hinv]
  simp only [neg_smul, neg_neg]
  module

section ExactSectionTwoGeodesicSpray

local instance articleSectionTwoGeodesicRiemannianBundle :
    RiemannianBundle (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.toRiemannianMetric⟩
local instance articleSectionTwoGeodesicContinuousRiemannianBundle :
    IsContinuousRiemannianBundle Ambient
      (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff.continuous,
    fun _ _ _ => rfl⟩
local instance articleSectionTwoGeodesicSmoothRiemannianBundle :
    IsContMDiffRiemannianBundle I₃ ∞ Ambient
      (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff,
    fun _ _ _ => rfl⟩

/-- Radial acceleration coefficient of geodesics for the article's exact
cutoff metric. It is `1/r^2` on the inverse-radius collar and vanishes on the
flat outer region. -/
def articleSectionTwoAuxiliaryAmbientGeodesicCoefficient (r : ℝ) : ℝ :=
  -deriv (fun s : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2) r /
    (2 * articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2 * r)

theorem articleSectionTwoAuxiliaryAmbientGeodesicCoefficient_contDiffAt
    {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ∞ articleSectionTwoAuxiliaryAmbientGeodesicCoefficient r := by
  have hderiv : ContDiff ℝ ∞ (deriv (fun s : ℝ =>
      articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2)) :=
    (contDiff_infty_iff_deriv.mp
      articleSectionTwoAuxiliaryAmbientOmegaProfile_sq_contDiff).2
  have hprofile := articleSectionTwoAuxiliaryAmbientOmegaProfile_contDiffAt (r := r)
  have hden : ContDiffAt ℝ ∞
      (fun s : ℝ => 2 * articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2 * s) r := by
    exact (contDiffAt_const.mul (hprofile.pow 2)).mul contDiffAt_id
  have hden0 : 2 * articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2 * r ≠ 0 := by
    have hpos : 0 < articleSectionTwoAuxiliaryAmbientOmegaProfile r := Real.exp_pos _
    positivity
  change ContDiffAt ℝ ∞
    (fun s : ℝ => -deriv
      (fun t : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile t ^ 2) s /
      (2 * articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2 * s)) r
  exact (hderiv.contDiffAt (x := r)).neg.div hden hden0

/-- The exact Section 2 metric is Euclidean on the strict outer region, so
its radial geodesic coefficient vanishes there. The strict inequality keeps
the derivative argument inside the open flat region. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicCoefficient_eq_zero_of_three_lt
    {r : ℝ} (hr : 3 < r) :
    articleSectionTwoAuxiliaryAmbientGeodesicCoefficient r = 0 := by
  have hlocal : (fun s : ℝ =>
      articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2) =ᶠ[𝓝 r]
        fun _ : ℝ => 1 := by
    filter_upwards [Metric.ball_mem_nhds r (by linarith : 0 < (r - 3) / 2)]
      with s hs
    have hs' : dist s r < (r - 3) / 2 := by
      simpa [Metric.mem_ball] using hs
    have hs3 : 3 ≤ s := by
      rw [dist_eq_norm] at hs'
      have hdiff : |s - r| < (r - 3) / 2 := by
        simpa [Real.norm_eq_abs] using hs'
      rw [abs_lt] at hdiff
      linarith
    rw [articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_three_le hs3]
    norm_num
  have hflat : HasDerivAt
      (fun s : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2) 0 r := by
    exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hlocal
  rw [articleSectionTwoAuxiliaryAmbientGeodesicCoefficient,
    hflat.deriv,
    articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_one_of_three_le hr.le]
  simp

/-- The exact position/velocity spray determined by the pinned Section 2
metric. Its natural ODE domain excludes the origin, where the article's
exterior carrier does not lie. -/
def articleSectionTwoAuxiliaryAmbientGeodesicSpray
    (q : Ambient × Ambient) : Ambient × Ambient :=
  (q.2, articleSectionTwoAuxiliaryAmbientGeodesicCoefficient ‖q.1‖ •
    (((2 : ℝ) * inner ℝ q.1 q.2) • q.2 - inner ℝ q.2 q.2 • q.1))

theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_contDiffOn :
    ContDiffOn ℝ ∞ articleSectionTwoAuxiliaryAmbientGeodesicSpray
      articleAuxiliaryAmbientGeodesicDomain := by
  have hcoeff : ContDiffOn ℝ ∞
      (fun q : Ambient × Ambient =>
        articleSectionTwoAuxiliaryAmbientGeodesicCoefficient ‖q.1‖)
      articleAuxiliaryAmbientGeodesicDomain := by
    intro q hq
    have hq0 : q.1 ≠ 0 := hq
    have hnorm : ContDiffAt ℝ ∞ (fun z : Ambient × Ambient => ‖z.1‖) q := by
      exact (contDiffAt_norm ℝ hq0).comp q contDiff_fst.contDiffAt
    exact ((articleSectionTwoAuxiliaryAmbientGeodesicCoefficient_contDiffAt
      (r := ‖q.1‖) (norm_ne_zero_iff.mpr hq0)).comp q hnorm).contDiffWithinAt
  have hcross : ContDiff ℝ ∞
      (fun q : Ambient × Ambient => inner ℝ q.1 q.2) :=
    contDiff_inner.comp (contDiff_fst.prodMk contDiff_snd)
  have hvel : ContDiff ℝ ∞
      (fun q : Ambient × Ambient => inner ℝ q.2 q.2) :=
    contDiff_inner.comp (contDiff_snd.prodMk contDiff_snd)
  have hv1 : ContDiff ℝ ∞ (fun q : Ambient × Ambient =>
      ((2 : ℝ) * inner ℝ q.1 q.2) • q.2) :=
    (contDiff_const.mul hcross).smul contDiff_snd
  have hv2 : ContDiff ℝ ∞ (fun q : Ambient × Ambient =>
      inner ℝ q.2 q.2 • q.1) := hvel.smul contDiff_fst
  have hbase : ContDiff ℝ ∞ (fun q : Ambient × Ambient =>
      ((2 : ℝ) * inner ℝ q.1 q.2) • q.2 - inner ℝ q.2 q.2 • q.1) :=
    hv1.sub hv2
  exact contDiffOn_snd.prodMk (hcoeff.smul hbase.contDiffOn)

/-- Two solutions of the exact Section 2 spray with the same nonzero initial
phase agree near time zero. The Lipschitz bound comes from the smooth pinned
spray on a compact ball in its genuine nonzero-position domain. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_solution_unique_nearby
    (q : Ambient × Ambient) (hq : q.1 ≠ 0) {f g : ℝ → Ambient × Ambient}
    {η : ℝ} (hη : 0 < η)
    (hf : ∀ t ∈ Metric.ball (0 : ℝ) η,
      HasDerivAt f (articleSectionTwoAuxiliaryAmbientGeodesicSpray (f t)) t)
    (hg : ∀ t ∈ Metric.ball (0 : ℝ) η,
      HasDerivAt g (articleSectionTwoAuxiliaryAmbientGeodesicSpray (g t)) t)
    (hf₀ : f 0 = q) (hg₀ : g 0 = q) :
    f =ᶠ[𝓝 (0 : ℝ)] g := by
  let r : ℝ := ‖q.1‖ / 2
  have hr : 0 < r := by
    dsimp [r]
    exact half_pos (norm_pos_iff.mpr hq)
  let K : Set (Ambient × Ambient) := Metric.closedBall q r
  have hKdomain : K ⊆ articleAuxiliaryAmbientGeodesicDomain := by
    intro z hz
    change z.1 ≠ 0
    intro hz0
    have hproj : ‖(z - q).1‖ ≤ ‖z - q‖ :=
      (norm_fst_le (x := z - q)).trans_eq (by simp)
    have hqnorm : ‖q.1‖ ≤ ‖z - q‖ := by
      rw [show (z - q).1 = -q.1 by simp [hz0]] at hproj
      simpa only [norm_neg] using hproj
    have hzdist : dist z q ≤ r := by
      simpa [K, Metric.mem_closedBall, dist_comm] using hz
    rw [dist_eq_norm] at hzdist
    dsimp [r] at hqnorm hzdist
    have hqpos : 0 < ‖q.1‖ := norm_pos_iff.mpr hq
    linarith
  have hsmooth : ContDiffOn ℝ 1 articleSectionTwoAuxiliaryAmbientGeodesicSpray K := by
    apply (articleSectionTwoAuxiliaryAmbientGeodesicSpray_contDiffOn.of_le
      (by norm_num)).mono
    exact hKdomain
  obtain ⟨L, hL⟩ := hsmooth.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall q r) (isCompact_closedBall q r)
  have hfcont : ContinuousAt f 0 :=
    (hf 0 (Metric.mem_ball_self hη)).continuousAt
  have hgcont : ContinuousAt g 0 :=
    (hg 0 (Metric.mem_ball_self hη)).continuousAt
  have hfK : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ K := by
    have hmem : Metric.closedBall q r ∈ 𝓝 q := Metric.closedBall_mem_nhds q hr
    have hmem' : Metric.closedBall q r ∈ 𝓝 (f 0) := by rw [hf₀]; exact hmem
    exact hfcont.eventually hmem'
  have hgK : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ K := by
    have hmem : Metric.closedBall q r ∈ 𝓝 q := Metric.closedBall_mem_nhds q hr
    have hmem' : Metric.closedBall q r ∈ 𝓝 (g 0) := by rw [hg₀]; exact hmem
    exact hgcont.eventually hmem'
  have htime : Metric.ball (0 : ℝ) η ∈ 𝓝 (0 : ℝ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη)
  have hfODE : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt f (articleSectionTwoAuxiliaryAmbientGeodesicSpray (f t)) t ∧ f t ∈ K := by
    filter_upwards [htime, hfK] with t ht htk
    exact ⟨hf t ht, htk⟩
  have hgODE : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt g (articleSectionTwoAuxiliaryAmbientGeodesicSpray (g t)) t ∧ g t ∈ K := by
    filter_upwards [htime, hgK] with t ht htk
    exact ⟨hg t ht, htk⟩
  have hLip : ∀ᶠ t in 𝓝 (0 : ℝ),
      LipschitzOnWith L articleSectionTwoAuxiliaryAmbientGeodesicSpray K :=
    Filter.Eventually.of_forall (fun _ => hL)
  exact ODE_solution_unique_of_eventually
    (v := fun _ z => articleSectionTwoAuxiliaryAmbientGeodesicSpray z)
    (s := fun _ => K) hLip hfODE hgODE (hf₀.trans hg₀.symm)

/-- Uniqueness extends across a common connected time interval: two exact
Section 2 spray trajectories with the same initial phase agree for every
time on which both are defined. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_solution_eq_on_interval
    (η : ℝ) (hη : 0 < η) (q : Ambient × Ambient) {f g : ℝ → Ambient × Ambient}
    (hfpos : ∀ t ∈ Metric.ball (0 : ℝ) η, (f t).1 ≠ 0)
    (hf : ∀ t ∈ Metric.ball (0 : ℝ) η,
      HasDerivAt f (articleSectionTwoAuxiliaryAmbientGeodesicSpray (f t)) t)
    (hg : ∀ t ∈ Metric.ball (0 : ℝ) η,
      HasDerivAt g (articleSectionTwoAuxiliaryAmbientGeodesicSpray (g t)) t)
    (hf₀ : f 0 = q) (hg₀ : g 0 = q) :
    ∀ t ∈ Metric.ball (0 : ℝ) η, f t = g t := by
  let I : Set ℝ := Set.Ioo (-η) η
  have hballToI (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) η) : t ∈ I := by
    have ht' : |t| < η := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    simpa [I, abs_lt] using ht'
  have hIToBall (t : ℝ) (ht : t ∈ I) : t ∈ Metric.ball (0 : ℝ) η := by
    have ht' : |t| < η := by simpa [I, abs_lt] using ht
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht'
  have hzero : (0 : ℝ) ∈ I := by
    change -η < 0 ∧ 0 < η
    exact ⟨by linarith, hη⟩
  let fI : I → Ambient × Ambient := fun t => f t.1
  let gI : I → Ambient × Ambient := fun t => g t.1
  let E : Set I := {t | fI t = gI t}
  have hfcont : ContinuousOn f I := by
    intro t ht
    exact (hf t (hIToBall t ht)).continuousAt.continuousWithinAt
  have hgcont : ContinuousOn g I := by
    intro t ht
    exact (hg t (hIToBall t ht)).continuousAt.continuousWithinAt
  have hfIcont : Continuous fI := hfcont.domRestrict
  have hgIcont : Continuous gI := hgcont.domRestrict
  have hEclosed : IsClosed E := by
    change IsClosed {t : I | fI t = gI t}
    exact isClosed_eq hfIcont hgIcont
  have hEopen : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    let t₀ : ℝ := t.1
    let q₀ : Ambient × Ambient := f t₀
    have hsame : g t₀ = q₀ := by
      simpa [E, fI, gI, t₀, q₀] using ht.symm
    have hq₀pos : q₀.1 ≠ 0 := hfpos t₀ (hIToBall t₀ t.2)
    have hmargin : 0 < η - |t₀| := by
      have htInterval : -η < t₀ ∧ t₀ < η := by
        change -η < t.1 ∧ t.1 < η
        exact t.2
      have htAbs : |t₀| < η := abs_lt.mpr htInterval
      linarith
    let εtime : ℝ := (η - |t₀|) / 2
    have hεtime : 0 < εtime := by dsimp [εtime]; positivity
    have hshiftf : ∀ s ∈ Metric.ball (0 : ℝ) εtime,
        HasDerivAt (fun u => f (t₀ + u))
          (articleSectionTwoAuxiliaryAmbientGeodesicSpray (f (t₀ + s))) s := by
      intro s hs
      have hs' : |s| < εtime := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
      have htime : |t₀ + s| < η := by
        calc
          |t₀ + s| ≤ |t₀| + |s| := abs_add_le _ _
          _ < |t₀| + (η - |t₀|) := by dsimp [εtime] at hs'; linarith
          _ = η := by ring
      have htimeBall : t₀ + s ∈ Metric.ball (0 : ℝ) η := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using htime
      simpa using (hf (t₀ + s) htimeBall).comp_const_add t₀ s
    have hshiftg : ∀ s ∈ Metric.ball (0 : ℝ) εtime,
        HasDerivAt (fun u => g (t₀ + u))
          (articleSectionTwoAuxiliaryAmbientGeodesicSpray (g (t₀ + s))) s := by
      intro s hs
      have hs' : |s| < εtime := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
      have htime : |t₀ + s| < η := by
        calc
          |t₀ + s| ≤ |t₀| + |s| := abs_add_le _ _
          _ < |t₀| + (η - |t₀|) := by dsimp [εtime] at hs'; linarith
          _ = η := by ring
      have htimeBall : t₀ + s ∈ Metric.ball (0 : ℝ) η := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using htime
      simpa using (hg (t₀ + s) htimeBall).comp_const_add t₀ s
    have hshiftf₀ : (fun s => f (t₀ + s)) 0 = q₀ := by simp [q₀]
    have hshiftg₀ : (fun s => g (t₀ + s)) 0 = q₀ := by simpa [q₀] using hsame
    have heventual := articleSectionTwoAuxiliaryAmbientGeodesicSpray_solution_unique_nearby
      q₀ hq₀pos hεtime hshiftf hshiftg hshiftf₀ hshiftg₀
    obtain ⟨ρ, hρ, heqball⟩ := Metric.mem_nhds_iff.mp heventual
    let ε := min ρ εtime
    have hε : 0 < ε := lt_min hρ hεtime
    have hnear : ∀ᶠ s : I in 𝓝 t, s.1 ∈ Metric.ball t₀ ε :=
      continuous_subtype_val.continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds t₀ hε)
    filter_upwards [hnear] with s hs
    have hdist : |s.1 - t₀| < ε := by
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using hs
    have hshift : s.1 - t₀ ∈ Metric.ball (0 : ℝ) ρ := by
      apply Metric.mem_ball.mpr
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
        lt_of_lt_of_le hdist (min_le_left _ _)
    have heq := heqball hshift
    change f s.1 = g s.1
    simpa [t₀, add_sub_cancel] using heq
  letI : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Ioo
  have hEall : E = Set.univ := IsClopen.eq_univ ⟨hEclosed, hEopen⟩ ⟨⟨0, hzero⟩, by
    change f 0 = g 0
    rw [hf₀, hg₀]⟩
  intro t ht
  have hE : (⟨t, hballToI t ht⟩ : I) ∈ E := by
    rw [hEall]
    simp
  change f t = g t at hE
  exact hE

/-- Christoffel's formula for the exact Section 2 metric on its open
product collar. The tangent connection is the one induced by the pinned
outer cutoff, not the cylinder model. -/
theorem articleSectionTwoAuxiliaryAmbientConnection_chartChristoffel
    (c p v : Ambient) (hp : p ≠ 0) :
    RiemannianSmoothChristoffel.chartConnection I₃ c p v v =
      (deriv (fun r : ℝ =>
        articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖ /
        (2 * articleSectionTwoAuxiliaryAmbientOmega p ^ 2 * ‖p‖)) •
        (inner ℝ p v • v + inner ℝ p v • v - inner ℝ v v • p) := by
  let τ := trivializationAt Ambient (TangentSpace I₃) c
  have hpChart : p ∈ (chartAt Ambient c).source := by simp [chartAt_self_eq]
  have hchart := InducedLeviChristoffelTransition.chartChristoffel_apply_eq_connection
    (RiemannianLeviCivita.connection (M := Ambient) I₃) c p v v hpChart
  have hfield : InducedLeviChristoffelTransition.chartConstantField
      (I := I₃) c v = articleAuxiliaryAmbientConstantField v := by
    funext q
    change SteklovLean.chartFrameFib I₃ p q v = v
    simp [SteklovLean.chartFrameFib, SteklovLean.chartFrame,
      tangentCoordChange]
    rfl
  have hlin : τ.continuousLinearMapAt ℝ p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).toContinuousLinearMap := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hpChart]
    simp [chartAt_self_eq, NormedSpace.fromTangentSpace]
    ext z
    rfl
  have hsym : τ.symmL ℝ p =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap := by
    ext z
    have hz := Bundle.Trivialization.symmL_continuousLinearMapAt (R := ℝ) τ hpChart
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm z)
    rw [hlin] at hz
    simpa using hz
  have hpoint : (extChartAt I₃ c).symm p = p := by simp [chartAt_self_eq]
  unfold RiemannianSmoothChristoffel.chartConnection
  rw [hpoint, hchart, hfield, hlin, hsym]
  simpa [NormedSpace.fromTangentSpace] using
    (articleSectionTwoAuxiliaryAmbientConnection_constant_fields_vector_of_ne
      p v v hp)

/-- On `1≤|p|<2`, the article's explicit position/velocity spray is exactly
the chart spray of the genuine Section 2 Riemannian metric. -/
theorem articleAuxiliaryAmbientGeodesicSpray_eq_exactSectionTwo_chartSpray
    (c p v : Ambient) (hp : 1 ≤ ‖p‖) (hp2 : ‖p‖ < 2) :
    articleAuxiliaryAmbientGeodesicSpray (p, v) =
      RiemannianSmoothChristoffel.spray I₃ c (p, v) := by
  change (v, (inner ℝ p p)⁻¹ •
      (((2 : ℝ) * inner ℝ p v) • v - inner ℝ v v • p)) =
    (v, -RiemannianSmoothChristoffel.chartConnection I₃ c p v v)
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    norm_num at hp
  have hr : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  rw [articleSectionTwoAuxiliaryAmbientConnection_chartChristoffel c p v hp0]
  have hprofile : articleSectionTwoAuxiliaryAmbientOmegaProfile ‖p‖ = ‖p‖⁻¹ := by
    rw [articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_sectionTwo_of_half_le
      (by linarith [hp])]
    exact articleSectionTwoAuxiliaryOmegaProfile_eq_inv_of_le_two
      (by linarith [hp]) (by linarith [hp2])
  have hOmega : articleSectionTwoAuxiliaryAmbientOmega p = ‖p‖⁻¹ := by
    exact hprofile
  have hderiv :=
    (articleSectionTwoAuxiliaryAmbientOmegaProfile_sq_hasDerivAt hp hp2).deriv
  refine Prod.ext rfl ?_
  have hchartCoeff :
      -(deriv (fun r : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2)
        ‖p‖ /
        (2 * articleSectionTwoAuxiliaryAmbientOmega p ^ 2 * ‖p‖)) =
          ‖p‖⁻¹ ^ 2 := by
    rw [hderiv, hOmega]
    field_simp [ne_of_gt hr]
  rw [← neg_smul, hchartCoeff]
  have hne : ‖p‖ ≠ 0 := ne_of_gt hr
  rw [real_inner_self_eq_norm_sq p]
  have hinv : (‖p‖ ^ 2)⁻¹ = ‖p‖⁻¹ ^ 2 := by
    rw [pow_two]
    field_simp
  rw [hinv]
  rw [show (((2 : ℝ) * inner ℝ p v) • v - inner ℝ v v • p) =
      (inner ℝ p v • v + inner ℝ p v • v - inner ℝ v v • p) by module]

/-- The exact cutoff spray is the chart spray of the genuine Section 2
metric at every nonzero position, including the transition and flat regions. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_chartSpray
    (c p v : Ambient) (hp : p ≠ 0) :
    articleSectionTwoAuxiliaryAmbientGeodesicSpray (p, v) =
      RiemannianSmoothChristoffel.spray I₃ c (p, v) := by
  change (v, articleSectionTwoAuxiliaryAmbientGeodesicCoefficient ‖p‖ •
      (((2 : ℝ) * inner ℝ p v) • v - inner ℝ v v • p)) =
    (v, -RiemannianSmoothChristoffel.chartConnection I₃ c p v v)
  rw [articleSectionTwoAuxiliaryAmbientConnection_chartChristoffel c p v hp]
  refine Prod.ext rfl ?_
  have hcoeff : articleSectionTwoAuxiliaryAmbientGeodesicCoefficient ‖p‖ =
      -(deriv (fun r : ℝ =>
        articleSectionTwoAuxiliaryAmbientOmegaProfile r ^ 2) ‖p‖ /
        (2 * articleSectionTwoAuxiliaryAmbientOmega p ^ 2 * ‖p‖)) := by
    simp [articleSectionTwoAuxiliaryAmbientGeodesicCoefficient,
      articleSectionTwoAuxiliaryAmbientOmega]
    ring_nf
  rw [hcoeff]
  rw [show (((2 : ℝ) * inner ℝ p v) • v - inner ℝ v v • p) =
      (inner ℝ p v • v + inner ℝ p v • v - inner ℝ v v • p) by module]
  simp only [neg_smul]

/-- The genuine Section 2 spray has a smooth local flow from every nonzero
phase point. Along each trajectory it solves the actual Levi--Civita
geodesic equation for the article's cutoff metric. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_exists_smooth_flow
    (p v : Ambient) (hp : p ≠ 0) :
    ∃ (δ : ℝ) (α : (Ambient × Ambient) × ℝ → Ambient × Ambient),
      0 < δ ∧
      ContDiffOn ℝ ∞ α (ball ((p, v)) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball ((p, v)) δ, α (q, 0) = q) ∧
      ∀ q ∈ ball ((p, v)) δ, ∀ t ∈ ball (0 : ℝ) δ,
        (α (q, t)).1 ≠ 0 ∧
        HasDerivAt (fun s => α (q, s))
          (articleSectionTwoAuxiliaryAmbientGeodesicSpray (α (q, t))) t ∧
        HasDerivAt (fun s => α (q, s))
          (RiemannianSmoothChristoffel.spray I₃ p (α (q, t))) t := by
  have hmem : (p, v) ∈ articleAuxiliaryAmbientGeodesicDomain := hp
  obtain ⟨δ, α, hδ, hsmooth, h0, hflow⟩ :=
    SmoothFieldOpenFlow.exists_smooth_flow articleAuxiliaryAmbientGeodesicDomain_isOpen
      articleSectionTwoAuxiliaryAmbientGeodesicSpray_contDiffOn hmem
  refine ⟨δ, α, hδ, hsmooth, h0, ?_⟩
  intro q hq t ht
  obtain ⟨hpos, hderiv⟩ := hflow q hq t ht
  refine ⟨hpos, hderiv, ?_⟩
  simpa only [articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_chartSpray
    p (α (q, t)).1 (α (q, t)).2 hpos] using hderiv


end ExactSectionTwoGeodesicSpray

/-- At every position strictly outside radius three, the exact Section 2
spray is the Euclidean free-particle spray. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_flat_of_three_lt
    (p v : Ambient) (hp : 3 < ‖p‖) :
    articleSectionTwoAuxiliaryAmbientGeodesicSpray (p, v) = (v, 0) := by
  simp [articleSectionTwoAuxiliaryAmbientGeodesicSpray,
    articleSectionTwoAuxiliaryAmbientGeodesicCoefficient_eq_zero_of_three_lt hp]

/-- The Euclidean candidate phase flow used in the flat outer region. -/
def articleSectionTwoAuxiliaryAmbientStraightPhaseFlow
    (q : (Ambient × Ambient) × ℝ) : Ambient × Ambient :=
  (q.1.1 + q.2 • q.1.2, q.1.2)

theorem articleSectionTwoAuxiliaryAmbientStraightPhaseFlow_contDiff :
    ContDiff ℝ ∞ articleSectionTwoAuxiliaryAmbientStraightPhaseFlow := by
  fun_prop [articleSectionTwoAuxiliaryAmbientStraightPhaseFlow]


/-- The linearized spray on a unit-sphere tangent phase has a closed formula
on the radial-tangent two-parameter family. -/
theorem articleAuxiliaryAmbientGeodesicSpray_fderiv_radialTangent
    (x v : Ambient) (a k : ℝ)
    (hunit : inner ℝ x x = 1) (htangent : inner ℝ x v = 0) :
    fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (x, v)
        (a • x, a • v + k • x) =
      (a • v + k • x, (2 * k) • v - (a * inner ℝ v v) • x) := by
  let X : ℝ → Ambient := fun s => x + s • (a • x)
  let V : ℝ → Ambient := fun s => v + s • (a • v + k • x)
  let qrad : ℝ → ℝ := fun s => inner ℝ (X s) (X s)
  let cross : ℝ → ℝ := fun s => inner ℝ (X s) (V s)
  let vsq : ℝ → ℝ := fun s => inner ℝ (V s) (V s)
  let U : ℝ → ℝ := fun s => 2 * cross s
  let W : ℝ → Ambient := fun s => U s • V s - vsq s • X s
  have hX : HasDerivAt X (a • x) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (a • x)).const_add x
    simpa [X] using h
  have hV : HasDerivAt V (a • v + k • x) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (a • v + k • x)).const_add v
    simpa [V] using h
  have hqrad : HasDerivAt qrad (2 * a) 0 := by
    have h := hX.inner ℝ hX
    have h' : HasDerivAt qrad
        (inner ℝ (X 0) (a • x) + inner ℝ (a • x) (X 0)) 0 := by
      simpa [qrad] using h
    apply h'.congr_deriv
    rw [show X 0 = x by simp [X], real_inner_smul_right,
      real_inner_smul_left, hunit]
    ring
  have hcross : HasDerivAt cross k 0 := by
    have h := hX.inner ℝ hV
    have h' : HasDerivAt cross
        (inner ℝ (X 0) (a • v + k • x) + inner ℝ (a • x) (V 0)) 0 := by
      simpa [cross] using h
    apply h'.congr_deriv
    rw [show X 0 = x by simp [X], show V 0 = v by simp [V], inner_add_right]
    simp only [real_inner_smul_right, real_inner_smul_left]
    rw [htangent, hunit]
    ring
  have hvsq : HasDerivAt vsq (2 * a * inner ℝ v v) 0 := by
    have h := hV.inner ℝ hV
    have h' : HasDerivAt vsq
        (inner ℝ (V 0) (a • v + k • x) + inner ℝ (a • v + k • x) (V 0)) 0 := by
      simpa [vsq] using h
    apply h'.congr_deriv
    rw [show V 0 = v by simp [V], inner_add_right, inner_add_left]
    simp only [real_inner_smul_right, real_inner_smul_left]
    rw [real_inner_comm x v, htangent]
    ring
  have hqrad0 : qrad 0 = 1 := by simpa [qrad, X] using hunit
  have hcross0 : cross 0 = 0 := by simpa [cross, X, V] using htangent
  have hvsq0 : vsq 0 = inner ℝ v v := by simp [vsq, V]
  have hU : HasDerivAt U (2 * k) 0 := by
    have h := hcross.const_mul (2 : ℝ)
    convert h using 1
  have hU0 : U 0 = 0 := by simp [U, hcross0]
  have hV0 : V 0 = v := by simp [V]
  have hUV : HasDerivAt (U • V) ((2 * k) • v) 0 := by
    have h := hU.smul hV
    simpa [hU0, hV0] using h
  have hvsqX : HasDerivAt (vsq • X)
      ((inner ℝ v v * a + 2 * a * inner ℝ v v) • x) 0 := by
    have h := hvsq.smul hX
    apply h.congr_deriv
    rw [hvsq0]
    rw [show X 0 = x by simp [X]]
    simp only [smul_smul]
    rw [← add_smul]
  have hW : HasDerivAt (U • V - vsq • X)
      ((2 * k) • v - (inner ℝ v v * a + 2 * a * inner ℝ v v) • x) 0 := by
    have h := hUV.sub hvsqX
    exact h
  have hW0 : W 0 = -inner ℝ v v • x := by
    change U 0 • V 0 - vsq 0 • X 0 = -inner ℝ v v • x
    rw [hU0, hV0, zero_smul, hvsq0, show X 0 = x by simp [X]]
    simp
  have hqradNe : qrad 0 ≠ 0 := by simp [hqrad0]
  have hqinv : HasDerivAt (fun s => (qrad s)⁻¹) (-2 * a) 0 := by
    have h := hqrad.inv hqradNe
    change HasDerivAt (qrad⁻¹) (-2 * a) 0
    simpa [hqrad0] using h
  have hacc : HasDerivAt (qrad⁻¹ • W)
      ((2 * k) • v - (a * inner ℝ v v) • x) 0 := by
    have h := hqinv.smul hW
    apply h.congr_deriv
    have hzero : (U • V - vsq • X) 0 = -inner ℝ v v • x := by
      simpa [W] using hW0
    rw [hqrad0, hzero]
    simp only [smul_smul]
    module
  have hline : HasDerivAt (fun s => (X s, V s))
      (a • x, a • v + k • x) 0 := hX.prodMk hV
  have hxne : x ≠ 0 := by
    intro hx
    rw [hx] at hunit
    norm_num at hunit
  have hphase : (x, v) ∈ articleAuxiliaryAmbientGeodesicDomain := hxne
  have hcontAt : ContDiffAt ℝ 1 articleAuxiliaryAmbientGeodesicSpray (x, v) :=
    (articleAuxiliaryAmbientGeodesicSpray_contDiffOn.contDiffAt
      (articleAuxiliaryAmbientGeodesicDomain_isOpen.mem_nhds hphase)).of_le (by norm_num)
  have hcontAt' : ContDiffAt ℝ 1 articleAuxiliaryAmbientGeodesicSpray (X 0, V 0) := by
    simpa [X, V] using hcontAt
  have hfd := (hcontAt'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hline
  have hcalc : HasDerivAt
      (fun s => articleAuxiliaryAmbientGeodesicSpray (X s, V s))
      (a • v + k • x, (2 * k) • v - (a * inner ℝ v v) • x) 0 := by
    have hfirst : HasDerivAt (fun s => V s) (a • v + k • x) 0 := hV
    have hsecond : HasDerivAt (qrad⁻¹ • W)
        ((2 * k) • v - (a * inner ℝ v v) • x) 0 := hacc
    change HasDerivAt (fun s => (V s, (qrad⁻¹ • W) s))
      (a • v + k • x, (2 * k) • v - (a * inner ℝ v v) • x) 0
    exact hfirst.prodMk hsecond
  have hfd0 : HasDerivAt
      (articleAuxiliaryAmbientGeodesicSpray ∘ fun s => (X s, V s))
      (fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (x, v)
        (a • x, a • v + k • x)) 0 := by
    simpa [X, V, zero_smul, add_zero] using hfd
  have hfd' : HasDerivAt
      (fun s => articleAuxiliaryAmbientGeodesicSpray (X s, V s))
      (fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (x, v)
        (a • x, a • v + k • x)) 0 := by
    apply hfd0.congr_of_eventuallyEq
    filter_upwards with s
    rfl
  exact hfd'.unique hcalc

/-- Along a unit-sphere geodesic, the radial-tangent candidate phase is a
solution of the genuine linearized spray equation. -/
theorem articleAuxiliaryAmbientGeodesicSpray_radialTangent_linearized
    (γ : ℝ → Ambient × Ambient) (k t : ℝ)
    (hγ : HasDerivAt γ (articleAuxiliaryAmbientGeodesicSpray (γ t)) t)
    (hunit : inner ℝ (γ t).1 (γ t).1 = 1)
    (htangent : inner ℝ (γ t).1 (γ t).2 = 0) :
    HasDerivAt
      (fun s => ((k * s - 1) • (γ s).1,
        (k * s - 1) • (γ s).2 + k • (γ s).1))
      ((fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (γ t))
        ((k * t - 1) • (γ t).1,
          (k * t - 1) • (γ t).2 + k • (γ t).1)) t := by
  let a : ℝ → ℝ := fun s => k * s - 1
  have ha : HasDerivAt a k t := by
    have h := (hasDerivAt_id t).const_mul k
    simpa [a] using h.sub_const 1
  have hγx : HasDerivAt (fun s => (γ s).1) (γ t).2 t := by
    have h := hγ.hasFDerivAt.fst.hasDerivAt
    simpa [articleAuxiliaryAmbientGeodesicSpray] using h
  have hγv : HasDerivAt (fun s => (γ s).2)
      ((inner ℝ (γ t).1 (γ t).1)⁻¹ •
        (((2 : ℝ) * inner ℝ (γ t).1 (γ t).2) • (γ t).2 -
          inner ℝ (γ t).2 (γ t).2 • (γ t).1)) t := by
    have h := hγ.hasFDerivAt.snd.hasDerivAt
    simpa [articleAuxiliaryAmbientGeodesicSpray] using h
  have hγv' : HasDerivAt (fun s => (γ s).2)
      (-inner ℝ (γ t).2 (γ t).2 • (γ t).1) t := by
    have h := hγv
    rw [hunit, htangent] at h
    simpa using h
  have hfirst : HasDerivAt (a • fun s => (γ s).1)
      (a t • (γ t).2 + k • (γ t).1) t := by
    exact ha.smul hγx
  have hsecond : HasDerivAt
      (a • (fun s => (γ s).2) + fun s => k • (γ s).1)
      ((2 * k) • (γ t).2 - (a t * inner ℝ (γ t).2 (γ t).2) • (γ t).1) t := by
    have h := (ha.smul hγv').add (HasDerivAt.const_smul k hγx)
    apply h.congr_deriv
    simp only [smul_smul]
    module
  have hpair := hfirst.prodMk hsecond
  have hlin := articleAuxiliaryAmbientGeodesicSpray_fderiv_radialTangent
    (γ t).1 (γ t).2 (a t) k hunit htangent
  have hpair' : HasDerivAt
      (fun s => (a s • (γ s).1, a s • (γ s).2 + k • (γ s).1))
      ((fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (γ t))
        (a t • (γ t).1, a t • (γ t).2 + k • (γ t).1)) t := by
    simpa [hlin] using hpair
  apply hpair'.congr_of_eventuallyEq
  filter_upwards with s
  rfl

/-- A joint smooth local flow of the explicit spray exists from every collar
phase. At every time that remains on the collar, its phase derivative is the
actual Levi--Civita geodesic spray in the ambient chart. -/
theorem articleAuxiliaryAmbientGeodesicSpray_exists_smooth_flow
    (p v : Ambient) (hp : 1 ≤ ‖p‖) :
    ∃ (δ : ℝ) (α : (Ambient × Ambient) × ℝ → Ambient × Ambient), 0 < δ ∧
      ContDiffOn ℝ ∞ α (ball ((p, v)) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball ((p, v)) δ, α (q, 0) = q) ∧
      ∀ q ∈ ball ((p, v)) δ, ∀ t ∈ ball (0 : ℝ) δ,
        (α (q, t)).1 ≠ 0 ∧
        HasDerivAt (fun s => α (q, s))
          (articleAuxiliaryAmbientGeodesicSpray (α (q, t))) t ∧
        (1 ≤ ‖(α (q, t)).1‖ → HasDerivAt (fun s => α (q, s))
        (RiemannianSmoothChristoffel.spray I₃ p (α (q, t))) t) := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    norm_num at hp
  have hmem : (p, v) ∈ articleAuxiliaryAmbientGeodesicDomain := hp0
  obtain ⟨δ, α, hδ, hsmooth, h0, hflow⟩ :=
    SmoothFieldOpenFlow.exists_smooth_flow articleAuxiliaryAmbientGeodesicDomain_isOpen
      articleAuxiliaryAmbientGeodesicSpray_contDiffOn hmem
  refine ⟨δ, α, hδ, hsmooth, h0, ?_⟩
  intro q hq t ht
  obtain ⟨hpos, hderiv⟩ := hflow q hq t ht
  refine ⟨hpos, hderiv, ?_⟩
  intro hcollar
  simpa only [articleAuxiliaryAmbientGeodesicSpray_eq_chartSpray p
    (α (q, t)).1 (α (q, t)).2 hcollar] using hderiv

/-- The actual auxiliary geodesic spray has a two-sided local flow whose
initial-data derivative is the variational operator solving the linearized
spray equation. The phase and its derivative remain on the nonzero-position
domain of the genuine ambient metric. -/
theorem articleAuxiliaryAmbientGeodesicSpray_exists_variational_flow
    (p v : Ambient) (hp : 1 ≤ ‖p‖) :
    ∃ (δ : ℝ)
      (Φ : (Ambient × Ambient) × ℝ →
        (Ambient × Ambient) × ((Ambient × Ambient) →L[ℝ] (Ambient × Ambient))),
      0 < δ ∧
      ContinuousOn Φ (ball ((p, v)) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball ((p, v)) δ,
        Φ (q, 0) = (q, ContinuousLinearMap.id ℝ (Ambient × Ambient))) ∧
      ∀ q ∈ ball ((p, v)) δ, ∀ t ∈ ball (0 : ℝ) δ,
        (Φ (q, t)).1 ∈ articleAuxiliaryAmbientGeodesicDomain ∧
        HasDerivAt (fun s => (Φ (q, s)).1)
          (articleAuxiliaryAmbientGeodesicSpray (Φ (q, t)).1) t ∧
        HasDerivAt (fun s => (Φ (q, s)).2)
          ((fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (Φ (q, t)).1).comp
            (Φ (q, t)).2) t ∧
        HasFDerivAt (fun z => (Φ (z, t)).1) (Φ (q, t)).2 q := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    norm_num at hp
  have hmem : (p, v) ∈ articleAuxiliaryAmbientGeodesicDomain := hp0
  obtain ⟨δ, Φ, hδ, hcontinuous, h0, hvariation⟩ :=
    SmoothFieldTwoSidedVariation.exists_differentiable_variational_family
      articleAuxiliaryAmbientGeodesicDomain_isOpen
      articleAuxiliaryAmbientGeodesicSpray_contDiffOn hmem
  refine ⟨δ, Φ, hδ, hcontinuous, h0, ?_⟩
  intro q hq t ht
  obtain ⟨hderivInitial, hmemFlow, hflow, hvariation⟩ := hvariation q hq t ht
  exact ⟨hmemFlow, hflow, hvariation, hderivInitial⟩

/-- The smooth local spray flow itself has the variational operator as its
initial-phase derivative at the center phase. Uniqueness identifies the
independently constructed smooth flow with the differentiable variational
flow on a smaller common product neighborhood. -/
theorem articleAuxiliaryAmbientGeodesicSpray_smoothFlow_hasFDerivAt_initialData
    (p v : Ambient) (hp : 1 ≤ ‖p‖) :
    ∃ (δ : ℝ) (α : (Ambient × Ambient) × ℝ → Ambient × Ambient)
      (Φ : (Ambient × Ambient) × ℝ →
        (Ambient × Ambient) × ((Ambient × Ambient) →L[ℝ] (Ambient × Ambient))),
      0 < δ ∧
      ContDiffOn ℝ ∞ α (ball ((p, v)) δ ×ˢ ball (0 : ℝ) δ) ∧
      ContinuousOn Φ (ball ((p, v)) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball ((p, v)) δ,
        α (q, 0) = q ∧
        Φ (q, 0) = (q, ContinuousLinearMap.id ℝ (Ambient × Ambient))) ∧
      (∀ q ∈ ball ((p, v)) δ, ∀ t ∈ ball (0 : ℝ) δ,
        (α (q, t)).1 ≠ 0 ∧
        HasDerivAt (fun s => α (q, s))
          (articleAuxiliaryAmbientGeodesicSpray (α (q, t))) t ∧
        (1 ≤ ‖(α (q, t)).1‖ → HasDerivAt (fun s => α (q, s))
          (RiemannianSmoothChristoffel.spray I₃ p (α (q, t))) t)) ∧
      (∀ t ∈ ball (0 : ℝ) δ,
        α ((p, v), t) = (Φ ((p, v), t)).1 ∧
        HasFDerivAt (fun q => α (q, t)) (Φ ((p, v), t)).2 (p, v) ∧
        (Φ ((p, v), t)).1 ∈ articleAuxiliaryAmbientGeodesicDomain ∧
        HasDerivAt (fun s => (Φ ((p, v), s)).1)
          (articleAuxiliaryAmbientGeodesicSpray (Φ ((p, v), t)).1) t ∧
        HasDerivAt (fun s => (Φ ((p, v), s)).2)
          ((fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (Φ ((p, v), t)).1).comp
            (Φ ((p, v), t)).2) t) ∧
      ∀ q ∈ ball ((p, v)) δ, ∀ t ∈ ball (0 : ℝ) δ,
        α (q, t) = (Φ (q, t)).1 ∧
        HasFDerivAt (fun q' => α (q', t)) (Φ (q, t)).2 q ∧
        HasDerivAt (fun s => (Φ (q, s)).2)
          ((fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (Φ (q, t)).1).comp
            (Φ (q, t)).2) t := by
  obtain ⟨δ₁, α, hδ₁, hαSmooth, hα₀, hαflow⟩ :=
    articleAuxiliaryAmbientGeodesicSpray_exists_smooth_flow p v hp
  obtain ⟨δ₂, Φ, hδ₂, hΦcontinuous, hΦ₀, hΦflow⟩ :=
    articleAuxiliaryAmbientGeodesicSpray_exists_variational_flow p v hp
  let q₀ : Ambient × Ambient := (p, v)
  let β : (Ambient × Ambient) × ℝ → Ambient × Ambient := fun z => (Φ z).1
  let δ₀ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  have hball₁ (q : Ambient × Ambient) (hq : q ∈ ball q₀ δ₀) :
      q ∈ ball q₀ δ₁ := ball_subset_ball (min_le_left _ _) hq
  have hball₂ (q : Ambient × Ambient) (hq : q ∈ ball q₀ δ₀) :
      q ∈ ball q₀ δ₂ := ball_subset_ball (min_le_right _ _) hq
  have htime₁ (t : ℝ) (ht : t ∈ ball (0 : ℝ) δ₀) :
      t ∈ ball (0 : ℝ) δ₁ := ball_subset_ball (min_le_left _ _) ht
  have htime₂ (t : ℝ) (ht : t ∈ ball (0 : ℝ) δ₀) :
      t ∈ ball (0 : ℝ) δ₂ := ball_subset_ball (min_le_right _ _) ht
  have hphase : (p, v) ∈ articleAuxiliaryAmbientGeodesicDomain := by
    have hp0 : p ≠ 0 := by
      intro h
      rw [h, norm_zero] at hp
      norm_num at hp
    exact hp0
  have hf : ContDiffAt ℝ 1 articleAuxiliaryAmbientGeodesicSpray (p, v) :=
    (articleAuxiliaryAmbientGeodesicSpray_contDiffOn.contDiffAt
      (articleAuxiliaryAmbientGeodesicDomain_isOpen.mem_nhds hphase)).of_le (by norm_num)
  have hopen₁ : IsOpen (ball q₀ δ₁ ×ˢ ball (0 : ℝ) δ₁) :=
    isOpen_ball.prod isOpen_ball
  have hopen₂ : IsOpen (ball q₀ δ₂ ×ˢ ball (0 : ℝ) δ₂) :=
    isOpen_ball.prod isOpen_ball
  have hcenter₁ : (q₀, (0 : ℝ)) ∈ ball q₀ δ₁ ×ˢ ball (0 : ℝ) δ₁ :=
    ⟨mem_ball_self hδ₁, mem_ball_self hδ₁⟩
  have hcenter₂ : (q₀, (0 : ℝ)) ∈ ball q₀ δ₂ ×ˢ ball (0 : ℝ) δ₂ :=
    ⟨mem_ball_self hδ₂, mem_ball_self hδ₂⟩
  have hαcontinuous : ContinuousAt α (q₀, (0 : ℝ)) :=
    hαSmooth.continuousOn.continuousAt (hopen₁.mem_nhds hcenter₁)
  have hβcontinuous : ContinuousAt β (q₀, (0 : ℝ)) :=
    (continuous_fst.comp_continuousOn hΦcontinuous).continuousAt (hopen₂.mem_nhds hcenter₂)
  have hαinitial : α (q₀, 0) = (p, v) := hα₀ q₀ (mem_ball_self hδ₁)
  have hβinitial : β (q₀, 0) = (p, v) := by
    change (Φ (q₀, 0)).1 = (p, v)
    exact congrArg Prod.fst (hΦ₀ q₀ (mem_ball_self hδ₂))
  have hinitial : ∀ᶠ q in 𝓝 q₀, α (q, 0) = β (q, 0) := by
    filter_upwards [ball_mem_nhds q₀ hδ₀] with q hq
    change α (q, 0) = (Φ (q, 0)).1
    rw [hα₀ q (hball₁ q hq), hΦ₀ q (hball₂ q hq)]
  have hderivα : ∀ᶠ z in 𝓝 (q₀, (0 : ℝ)),
      HasDerivAt (fun s => α (z.1, s))
        (articleAuxiliaryAmbientGeodesicSpray (α z)) z.2 := by
    filter_upwards [hopen₁.mem_nhds hcenter₁] with z hz
    obtain ⟨_, hderiv, _⟩ := hαflow z.1 hz.1 z.2 hz.2
    exact hderiv
  have hderivβ : ∀ᶠ z in 𝓝 (q₀, (0 : ℝ)),
      HasDerivAt (fun s => β (z.1, s))
        (articleAuxiliaryAmbientGeodesicSpray (β z)) z.2 := by
    filter_upwards [hopen₂.mem_nhds hcenter₂] with z hz
    obtain ⟨_, hderiv, _, _⟩ := hΦflow z.1 hz.1 z.2 hz.2
    simpa [β] using hderiv
  have heq : α =ᶠ[𝓝 (q₀, (0 : ℝ))] β :=
    SmoothFieldFamilyUniqueness.eventuallyEq_families hf hαcontinuous hβcontinuous
      hαinitial hβinitial hinitial hderivα hderivβ
  obtain ⟨r, hr, heqBall⟩ := Metric.mem_nhds_iff.mp heq
  let δ := min δ₀ r
  have hδ : 0 < δ := lt_min hδ₀ hr
  have hsmall₀ : δ ≤ δ₀ := min_le_left _ _
  have hsmallr : δ ≤ r := min_le_right _ _
  have hballSmall₁ (q : Ambient × Ambient) (hq : q ∈ ball q₀ δ) :
      q ∈ ball q₀ δ₁ := hball₁ q (ball_subset_ball hsmall₀ hq)
  have hballSmall₂ (q : Ambient × Ambient) (hq : q ∈ ball q₀ δ) :
      q ∈ ball q₀ δ₂ := hball₂ q (ball_subset_ball hsmall₀ hq)
  have htimeSmall₁ (t : ℝ) (ht : t ∈ ball (0 : ℝ) δ) :
      t ∈ ball (0 : ℝ) δ₁ := htime₁ t (ball_subset_ball hsmall₀ ht)
  have htimeSmall₂ (t : ℝ) (ht : t ∈ ball (0 : ℝ) δ) :
      t ∈ ball (0 : ℝ) δ₂ := htime₂ t (ball_subset_ball hsmall₀ ht)
  have hflowEq (q : Ambient × Ambient) (hq : q ∈ ball q₀ δ)
      (t : ℝ) (ht : t ∈ ball (0 : ℝ) δ) : α (q, t) = β (q, t) := by
    apply heqBall
    apply ball_subset_ball hsmallr
    rw [← ball_prod_same]
    exact ⟨hq, ht⟩
  refine ⟨δ, α, Φ, hδ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hαSmooth.mono (by
      intro z hz
      exact ⟨hballSmall₁ z.1 hz.1, htimeSmall₁ z.2 hz.2⟩)
  · exact hΦcontinuous.mono (by
      intro z hz
      exact ⟨hballSmall₂ z.1 hz.1, htimeSmall₂ z.2 hz.2⟩)
  · intro q hq
    exact ⟨hα₀ q (hballSmall₁ q hq), hΦ₀ q (hballSmall₂ q hq)⟩
  · intro q hq t ht
    obtain ⟨hpos, hderiv, hcollar⟩ :=
      hαflow q (hballSmall₁ q hq) t (htimeSmall₁ t ht)
    exact ⟨hpos, hderiv, hcollar⟩
  · intro t ht
    have hq : q₀ ∈ ball q₀ δ := mem_ball_self hδ
    have hEqCenter := hflowEq q₀ hq t ht
    have hEqSlice' : (fun q => α (q, t)) =ᶠ[𝓝 q₀]
        (fun q => (Φ (q, t)).1) := by
      filter_upwards [ball_mem_nhds q₀ hδ] with q hq'
      change α (q, t) = β (q, t)
      exact hflowEq q hq' t ht
    obtain ⟨hmem, hphase, hlinear, hderivInitial⟩ :=
      hΦflow q₀ (hballSmall₂ q₀ hq) t (htimeSmall₂ t ht)
    exact ⟨hEqCenter, hderivInitial.congr_of_eventuallyEq hEqSlice', hmem, hphase, hlinear⟩
  · intro q hq t ht
    obtain ⟨_, _, hvariationΦ, hderivΦ⟩ :=
      hΦflow q (hballSmall₂ q hq) t (htimeSmall₂ t ht)
    have hEq : α (q, t) = β (q, t) := hflowEq q hq t ht
    have hsliceEq : (fun q' => α (q', t)) =ᶠ[𝓝 q]
        (fun q' => (Φ (q', t)).1) := by
      filter_upwards [isOpen_ball.mem_nhds hq] with q' hq'
      change α (q', t) = β (q', t)
      exact hflowEq q' hq' t ht
    exact ⟨by simpa [β] using hEq,
      hderivΦ.congr_of_eventuallyEq hsliceEq, hvariationΦ⟩

/-- Along any integral curve of the explicit spray, the radial velocity
satisfies the scalar differential identity induced by the true connection. -/
theorem articleAuxiliaryAmbientGeodesicSpray_radialVelocity_deriv
    (γ : ℝ → Ambient × Ambient) (t : ℝ)
    (hγ : HasDerivAt γ (articleAuxiliaryAmbientGeodesicSpray (γ t)) t)
    (hx : (γ t).1 ≠ 0) :
    HasDerivAt (fun s => inner ℝ (γ s).1 (γ s).2)
      (2 * (inner ℝ (γ t).1 (γ t).2)^2 / inner ℝ (γ t).1 (γ t).1) t := by
  have hfst : HasDerivAt (fun s => (γ s).1) (γ t).2 t := by
    have h := hγ.hasFDerivAt.fst.hasDerivAt
    simpa [articleAuxiliaryAmbientGeodesicSpray] using h
  have hsnd : HasDerivAt (fun s => (γ s).2)
      ((inner ℝ (γ t).1 (γ t).1)⁻¹ •
        (((2 : ℝ) * inner ℝ (γ t).1 (γ t).2) • (γ t).2 -
          inner ℝ (γ t).2 (γ t).2 • (γ t).1)) t := by
    have h := hγ.hasFDerivAt.snd.hasDerivAt
    simpa [articleAuxiliaryAmbientGeodesicSpray] using h
  have hy := HasDerivAt.inner ℝ hfst hsnd
  apply hy.congr_deriv
  have hQ : inner ℝ (γ t).1 (γ t).1 ≠ 0 := by
    exact ne_of_gt (real_inner_self_pos.mpr hx)
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Along an integral curve of the explicit spray, the squared position radius
has derivative twice its radial position/velocity pairing. -/
theorem articleAuxiliaryAmbientGeodesicSpray_radialNormSq_deriv
    (γ : ℝ → Ambient × Ambient) (t : ℝ)
    (hγ : HasDerivAt γ (articleAuxiliaryAmbientGeodesicSpray (γ t)) t) :
    HasDerivAt (fun s => inner ℝ (γ s).1 (γ s).1)
      (2 * inner ℝ (γ t).1 (γ t).2) t := by
  have hfst : HasDerivAt (fun s => (γ s).1) (γ t).2 t := by
    have h := hγ.hasFDerivAt.fst.hasDerivAt
    simpa [articleAuxiliaryAmbientGeodesicSpray] using h
  have hinner := HasDerivAt.inner ℝ hfst hfst
  apply hinner.congr_deriv
  rw [real_inner_comm (γ t).2 (γ t).1]
  ring

/-- The ratio of radial velocity to squared radius is constant along every
integral curve away from the origin. -/
theorem articleAuxiliaryAmbientGeodesicSpray_radialRatio_deriv
    (γ : ℝ → Ambient × Ambient) (t : ℝ)
    (hγ : HasDerivAt γ (articleAuxiliaryAmbientGeodesicSpray (γ t)) t)
    (hx : (γ t).1 ≠ 0) :
    HasDerivAt (fun s => inner ℝ (γ s).1 (γ s).2 / inner ℝ (γ s).1 (γ s).1) 0 t := by
  have hpos : 0 < inner ℝ (γ t).1 (γ t).1 := real_inner_self_pos.mpr hx
  have hy := articleAuxiliaryAmbientGeodesicSpray_radialVelocity_deriv γ t hγ hx
  have hq := articleAuxiliaryAmbientGeodesicSpray_radialNormSq_deriv γ t hγ
  have hr := hy.div hq (ne_of_gt hpos)
  apply hr.congr_deriv
  field_simp
  ring

/-- Any actual spray trajectory with unit tangent initial data remains tangent
to the unit sphere on its entire interval of existence in the nonzero domain. -/
theorem articleAuxiliaryAmbientGeodesicSpray_unitSphereOnInterval
    (γ : ℝ → Ambient × Ambient) (a d : ℝ)
    (hpos : ∀ t ∈ Ioo a d, (γ t).1 ≠ 0)
    (hflow : ∀ t ∈ Ioo a d,
      HasDerivAt γ (articleAuxiliaryAmbientGeodesicSpray (γ t)) t)
    (hzero : (0 : ℝ) ∈ Ioo a d)
    (hunit0 : inner ℝ (γ 0).1 (γ 0).1 = 1)
    (htangent0 : inner ℝ (γ 0).1 (γ 0).2 = 0) :
    ∀ t ∈ Ioo a d,
      inner ℝ (γ t).1 (γ t).1 = 1 ∧ inner ℝ (γ t).1 (γ t).2 = 0 := by
  let ratio : ℝ → ℝ := fun s =>
    inner ℝ (γ s).1 (γ s).2 / inner ℝ (γ s).1 (γ s).1
  have hratioDiff : DifferentiableOn ℝ ratio (Ioo a d) := by
    intro s hs
    exact ((articleAuxiliaryAmbientGeodesicSpray_radialRatio_deriv
      γ s (hflow s hs) (hpos s hs)).differentiableAt).differentiableWithinAt
  have hratioDeriv : (Ioo a d).EqOn (deriv ratio) 0 := by
    intro s hs
    have h := articleAuxiliaryAmbientGeodesicSpray_radialRatio_deriv
      γ s (hflow s hs) (hpos s hs)
    change deriv (fun u => inner ℝ (γ u).1 (γ u).2 /
      inner ℝ (γ u).1 (γ u).1) s = 0
    exact h.deriv
  have hratioConst : ∀ s ∈ Ioo a d, ratio s = ratio 0 := by
    intro s hs
    exact isOpen_Ioo.is_const_of_deriv_eq_zero
      (convex_Ioo a d).isPreconnected hratioDiff hratioDeriv hs hzero
  have hratio0 : ratio 0 = 0 := by
    simp [ratio, htangent0]
  have horth (t : ℝ) (ht : t ∈ Ioo a d) :
      inner ℝ (γ t).1 (γ t).2 = 0 := by
    have h := hratioConst t ht
    rw [hratio0] at h
    have hq : inner ℝ (γ t).1 (γ t).1 ≠ 0 :=
      (real_inner_self_pos.mpr (hpos t ht)).ne'
    simpa using (div_eq_iff hq).mp h
  have hqDiff : DifferentiableOn ℝ
      (fun s => inner ℝ (γ s).1 (γ s).1) (Ioo a d) := by
    intro s hs
    exact ((articleAuxiliaryAmbientGeodesicSpray_radialNormSq_deriv
      γ s (hflow s hs)).differentiableAt).differentiableWithinAt
  have hqDeriv : (Ioo a d).EqOn
      (deriv (fun s => inner ℝ (γ s).1 (γ s).1)) 0 := by
    intro s hs
    have h := articleAuxiliaryAmbientGeodesicSpray_radialNormSq_deriv γ s (hflow s hs)
    change deriv (fun u => inner ℝ (γ u).1 (γ u).1) s = 0
    rw [h.deriv, horth s hs]
    ring
  have hqConst : ∀ s ∈ Ioo a d,
      inner ℝ (γ s).1 (γ s).1 = inner ℝ (γ 0).1 (γ 0).1 := by
    intro s hs
    exact isOpen_Ioo.is_const_of_deriv_eq_zero
      (convex_Ioo a d).isPreconnected hqDiff hqDeriv hs hzero
  intro t ht
  exact ⟨(hqConst t ht).trans hunit0, horth t ht⟩

section ExactSectionTwoGeodesicTransfer

local instance articleSectionTwoTransferRiemannianBundle :
    RiemannianBundle (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.toRiemannianMetric⟩
local instance articleSectionTwoTransferContinuousRiemannianBundle :
    IsContinuousRiemannianBundle Ambient
      (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff.continuous,
    fun _ _ _ => rfl⟩
local instance articleSectionTwoTransferSmoothRiemannianBundle :
    IsContMDiffRiemannianBundle I₃ ∞ Ambient
      (fun x : Ambient => TangentSpace I₃ x) :=
  ⟨articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.inner,
    articleSectionTwoAuxiliaryAmbientContMDiffRiemannianMetric.contMDiff,
    fun _ _ _ => rfl⟩


end ExactSectionTwoGeodesicTransfer

theorem articleAuxiliaryAmbientGeodesicSpray_linearODE_unique_Ioo
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ℝ → F →L[ℝ] F} {a d t₀ : ℝ} (hA : ContinuousOn A (Icc a d))
    (ht₀ : t₀ ∈ Ioo a d) {Q R : ℝ → F}
    (hQ : ∀ t ∈ Ioo a d, HasDerivAt Q (A t (Q t)) t)
    (hR : ∀ t ∈ Ioo a d, HasDerivAt R (A t (R t)) t)
    (he : Q t₀ = R t₀) : EqOn Q R (Ioo a d) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc a d)).exists_bound_of_continuousOn hA
  let B : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hLip : ∀ t ∈ Ioo a d, LipschitzOnWith B (fun x => A t x) univ := by
    intro t ht
    apply LipschitzWith.lipschitzOnWith
    apply (A t).lipschitzWith.weaken
    change ‖A t‖ ≤ max C 0
    exact (hC t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left _ _)
  exact ODE_solution_unique_of_mem_Ioo hLip ht₀
    (fun t ht => ⟨hQ t ht, mem_univ _⟩)
    (fun t ht => ⟨hR t ht, mem_univ _⟩) he


/-- On one neighborhood of a unit tangent phase, the radial Jacobi formula
holds at every unit tangent initial phase in that neighborhood. The common
time radius is supplied by the local flow itself; it does not depend on the
chosen nearby phase. -/
theorem articleAuxiliaryAmbientGeodesicSpray_radialJacobi_variation_nearby
    (p v : Ambient) (hp : ‖p‖ = 1)
    (_hpv : inner ℝ p v = 0) :
    ∃ (δ : ℝ) (α : (Ambient × Ambient) × ℝ → Ambient × Ambient),
      0 < δ ∧
      ContDiffOn ℝ ∞ α (ball ((p, v)) δ ×ˢ ball (0 : ℝ) δ) ∧
      (∀ q ∈ ball ((p, v)) δ, α (q, 0) = q) ∧
      (∀ q ∈ ball ((p, v)) δ, ∀ t ∈ ball (0 : ℝ) δ,
        HasDerivAt (fun s => α (q, s))
          (articleAuxiliaryAmbientGeodesicSpray (α (q, t))) t) ∧
      (∀ q ∈ ball ((p, v)) δ, ‖q.1‖ = 1 → inner ℝ q.1 q.2 = 0 →
        ∀ k : ℝ, ∀ t ∈ ball (0 : ℝ) δ,
          (fderiv ℝ (fun q' => α (q', t)) q
            (-q.1, k • q.1 - q.2)).1 =
              (k * t - 1) • (α (q, t)).1) ∧
      (∀ q ∈ ball ((p, v)) δ, ‖q.1‖ = 1 → inner ℝ q.1 q.2 = 0 →
        ∀ t ∈ ball (0 : ℝ) δ, ‖(α (q, t)).1‖ = 1) := by
  obtain ⟨δ₀, α, Φ, hδ₀, hαSmooth, _, hinitial, hflowFamily, _, hflowAll⟩ :=
    articleAuxiliaryAmbientGeodesicSpray_smoothFlow_hasFDerivAt_initialData
      p v (by rw [hp])
  let δ : ℝ := δ₀ / 2
  let q₀ : Ambient × Ambient := (p, v)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < δ₀ := by dsimp [δ]; linarith
  have hclosedBall (s : ℝ) (hs : s ∈ Icc (-δ) δ) :
      s ∈ ball (0 : ℝ) δ₀ := by
    have habs : |s| ≤ δ := abs_le.mpr ⟨hs.1, hs.2⟩
    change dist s 0 < δ₀
    rw [dist_zero_right, Real.norm_eq_abs]
    exact habs.trans_lt hδlt
  have hqBig (q : Ambient × Ambient) (hq : q ∈ ball q₀ δ) :
      q ∈ ball q₀ δ₀ := ball_subset_ball (le_of_lt hδlt) hq
  refine ⟨δ, α, hδ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hαSmooth.mono (by
      intro z hz
      exact ⟨ball_subset_ball (le_of_lt hδlt) hz.1,
        ball_subset_ball (le_of_lt hδlt) hz.2⟩)
  · intro q hq
    exact (hinitial q (hqBig q hq)).1
  · intro q hq t ht
    obtain ⟨_, hflow, _⟩ := hflowFamily q (hqBig q hq) t
      (ball_subset_ball (le_of_lt hδlt) ht)
    exact hflow
  · intro q hq hqnorm hqorth k t ht
    let direction : Ambient × Ambient := (-q.1, k • q.1 - q.2)
    let γ : ℝ → Ambient × Ambient := fun s => α (q, s)
    let L : ℝ → (Ambient × Ambient) →L[ℝ] (Ambient × Ambient) :=
      fun s => (Φ (q, s)).2
    let A : ℝ → (Ambient × Ambient) →L[ℝ] (Ambient × Ambient) :=
      fun s => fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (γ s)
    let Q : ℝ → Ambient × Ambient := fun s => L s direction
    let a : ℝ → ℝ := fun s => k * s - 1
    let R : ℝ → Ambient × Ambient := fun s =>
      (a s • (γ s).1, a s • (γ s).2 + k • (γ s).1)
    have hq' := hqBig q hq
    have hinitQ := hinitial q hq'
    have hγ0 : γ 0 = q := by simpa [γ] using hinitQ.1
    have hL0 : L 0 = ContinuousLinearMap.id ℝ (Ambient × Ambient) := by
      have h := congrArg Prod.snd hinitQ.2
      simpa [L] using h
    have hdomain : ∀ s ∈ Icc (-δ) δ,
        γ s ∈ articleAuxiliaryAmbientGeodesicDomain := by
      intro s hs
      obtain ⟨hpos, _, _⟩ := hflowFamily q hq' s (hclosedBall s hs)
      exact hpos
    have hphaseDeriv (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
        HasDerivAt γ (articleAuxiliaryAmbientGeodesicSpray (γ s)) s := by
      obtain ⟨_, hderiv, _⟩ := hflowFamily q hq' s
        (hclosedBall s ⟨hs.1.le, hs.2.le⟩)
      simpa [γ] using hderiv
    have hunit0 : inner ℝ (γ 0).1 (γ 0).1 = 1 := by
      rw [hγ0, real_inner_self_eq_norm_sq, hqnorm]
      norm_num
    have htangent0 : inner ℝ (γ 0).1 (γ 0).2 = 0 := by
      rw [hγ0]
      exact hqorth
    have hunitSphere := articleAuxiliaryAmbientGeodesicSpray_unitSphereOnInterval
      γ (-δ) δ
      (fun s hs => hdomain s ⟨hs.1.le, hs.2.le⟩)
      hphaseDeriv (by constructor <;> linarith) hunit0 htangent0
    have hpathContinuous : Continuous (fun s : ℝ => (q, s)) :=
      continuous_const.prodMk continuous_id
    have hpathMaps : MapsTo (fun s : ℝ => (q, s)) (Icc (-δ) δ)
        (ball q₀ δ₀ ×ˢ ball (0 : ℝ) δ₀) := by
      intro s hs
      refine ⟨hq', hclosedBall s hs⟩
    have hαContinuous : ContinuousOn γ (Icc (-δ) δ) := by
      have hαPath := hαSmooth.continuousOn.comp hpathContinuous.continuousOn hpathMaps
      have hfst : ContinuousOn (fun s : ℝ => (α (q, s)).1) (Icc (-δ) δ) :=
        continuous_fst.continuousOn.comp hαPath (fun _ _ => mem_univ _)
      have hsnd : ContinuousOn (fun s : ℝ => (α (q, s)).2) (Icc (-δ) δ) :=
        continuous_snd.continuousOn.comp hαPath (fun _ _ => mem_univ _)
      simpa [γ] using hfst.prodMk hsnd
    have hfdContinuous : ContinuousOn
        (fderiv ℝ articleAuxiliaryAmbientGeodesicSpray)
        articleAuxiliaryAmbientGeodesicDomain :=
      articleAuxiliaryAmbientGeodesicSpray_contDiffOn.continuousOn_fderiv_of_isOpen
        articleAuxiliaryAmbientGeodesicDomain_isOpen (by norm_num)
    have hAContinuous : ContinuousOn A (Icc (-δ) δ) :=
      hfdContinuous.comp hαContinuous hdomain
    have hQderiv (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
        HasDerivAt Q (A s (Q s)) s := by
      obtain ⟨_, _, hlinear⟩ := hflowAll q hq' s
        (hclosedBall s ⟨hs.1.le, hs.2.le⟩)
      have hlinear' : HasDerivAt (fun u => L u)
          ((fderiv ℝ articleAuxiliaryAmbientGeodesicSpray (γ s)).comp (L s)) s := by
        have hvalue := (hflowAll q hq' s
          (hclosedBall s ⟨hs.1.le, hs.2.le⟩)).1
        simpa [L, γ, hvalue] using hlinear
      have h := hlinear'.clm_apply (hasDerivAt_const s direction)
      simpa [Q, A, ContinuousLinearMap.comp_apply] using h
    have hRderiv (s : ℝ) (hs : s ∈ Ioo (-δ) δ) :
        HasDerivAt R (A s (R s)) s := by
      obtain ⟨hunit, htangent⟩ := hunitSphere s hs
      have h := articleAuxiliaryAmbientGeodesicSpray_radialTangent_linearized
        γ k s (hphaseDeriv s hs) hunit htangent
      simpa [R, A, a] using h
    have hQ0 : Q 0 = direction := by
      dsimp [Q, L]
      have hL0' : (Φ (q, 0)).2 = ContinuousLinearMap.id ℝ (Ambient × Ambient) :=
        congrArg Prod.snd hinitQ.2
      rw [hL0']
      simp [direction]
    have hR0 : R 0 = direction := by
      change ((k * 0 - 1) • (γ 0).1,
        (k * 0 - 1) • (γ 0).2 + k • (γ 0).1) = direction
      rw [hγ0]
      simp only [mul_zero, zero_sub, neg_one_smul]
      dsimp [direction]
      apply Prod.ext
      · rfl
      · calc
          -q.2 + k • q.1 = k • q.1 + -q.2 := add_comm _ _
          _ = k • q.1 - q.2 := rfl
    have hunique := articleAuxiliaryAmbientGeodesicSpray_linearODE_unique_Ioo
      hAContinuous (by constructor <;> linarith) hQderiv hRderiv (hQ0.trans hR0.symm)
    have htI : t ∈ Ioo (-δ) δ := by
      change dist t 0 < δ at ht
      rw [dist_zero_right, Real.norm_eq_abs] at ht
      exact abs_lt.mp ht
    obtain ⟨_, hderivAlpha, _⟩ := hflowAll q hq' t
      (ball_subset_ball (le_of_lt hδlt) ht)
    have hderivMap :
        fderiv ℝ (fun q' => α (q', t)) q direction = Q t := by
      have h := congrArg
        (fun T : (Ambient × Ambient) →L[ℝ] (Ambient × Ambient) => T direction)
        hderivAlpha.fderiv
      simpa [Q, L] using h
    calc
      (fderiv ℝ (fun q' => α (q', t)) q direction).1 = (Q t).1 :=
        congrArg Prod.fst hderivMap
      _ = (R t).1 := congrArg Prod.fst (hunique htI)
      _ = (k * t - 1) • (α (q, t)).1 := by
        simp [R, a, γ]
  · intro q hq hqnorm hqorth t ht
    let γ : ℝ → Ambient × Ambient := fun s => α (q, s)
    have hq' := hqBig q hq
    have hγ0 : γ 0 = q := by simpa [γ] using (hinitial q hq').1
    have hpos : ∀ s ∈ Ioo (-δ) δ, (γ s).1 ≠ 0 := by
      intro s hs
      obtain ⟨hpos, _, _⟩ := hflowFamily q hq' s
        (hclosedBall s ⟨hs.1.le, hs.2.le⟩)
      exact hpos
    have hflow : ∀ s ∈ Ioo (-δ) δ,
        HasDerivAt γ (articleAuxiliaryAmbientGeodesicSpray (γ s)) s := by
      intro s hs
      obtain ⟨_, hderiv, _⟩ := hflowFamily q hq' s
        (hclosedBall s ⟨hs.1.le, hs.2.le⟩)
      simpa [γ] using hderiv
    have hunit0 : inner ℝ (γ 0).1 (γ 0).1 = 1 := by
      rw [hγ0, real_inner_self_eq_norm_sq, hqnorm]
      norm_num
    have htangent0 : inner ℝ (γ 0).1 (γ 0).2 = 0 := by
      rw [hγ0]
      exact hqorth
    have hunitSphere := articleAuxiliaryAmbientGeodesicSpray_unitSphereOnInterval
      γ (-δ) δ hpos hflow (by constructor <;> linarith) hunit0 htangent0
    have htI : t ∈ Ioo (-δ) δ := by
      change dist t 0 < δ at ht
      rw [dist_zero_right, Real.norm_eq_abs] at ht
      exact abs_lt.mp ht
    have hunitT := (hunitSphere t htI).1
    have hsquare : ‖(γ t).1‖ ^ 2 = 1 := by
      simpa only [real_inner_self_eq_norm_sq] using hunitT
    have hnormT : ‖(γ t).1‖ = 1 := by
      nlinarith [norm_nonneg (γ t).1]
    simpa [γ] using hnormT


end
end SteklovLean.Realization.Finite



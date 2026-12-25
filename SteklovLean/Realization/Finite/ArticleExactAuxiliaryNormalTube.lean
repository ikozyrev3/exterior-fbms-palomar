module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import SteklovLean.HigherCodimensionStandardExteriorFBMS
public import SteklovLean.Realization.Finite.ArticleAuxiliaryAmbientGeodesicFlow

@[expose] public section

/-! The exact unit-normal exponential tube for the pinned Section 2 metric.
Its phase uses `Omega⁻¹ N`, and the common flow is the actual cutoff-metric
spray on both the compact transition and the flat unbounded tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Metric
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.Realization.Finite

open HigherCodimensionImmersionCoordinates
open HigherCodimensionImmersionChartConormal
open HigherCodimensionStandardExteriorFBMS (standardBasis)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {F : C2Immersion 3 (M := M) (𝓡∂ 2)}


/-- At unit position, the exact cutoff-metric spray agrees with the cylinder
spray used for the article's normalized sphere geodesics. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_cylinder_of_unit_radius
    (p v : ExteriorAmbient) (hp : ‖p‖ = 1) :
    articleSectionTwoAuxiliaryAmbientGeodesicSpray (p, v) =
      articleAuxiliaryAmbientGeodesicSpray (p, v) := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hp
    norm_num at hp
  have hExact := articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_chartSpray
    (c := 0) p v hp0
  have hCylinder := articleAuxiliaryAmbientGeodesicSpray_eq_exactSectionTwo_chartSpray
    (c := 0) p v (by simp [hp]) (by simp [hp])
  exact hExact.trans hCylinder.symm

/-- On the open inverse-radius collar, the exact cutoff metric and the
cylinder model have the same radial geodesic coefficient. The collar is open
across the physical sphere, which is needed when comparing smooth local flow
families in a full phase neighborhood. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicCoefficient_eq_inv_sq_on_open_collar
    {r : ℝ} (hrlo : (1 / 2 : ℝ) < r) (hrhi : r < 2) :
    articleSectionTwoAuxiliaryAmbientGeodesicCoefficient r = r⁻¹ ^ 2 := by
  have hδ : 0 < min (r - (1 / 2 : ℝ)) (2 - r) :=
    lt_min (by linarith) (by linarith)
  have hprofile : articleSectionTwoAuxiliaryAmbientOmegaProfile =ᶠ[𝓝 r]
      fun s : ℝ => s⁻¹ := by
    filter_upwards [Metric.ball_mem_nhds r hδ] with s hs
    have hdist : |s - r| < min (r - (1 / 2 : ℝ)) (2 - r) := by
      simpa [Real.dist_eq] using hs
    rw [abs_sub_lt_iff] at hdist
    have hslo : (1 / 2 : ℝ) ≤ s := by
      have hbound := min_le_left (r - (1 / 2 : ℝ)) (2 - r)
      linarith
    have hshi : s ≤ 2 := by
      have hbound := min_le_right (r - (1 / 2 : ℝ)) (2 - r)
      linarith
    calc
      articleSectionTwoAuxiliaryAmbientOmegaProfile s =
          articleSectionTwoAuxiliaryOmegaProfile s :=
        articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_sectionTwo_of_half_le hslo
      _ = s⁻¹ := articleSectionTwoAuxiliaryOmegaProfile_eq_inv_of_le_two
        (by linarith [hslo]) hshi
  have hprofileSq : (fun s : ℝ => s⁻¹ ^ 2) =ᶠ[𝓝 r]
      fun s => articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2 := by
    filter_upwards [hprofile] with s hs
    rw [hs]
  have hrpos : 0 < r := by linarith
  have hderivInv : HasDerivAt (fun s : ℝ => s⁻¹ ^ 2) (-2 * r⁻¹ ^ 3) r := by
    convert (hasDerivAt_inv hrpos.ne').pow 2 using 1 <;>
      first | rfl | (norm_num; field_simp [hrpos.ne'])
  have hderiv : deriv
      (fun s : ℝ => articleSectionTwoAuxiliaryAmbientOmegaProfile s ^ 2) r =
        -2 * r⁻¹ ^ 3 :=
    (hderivInv.congr_of_eventuallyEq hprofileSq.symm).deriv
  have hprofileAt : articleSectionTwoAuxiliaryAmbientOmegaProfile r = r⁻¹ := by
    calc
      articleSectionTwoAuxiliaryAmbientOmegaProfile r =
          articleSectionTwoAuxiliaryOmegaProfile r :=
        articleSectionTwoAuxiliaryAmbientOmegaProfile_eq_sectionTwo_of_half_le
          (by linarith)
      _ = r⁻¹ := articleSectionTwoAuxiliaryOmegaProfile_eq_inv_of_le_two
        (by linarith) (by linarith)
  rw [articleSectionTwoAuxiliaryAmbientGeodesicCoefficient, hderiv, hprofileAt]
  field_simp [hrpos.ne']

/-- The exact Section 2 spray agrees with the cylinder spray throughout an
open phase collar containing every unit-position phase. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_cylinder_on_open_collar
    (p v : ExteriorAmbient) (hpLower : (1 / 2 : ℝ) < ‖p‖)
    (hpUpper : ‖p‖ < 2) :
    articleSectionTwoAuxiliaryAmbientGeodesicSpray (p, v) =
      articleAuxiliaryAmbientGeodesicSpray (p, v) := by
  have hcoeff := articleSectionTwoAuxiliaryAmbientGeodesicCoefficient_eq_inv_sq_on_open_collar
    hpLower hpUpper
  have hp0 : ‖p‖ ≠ 0 := ne_of_gt (by linarith)
  change (v, articleSectionTwoAuxiliaryAmbientGeodesicCoefficient ‖p‖ •
      (((2 : ℝ) * inner ℝ p v) • v - inner ℝ v v • p)) =
    (v, (inner ℝ p p)⁻¹ •
      (((2 : ℝ) * inner ℝ p v) • v - inner ℝ v v • p))
  rw [hcoeff, real_inner_self_eq_norm_sq p]
  have hinv : (‖p‖ ^ 2)⁻¹ = ‖p‖⁻¹ ^ 2 := by
    rw [pow_two]
    field_simp
  rw [hinv]

/-- An exact Section 2 flow preserves the unit sphere and its tangent phase
when it starts from a unit tangent phase. The proof uses local ODE uniqueness
against the cylinder spray and then continuation across the connected time
interval; the metric spray is only identified with the cylinder spray on the
unit sphere. -/
theorem articleSectionTwoAuxiliaryAmbientGeodesicSpray_preserves_unitSphere
    (η : ℝ) (V : Set (ExteriorAmbient × ExteriorAmbient))
    (β : ((ExteriorAmbient × ExteriorAmbient) × ℝ) →
      ExteriorAmbient × ExteriorAmbient)
    (hη : 0 < η)
    (hβ0 : ∀ z ∈ V, β (z, 0) = z)
    (hβflow : ∀ z ∈ V, ∀ t ∈ Metric.ball (0 : ℝ) η,
      (β (z, t)).1 ≠ 0 ∧
      HasDerivAt (fun s => β (z, s))
        (articleSectionTwoAuxiliaryAmbientGeodesicSpray (β (z, t))) t)
    (z : ExteriorAmbient × ExteriorAmbient) (hz : z ∈ V)
    (hunit : inner ℝ z.1 z.1 = 1)
    (htangent : inner ℝ z.1 z.2 = 0) :
    ∀ t ∈ Metric.ball (0 : ℝ) η,
      inner ℝ (β (z, t)).1 (β (z, t)).1 = 1 ∧
      inner ℝ (β (z, t)).1 (β (z, t)).2 = 0 := by
  let γ : ℝ → ExteriorAmbient × ExteriorAmbient := fun t => β (z, t)
  let I : Set ℝ := Set.Ioo (-η) η
  have htimeBall (t : ℝ) (ht : t ∈ I) : t ∈ Metric.ball (0 : ℝ) η := by
    have ht' : |t| < η := by
      simpa [I, abs_lt] using ht
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht'
  have hballTime (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) η) : t ∈ I := by
    have ht' : |t| < η := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    simpa [I, abs_lt] using ht'
  have hzero : (0 : ℝ) ∈ I := by
    change -η < 0 ∧ 0 < η
    exact ⟨by linarith, hη⟩
  have hγzero : γ 0 = z := by
    exact hβ0 z hz
  have hγpos : ∀ t ∈ I, (γ t).1 ≠ 0 := by
    intro t ht
    exact (hβflow z hz t (htimeBall t ht)).1
  have hγflow : ∀ t ∈ I,
      HasDerivAt γ (articleSectionTwoAuxiliaryAmbientGeodesicSpray (γ t)) t := by
    intro t ht
    exact (hβflow z hz t (htimeBall t ht)).2
  let Q : ℝ → ℝ := fun t => inner ℝ (γ t).1 (γ t).1
  let A : ℝ → ℝ := fun t => inner ℝ (γ t).1 (γ t).2
  let E : Set I := {t | Q t.1 = 1 ∧ A t.1 = 0}
  have hlocal (t₀ : ℝ) (ht₀ : t₀ ∈ I)
      (hQ₀ : Q t₀ = 1) (hA₀ : A t₀ = 0) :
      ∃ ε > 0, ∀ t ∈ Metric.ball t₀ ε, Q t = 1 ∧ A t = 0 := by
    let q₀ := γ t₀
    have hq₀pos : q₀.1 ≠ 0 := hγpos t₀ ht₀
    have hq₀normsq : ‖q₀.1‖ ^ 2 = 1 := by
      simpa [real_inner_self_eq_norm_sq, q₀, Q] using hQ₀
    have hq₀norm : ‖q₀.1‖ = 1 := by
      have hn := norm_nonneg q₀.1
      nlinarith
    obtain ⟨δ, α, hδ, hαsmooth, hαzero, hαflow⟩ :=
      articleAuxiliaryAmbientGeodesicSpray_exists_smooth_flow q₀.1 q₀.2
        (by rw [hq₀norm])
    let γold : ℝ → ExteriorAmbient × ExteriorAmbient := fun s => α (q₀, s)
    have hballToI (s : ℝ) (hs : s ∈ Metric.ball (0 : ℝ) δ) :
        s ∈ Set.Ioo (-δ) δ := by
      have hs' : |s| < δ := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
      simpa [abs_lt] using hs'
    have hIToBall (s : ℝ) (hs : s ∈ Set.Ioo (-δ) δ) :
        s ∈ Metric.ball (0 : ℝ) δ := by
      have hs' : |s| < δ := by simpa [abs_lt] using hs
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs'
    have hzeroOld : (0 : ℝ) ∈ Set.Ioo (-δ) δ := by
      constructor <;> linarith
    have holdpos : ∀ s ∈ Set.Ioo (-δ) δ, (γold s).1 ≠ 0 := by
      intro s hs
      exact (hαflow q₀ (Metric.mem_ball_self hδ) s (hIToBall s hs)).1
    have holdflow : ∀ s ∈ Set.Ioo (-δ) δ,
        HasDerivAt γold (articleAuxiliaryAmbientGeodesicSpray (γold s)) s := by
      intro s hs
      exact (hαflow q₀ (Metric.mem_ball_self hδ) s (hIToBall s hs)).2.1
    have hunitOld : inner ℝ (γold 0).1 (γold 0).1 = 1 := by
      have hzero' : γold 0 = q₀ := by
        simpa [γold] using hαzero q₀ (Metric.mem_ball_self hδ)
      rw [hzero']
      simpa [q₀, Q] using hQ₀
    have htangentOld : inner ℝ (γold 0).1 (γold 0).2 = 0 := by
      have hzero' : γold 0 = q₀ := by
        simpa [γold] using hαzero q₀ (Metric.mem_ball_self hδ)
      rw [hzero']
      simpa [q₀, A] using hA₀
    have holdSphere := articleAuxiliaryAmbientGeodesicSpray_unitSphereOnInterval
      γold (-δ) δ holdpos holdflow hzeroOld hunitOld htangentOld
    have hshift (s : ℝ) (hs : t₀ + s ∈ Metric.ball (0 : ℝ) η) :
        HasDerivAt (fun u => γ (t₀ + u))
          (articleSectionTwoAuxiliaryAmbientGeodesicSpray (γ (t₀ + s))) s := by
      simpa [γ] using
        (hβflow z hz (t₀ + s) hs).2.comp_const_add t₀ s
    have hmargin : 0 < η - |t₀| := by
      have ht₀' : |t₀| < η := by simpa [I, abs_lt] using ht₀
      linarith
    have hshift0 : HasDerivAt (fun u => γ (t₀ + u))
        (articleSectionTwoAuxiliaryAmbientGeodesicSpray (γ t₀)) 0 := by
      simpa using hshift 0 (by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
          (show |t₀| < η by simpa [I, abs_lt] using ht₀))
    have hfield : ContDiffAt ℝ 1
        articleSectionTwoAuxiliaryAmbientGeodesicSpray q₀ :=
      (articleSectionTwoAuxiliaryAmbientGeodesicSpray_contDiffOn.contDiffAt
        (articleAuxiliaryAmbientGeodesicDomain_isOpen.mem_nhds hq₀pos)).of_le
          (by norm_num)
    obtain ⟨K, S, hS, hLip⟩ := hfield.exists_lipschitzOnWith
    have hshiftCenter : (fun s => γ (t₀ + s)) 0 = q₀ := by
      simp [q₀, γ]
    have hSshift : S ∈ 𝓝 ((fun s => γ (t₀ + s)) 0) := by
      rw [hshiftCenter]
      exact hS
    have hγshiftS : ∀ᶠ s in 𝓝 (0 : ℝ), γ (t₀ + s) ∈ S :=
      hshift0.continuousAt.preimage_mem_nhds hSshift
    have hold0 : γold 0 = q₀ := by
      simpa [γold] using hαzero q₀ (Metric.mem_ball_self hδ)
    have holdS : ∀ᶠ s in 𝓝 (0 : ℝ), γold s ∈ S := by
      have holdderiv := holdflow 0 hzeroOld
      have holdderiv0 : HasDerivAt γold
          (articleAuxiliaryAmbientGeodesicSpray (γold 0)) 0 := by
        simpa using holdderiv
      have hSold : S ∈ 𝓝 (γold 0) := by rw [hold0]; exact hS
      exact holdderiv0.continuousAt.preimage_mem_nhds hSold
    have hexactODE : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun u => γ (t₀ + u))
          (articleSectionTwoAuxiliaryAmbientGeodesicSpray (γ (t₀ + s))) s := by
      have hε : 0 < (η - |t₀|) / 2 := by positivity
      filter_upwards [Metric.ball_mem_nhds 0 hε] with s hs
      have hs' : |s| < (η - |t₀|) / 2 := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs
      have htime : |t₀ + s| < η := by
        calc
          |t₀ + s| ≤ |t₀| + |s| := abs_add_le _ _
          _ < |t₀| + (η - |t₀|) := by linarith
          _ = η := by ring
      have htimeBall : t₀ + s ∈ Metric.ball (0 : ℝ) η := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using htime
      exact hshift s htimeBall
    have holdExact : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt γold
          (articleSectionTwoAuxiliaryAmbientGeodesicSpray (γold s)) s := by
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with s hs
      have hsI : s ∈ Set.Ioo (-δ) δ := hballToI s hs
      have hs := holdflow s hsI
      have hq := holdSphere s hsI
      have hnormsq : ‖(γold s).1‖ ^ 2 = 1 := by
        simpa [real_inner_self_eq_norm_sq] using hq.1
      have hnorm : ‖(γold s).1‖ = 1 := by
        have hn := norm_nonneg (γold s).1
        nlinarith
      have hspray := articleSectionTwoAuxiliaryAmbientGeodesicSpray_eq_cylinder_of_unit_radius
        (γold s).1 (γold s).2 hnorm
      have hspray' : articleAuxiliaryAmbientGeodesicSpray (γold s) =
          articleSectionTwoAuxiliaryAmbientGeodesicSpray (γold s) := by
        simpa using hspray.symm
      exact hs.congr_deriv hspray'
    have hsame0 : (fun s => γ (t₀ + s)) 0 = γold 0 := by
      simpa [q₀] using hold0.symm
    have heq := ODE_solution_unique_of_eventually
      (K := K) (v := fun _ : ℝ => articleSectionTwoAuxiliaryAmbientGeodesicSpray)
      (s := fun _ : ℝ => S)
      (Filter.Eventually.of_forall fun _ => hLip)
      (hexactODE.and hγshiftS) (holdExact.and holdS) hsame0
    obtain ⟨ρ, hρ, heqball⟩ := Metric.mem_nhds_iff.mp heq
    let ε := min ρ δ
    have hε : 0 < ε := lt_min hρ hδ
    refine ⟨ε, hε, ?_⟩
    intro t ht
    let s := t - t₀
    have hsρ : s ∈ Metric.ball (0 : ℝ) ρ := by
      apply Metric.mem_ball.mpr
      dsimp [s]
      have hdist : |t - t₀| < ε := by
        simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using ht
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
        lt_of_lt_of_le hdist (min_le_left _ _)
    have hsδ : s ∈ Metric.ball (0 : ℝ) δ := by
      apply Metric.mem_ball.mpr
      dsimp [s]
      have hdist : |t - t₀| < ε := by
        simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] using ht
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
        lt_of_lt_of_le hdist (min_le_right _ _)
    have hsI : s ∈ Set.Ioo (-δ) δ := hballToI s hsδ
    have heq' : γ t = γold s := by
      have h := heqball hsρ
      simpa [s] using h
    have hOld := holdSphere s hsI
    constructor
    · simpa [Q, heq'] using hOld.1
    · simpa [A, heq'] using hOld.2
  have hγcontinuous : ContinuousOn γ I := by
    intro t ht
    exact (hγflow t ht).continuousAt.continuousWithinAt
  let γI : I → ExteriorAmbient × ExteriorAmbient := fun t => γ t.1
  have hγIcontinuous : Continuous γI := hγcontinuous.domRestrict
  let QI : I → ℝ := fun t => inner ℝ (γI t).1 (γI t).1
  let AI : I → ℝ := fun t => inner ℝ (γI t).1 (γI t).2
  have hQI : Continuous QI := by
    exact continuous_inner.comp
      ((continuous_fst.comp hγIcontinuous).prodMk (continuous_fst.comp hγIcontinuous))
  have hAI : Continuous AI := by
    exact continuous_inner.comp
      ((continuous_fst.comp hγIcontinuous).prodMk (continuous_snd.comp hγIcontinuous))
  have hEclosed : IsClosed E := by
    change IsClosed (QI ⁻¹' ({1} : Set ℝ) ∩ AI ⁻¹' ({0} : Set ℝ))
    exact (isClosed_singleton.preimage hQI).inter (isClosed_singleton.preimage hAI)
  have hEopen : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨ε, hε, hlocal⟩ := hlocal t.1 t.2 ht.1 ht.2
    have hval : ∀ᶠ s : I in 𝓝 t, s.1 ∈ Metric.ball t.1 ε :=
      continuous_subtype_val.continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds t.1 hε)
    filter_upwards [hval] with s hs
    change Q s.1 = 1 ∧ A s.1 = 0
    exact hlocal s.1 hs
  letI : PreconnectedSpace I := Subtype.preconnectedSpace (isPreconnected_Ioo)
  have hEall : E = Set.univ :=
    IsClopen.eq_univ ⟨hEclosed, hEopen⟩ ⟨⟨0, hzero⟩, by
      change Q 0 = 1 ∧ A 0 = 0
      simpa [Q, A, γ, hγzero] using And.intro hunit htangent⟩
  intro t ht
  have hE : (⟨t, hballTime t ht⟩ : I) ∈ E := by
    rw [hEall]
    simp
  change Q t = 1 ∧ A t = 0 at hE
  exact hE


end SteklovLean.Realization.Finite



module

public import SteklovLean.Realization.Finite.GraphBernsteinPositivity
public import SteklovLean.Realization.Finite.GraphScaleProducts

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal NNReal BigOperators
namespace SteklovLean.Realization.Finite

theorem heightGraphLinearized_lower_of_density_bound (f : ℂ → ℝ) (z : ℂ)
    {B : ℝ} (hB : 1 ≤ B) (hW : heightGraphAreaDensity f z ≤ B) (v : ℂ) :
    (v.re^2+v.im^2)/B^3 ≤ heightGraphLinearizedQuadratic f z v := by
  apply le_trans _ (heightGraphLinearizedQuadratic_lower f z v)
  apply div_le_div_of_nonneg_left (by positivity)
    (pow_pos (heightGraphAreaDensity_pos f z) 3)
  exact pow_le_pow_left₀ (le_of_lt (heightGraphAreaDensity_pos f z)) hW 3

theorem graphDyadicCutoff_uniform_properties :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℂ, ∀ a δ : ℝ, 0 ≤ a → 0 < δ → ∀ n : ℕ,
      ContDiff ℝ ∞ (graphDyadicCutoff c a δ n) ∧
      HasCompactSupport (graphDyadicCutoff c a δ n) ∧
      tsupport (graphDyadicCutoff c a δ n) ⊆ Metric.closedBall c (graphDyadicRadius a δ n) ∧
      (∀ z ∈ Metric.closedBall c (graphDyadicRadius a δ (n+1)), graphDyadicCutoff c a δ n z = 1) ∧
      (∀ z : ℂ, ‖fderiv ℝ (graphDyadicCutoff c a δ n) z‖ ≤ (4*C/δ)*(2 : ℝ)^n) := by
  obtain ⟨C, hC, hb⟩ := graphPlanarCutoff_exists_uniform_bound
  refine ⟨C, hC, ?_⟩
  intro c a δ ha hδ n
  obtain ⟨hr, hR, _⟩ := graphDyadicRadius_bounds ha hδ n
  refine ⟨graphPlanarCutoff_contDiff _ _ _, graphPlanarCutoff_hasCompactSupport hr hR,
    graphPlanarCutoff_support hr hR, fun z hz ↦ graphPlanarCutoff_one hr hR hz, ?_⟩
  intro z
  have hh := hb c _ _ hr hR z
  rw [graphDyadicRadius_gap] at hh
  convert! hh using 1
  rw [pow_succ]
  field_simp
  <;> ring

open Bundle Manifold
open scoped Manifold
open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionPullbackMetric
variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (F : C2Immersion 3 (M := M) (𝓡∂ 2))

theorem ArticleExteriorMinimalSurface.graph_power_cutoff_L2_of_density_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ {z : ℂ | G.radius < ‖z‖})
    (B : ℝ) (hB : 1 ≤ B) (hW : ∀ z ∈ K, heightGraphAreaDensity G.height z ≤ B) :
    ∀ η : ℂ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ K → ∀ v : ℂ, ∀ k : ℕ,
      (∫ z, ‖fderiv ℝ (fun w ↦ η w*(fderiv ℝ G.height w v)^(k+1)) z‖^2) ≤
        (8*((k : ℝ)+1)^2*B^3+2)*
          (∫ z, graphCutoffEuclideanError (fun w ↦ (fderiv ℝ G.height w v)^(k+1)) η z) := by
  have hs := isOpen_complexExterior G.radius
  intro η hη hc hηK v k
  have hsupp := hηK.trans hKs
  have hu : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ G.height w v) {z : ℂ | G.radius < ‖z‖} :=
    (G.height_smooth.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hi := graphCutoff_L2_from_energy hs G.height_smooth (hu.pow (k+1)) hη hc hsupp B hB
    (fun z hz w ↦ heightGraphLinearized_lower_of_density_bound G.height z hB (hW z (hηK hz)) w)
  have hp := S.graph_integer_power_energy F G η hη hc hsupp v k
  obtain ⟨_, _, hH⟩ := graphPowerCutoffs_integrable hs G.height_smooth hu hη hc hsupp k
  have hR := graphCutoffEuclideanError_integrable hs (hu.pow (k+1)) hη hc hsupp
  have hcomp := integral_mono hH hR (graphPowerError_le_euclidean G.height
    (fun w ↦ fderiv ℝ G.height w v) η k)
  have hfac : 0 ≤ 2*B^3 := by positivity
  have hm := mul_le_mul_of_nonneg_left hp hfac
  have hm2 := mul_le_mul_of_nonneg_left hcomp
    (show 0 ≤ 8*((k : ℝ)+1)^2*B^3 from by positivity)
  nlinarith


theorem ArticleExteriorMinimalSurface.graph_power_sobolev_energy_step_of_density_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ {z : ℂ | G.radius < ‖z‖})
    (B : ℝ) (hB : 1 ≤ B) (hW : ∀ z ∈ K, heightGraphAreaDensity G.height z ≤ B) :
    ∀ η : ℂ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ K → ∀ v : ℂ, ∀ k : ℕ,
      (eLpNorm (fun z ↦ η z*(fderiv ℝ G.height z v)^(k+1)) 4 volume)^2 ≤
        (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) (4/3) : ℝ≥0∞)^2 *
          (volume K)^(1/2 : ℝ) *
          ENNReal.ofReal ((8*((k : ℝ)+1)^2*B^3+2)*
            (∫ z, graphCutoffEuclideanError (fun w ↦ (fderiv ℝ G.height w v)^(k+1)) η z)) := by
  have henergy := S.graph_power_cutoff_L2_of_density_bound F G hK hKs B hB hW
  intro η hη hc hηK v k
  have hs := isOpen_complexExterior G.radius
  have hsupp := hηK.trans hKs
  have hu : ContDiffOn ℝ ∞ (fun w ↦ (fderiv ℝ G.height w v)^(k+1))
      {z : ℂ | G.radius < ‖z‖} :=
    ((G.height_smooth.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply
      contDiffOn_const).pow (k+1)
  have ht := compactCutoff_mul_contDiff hs hu hη hsupp
  have htc := hc.mul_right (f' := fun w ↦ (fderiv ℝ G.height w v)^(k+1))
  have hts := (tsupport_mul_subset_left (f := η)
    (g := fun w ↦ (fderiv ℝ G.height w v)^(k+1))).trans hηK
  have hh := graphPlane_sobolev_L4_squared ht htc hts
    (graphCutoff_fderiv_sq_integrable hs hu hη hc hsupp)
  apply hh.trans
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (henergy η hη hc hηK v k)) _


theorem ArticleExteriorMinimalSurface.graph_derivative_Lp_recurrence_of_density_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ {z : ℂ | G.radius < ‖z‖})
    (B : ℝ) (hB : 1 ≤ B) (hW : ∀ z ∈ K, heightGraphAreaDensity G.height z ≤ B) :
    ∀ R : Set ℂ, IsCompact R → R ⊆ K →
      ∀ η : ℂ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ R → ∀ L : ℝ, 0 ≤ L → (∀ z ∈ R, ‖fderiv ℝ η z‖ ≤ L) →
      ∀ A : Set ℂ, MeasurableSet A → (∀ z ∈ A, η z = 1) → ∀ v : ℂ, ∀ k : ℕ,
      (eLpNorm (fun z ↦ fderiv ℝ G.height z v) (4*(k+1)) (volume.restrict A))^(2*(k+1)) ≤
        (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) (4/3) : ℝ≥0∞)^2 *
          (volume K)^(1/2 : ℝ) * ENNReal.ofReal ((8*((k : ℝ)+1)^2*B^3+2)*L^2) *
          (eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(k+1)) (volume.restrict R))^(2*(k+1)) := by
  have hgain := S.graph_power_sobolev_energy_step_of_density_bound F G hK hKs B hB hW
  intro R hR hRK η hη hc hηR L hL hbound A hA hηA v k
  have hh0 := hgain η hη hc (hηR.trans hRK) v k
  have hs := isOpen_complexExterior G.radius
  have hu : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ G.height w v) {z : ℂ | G.radius < ‖z‖} :=
    (G.height_smooth.fderiv_of_isOpen hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have hmeasR : AEStronglyMeasurable (fun z ↦ fderiv ℝ G.height z v)
      (volume.restrict R) :=
    (hu.continuousOn.mono (hRK.trans hKs)).aestronglyMeasurable hR.measurableSet
  have hAR : A ⊆ R := by
    intro z hz
    by_contra hzR
    have hznot : z ∉ tsupport η := fun hzs ↦ hzR (hηR hzs)
    have hzero : η z = 0 := image_eq_zero_of_notMem_tsupport hznot
    have hone := hηA z hz
    rw [hzero] at hone
    norm_num at hone
  have hmeasA : AEStronglyMeasurable (fun z ↦ fderiv ℝ G.height z v)
      (volume.restrict A) :=
    (hu.continuousOn.mono (hAR.trans (hRK.trans hKs))).aestronglyMeasurable hA
  have hi : Integrable (fun z ↦ ((fderiv ℝ G.height z v)^(k+1))^2) (volume.restrict R) :=
    (((hu.pow (k+1)).pow 2).continuousOn.mono (hRK.trans hKs)).integrableOn_compact hR
  have he := real_power_integral_eq_eLpNorm (volume.restrict R)
    (fun z ↦ fderiv ℝ G.height z v) hmeasR (k+1) (by omega) hi
  have hleft := pow_le_pow_left₀ (show (0 : ℝ≥0∞) ≤
      eLpNorm (fun z ↦ (fderiv ℝ G.height z v)^(k+1)) 4 (volume.restrict A) from bot_le)
    (eLpNorm_inner_le_cutoff (u := fun z ↦ (fderiv ℝ G.height z v)^(k+1)) hA hηA 4) 2
  rw [real_eLpNorm_nat_pow (volume.restrict A) (fun z ↦ fderiv ℝ G.height z v)
    hmeasA 4
    (k+1) (by omega)] at hleft
  have herr := graphCutoffEuclideanError_integral_le hs (hu.pow (k+1)) hη hc hηR hR
    (hRK.trans hKs) L hL hbound
  have hcoef : 0 ≤ 8*((k : ℝ)+1)^2*B^3+2 := by positivity
  have herror := mul_le_mul_of_nonneg_left herr hcoef
  have hh := hh0.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal herror) _)
  have hfac : 0 ≤ (8*((k : ℝ)+1)^2*B^3+2)*L^2 := by positivity
  rw [← mul_assoc, ENNReal.ofReal_mul hfac, he] at hh
  have htotal := hleft.trans hh
  simpa only [← pow_mul, Nat.mul_comm, mul_assoc, Nat.cast_add, Nat.cast_one] using! htotal


theorem ArticleExteriorMinimalSurface.graph_derivative_Lp_rooted_recurrence_of_density_bound
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    {K : Set ℂ} (hK : IsCompact K) (hKs : K ⊆ {z : ℂ | G.radius < ‖z‖})
    (B : ℝ) (hB : 1 ≤ B) (hW : ∀ z ∈ K, heightGraphAreaDensity G.height z ≤ B) :
    ∀ R : Set ℂ, IsCompact R → R ⊆ K →
      ∀ η : ℂ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ R → ∀ L : ℝ, 0 ≤ L → (∀ z ∈ R, ‖fderiv ℝ η z‖ ≤ L) →
      ∀ A : Set ℂ, MeasurableSet A → (∀ z ∈ A, η z = 1) → ∀ v : ℂ, ∀ k : ℕ,
      eLpNorm (fun z ↦ fderiv ℝ G.height z v) (4*(k+1)) (volume.restrict A) ≤
        (graphLpStepFactor K B L (k+1))^(1/(2*((k : ℝ)+1))) *
          eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(k+1)) (volume.restrict R) := by
  have hrec := S.graph_derivative_Lp_recurrence_of_density_bound F G hK hKs B hB hW
  intro R hR hRK η hη hc hηR L hL hbound A hA hηA v k
  have hh := hrec R hR hRK η hη hc hηR L hL hbound A hA hηA v k
  have hi : (eLpNorm (fun z ↦ fderiv ℝ G.height z v) (4*(k+1)) (volume.restrict A))^(2*(k+1)) ≤
      graphLpStepFactor K B L (k+1) *
        (eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(k+1)) (volume.restrict R))^(2*(k+1)) := by
    simpa only [graphLpStepFactor, Nat.cast_add, Nat.cast_one, mul_assoc] using! hh
  have hroot := ennreal_nat_power_root_bound (2*(k+1)) (by omega) hi
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using! hroot


theorem ArticleExteriorMinimalSurface.graph_uniform_dyadic_Lp_recurrence
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℂ, ∀ a δ : ℝ, 0 ≤ a → 0 < δ →
      Metric.closedBall c (a+δ) ⊆ {z : ℂ | G.radius < ‖z‖} →
      (∀ z ∈ Metric.closedBall c (a+δ), heightGraphAreaDensity G.height z ≤ B) →
      ∀ n : ℕ, ∀ v : ℂ,
      eLpNorm (fun z ↦ fderiv ℝ G.height z v) (4*(2 : ℝ≥0∞)^n)
        (volume.restrict (Metric.closedBall c (graphDyadicRadius a δ (n+1)))) ≤
      (graphLpStepFactor (Metric.closedBall c (a+δ)) B ((4*C/δ)*(2 : ℝ)^n) (2^n))^
        (1/(2*(2 : ℝ)^n)) *
      eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(2 : ℝ≥0∞)^n)
        (volume.restrict (Metric.closedBall c (graphDyadicRadius a δ n))) := by
  obtain ⟨C,hC,hcut⟩ := graphDyadicCutoff_uniform_properties
  refine ⟨C,hC,?_⟩
  intro c a δ ha hδ hKs hW
  have hrec := S.graph_derivative_Lp_rooted_recurrence_of_density_bound F G
    (isCompact_closedBall c (a+δ)) hKs B hB hW
  have hc := hcut c a δ ha hδ
  intro n v
  obtain ⟨hη, hcompact, hsupp, hone, hderiv⟩ := hc n
  have hR := (graphDyadicRadius_bounds ha hδ n).2.2
  have hrsub : Metric.closedBall c (graphDyadicRadius a δ n) ⊆ Metric.closedBall c (a+δ) :=
    Metric.closedBall_subset_closedBall hR
  have hpos : 0 < (2 : ℕ)^n := pow_pos (by decide) n
  have hk : 2^n-1+1 = (2 : ℕ)^n := by omega
  have hh := hrec _ (isCompact_closedBall c _) hrsub _ hη hcompact hsupp
    ((4*C/δ)*(2 : ℝ)^n) (by positivity) (fun z _ ↦ hderiv z)
    _ Metric.isClosed_closedBall.measurableSet hone v (2^n-1)
  have he : (((2^n-1 : ℕ) : ℝ≥0∞)+1) = (2 : ℝ≥0∞)^n := by
    calc
      _ = ((2^n-1+1 : ℕ) : ℝ≥0∞) := by simp
      _ = _ := by rw [hk]; simp
  simpa only [hk, he, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ (2 : ℕ)^n),
    Nat.cast_pow, Nat.cast_ofNat, sub_add_cancel] using! hh

theorem ArticleExteriorMinimalSurface.graph_uniform_dyadic_finite_iteration
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℂ, ∀ a δ : ℝ, 0 ≤ a → 0 < δ →
      Metric.closedBall c (a+δ) ⊆ {z : ℂ | G.radius < ‖z‖} →
      (∀ z ∈ Metric.closedBall c (a+δ), heightGraphAreaDensity G.height z ≤ B) →
      ∀ N : ℕ, ∀ v : ℂ,
      eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(2 : ℝ≥0∞)^N)
        (volume.restrict (Metric.closedBall c (graphDyadicRadius a δ N))) ≤
      (∏ n ∈ Finset.range N, graphDyadicStep (Metric.closedBall c (a+δ)) B C δ n)*
      eLpNorm (fun z ↦ fderiv ℝ G.height z v) 2 (volume.restrict (Metric.closedBall c (a+δ))) := by
  obtain ⟨C,hC,hrecs⟩ := S.graph_uniform_dyadic_Lp_recurrence F G B hB
  refine ⟨C,hC,?_⟩
  intro c a δ ha hδ hKs hW
  have hrec := hrecs c a δ ha hδ hKs hW
  intro N v
  have hstep : ∀ n, eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(2 : ℝ≥0∞)^(n+1))
      (volume.restrict (Metric.closedBall c (graphDyadicRadius a δ (n+1)))) ≤
      graphDyadicStep (Metric.closedBall c (a+δ)) B C δ n *
      eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(2 : ℝ≥0∞)^n)
      (volume.restrict (Metric.closedBall c (graphDyadicRadius a δ n))) := by
    intro n
    convert! hrec n v using 1 <;> simp [graphDyadicStep, pow_succ] <;> ring
  let normSeq : ℕ → ℝ≥0∞ := fun n ↦
    eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(2 : ℝ≥0∞)^n)
      (volume.restrict (Metric.closedBall c (graphDyadicRadius a δ n)))
  let factorSeq : ℕ → ℝ≥0∞ := fun n ↦
    graphDyadicStep (Metric.closedBall c (a+δ)) B C δ n
  have hstep' : ∀ n, normSeq (n+1) ≤ factorSeq n * normSeq n := by
    intro n
    exact hstep n
  have hh := ennreal_recurrence_finite_product normSeq factorSeq hstep' N
  simpa [normSeq,factorSeq,graphDyadicRadius] using! hh

theorem ArticleExteriorMinimalSurface.graph_uniform_inner_Linfinity_estimate
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℂ, ∀ a δ : ℝ, 0 ≤ a → 0 < δ →
      Metric.closedBall c (a+δ) ⊆ {z : ℂ | G.radius < ‖z‖} →
      (∀ z ∈ Metric.closedBall c (a+δ), heightGraphAreaDensity G.height z ≤ B) →
      ∀ v : ℂ,
      eLpNorm (fun z ↦ fderiv ℝ G.height z v) ∞ (volume.restrict (Metric.closedBall c a)) ≤
        (16*graphLpStepFactor (Metric.closedBall c (a+δ)) B (4*C/δ) 1)*
          eLpNorm (fun z ↦ fderiv ℝ G.height z v) 2 (volume.restrict (Metric.closedBall c (a+δ))) := by
  obtain ⟨C,hC,hiters⟩ := S.graph_uniform_dyadic_finite_iteration F G B hB
  refine ⟨C,hC,?_⟩
  intro c a δ ha hδ hKs hW
  have hiter := hiters c a δ ha hδ hKs hW
  intro v
  let K := Metric.closedBall c (a+δ)
  let D := graphLpStepFactor K B (4*C/δ) 1
  let L := eLpNorm (fun z ↦ fderiv ℝ G.height z v) 2 (volume.restrict K)
  have hDt : D ≠ (∞ : ℝ≥0∞) := by
    have hvol : volume K ≠ (∞ : ℝ≥0∞) := (isCompact_closedBall c (a+δ)).measure_ne_top
    dsimp [D,graphLpStepFactor]
    finiteness
  have hLt : L ≠ (∞ : ℝ≥0∞) :=
    ne_of_lt (G.directional_L2_lt_top (isCompact_closedBall c (a+δ)) hKs v)
  have hlim : Tendsto (fun N : ℕ ↦ (16*D^(1-1/(2 : ℝ)^N))*L) atTop (𝓝 ((16*D)*L)) := by
    exact ENNReal.Tendsto.mul_const
      (ENNReal.Tendsto.const_mul (ennreal_dyadic_rpow_tendsto hDt) (Or.inr (by norm_num))) (Or.inr hLt)
  have hinner : Metric.closedBall c a ⊆ {z : ℂ | G.radius < ‖z‖} :=
    (Metric.closedBall_subset_closedBall (show a ≤ a+δ by linarith)).trans hKs
  have hu := ((G.height_smooth.fderiv_of_isOpen (isOpen_complexExterior G.radius)
    (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := v))).continuousOn
  have hmeas := (hu.mono hinner).aestronglyMeasurable (μ := (volume : Measure ℂ)) Metric.isClosed_closedBall.measurableSet
  apply eLpNorm_top_le_of_dyadic_norm_limit _ _ hmeas _ _ hlim
  intro N
  have hrad : a ≤ graphDyadicRadius a δ N := by
    unfold graphDyadicRadius
    have hp : 0 ≤ δ/(2 : ℝ)^N := by positivity
    linarith
  have hmono : eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(2 : ℝ≥0∞)^N)
      (volume.restrict (Metric.closedBall c a)) ≤
      eLpNorm (fun z ↦ fderiv ℝ G.height z v) (2*(2 : ℝ≥0∞)^N)
        (volume.restrict (Metric.closedBall c (graphDyadicRadius a δ N))) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono
      (Metric.closedBall_subset_closedBall (x := c) hrad) le_rfl)
  apply (hmono.trans (hiter N v)).trans
  simpa only [D, K, L, mul_comm] using mul_le_mul_right
    (graphDyadicStep_product_scale_bound K B C δ N) L

theorem ArticleExteriorMinimalSurface.graph_uniform_inner_pointwise_estimate
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c : ℂ, ∀ a δ : ℝ, 0 ≤ a → 0 < δ →
      Metric.closedBall c (a+δ) ⊆ {z : ℂ | G.radius < ‖z‖} →
      (∀ z ∈ Metric.closedBall c (a+δ), heightGraphAreaDensity G.height z ≤ B) →
      ∀ v : ℂ, ∀ z ∈ Metric.ball c a,
      ‖fderiv ℝ G.height z v‖ₑ ≤
        (16*graphLpStepFactor (Metric.closedBall c (a+δ)) B (4*C/δ) 1)*
          eLpNorm (fun w ↦ fderiv ℝ G.height w v) 2 (volume.restrict (Metric.closedBall c (a+δ))) := by
  obtain ⟨C,hC,hbs⟩ := S.graph_uniform_inner_Linfinity_estimate F G B hB
  refine ⟨C,hC,?_⟩
  intro c a δ ha hδ hKs hW
  have hb := hbs c a δ ha hδ hKs hW
  intro v
  have hu := ((G.height_smooth.fderiv_of_isOpen (isOpen_complexExterior G.radius)
    (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := v))).continuousOn
  have hinner : Metric.closedBall c a ⊆ {z : ℂ | G.radius < ‖z‖} :=
    (Metric.closedBall_subset_closedBall (show a ≤ a+δ by linarith)).trans hKs
  have hmeas := (hu.mono hinner).aestronglyMeasurable
    (μ := (volume : Measure ℂ)) Metric.isClosed_closedBall.measurableSet
  have hv := hb v
  rw [eLpNorm_exponent_top hmeas] at hv
  have hclosed := (enorm_ae_le_eLpNormEssSup (fun w ↦ fderiv ℝ G.height w v)
    (volume.restrict (Metric.closedBall c a))).mono (fun w hw ↦ hw.trans hv)
  have hglobal := (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp hclosed
  apply continuousOn_enorm_le_of_ae Metric.isOpen_ball
    (hu.mono (Metric.ball_subset_closedBall.trans hinner))
  exact (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
    (hglobal.mono (fun w hw hball ↦ hw (Metric.ball_subset_closedBall hball)))

/-- One common ellipticity and cutoff constant for all sufficiently far
original balls; the right side keeps the actual ball volume and radius. -/
theorem ArticleExteriorMinimalSurface.graph_far_pointwise_uniform_iteration
    (S : ArticleExteriorMinimalSurface F) (G : RegularGraphEndPresentation F.toFun) :
    ∃ C T : ℝ, 1 ≤ C ∧ 1 ≤ T ∧ ∀ p : ℂ, T ≤ ‖p‖ → ∀ v : ℂ,
      ‖fderiv ℝ G.height p v‖ₑ ≤
        (16*graphLpStepFactor (Metric.closedBall p (‖p‖/8)) (2*(Real.exp 2+1))
          (64*C/‖p‖) 1)*
        eLpNorm (fun w ↦ fderiv ℝ G.height w v) 2 (volume.restrict (Metric.closedBall p (‖p‖/8))) := by
  have hB : 1 ≤ 2*(Real.exp 2+1) := by linarith [Real.exp_pos (2 : ℝ)]
  obtain ⟨C,hC,hest⟩ := S.graph_uniform_inner_pointwise_estimate F G _ hB
  obtain ⟨T0,hT0,hW⟩ := S.graph_far_uniform_density_bound F G
  let T := 4*(|G.radius|+T0+1)
  refine ⟨C,T,hC,by dsimp [T]; nlinarith [abs_nonneg G.radius],?_⟩
  intro p hp v
  have hp0 : 0 < ‖p‖ := by dsimp [T] at hp; nlinarith [abs_nonneg G.radius]
  have hrad : ∀ z ∈ Metric.closedBall p (‖p‖/16+‖p‖/16),
      G.radius < ‖z‖ ∧ T0 ≤ ‖z‖ := by
    intro z hz
    have hzq : z ∈ Metric.closedBall p (‖p‖/4) :=
      Metric.closedBall_subset_closedBall (by linarith) hz
    have hn := (norm_bounds_on_quarter_ball p z hzq).1
    dsimp [T] at hp
    constructor <;> nlinarith [le_abs_self G.radius, abs_nonneg G.radius]
  have hh := hest p (‖p‖/16) (‖p‖/16) (by positivity) (by positivity)
    (fun z hz ↦ (hrad z hz).1) (fun z hz ↦ hW z (hrad z hz).2) v p
    (Metric.mem_ball_self (by positivity))
  have hr : ‖p‖/16+‖p‖/16 = ‖p‖/8 := by ring
  have hc : 4*C/(‖p‖/16) = 64*C/‖p‖ := by field_simp <;> ring
  rwa [hr,hc] at hh

end SteklovLean.Realization.Finite



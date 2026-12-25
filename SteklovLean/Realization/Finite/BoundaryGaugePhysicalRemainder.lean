module

public import SteklovLean.Realization.Finite.BoundaryPolePhysicalRemainder
public import SteklovLean.Realization.Finite.ComplexHalfAnnulusProduct
public import SteklovLean.Realization.Finite.QuadraticLogPhysicalGerm

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- The exact gauge defect multiplying the regular pole value. -/
def boundaryGaugeLinearDefect (c : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-c*q.1)*(1+c*q.1)-1

theorem boundaryGaugeLinearDefect_zero_jet (c : ℝ) :
    ContDiff ℝ ∞ (boundaryGaugeLinearDefect c) ∧
      boundaryGaugeLinearDefect c 0 = 0 ∧ fderiv ℝ (boundaryGaugeLinearDefect c) 0 = 0 := by
  have hc : ContDiff ℝ ∞ (boundaryGaugeLinearDefect c) := by
    unfold boundaryGaugeLinearDefect
    fun_prop
  have hz : boundaryGaugeLinearDefect c 0 = 0 := by simp [boundaryGaugeLinearDefect]
  have hd : HasFDerivAt (boundaryGaugeLinearDefect c) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have he := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).const_mul (-c)).exp
    have ha := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).const_mul c).const_add 1
    have hh := (he.mul ha).sub (hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) 0)
    have heq : Real.exp (-c*(0:ℝ × ℝ).1) • c • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1+c*(0:ℝ × ℝ).1) • Real.exp (-c*(0:ℝ × ℝ).1) • (-c) • ContinuousLinearMap.fst ℝ ℝ ℝ - 0 = 0 := by
      simp only [Prod.fst_zero,mul_zero,neg_zero,Real.exp_zero,one_smul,zero_add,add_zero,sub_zero]
      module
    rw [heq] at hh
    convert hh using 1
    funext q
    simp [boundaryGaugeLinearDefect]
  exact ⟨hc,hz,hd.fderiv⟩

/-- The exact gauged remainder appearing in the boundary-pole identity. -/
def boundaryPoleNativeGaugeRemainder (c R₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (-c*q.1)*boundaryPoleNativeFirstJetRemainder c q +
    boundaryGaugeLinearDefect c q*
      (Real.log (Real.sqrt (q.1^2+q.2^2))+R₀) +
    (Real.exp (-c*q.1)-1)*c*boundaryPoleNativeHalfTail 1 q

/-- The full exact gauged pole remainder has the original scaled
quadratic-logarithmic Hölder rate on physical closed half-annuli. -/
theorem boundaryPoleNativeGaugeRemainder_actualPhysical_closed_holder
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ R₀ : ℝ) :
    ∃ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ,
      ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0 ∧
      nativeBoundaryPhysicalInverse c θ g 0 = 0 ∧
      (∀ᶠ x : ℝ × ℝ in 𝓝 0,
        nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
        (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
        (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) ∧
      let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
      ∀ (k : ℕ), k ≤ 4 → ∀ (α : ℝ), 0 < α → α < 1 →
        PhysicalQuadraticLogHolder k α (fun z => boundaryPoleNativeGaugeRemainder c R₀ (W z)) := by
  dsimp only
  obtain ⟨g,hg,hg0,hgeom,hE⟩ := boundaryPoleNativeFirstJetRemainder_actualPhysical_closed_holder hc hc1 θ
  refine ⟨g,hg,hg0,hgeom,?_⟩
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let E : ℂ → ℝ := fun z => boundaryPoleNativeFirstJetRemainder c (W z)
  let Q : ℂ → ℝ := fun z => Real.exp (-c*(W z).1)
  let F : ℝ × ℝ → ℝ := fun q => (Real.exp (-c*q.1)-1)*c
  let P : ℂ → ℝ := fun z => F (W z)*(boundaryDampedSquareSeries (W z).1 (W z).2-boundaryDampedSquareSeries 0 0)
  let A : ℂ → ℝ := fun z => (-F (W z))*(boundaryDampedSquareSeries (W z).1 (W z).2-
    boundaryDampedSquareSeries 0 0-(W z).1*Real.log (Real.sqrt ((W z).1^2+(W z).2^2))-
      boundaryPoleNativeHalfTail 1 (W z))
  let B : ℂ → ℝ := fun z => boundaryGaugeLinearDefect c (W z)*R₀
  let D : ℂ → ℝ := fun z => (Real.exp (-c*(W z).1)-1+c*(W z).1)*
    Real.log (Real.sqrt ((W z).1^2+(W z).2^2))
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hQ : ContDiffAt ℝ ∞ Q 0 := (contDiffAt_const.mul hW.fst).exp
  have hF : ContDiffAt ℝ ∞ F 0 := by dsimp [F]; fun_prop
  have hF0 : F 0 = 0 := by simp [F]
  obtain ⟨hb,hb0,hbd⟩ := boundaryGaugeLinearDefect_zero_jet c
  have hBs : ContDiffAt ℝ ∞ B 0 := (hb.contDiffAt.comp 0 hW).mul contDiffAt_const
  have hB0 : B 0 = 0 := by simp [B,hW0,hb0]
  have hBd : fderiv ℝ B 0 = 0 := by
    have hbd' : HasFDerivAt (boundaryGaugeLinearDefect c) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (W 0) := by
      rw [hW0,← hbd]
      exact (hb.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    have hWd : HasFDerivAt W (fderiv ℝ W 0) 0 :=
      ((hW.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have hh := (hbd'.comp 0 hWd).mul (hasFDerivAt_const (𝕜 := ℝ) R₀ 0)
    have hzder : ((boundaryGaugeLinearDefect c ∘ W) 0) • (0 : ℂ →L[ℝ] ℝ) +
        R₀ • (0 : (ℝ × ℝ) →L[ℝ] ℝ).comp (fderiv ℝ W 0) = 0 := by simp
    rw [hzder] at hh
    have hd : HasFDerivAt B (0 : ℂ →L[ℝ] ℝ) 0 := by
      convert hh using 1
      funext z
      rfl
    exact hd.fderiv
  intro k hk α hα hα1
  have h1 : PhysicalQuadraticLogHolder k α (fun z => Q z*E z) :=
    physicalQuadraticLogHolder_mul_smooth hα hα1 (hE k hk α hα hα1) Q hQ
  have h2 : PhysicalQuadraticLogHolder k α P :=
    boundarySquare_vanishingWeight_fixedPhysical_closed_holder hc hc1 θ g hg hg0 hgeom F hF hF0 k hα hα1
  have h3 : PhysicalQuadraticLogHolder k α A := physicalQuadraticLogHolder_of_quadratic
    (boundarySquareSingularCancellation_weighted_physical_closed_holder hc hc1 θ g hg hg0
      (hgeom.mono (fun _ hx => hx.2.1)) (-F) hF.neg k hα hα1)
  have h4 : PhysicalQuadraticLogHolder k α B :=
    physicalQuadraticLogHolder_of_smooth_zero_jet B hBs hB0 hBd k hα hα1
  have h5 : PhysicalQuadraticLogHolder k α D :=
    boundaryGaugeQuadraticLog_fixedPhysical_closed_holder (show 0 < c by linarith) hc1 θ g hg hg0
      (hgeom.mono (fun _ hx => hx.1)) k hα hα1
  have hall := physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add
    (physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add h1 h2) h3) h4) h5
  have he : (fun z => Q z*E z)+P+A+B+D =
      (fun z : ℂ => boundaryPoleNativeGaugeRemainder c R₀ (W z)) := by
    funext z
    dsimp [Q,E,P,A,B,D,F,boundaryPoleNativeGaugeRemainder,boundaryGaugeLinearDefect]
    ring
  rw [he] at hall
  exact hall


/-- The exact gauged identity extends to both straight-edge rays, using the
actual boundary Green series and the literal edge value of the half-tail. -/
theorem boundaryPole_gauged_halfTail_remainder_closed_exact {c h φ : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (hh : 0 ≤ h) (hsmall : |φ| ≤ 1) (hne : (h,φ) ≠ (0,0))
    (v : AddCircle (2*Real.pi)) :
    Real.exp (-c*h)*boundaryCylinderPolePullback c v (Real.artanh c+h) φ -
      Real.log (Real.sqrt (h^2+φ^2))-boundaryPoleNativeHalfTail c (h,φ)-
      boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v) =
      boundaryPoleNativeGaugeRemainder c
        (boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v)) (h,φ) := by
  by_cases hp : 0 < h
  · have he := boundaryPole_gauged_halfTail_remainder_exact hc hc1 hd hp hsmall v
    dsimp only at he
    dsimp [boundaryPoleNativeGaugeRemainder,boundaryGaugeLinearDefect,boundaryPoleNativeFirstJetRemainder]
    convert he using 1 <;> ring
  · have h0 : h = 0 := le_antisymm (le_of_not_gt hp) hh
    subst h
    have hφ : φ ≠ 0 := by intro he; apply hne; simp [he]
    have hangle : (φ : Real.Angle) ≠ 0 := by
      intro he
      have hs : (φ : Real.Angle).toReal = φ := Real.Angle.toReal_coe_eq_self_iff.mpr (by
        have h := abs_le.mp hsmall
        constructor <;> linarith [Real.pi_gt_three])
      rw [he] at hs
      have : φ = 0 := by simpa using hs.symm
      exact hφ this
    have hclosed := boundaryCylinderPolePullback_log_smooth_decomposition_closed
      (show 0 < c by linarith) hc1 v (show (0:ℝ) ≤ 0 by norm_num)
      (show |φ| ≤ Real.pi by linarith [Real.pi_gt_three]) (Or.inr hangle)
    have hgreen := greenPositiveRemainderSum_boundary_decomposition hc hc1 hsmall v
    have hreg := boundaryCylinderPoleRegularPart_diagonal_series_identity hc hc1 v
    have hw := radialW_boundary (show 0 < c by linarith) hc1
    have htail : boundaryPoleNativeHalfTail c (0,φ) = c*boundaryPoleNativeHalfTail 1 (0,φ) := by
      dsimp [boundaryPoleNativeHalfTail,ArticleHalfCorrectionBoundary.edgeCorrection]
      ring
    rw [htail]
    dsimp [boundaryPoleNativeGaugeRemainder,boundaryGaugeLinearDefect,boundaryPoleNativeFirstJetRemainder]
    simp only [mul_zero,neg_zero,Real.exp_zero,one_mul,add_zero,sub_zero,
      zero_mul,zero_add]
    simp only [add_zero,mul_zero,zero_div,sub_zero] at hclosed
    rw [hgreen,hw] at hclosed
    rw [hclosed,hreg,hw]
    ring

/-- A quadratic-logarithmic half-annular estimate depends only on the
punctured closed physical germ. -/
theorem PhysicalQuadraticLogHolder.congr_punctured_closed_germ {k : ℕ} {α : ℝ} {f g : ℂ → ℝ}
    (hf : PhysicalQuadraticLogHolder k α f)
    (he : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ z.re → z ≠ 0 → f z = g z) :
    PhysicalQuadraticLogHolder k α g := by
  obtain ⟨ε,C,hε,hC,hf⟩ := hf
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min ε (δ/3),C,lt_min hε (by positivity),hC,?_⟩
  intro r hr hre
  have hb := hf r hr (hre.trans_le (min_le_left _ _))
  let S := complexHalfAnnulus r (2*r)
  have heq : EqOn f g S := by
    intro z hz
    have hzn : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz.1.1)
    apply hnear _ hz.2 hzn
    have hrδ := hre.trans_le (min_le_right ε (δ/3))
    simpa [dist_zero_right] using (show ‖z‖ < δ by linarith [hz.1.2])
  have hnorm := congrArg ENNReal.toReal (eScaledHolderNorm_congr S k α r heq)
  change scaledHolderNorm S k α r f = scaledHolderNorm S k α r g at hnorm
  refine ⟨hb.1.congr heq,?_⟩
  change scaledHolderNorm S k α r g ≤ _
  rw [← hnorm]
  exact hb.2

/-- The original gauged boundary pole itself, with the exact native
logarithm, half-tail and regular value subtracted, has the full closed
physical half-annulus estimate through order four. -/
theorem boundaryPole_gauged_actualPhysical_closed_holder
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (θ : ℝ) (v : AddCircle (2*Real.pi)) :
    ∃ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ,
      ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0 ∧
      nativeBoundaryPhysicalInverse c θ g 0 = 0 ∧
      (∀ᶠ x : ℝ × ℝ in 𝓝 0,
        nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
        (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
        (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) ∧
      let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
      let G := fun z : ℂ => Real.exp (-c*(W z).1)*
        boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 -
          Real.log (Real.sqrt ((W z).1^2+(W z).2^2)) -
          boundaryPoleNativeHalfTail c (W z) -
          boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v)
      ∀ (k : ℕ), k ≤ 4 → ∀ (α : ℝ), 0 < α → α < 1 → PhysicalQuadraticLogHolder k α G := by
  dsimp only
  let R₀ := boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v)
  obtain ⟨g,hg,hg0,hgeom,hbound⟩ := boundaryPoleNativeGaugeRemainder_actualPhysical_closed_holder hc hc1 θ R₀
  refine ⟨g,hg,hg0,hgeom,?_⟩
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let G : ℂ → ℝ := fun z => Real.exp (-c*(W z).1)*
    boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 -
      Real.log (Real.sqrt ((W z).1^2+(W z).2^2)) - boundaryPoleNativeHalfTail c (W z) - R₀
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  obtain ⟨K,hK,hKl⟩ := nativeBoundaryPhysicalInverse_radius_lower (show 0 < c by linarith) hc1 θ g
    (hg.of_le (by simp)) hg0 (hgeom.mono (fun _ hx => hx.1))
  have heq : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ z.re → z ≠ 0 →
      boundaryPoleNativeGaugeRemainder c R₀ (W z) = G z := by
    filter_upwards [hpair.eventually hgeom,hpair.eventually hKl,
      hWlim.eventually (Metric.closedBall_mem_nhds (0:ℝ × ℝ) (by norm_num : (0:ℝ)<1))] with z hz hl hsmall hzside hzne
    have hside : 0 ≤ (W z).1 := hz.2.1.mpr hzside
    have hn : ‖W z‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hsmall
    have hangle : |(W z).2| ≤ 1 := by
      have hh := norm_snd_le (W z)
      rw [Real.norm_eq_abs] at hh
      exact hh.trans hn
    have hwne : W z ≠ 0 := by
      intro he
      have hpair0 : ‖(z.re,z.im)‖ = 0 := by
        change ‖(z.re,z.im)‖ ≤ K*‖W z‖ at hl
        rw [he,norm_zero,mul_zero] at hl
        exact le_antisymm hl (norm_nonneg _)
      have hh : (z.re,z.im) = (0:ℝ × ℝ) := norm_eq_zero.mp hpair0
      apply hzne
      apply Complex.ext
      · have hh' := congrArg Prod.fst hh; simpa using hh'
      · have hh' := congrArg Prod.snd hh; simpa using hh'
    have hp : ((W z).1,(W z).2) ≠ ((0,0):ℝ × ℝ) := by
      simpa only [Prod.mk.eta,show ((0,0):ℝ × ℝ) = 0 from rfl] using hwne
    have hh := boundaryPole_gauged_halfTail_remainder_closed_exact hc hc1 hd hside hangle hp v
    exact hh.symm
  intro k hk α hα hα1
  exact (hbound k hk α hα hα1).congr_punctured_closed_germ heq


end SteklovLean.Realization.Finite

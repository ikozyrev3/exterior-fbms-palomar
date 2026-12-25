module

public import SteklovLean.Realization.Finite.BoundaryGaugePhysicalRemainder
public import SteklovLean.Realization.Finite.BoundaryPoleVerticalGaugeComparison
public import SteklovLean.Realization.Finite.QuadraticLogLocalPlane

@[expose] public section

noncomputable section
open Set Filter Metric Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- The literal sphere-chart denominator minus the exponential gauge. -/
def boundaryVerticalGaugeDifference (c θ : ℝ) (q : ℝ × ℝ) : ℝ :=
  sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c+q.1) (θ+q.2)) -
    Real.exp (-c*q.1)

/-- The actual denominator-gauge difference is locally smooth and has a
vanishing genuine first jet, by the established exact chart comparison. -/
theorem boundaryVerticalGaugeDifference_zero_jet {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (boundaryVerticalGaugeDifference c θ) 0 ∧
      boundaryVerticalGaugeDifference c θ 0 = 0 ∧ fderiv ℝ (boundaryVerticalGaugeDifference c θ) 0 = 0 := by
  let F : ℝ × ℝ → ℝ := boundaryVerticalGaugeDifference c θ
  have hchart := articleActualAnnulusChart_contDiffAt_center hc hc1 θ 0
  have hD : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sphereChartDenom
      (articleActualAnnulusChart c θ 0 q.1 q.2)) (Real.artanh c,θ) :=
    (sphereChartDenom_contDiff.of_le (show (∞ : ℕ∞ω) ≤ ω by simp)).contDiffAt.comp _ hchart
  have hD0 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => sphereChartDenom
      (articleActualAnnulusChart c θ 0 q.1 q.2))
      (Real.artanh c+(0:ℝ × ℝ).1,θ+(0:ℝ × ℝ).2) := by simpa using hD
  have hm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (Real.artanh c+q.1,θ+q.2)) := by fun_prop
  have hf : ContDiffAt ℝ ∞ F 0 := by
    have hh := hD0.comp (0:ℝ × ℝ) hm.contDiffAt
    have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.exp (-c*q.1)) 0 := by fun_prop
    exact hh.sub he
  have hf0 : F 0 = 0 := by
    simp [F,boundaryVerticalGaugeDifference,articleActualAnnulusChart_center hc hc1,sphereChartDenom]
  obtain ⟨K,hK,hbound⟩ := Asymptotics.isBigO_iff'.mp (boundary_verticalDenom_sub_gauge_quadratic hc hc1 θ)
  have hmap : Tendsto (fun q : ℝ × ℝ => (Real.artanh c+q.1,θ+q.2)) (𝓝 0) (𝓝 (Real.artanh c,θ)) := by
    have hh : Continuous (fun q : ℝ × ℝ => (Real.artanh c+q.1,θ+q.2)) := by fun_prop
    simpa using hh.continuousAt.tendsto (x := (0:ℝ × ℝ))
  have hq : ∀ᶠ q : ℝ × ℝ in 𝓝 0, |F q| ≤ K*(1+|Real.log ‖q-0‖|)*‖q-0‖^2 := by
    filter_upwards [hmap.eventually hbound] with q hq
    have he : ((Real.artanh c+q.1,θ+q.2):ℝ × ℝ)-(Real.artanh c,θ) = q := by ext <;> simp
    have hfq : sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c+q.1) (θ+q.2)) -
        Real.exp (-c*(Real.artanh c+q.1-Real.artanh c)) = F q := by dsimp [F,boundaryVerticalGaugeDifference]; congr 2 <;> ring
    rw [hfq,he] at hq
    simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖q‖)] at hq
    have hh : 0 ≤ K*‖q‖^2*|Real.log ‖q‖| := by positivity
    simpa only [sub_zero] using (show |F q| ≤ K*(1+|Real.log ‖q‖|)*‖q‖^2 by nlinarith)
  have hd := hasFDerivAt_zero_of_quadratic_log_bound hK.le hf0 hq
  exact ⟨hf,hf0,hd.fderiv⟩


/-- A smooth native factor vanishing at the pole times the literal half-tail
has the full quadratic-logarithmic physical half-annular estimate. -/
theorem nativeVanishingWeight_halfTail_fixedPhysical_closed_holder {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1))
    (a : ℝ × ℝ → ℝ) (ha : ContDiffAt ℝ ∞ a 0) (ha0 : a 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    PhysicalQuadraticLogHolder k α (fun z => a (W z)*boundaryPoleNativeHalfTail 1 (W z)) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let F : ℝ × ℝ → ℝ := fun q => -a q*q.1
  let P : ℂ → ℝ := fun z => a (W z)*(boundaryDampedSquareSeries (W z).1 (W z).2-boundaryDampedSquareSeries 0 0)
  let Q : ℂ → ℝ := fun z => (-a (W z))*(boundaryDampedSquareSeries (W z).1 (W z).2-
    boundaryDampedSquareSeries 0 0-(W z).1*Real.log (Real.sqrt ((W z).1^2+(W z).2^2))-
      boundaryPoleNativeHalfTail 1 (W z))
  let R : ℂ → ℝ := fun z => F (W z)*Real.log (Real.sqrt ((W z).1^2+(W z).2^2))
  have hF : ContDiffAt ℝ ∞ F 0 := ha.neg.mul contDiffAt_fst
  have hF0 : F 0 = 0 := by simp [F]
  have hFd : fderiv ℝ F 0 = 0 := by
    have had : HasFDerivAt a (fderiv ℝ a 0) 0 :=
      ((ha.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have hh := had.neg.mul (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ)))
    convert hh.fderiv using 1 <;> simp [F,ha0]
  have hP : PhysicalQuadraticLogHolder k α P :=
    boundarySquare_vanishingWeight_fixedPhysical_closed_holder hc hc1 θ g hg hg0 hgeom a ha ha0 k hα hα1
  have hQ : PhysicalQuadraticLogHolder k α Q := physicalQuadraticLogHolder_of_quadratic
    (boundarySquareSingularCancellation_weighted_physical_closed_holder hc hc1 θ g hg hg0
      (hgeom.mono (fun _ hx => hx.2.1)) (-a) ha.neg k hα hα1)
  have hR : PhysicalQuadraticLogHolder k α R :=
    nativeSmoothQuadraticLog_fixedPhysical_closed_holder (show 0 < c by linarith) hc1 θ g hg hg0
      (hgeom.mono (fun _ hx => hx.1)) F hF hF0 hFd k hα hα1
  have hh := physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add hP hQ) hR
  have he : P+Q+R = (fun z : ℂ => a (W z)*boundaryPoleNativeHalfTail 1 (W z)) := by
    funext z
    dsimp [P,Q,R,F]
    ring
  rw [he] at hh
  exact hh

/-- The exact gauge difference normalized by the exponential factor. -/
def boundaryVerticalGaugeNormalizedDifference (c θ : ℝ) (q : ℝ × ℝ) : ℝ :=
  boundaryVerticalGaugeDifference c θ q * Real.exp (c*q.1)

theorem boundaryVerticalGaugeNormalizedDifference_zero_jet {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (boundaryVerticalGaugeNormalizedDifference c θ) 0 ∧
      boundaryVerticalGaugeNormalizedDifference c θ 0 = 0 ∧
      fderiv ℝ (boundaryVerticalGaugeNormalizedDifference c θ) 0 = 0 := by
  obtain ⟨ha,ha0,had⟩ := boundaryVerticalGaugeDifference_zero_jet hc hc1 θ
  have he : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.exp (c*q.1)) 0 := by fun_prop
  have h : ContDiffAt ℝ ∞ (boundaryVerticalGaugeNormalizedDifference c θ) 0 := ha.mul he
  have h0 : boundaryVerticalGaugeNormalizedDifference c θ 0 = 0 := by simp [boundaryVerticalGaugeNormalizedDifference,ha0]
  have hd : fderiv ℝ (boundaryVerticalGaugeNormalizedDifference c θ) 0 = 0 := by
    have ha' : HasFDerivAt (boundaryVerticalGaugeDifference c θ) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
      rw [← had]
      exact ((ha.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have he' : HasFDerivAt (fun q : ℝ × ℝ => Real.exp (c*q.1))
        (fderiv ℝ (fun q : ℝ × ℝ => Real.exp (c*q.1)) 0) 0 :=
      ((he.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have hh := ha'.mul he'
    have hz : (boundaryVerticalGaugeDifference c θ 0) •
        fderiv ℝ (fun q : ℝ × ℝ => Real.exp (c*q.1)) 0 +
          Real.exp (c*(0:ℝ × ℝ).1) • (0 : (ℝ × ℝ) →L[ℝ] ℝ) = 0 := by simp [ha0]
    rw [hz] at hh
    have hder : HasFDerivAt (boundaryVerticalGaugeNormalizedDifference c θ)
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
      convert hh using 1
      funext q
      rfl
    exact hder.fderiv
  exact ⟨h,h0,hd⟩

/-- The actual spherical-denominator boundary pole, after subtracting its
native radial logarithm, half-tail and diagonal value, satisfies the full
scaled physical C^{k,alpha} bound on the closed half-annulus for k <= 4. -/
theorem boundaryPole_vertical_actualPhysical_closed_holder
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
      let G := fun z : ℂ => sphereChartDenom
        (articleActualAnnulusChart c θ 0 (Real.artanh c+(W z).1) (θ+(W z).2))*
        boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 -
          Real.log (Real.sqrt ((W z).1^2+(W z).2^2)) -
          boundaryPoleNativeHalfTail c (W z) -
          boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v)
      ∀ (k : ℕ), k ≤ 4 → ∀ (α : ℝ), 0 < α → α < 1 → PhysicalQuadraticLogHolder k α G := by
  dsimp only
  obtain ⟨g,hg,hg0,hgeom,hgauge⟩ := boundaryPole_gauged_actualPhysical_closed_holder hc hc1 hd θ v
  refine ⟨g,hg,hg0,hgeom,?_⟩
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let R₀ := boundaryCylinderPoleRegularPart c v (boundaryCylinderPoint c v)
  let G : ℂ → ℝ := fun z => Real.exp (-c*(W z).1)*
    boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 -
      Real.log (Real.sqrt ((W z).1^2+(W z).2^2)) - boundaryPoleNativeHalfTail c (W z) - R₀
  let A : ℝ × ℝ → ℝ := boundaryVerticalGaugeNormalizedDifference c θ
  let Q : ℂ → ℝ := fun z => A (W z)
  let P : ℂ → ℝ := fun z => Q z*G z
  let L : ℂ → ℝ := fun z => A (W z)*Real.log (Real.sqrt ((W z).1^2+(W z).2^2))
  let T : ℂ → ℝ := fun z => (c*A (W z))*boundaryPoleNativeHalfTail 1 (W z)
  let C : ℂ → ℝ := fun z => A (W z)*R₀
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  obtain ⟨hA,hA0,hAd⟩ := boundaryVerticalGaugeNormalizedDifference_zero_jet (show 0 < c by linarith) hc1 θ
  have hA0' : A 0 = 0 := hA0
  have hQ : ContDiffAt ℝ ∞ Q 0 := (hW0 ▸ hA).comp 0 hW
  have hC : ContDiffAt ℝ ∞ C 0 := hQ.mul contDiffAt_const
  have hC0 : C 0 = 0 := by simp [C,hW0,hA0']
  have hCd : fderiv ℝ C 0 = 0 := by
    have ha' : HasFDerivAt A (0 : (ℝ × ℝ) →L[ℝ] ℝ) (W 0) := by
      rw [hW0,← hAd]
      exact ((hA.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have hw' : HasFDerivAt W (fderiv ℝ W 0) 0 :=
      ((hW.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have hh := (ha'.comp 0 hw').mul (hasFDerivAt_const (𝕜 := ℝ) R₀ 0)
    have hz : ((A ∘ W) 0) • (0 : ℂ →L[ℝ] ℝ) + R₀ • (0 : (ℝ × ℝ) →L[ℝ] ℝ).comp (fderiv ℝ W 0) = 0 := by simp
    rw [hz] at hh
    have hc' : HasFDerivAt C (0 : ℂ →L[ℝ] ℝ) 0 := by
      convert hh using 1
      funext z
      rfl
    exact hc'.fderiv
  have hA' : ContDiffAt ℝ ∞ (fun q => c*A q) 0 := contDiffAt_const.mul hA
  have hA'0 : (fun q => c*A q) 0 = 0 := by simp [hA0']
  intro k hk α hα hα1
  have hG : PhysicalQuadraticLogHolder k α G := hgauge k hk α hα hα1
  have hP : PhysicalQuadraticLogHolder k α P := physicalQuadraticLogHolder_mul_smooth hα hα1 hG Q hQ
  have hL : PhysicalQuadraticLogHolder k α L :=
    nativeSmoothQuadraticLog_fixedPhysical_closed_holder (show 0 < c by linarith) hc1 θ g hg hg0
      (hgeom.mono (fun _ hx => hx.1)) A hA hA0 hAd k hα hα1
  have hT : PhysicalQuadraticLogHolder k α T :=
    nativeVanishingWeight_halfTail_fixedPhysical_closed_holder hc hc1 θ g hg hg0 hgeom
      (fun q => c*A q) hA' hA'0 k hα hα1
  have hCb : PhysicalQuadraticLogHolder k α C := physicalQuadraticLogHolder_of_smooth_zero_jet C hC hC0 hCd k hα hα1
  have hall := physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add
    (physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add hG hP) hL) hT) hCb
  have he : G+P+L+T+C = (fun z : ℂ => sphereChartDenom
      (articleActualAnnulusChart c θ 0 (Real.artanh c+(W z).1) (θ+(W z).2))*
      boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 -
        Real.log (Real.sqrt ((W z).1^2+(W z).2^2)) - boundaryPoleNativeHalfTail c (W z) - R₀) := by
    funext z
    have he : Real.exp (c*(W z).1)*Real.exp (-c*(W z).1) = 1 := by
      rw [← Real.exp_add]
      simp
    have ht : boundaryPoleNativeHalfTail c (W z) = c*boundaryPoleNativeHalfTail 1 (W z) := by
      dsimp [boundaryPoleNativeHalfTail,ArticleHalfCorrectionBoundary.edgeCorrection]
      ring
    dsimp [G,P,Q,L,T,C,A,boundaryVerticalGaugeNormalizedDifference,boundaryVerticalGaugeDifference]
    rw [ht]
    have hDexp : sphereChartDenom (articleActualAnnulusChart c θ 0
        (Real.artanh c+(W z).1) (θ+(W z).2)) *
        (Real.exp (c*(W z).1)*Real.exp (-c*(W z).1)) *
        boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 =
      sphereChartDenom (articleActualAnnulusChart c θ 0 (Real.artanh c+(W z).1) (θ+(W z).2)) *
        boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 := by rw [he,mul_one]
    have hEexp : Real.exp (-c*(W z).1) *
        (Real.exp (c*(W z).1)*Real.exp (-c*(W z).1)) *
        boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 =
      Real.exp (-c*(W z).1)*boundaryCylinderPolePullback c v (Real.artanh c+(W z).1) (W z).2 := by rw [he,mul_one]
    nlinarith [hDexp,hEexp]
  rw [he] at hall
  exact hall


end SteklovLean.Realization.Finite

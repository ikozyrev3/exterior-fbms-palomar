module

public import SteklovLean.Realization.Finite.BoundaryChartLogCancellation
public import SteklovLean.Realization.Finite.BoundaryQuadraticComposition
public import SteklovLean.Realization.Finite.BoundaryVerticalGaugePhysical

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- The logarithm of the literal spherical denominator, after removing its
normal linear jet, is a smooth quadratic-zero germ. -/
theorem nativeBoundary_denomLog_zero_first_jet {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    let F : ℝ × ℝ → ℝ := fun q => Real.log (nativeBoundaryVerticalDenom c θ q)+c*q.1
    ContDiffAt ℝ ∞ F 0 ∧ F 0 = 0 ∧ fderiv ℝ F 0 = 0 := by
  dsimp only
  let D := nativeBoundaryVerticalDenom c θ
  let F : ℝ × ℝ → ℝ := fun q => Real.log (D q)+c*q.1
  obtain ⟨hA,_,_⟩ := boundaryVerticalGaugeDifference_zero_jet hc hc1 θ
  have hE : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.exp (-c*q.1)) 0 := by fun_prop
  have hD : ContDiffAt ℝ ∞ D 0 := by
    have hh := hA.add hE
    convert hh using 1
    funext q
    simp [D,nativeBoundaryVerticalDenom,boundaryVerticalGaugeDifference]
  obtain ⟨_,hD0,hDd⟩ := nativeBoundaryVerticalDenom_jet hc hc1 θ
  have hDf : D 0 = 1 := hD0
  have hF : ContDiffAt ℝ ∞ F 0 := (hD.log (by simp [hDf])).add (contDiffAt_const.mul contDiffAt_fst)
  have hF0 : F 0 = 0 := by simp [F,hDf]
  have hdlog := hDd.log (by simp [D,hDf])
  have hdlin := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).const_mul c
  have hd := hdlog.add hdlin
  have he : (-c) • ContinuousLinearMap.fst ℝ ℝ ℝ + c • ContinuousLinearMap.fst ℝ ℝ ℝ = 0 := by
    rw [← add_smul,neg_add_cancel,zero_smul]
  have hFd : fderiv ℝ F 0 = 0 := by
    have hh : HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by simpa [F,D,hDf,he,Pi.add_def] using hd
    exact hh.fderiv
  exact ⟨hF,hF0,hFd⟩

/-- The spherical denominator and height corrections convert the actual
ambient chord logarithm to the actual horizontal physical-radius logarithm
with a quadratic scaled Hölder bound on closed half-annuli. -/
theorem nativeBoundary_chord_horizontal_fixedPhysical_closed_holder {c : ℝ}
    (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
      (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
      (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1))
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    PhysicalQuadraticLogHolder k α (fun z =>
      Real.log ‖annulusPosition c (Real.artanh c+(W z).1) (θ+(W z).2)-
        annulusPosition c (Real.artanh c) θ‖ - Real.log ‖z‖ - c/2*(W z).1) := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let H : ℂ → ℝ := fun z => nativeBoundaryChartHeight c θ (W z)
  let Z : ℂ → ℝ := fun z => Real.log (1+(H z)^2/‖z‖^2)
  let D : ℝ × ℝ → ℝ := fun q => Real.log (nativeBoundaryVerticalDenom c θ q)+c*q.1
  let E : ℂ → ℝ := fun z => D (W z)
  have hc0 : 0 < c := by linarith
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  obtain ⟨hD,hD0,hDd⟩ := nativeBoundary_denomLog_zero_first_jet hc0 hc1 θ
  have hE : ContDiffAt ℝ ∞ E 0 := (hW0 ▸ hD).comp 0 hW
  have hE0 : E 0 = 0 := by simpa [E,D,hW0] using hD0
  have hEd : fderiv ℝ E 0 = 0 := by
    have hh := fderiv_comp (0:ℂ) ((hW0 ▸ hD).differentiableAt (by simp))
      (hW.differentiableAt (by simp))
    change fderiv ℝ E 0 = _ at hh
    rw [hh,hW0,hDd]
    simp
  have hz : PhysicalQuadraticLogHolder k α Z := physicalQuadraticLogHolder_of_quadratic
    (nativeBoundary_physicalHeight_log_closed_holder hc0 hc1 θ g hg hg0 k hα hα1)
  have hd : PhysicalQuadraticLogHolder k α E :=
    physicalQuadraticLogHolder_of_smooth_zero_jet E hE hE0 hEd k hα hα1
  have hza := physicalQuadraticLogHolder_mul_smooth hα hα1 hz (fun _ => (1/2:ℝ)) contDiffAt_const
  have hda := physicalQuadraticLogHolder_mul_smooth hα hα1 hd (fun _ => (-1/2:ℝ)) contDiffAt_const
  have hsum := physicalQuadraticLogHolder_add hza hda
  apply hsum.congr_punctured_closed_germ
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  have hnear : ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      ‖(articleAnnulusHalfCenterFrame c θ 0).symm
        (annulusPosition c (Real.artanh c+w.1) (θ+w.2)) - sphereChartXAxis‖ < 1/4 := by
    have hpos : Continuous (fun w : ℝ × ℝ => annulusPosition c (Real.artanh c+w.1) (θ+w.2)) := by
      have h : ContDiff ℝ ∞ (fun w : ℝ × ℝ => annulusPosition c (Real.artanh c+w.1) (θ+w.2)) := by
        apply (contDiff_piLp 2).2
        intro i
        fin_cases i <;> simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight] <;> fun_prop
      exact h.continuous
    have hcont : ContinuousAt (fun w : ℝ × ℝ =>
        ‖(articleAnnulusHalfCenterFrame c θ 0).symm
          (annulusPosition c (Real.artanh c+w.1) (θ+w.2)) - sphereChartXAxis‖) 0 := by
      exact (((articleAnnulusHalfCenterFrame c θ 0).symm.toAffineIsometry.toContinuousAffineMap.continuous.comp hpos).sub continuous_const).norm.continuousAt
    apply hcont.eventually_lt_const
    simp [articleAnnulusHalfCenterFrame_symm_center hc0 hc1]
  filter_upwards [hpair.eventually hgeom,hWlim.eventually hnear] with z hgeomz hnearz hzside hzne
  have hpairne : (z.re,z.im) ≠ (0,0) := by
    intro hh
    have hre := congrArg Prod.fst hh
    have him := congrArg Prod.snd hh
    apply hzne
    exact Complex.ext hre him
  have hhoriz : articleHorizontalProjection (articleAnnulusVerticalParam c θ)
      (Real.artanh c+(W z).1,θ+(W z).2) ≠ 0 := by
    change nativeBoundaryHorizontal c θ (W z) ≠ 0
    rw [hgeomz.1]
    exact hpairne
  have hdec := nativeBoundary_log_chord_decomposition hc0 hc1 θ (W z) hnearz hhoriz
  have hnorm : physicalRadiusFlatDisplacement (z.re,z.im) = ‖z‖ := by
    simp [physicalRadiusFlatDisplacement,Complex.norm_def,Complex.normSq_apply,pow_two]
  have hcenter : articleAnnulusBoundaryCenter c (θ : Real.Angle) = annulusPosition c (Real.artanh c) θ := by
    change annulusCylinderPosition c (_, (θ : AddCircle (2*Real.pi))) = _
    rw [annulusCylinderPosition_coe]
  dsimp only at hdec
  change Real.log ‖annulusPosition c (Real.artanh c+(W z).1) (θ+(W z).2) -
      articleAnnulusBoundaryCenter c (θ : Real.Angle)‖ = _ at hdec
  rw [hcenter] at hdec
  have hHz : nativeBoundaryHorizontal c θ (W z) = (z.re,z.im) := hgeomz.1
  dsimp [Z,E,D,H] at *
  have hrad : Real.sqrt ((nativeBoundaryHorizontal c θ (W z)).1^2+
      (nativeBoundaryHorizontal c θ (W z)).2^2) = ‖z‖ := by
    rw [hHz]
    simpa [physicalRadiusFlatDisplacement] using hnorm
  change Real.sqrt ((articleHorizontalProjection (articleAnnulusVerticalParam c θ)
      (Real.artanh c+(W z).1,θ+(W z).2)).1^2+
      (articleHorizontalProjection (articleAnnulusVerticalParam c θ)
      (Real.artanh c+(W z).1,θ+(W z).2)).2^2) = ‖z‖ at hrad
  dsimp [nativeBoundaryChartHeight,articleAnnulusVerticalParam,articleAnnulusVerticalCoordinates] at *
  rw [hrad,div_pow] at hdec
  dsimp [W] at *
  linarith


end SteklovLean.Realization.Finite

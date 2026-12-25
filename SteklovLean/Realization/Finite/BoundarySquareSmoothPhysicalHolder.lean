module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BoundaryPhysicalInverseGap
public import SteklovLean.Realization.Finite.BoundarySquareSmoothCancellation
public import SteklovLean.Realization.Finite.ScaledHolderOpenRestriction
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison
public import SteklovLean.Realization.Finite.SmoothGermScaledHolder
public import SteklovLean.W12Injective

@[expose] public section

noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The exact smooth square-series remainder after subtracting its literal
radial logarithm and half-tail. -/
def boundarySquareSingularCancellation (q : ℝ × ℝ) : ℝ :=
  q.2^2/4-q.1^2/4+boundarySquareSmoothRemainder q

/-- Its full first jet vanishes: no unrecorded affine term is hidden in the
smooth cancellation. -/
theorem boundarySquareSingularCancellation_smooth_zero_jet :
    ContDiff ℝ ∞ boundarySquareSingularCancellation ∧
    boundarySquareSingularCancellation 0 = 0 ∧
    fderiv ℝ boundarySquareSingularCancellation 0 = 0 := by
  let I : ℝ × ℝ → ℝ := fun q => ∫ t in Icc (0:ℝ) 1, boundarySquareCorrectionCutoff (t*q.1,q.2)
  have hF : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
      boundarySquareCorrectionCutoff (p.2*p.1.1,p.1.2)) := by
    apply boundarySquareCorrectionCutoff_smooth.comp
    fun_prop
  have hI : ContDiff ℝ ∞ I := SteklovLean.CompactParameterSmoothIntegral.contDiff_integral
    (K := Icc (0:ℝ) 1) isCompact_Icc hF
  have hcut0 : boundarySquareCorrectionCutoff 0 = 0 := by
    simp [boundarySquareCorrectionCutoff,show (0:ℝ × ℝ) = (0,0) from rfl,
      smoothLogarithmicPoleCorrection_zero]
  have hI0 : I 0 = 0 := by
    simp only [I,Prod.fst_zero,Prod.snd_zero,mul_zero,show ((0,0):ℝ × ℝ) = 0 from rfl,hcut0,integral_zero]
  have hR : ContDiff ℝ ∞ boundarySquareSingularCancellation := by
    exact (((contDiff_snd.pow 2).div_const 4).sub ((contDiff_fst.pow 2).div_const 4)).add
      boundaryDampedSquareSeries_smooth_residual_germ.1
  have hR0 : boundarySquareSingularCancellation 0 = 0 := by
    simp [boundarySquareSingularCancellation,boundarySquareSmoothRemainder]
  have hIder : HasFDerivAt I (fderiv ℝ I 0) 0 :=
    ((hI.contDiffAt.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hprod : HasFDerivAt (fun q : ℝ × ℝ => q.1*I q) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).mul hIder
    convert hh using 1 <;> simp [hI0]
  have hpoly : HasFDerivAt (fun q : ℝ × ℝ => q.2^2/4-q.1^2/4) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have hh := (((hasFDerivAt_snd (𝕜 := ℝ) (p := (0:ℝ × ℝ))).pow 2).const_mul (1/4:ℝ)).sub
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).pow 2).const_mul (1/4:ℝ))
    convert hh using 1 <;> ext q <;> simp [div_eq_mul_inv,mul_comm]
  have heq : boundarySquareSingularCancellation =
      (fun q : ℝ × ℝ => q.2^2/4-q.1^2/4) + (fun q => q.1*I q) := by
    funext q
    rfl
  have hd : HasFDerivAt boundarySquareSingularCancellation (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    rw [heq]
    simpa using hpoly.add hprod
  exact ⟨hR,hR0,hd.fderiv⟩

/-- This smooth model equals the actual inverse-square Fourier series after
subtracting precisely the singular terms on the closed native side. -/
theorem boundarySquareSingularCancellation_actual_germ :
    ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 ≤ q.1 →
      boundarySquareSingularCancellation q = boundaryDampedSquareSeries q.1 q.2-
        boundaryDampedSquareSeries 0 0-q.1*Real.log (Real.sqrt (q.1^2+q.2^2))-
          boundaryPoleNativeHalfTail 1 q := by
  filter_upwards [boundaryDampedSquareSeries_smooth_residual_germ.2] with q hq hside
  have hh := hq hside
  dsimp [boundarySquareSingularCancellation]
  linarith

/-- The exact smooth cancellation, with any smooth coefficient and any
genuine physical inverse, has a quadratic scaled Hölder norm on the full
closed physical half-annulus. -/
theorem boundarySquareSingularCancellation_weighted_physical_closed_holder
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ)
    (g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)
    (hg : ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0)
    (hg0 : nativeBoundaryPhysicalInverse c θ g 0 = 0)
    (hgeom : ∀ᶠ x : ℝ × ℝ in 𝓝 0,
      0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1)
    (A : ℝ × ℝ → ℝ) (hA : ContDiffAt ℝ ∞ A 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
    let P := fun z : ℂ => A (W z)*(boundaryDampedSquareSeries (W z).1 (W z).2-
      boundaryDampedSquareSeries 0 0-(W z).1*Real.log (Real.sqrt ((W z).1^2+(W z).2^2))-
        boundaryPoleNativeHalfTail 1 (W z))
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r P ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r P ≤ C*r^2 := by
  dsimp only
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let P : ℂ → ℝ := fun z => A (W z)*(boundaryDampedSquareSeries (W z).1 (W z).2-
      boundaryDampedSquareSeries 0 0-(W z).1*Real.log (Real.sqrt ((W z).1^2+(W z).2^2))-
        boundaryPoleNativeHalfTail 1 (W z))
  let Q : ℂ → ℝ := fun z => A (W z)*boundarySquareSingularCancellation (W z)
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  obtain ⟨hR,hR0,hRd⟩ := boundarySquareSingularCancellation_smooth_zero_jet
  have hAR : ContDiffAt ℝ ∞ A (W 0) := by simpa [hW0] using hA
  have hRR : ContDiffAt ℝ ∞ boundarySquareSingularCancellation (W 0) := hR.contDiffAt
  have hQ : ContDiffAt ℝ ∞ Q 0 := (hAR.comp 0 hW).mul (hRR.comp 0 hW)
  have hQ0 : Q 0 = 0 := by simp [Q,hW0,hR0]
  have hRder : HasFDerivAt boundarySquareSingularCancellation
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (W 0) := by
    rw [hW0,← hRd]
    exact ((hR.contDiffAt.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hWder : HasFDerivAt W (fderiv ℝ W 0) 0 :=
    ((hW.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hAder : HasFDerivAt A (fderiv ℝ A (W 0)) (W 0) :=
    ((hAR.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have hQder : HasFDerivAt Q (0 : ℂ →L[ℝ] ℝ) 0 := by
    have hh := (hAder.comp 0 hWder).mul (hRder.comp 0 hWder)
    convert hh using 1 <;> ext z <;> simp [Q,hW0,hR0,Function.comp_def]
  have hcenter : centeredAffineRemainder Q = Q := by
    funext z
    simp [centeredAffineRemainder,hQ0,hQder.fderiv]
  obtain ⟨ε,C,hε,hC,hball⟩ := smoothGerm_scaledHolder_centered_quadratic Q hQ k hα hα1
  have hpair : Tendsto (fun z : ℂ => (z.re,z.im)) (𝓝 0) (𝓝 (0:ℝ × ℝ)) := by
    have hh : Tendsto (fun z : ℂ => Complex.equivRealProdCLM z) (𝓝 0)
        (𝓝 (Complex.equivRealProdCLM (0:ℂ))) := Complex.equivRealProdCLM.continuous.continuousAt.tendsto
    simpa [show ((0,0):ℝ × ℝ) = 0 from rfl] using hh
  have hWlim : Tendsto W (𝓝 0) (𝓝 0) := by simpa [hW0] using hW.continuousAt.tendsto
  have heq : ∀ᶠ z : ℂ in 𝓝 0, 0 ≤ z.re → Q z = P z := by
    filter_upwards [hWlim.eventually boundarySquareSingularCancellation_actual_germ,
      hpair.eventually hgeom] with z hz hs hzpos
    have hside : 0 ≤ (W z).1 := hs.mpr hzpos
    dsimp [Q,P]
    rw [hz hside]
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp heq
  let e := min (ε/3) (δ/3)
  refine ⟨e,9*C,by dsimp [e]; positivity,by positivity,?_⟩
  intro r hr hre
  have hrε : 3*r < ε := by have hh := lt_of_lt_of_le hre (min_le_left (ε/3) (δ/3)); linarith
  have hrδ : 2*r < δ := by have hh := lt_of_lt_of_le hre (min_le_right (ε/3) (δ/3)); linarith
  have hb := hball (3*r) (by positivity) hrε
  rw [hcenter] at hb
  let S := complexHalfAnnulus r (2*r)
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hsub : S ⊆ Metric.ball (0:ℂ) (3*r) := by
    intro z hz
    have hn : ‖z‖ ≤ 2*r := hz.1.2
    simpa [Metric.mem_ball,dist_zero_right] using (show ‖z‖ < 3*r by linarith)
  have heqS : EqOn Q P S := by
    intro z hz
    apply hδsub _ hz.2
    simpa [Metric.mem_ball,dist_zero_right] using (show ‖z‖ < δ by linarith [hz.1.2])
  have hm := ScaledHolder.memScaledHolder_subset huniq Metric.isOpen_ball.uniqueDiffOn hsub hb.1
  have hn := (ScaledHolder.scaledHolderNorm_subset_le huniq Metric.isOpen_ball.uniqueDiffOn hsub hb.1).trans hb.2
  have hm' := (hm.change_radius hr).congr heqS
  have hn' := ScaledHolder.scaledHolderNorm_radius_le hm hr (Λ := 1) le_rfl (by linarith : r ≤ 1*(3*r))
  refine ⟨hm',?_⟩
  have heN := congrArg ENNReal.toReal (ScaledHolder.eScaledHolderNorm_congr S k α r heqS)
  change scaledHolderNorm S k α r Q = scaledHolderNorm S k α r P at heN
  rw [← heN]
  calc
    _ ≤ scaledHolderNorm S k α (3*r) Q := by simpa using hn'
    _ ≤ C*(3*r)^2 := hn
    _ = (9*C)*r^2 := by ring


end SteklovLean.Realization.Finite

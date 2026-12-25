module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import SteklovLean.Realization.Finite.BoundaryCollarJets
public import SteklovLean.Realization.Finite.BoundaryHalfAnnulusJetEstimate
public import SteklovLean.Realization.Finite.BoundaryPhysicalClosedGap
public import SteklovLean.Realization.Finite.ScaledHolderLinear

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- On the closed right half-plane the principal complex argument is the
actual continuous polar angle, including its values on both edge rays. -/
theorem physicalHalfAngle_eq_complexArg {z : ℂ} (hside : 0 ≤ z.re) (hne : z ≠ 0) :
    physicalHalfAngle (z.re,z.im) = Complex.arg z := by
  by_cases hp : 0 < z.re
  · have hlo : -(Real.pi/2) < Complex.arg z := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hp)
    have hhi : Complex.arg z < Real.pi/2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hp)
    have hh := Real.arctan_tan hlo hhi
    rw [Complex.tan_arg] at hh
    simpa [physicalHalfAngle,hp] using hh
  · have hz : z.re = 0 := le_antisymm (le_of_not_gt hp) hside
    have him : z.im ≠ 0 := by intro he; apply hne; exact Complex.ext hz he
    by_cases hy : 0 < z.im
    · have ha : Complex.arg z = Real.pi/2 := Complex.arg_eq_pi_div_two_iff.mpr ⟨hz,hy⟩
      simp [physicalHalfAngle,hp,hy,ha]
    · have hyneg : z.im < 0 := lt_of_le_of_ne (le_of_not_gt hy) him
      have ha : Complex.arg z = -(Real.pi/2) := Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hz,hyneg⟩
      simp [physicalHalfAngle,hp,hy,ha]

/-- The actual closed-edge half-tail is the restriction of a single
complex-argument expression on the whole punctured closed half-plane. -/
theorem boundaryPoleNativeHalfTail_eq_complexArg (a : ℝ) {z : ℂ}
    (hside : 0 ≤ z.re) (hne : z ≠ 0) :
    boundaryPoleNativeHalfTail a (z.re,z.im) = -a*(z.re+z.im*Complex.arg z) := by
  by_cases hp : 0 < z.re
  · have he := boundaryPoleNativeHalfTail_eq_article a (z.re,z.im) hp
    have hc := ArticleGapExpansionCore.angularCorrection_eq_cartesian_polar a z.re z.im hp
    have ha := physicalHalfAngle_eq_complexArg hside hne
    have ha' : Real.arctan (z.im/z.re) = Complex.arg z := by simpa [physicalHalfAngle,hp] using ha
    rw [he]
    change ArticleGapExpansionCore.angularCorrection a (Real.sqrt (z.re^2+z.im^2))
      (Real.arctan (z.im/z.re)) = _
    rw [hc]
    simp [ArticleGapExpansionCore.correction,ha']
  · have hz : z.re = 0 := le_antisymm (le_of_not_gt hp) hside
    have him : z.im ≠ 0 := by intro he; apply hne; exact Complex.ext hz he
    have htail : boundaryPoleNativeHalfTail a (z.re,z.im) = -a*|z.im| * (Real.pi/2) := by
      rw [hz,boundaryPoleNativeHalfTail_edge]
    by_cases hy : 0 < z.im
    · have ha : Complex.arg z = Real.pi/2 := Complex.arg_eq_pi_div_two_iff.mpr ⟨hz,hy⟩
      rw [htail,hz,ha,abs_of_pos hy]
      ring
    · have hyneg : z.im < 0 := lt_of_le_of_ne (le_of_not_gt hy) him
      have ha : Complex.arg z = -(Real.pi/2) := Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hz,hyneg⟩
      rw [htail,hz,ha,abs_of_neg hyneg]
      ring

/-- The genuine half-tail admits a smooth extension across either edge ray,
with no loss of finite differentiability. -/
theorem physicalHalfTail_complexArg_contDiffAt {z : ℂ} (hside : 0 ≤ z.re) (hne : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => -w.re-w.im*Complex.arg w) z := by
  have ha : ContDiffAt ℝ ∞ Complex.arg z := by
    have hs : z ∈ Complex.slitPlane := by
      rcases lt_or_eq_of_le hside with hp|hp
      · exact Or.inl hp
      · exact Or.inr (fun hi => hne (Complex.ext hp.symm hi))
    rw [show Complex.arg = Complex.imCLM ∘ Complex.log by funext w; simp [Complex.log_im]]
    exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
  exact Complex.reCLM.contDiff.contDiffAt.neg.sub (Complex.imCLM.contDiff.contDiffAt.mul ha)

/-- Positive physical dilations preserve the exact closed-edge profile. -/
theorem physicalHalfTail_complexArg_dilation (r : ℝ) (hr : 0 < r) (z : ℂ) :
    (-(r • z).re-(r • z).im*Complex.arg (r • z)) =
      r*(-z.re-z.im*Complex.arg z) := by
  rw [Complex.real_smul,Complex.arg_real_mul _ hr]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring

/-- Exact scaled Hölder control of any smooth homogeneous profile on the
actual closed physical half-annulus, including both boundary rays. -/
theorem physicalHalfAnnulus_homogeneous_closed_holder
    (f : ℂ → ℝ) (m k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hsmooth : ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hscale : ∀ r : ℝ, 0 < r → ∀ z : ℂ, f (r • z) = r^m*f z) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r f ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f ≤ C*r^m := by
  let S : Set ℂ := complexHalfAnnulus 1 2
  have hSclosed : IsClosed S := by
    dsimp [S,complexHalfAnnulus,closedAnnulus]
    exact ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).inter
        (isClosed_le continuous_const Complex.continuous_re)
  have hcompact : IsCompact S := by
    apply (isCompact_closedBall (0:ℂ) 2).of_isClosed_subset hSclosed
    intro z hz
    simpa [Metric.mem_closedBall,dist_zero_right] using hz.1.2
  have hlocal (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ ∞ f z :=
    hsmooth z hz.2 (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.1.1))
  obtain ⟨B,hB,hjets⟩ := BoundaryCollar.compact_bounds hcompact (fun z hz => hlocal z hz) (k+1)
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn (by norm_num) (by norm_num)
  have hu : ContDiffOn ℝ (k+1) f S := fun z hz => ((hlocal z hz).of_le (by simp)).contDiffWithinAt
  have hj (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      (1:ℝ)^j*‖iteratedFDerivWithin ℝ j f S z‖ ≤ B := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hlocal z hz).of_le (by simp)) hz]
    simpa using hjets z hz j hj
  have hu1 := wide_halfAnnulus_scaled_holder_from_jets (u := f)
    (k := k) (Λ := 2) (R := 1) (B := B) (by norm_num) hα hα1 (by norm_num)
    (by linarith) (by simpa [S] using hu) (by simpa [S] using hj)
  have huS : MemScaledHolder S k α 1 f := by simpa [S] using hu1.1
  let C := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*B+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro r hr
  let T := complexHalfAnnulus r (2*r)
  have hT : UniqueDiffOn ℝ T := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hpre : (fun z : ℂ => r • z) ⁻¹' T = S := by
    ext z
    change (r ≤ ‖r • z‖ ∧ ‖r • z‖ ≤ 2*r) ∧ 0 ≤ (r • z).re ↔
      ((1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) ∧ 0 ≤ z.re)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    constructor <;> intro h <;> constructor
    · constructor <;> nlinarith [h.1.1,h.1.2]
    · nlinarith [h.2]
    · constructor <;> nlinarith [h.1.1,h.1.2]
    · exact mul_nonneg hr.le h.2
  have hfscale : (fun z : ℂ => f (r • z)) = (r^m) • f := by
    funext z
    simpa [smul_eq_mul] using hscale r hr z
  have hm0 : MemScaledHolder ((fun z : ℂ => r • z) ⁻¹' T) k α 1
      (fun z => f (r • z)) := by
    rw [hpre,hfscale]
    exact huS.const_smul huniq _
  have hm := (memScaledHolder_dilation_iff T hT f hr k α).1 hm0
  have hn := scaledHolderNorm_dilation T hT f hr k α hm
  rw [hpre,hfscale,scaledHolderNorm_smul S huniq huS] at hn
  simp only [Real.norm_eq_abs,abs_pow,abs_of_pos hr] at hn
  refine ⟨hm,?_⟩
  rw [← hn]
  have hU : scaledHolderNorm S k α 1 f ≤ C := by
    dsimp [C]
    have hh : scaledHolderNorm S k α 1 f ≤
        ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*B := by
      simpa [S, show (2:ℝ)*2 = 4 by norm_num] using hu1.2
    linarith
  have hh := mul_le_mul_of_nonneg_left hU (pow_nonneg hr.le m)
  simpa [mul_comm] using hh

/-- The physical polar angle has a uniform scaled Hölder norm, even on both
edge rays, in every finite order. -/
theorem physicalHalfAngle_complex_closed_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r Complex.arg ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r Complex.arg ≤ C := by
  have hs (z : ℂ) (hz : 0 ≤ z.re) (hne : z ≠ 0) : ContDiffAt ℝ ∞ Complex.arg z := by
    have hslit : z ∈ Complex.slitPlane := by
      rcases lt_or_eq_of_le hz with hp|hp
      · exact Or.inl hp
      · exact Or.inr (fun hi => hne (Complex.ext hp.symm hi))
    rw [show Complex.arg = Complex.imCLM ∘ Complex.log by funext w; simp [Complex.log_im]]
    exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hslit).restrict_scalars ℝ)
  have hscale (r : ℝ) (hr : 0 < r) (z : ℂ) : Complex.arg (r • z) = r^0*Complex.arg z := by
    simpa [Complex.real_smul] using Complex.arg_real_mul z hr
  simpa using physicalHalfAnnulus_homogeneous_closed_holder Complex.arg 0 k hα hα1 hs hscale

/-- The exact physical half-tail has its natural order-r Hölder norm on
all closed dyadic half-annuli. -/
theorem physicalHalfTail_complexArg_closed_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      let T : ℂ → ℝ := fun z => -z.re-z.im*Complex.arg z
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r T ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r T ≤ C*r := by
  let T : ℂ → ℝ := fun z => -z.re-z.im*Complex.arg z
  have hs (z : ℂ) (hz : 0 ≤ z.re) (hne : z ≠ 0) : ContDiffAt ℝ ∞ T z :=
    physicalHalfTail_complexArg_contDiffAt hz hne
  have hscale (r : ℝ) (hr : 0 < r) (z : ℂ) : T (r • z) = r^1*T z := by
    simpa [T] using physicalHalfTail_complexArg_dilation r hr z
  simpa [T] using physicalHalfAnnulus_homogeneous_closed_holder T 1 k hα hα1 hs hscale

/-- The literal closed-edge Fourier half-tail itself has the same sharp
order-r physical norm; equality includes both edge rays. -/
theorem boundaryPoleNativeHalfTail_complex_closed_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      let T : ℂ → ℝ := fun z => boundaryPoleNativeHalfTail 1 (z.re,z.im)
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r T ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r T ≤ C*r := by
  obtain ⟨C,hC,hbound⟩ := physicalHalfTail_complexArg_closed_holder k hα hα1
  refine ⟨C,hC,?_⟩
  intro r hr T
  let S := complexHalfAnnulus r (2*r)
  have he : EqOn (fun z : ℂ => -z.re-z.im*Complex.arg z) T S := by
    intro z hz
    have hne : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz.1.1)
    have hh := boundaryPoleNativeHalfTail_eq_complexArg 1 hz.2 hne
    dsimp [T]
    linarith
  have h := hbound r hr
  refine ⟨h.1.congr he,?_⟩
  have hn := congrArg ENNReal.toReal (eScaledHolderNorm_congr S k α r he)
  change scaledHolderNorm S k α r (fun z => -z.re-z.im*Complex.arg z) = scaledHolderNorm S k α r T at hn
  rw [← hn]
  exact h.2


end SteklovLean.Realization.Finite

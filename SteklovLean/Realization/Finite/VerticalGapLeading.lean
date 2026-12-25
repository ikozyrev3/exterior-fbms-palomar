module

public import SteklovLean.Realization.Finite.ArticleCatenoidTail
public import SteklovLean.Realization.Finite.BoundaryPhysicalHalfTailAnalytic
public import SteklovLean.Realization.Finite.ScaledHolderCompositionBound
public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Removing the constant log r makes the scaled norm independent of r. -/
theorem normalizedLog_halfAnnulus_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      let f := fun z : ℂ => Real.log (‖z‖/r)
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r f ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f ≤ C := by
  let f := fun z : ℂ => Real.log ‖z‖
  have hsmooth (z : ℂ) (_ : 0 ≤ z.re) (hz : z ≠ 0) : ContDiffAt ℝ ∞ f z :=
    (contDiffAt_norm ℝ hz).log (norm_ne_zero_iff.mpr hz)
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
  let C := scaledHolderNorm S k α 1 f + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (scaledHolderNorm_nonneg _ _ _ _ _) zero_lt_one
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
  intro g
  have he : (fun z : ℂ => g (r • z)) = f := by
    funext z
    simp only [g,f,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_div_cancel_left₀ _ hr.ne']
  have hm0 : MemScaledHolder ((fun z : ℂ => r • z) ⁻¹' T) k α 1
      (fun z => g (r • z)) := by rw [hpre,he]; exact huS
  have hm := (memScaledHolder_dilation_iff T hT g hr k α).1 hm0
  have hn := scaledHolderNorm_dilation T hT g hr k α hm
  rw [hpre,he] at hn
  refine ⟨hm,?_⟩
  rw [← hn]
  exact le_add_of_nonneg_right zero_le_one

/-- The three principal terms of the half-gap expansion in the physical
polar coordinates of the paper, including both rays of the edge. -/
def articleHalfGapPrincipal (a β : ℝ) (z : ℂ) : ℝ :=
  articleCatenoidLogTail a ‖z‖ +
    a*articleBridgeHalfTailCorrection 1 ‖z‖ (Complex.arg z) + β*z.im

theorem articleHalfGapPrincipal_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ a β r : ℝ, 0 < a → 0 < r → r ≤ 1 →
      let S := complexHalfAnnulus r (2*r)
      MemScaledHolder S k α r (articleHalfGapPrincipal a β) ∧
      scaledHolderNorm S k α r (articleHalfGapPrincipal a β) ≤
        C*(a*(1+|Real.log (2/a*r)|)+|β| *r) := by
  obtain ⟨A,hA,hlog⟩ := normalizedLog_halfAnnulus_holder k hα hα1
  obtain ⟨B,hB,hconst⟩ := physicalHalfAnnulus_homogeneous_closed_holder
    (fun _ => 1) 0 k hα hα1 (fun _ _ _ => contDiffAt_const) (by intros; simp)
  obtain ⟨D,hD,htail⟩ := boundaryPoleNativeHalfTail_complex_closed_holder k hα hα1
  obtain ⟨E,hE,him⟩ := physicalHalfAnnulus_homogeneous_closed_holder
    Complex.im 1 k hα hα1 (fun _ _ _ => Complex.imCLM.contDiff.contDiffAt)
      (by intros; simp [Complex.real_smul])
  refine ⟨A+B+D+E,by positivity,?_⟩
  intro a β r ha hr hr1 S
  have hu := complexHalfAnnulus_uniqueDiffOn hr (by linarith : r < 2*r)
  obtain ⟨hf,hfn⟩ := hlog r hr
  obtain ⟨hg,hgn⟩ := hconst r hr
  obtain ⟨hh,hhn⟩ := htail r hr
  obtain ⟨hi,hin⟩ := him r hr
  rw [pow_zero,mul_one] at hgn
  rw [pow_one] at hin
  let b := Real.log (2/a*r)
  let F := a • (fun z : ℂ => Real.log (‖z‖/r))
  let G := (a*b) • (fun _ : ℂ => (1:ℝ))
  let H := a • (fun z : ℂ => boundaryPoleNativeHalfTail 1 (z.re,z.im))
  let I := β • Complex.im
  have hF := hf.const_smul hu a
  have hG := hg.const_smul hu (a*b)
  have hH := hh.const_smul hu a
  have hI := hi.const_smul hu β
  have he : EqOn (F+G+H+I) (articleHalfGapPrincipal a β) S := by
    intro z hz
    have hn := hr.trans_le hz.1.1
    have hne := norm_pos_iff.mp hn
    have hx : (z.re,z.im) ≠ (0,0) :=
      fun h => hne (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    have hnorm : physicalRadiusFlatDisplacement (z.re,z.im) = ‖z‖ := by
      simp [physicalRadiusFlatDisplacement,Complex.norm_eq_sqrt_sq_add_sq]
    simp only [F,G,H,I,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      articleHalfGapPrincipal,articleCatenoidLogTail,b]
    rw [boundaryPoleNativeHalfTail_eq_closed_polar (z.re,z.im) hz.2 hx,
      physicalHalfAngle_eq_complexArg (z := z) hz.2 hne,hnorm,
      Real.log_div hn.ne' hr.ne',Real.log_mul (by positivity : 2/a ≠ 0) hr.ne',
      Real.log_mul (by positivity : 2/a ≠ 0) hn.ne']
    ring
  have hFG := hF.add hG hu
  have hFGH := hFG.add hH hu
  refine ⟨(hFGH.add hI hu).congr he,?_⟩
  have heq : scaledHolderNorm S k α r (F+G+H+I) =
      scaledHolderNorm S k α r (articleHalfGapPrincipal a β) :=
    congrArg ENNReal.toReal (eScaledHolderNorm_congr S k α r he)
  rw [← heq]
  apply (scaledHolderNorm_add_le hu hFGH hI).trans
  apply (add_le_add (le_trans (scaledHolderNorm_add_le hu hFG hH) (add_le_add (scaledHolderNorm_add_le hu hF hG) le_rfl)) le_rfl).trans
  have hbound := add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hfn ha.le)
      (mul_le_mul_of_nonneg_left hgn (mul_nonneg ha.le (abs_nonneg b))))
    (mul_le_mul_of_nonneg_left (hhn.trans (mul_le_of_le_one_right hD.le hr1)) ha.le))
    (mul_le_mul_of_nonneg_left hin (abs_nonneg β))
  rw [scaledHolderNorm_smul _ hu hf,scaledHolderNorm_smul _ hu hg,
    scaledHolderNorm_smul _ hu hh,scaledHolderNorm_smul _ hu hi]
  simp only [Real.norm_eq_abs,abs_mul,abs_of_pos ha]
  apply hbound.trans
  change _ ≤ (A+B+D+E)*(a*(1+|b|)+|β| *r)
  have h1 := mul_le_mul_of_nonneg_right (show A+D ≤ A+B+D+E by linarith) ha.le
  have h2 := mul_le_mul_of_nonneg_right (show B ≤ A+B+D+E by linarith) (mul_nonneg ha.le (abs_nonneg b))
  have h3 := mul_le_mul_of_nonneg_right (show E ≤ A+B+D+E by linarith) (mul_nonneg (abs_nonneg β) hr.le)
  linarith only [h1,h2,h3]

end SteklovLean.Realization.Finite

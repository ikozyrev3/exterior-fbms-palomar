module

public import SteklovLean.Realization.Finite.ArticleCatenoidTail
public import SteklovLean.Realization.Finite.BridgeCatenoidShift
public import SteklovLean.Realization.Finite.BridgeFullHeight
public import SteklovLean.Realization.Finite.BridgeHalfRingNorm
public import SteklovLean.Realization.Finite.BridgeRingNorm
public import SteklovLean.Realization.Finite.ScaledHolderLinear

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1500000

/-- Rationalize the square root before taking the divided difference at unity. -/
def logProfile (z : ℝ × ℂ) : ℝ :=
  let u := Real.sqrt (1-(z.1/‖z.2‖)^2)
  dslope Real.log 1 (2/(1+u)) / (‖z.2‖^2*(1+u)^2)

theorem log_profile_smooth {p : ℝ} (hp : p ∈ Icc 0 (1/2:ℝ))
    {x : ℂ} (hx : x ∈ closedAnnulus 1 4) :
    ContDiffAt ℝ 5 logProfile (p,x) := by
  have hn : 1 ≤ ‖x‖ := hx.1
  have hn' : 0 < ‖x‖ := by linarith
  have hq := (div_le_self hp.1 hn).trans hp.2
  have hs : 0 < 1-(p/‖x‖)^2 := by nlinarith [div_nonneg hp.1 hn'.le]
  have hm : ContDiffAt ℝ 5 (fun z : ℝ × ℂ => ‖z.2‖) (p,x) :=
    contDiffAt_snd.norm ℝ (norm_pos_iff.mp hn')
  have hlog := log_slope_smooth (show 0 < 2/(1+Real.sqrt (1-(p/‖x‖)^2)) by positivity)
  unfold logProfile
  dsimp only
  apply ContDiffAt.div
  · apply hlog.comp (f := fun z : ℝ × ℂ => 2/(1+Real.sqrt (1-(z.1/‖z.2‖)^2))) (p,x)
    fun_prop (disch := first | exact hs.ne' | exact hn'.ne' | positivity)
  · fun_prop (disch := first | exact hs.ne' | exact hn'.ne' | positivity)
  · positivity

theorem log_profile_eq {a R : ℝ} (ha : 0 < a) (hr : 0 < R) (hq : a/R ≤ 1/2)
    {x : ℂ} (hx : x ∈ closedAnnulus 1 4) :
    articleCatenoidLogTail a ‖R • x‖ - articleCatenoidTail a ‖R • x‖ =
      a^3/R^2 * logProfile (a/R,x) := by
  have hn : 1 ≤ ‖x‖ := hx.1
  have hn' : 0 < ‖x‖ := by linarith
  have har : a ≤ R*‖x‖ := by
    linarith [(div_le_iff₀ hr).mp hq,le_mul_of_one_le_right hr.le hn]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,articleCatenoidTail_logDifference_exact ha har,
    ← div_div]
  let u := Real.sqrt (1-(a/R/‖x‖)^2)
  have hu : 0 < 1+u := by unfold u; positivity
  have hs : u^2 = 1-(a/R/‖x‖)^2 := Real.sq_sqrt (by
    nlinarith [(div_le_self (div_pos ha hr).le hn).trans hq,div_pos (div_pos ha hr) hn'])
  have hd := sub_smul_dslope Real.log 1 (2/(1+u))
  rw [smul_eq_mul,Real.log_one,sub_zero] at hd
  have he : 2/(1+u)-1 = (a/R/‖x‖)^2/(1+u)^2 := by
    rw [show (a/R/‖x‖)^2 = 1-u^2 by linarith]
    field_simp
    nlinarith
  change a * Real.log (2/(1+u)) = a^3/R^2 * (dslope Real.log 1 (2/(1+u)) / (‖x‖^2*(1+u)^2))
  rw [← hd,he]
  field_simp

def matchingRing (half : Bool) (R : ℝ) : Set ℂ :=
  if half then complexHalfAnnulus R (4*R) else closedAnnulus R (4*R)

theorem matching_unique (half : Bool) {R : ℝ} (hr : 0 < R) :
    UniqueDiffOn ℝ (matchingRing half R) := by
  cases half
  · exact closedAnnulus_uniqueDiffOn hr (by linarith)
  · exact complexHalfAnnulus_uniqueDiffOn hr (by linarith)

theorem matching_dilate (half : Bool) {R : ℝ} (hr : 0 < R) :
    (fun x : ℂ => R • x) ⁻¹' matchingRing half R = matchingRing half 1 := by
  cases half
  · simpa [matchingRing] using full_dilate hr
  · simpa [matchingRing] using half_dilate hr

theorem log_tail_bound {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (half : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ a R : ℝ, 0 < a → 0 < R → a/R ≤ 1/2 →
      let S := matchingRing half R
      let E := fun x : ℂ => articleCatenoidLogTail a ‖x‖ - articleCatenoidTail a ‖x‖
      MemScaledHolder S 4 α R E ∧ scaledHolderNorm S 4 α R E ≤ C*a^3/R^2 := by
  have h : ∃ C : ℝ, 0 < C ∧ ∀ p ∈ Icc 0 (1/2:ℝ),
      MemScaledHolder (matchingRing half 1) 4 α 1 (fun x => logProfile (p,x)) ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 (fun x => logProfile (p,x)) ≤ C := by
    cases half
    · simpa [matchingRing] using ring_norm isCompact_Icc logProfile ha ha1
        (fun _ hp _ hx => log_profile_smooth hp hx)
    · simpa [matchingRing] using half_ring_norm isCompact_Icc logProfile ha ha1
        (fun _ hp _ hx => log_profile_smooth hp hx.1)
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro a R hp hr hq S E
  obtain ⟨hm,hn⟩ := h (a/R) ⟨(div_pos hp hr).le,hq⟩
  let b := a^3/R^2
  let f := fun x => logProfile (a/R,x)
  have he : EqOn (b • f) (fun x => E (R • x)) (matchingRing half 1) := by
    intro x hx
    apply Eq.symm
    apply log_profile_eq hp hr hq
    cases half <;> simp [matchingRing] at hx
    · exact hx
    · exact hx.1
  have hs := matching_unique half hr
  have ht := matching_unique half one_pos
  have hd := memScaledHolder_dilation_iff S hs E hr 4 α
  unfold S at hd
  rw [matching_dilate half hr] at hd
  have hmem := hd.mp ((hm.const_smul ht b).congr he)
  refine ⟨hmem,?_⟩
  have heq := scaledHolderNorm_dilation S hs E hr 4 α hmem
  unfold S at heq ⊢
  rw [matching_dilate half hr] at heq
  rw [← heq]
  have he' : scaledHolderNorm (matchingRing half 1) 4 α 1 (fun x => E (R • x)) =
      scaledHolderNorm (matchingRing half 1) 4 α 1 (b • f) := by
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_congr _ _ _ _ he]
  rw [he',scaledHolderNorm_smul _ ht hm b,Real.norm_eq_abs,abs_of_pos (by unfold b; positivity : 0 < b)]
  exact (mul_le_mul_of_nonneg_left hn (by unfold b; positivity : 0 ≤ b)).trans_eq
    (by unfold b; ring)

end SteklovLean.Realization.Finite.BridgeScale



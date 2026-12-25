module

public import SteklovLean.Realization.Finite.ArticleMatchedZeroMode

@[expose] public section

/-! Uniform positive margin between the limiting zero mode and the single-pole loss. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)

variable (γ b : ℕ) [NeZero γ] [NeZero b]

def modeMargin (d : ℝ) (y : FiniteDoublingCoordinates (ZMod γ) (ZMod b)) :=
  let c := realizationCriticalParameter d
  c * (2*c*doublingBackground y + (∑ j, doublingBoundaryWeight y j)/2) +
    33/50 * doublingVarsigma y

theorem modeMargin_limit :
    doublingSourceGamma γ b / 25 <
      modeMargin γ b 0 (regularPolygonDoublingCoordinates γ b) := by
  let c := realizationCriticalParameter 0
  have h : 7/10 < c := by
    have hs : c^2 = (1-0)/2 := Real.sq_sqrt (by norm_num)
    nlinarith [show 0 ≤ c from Real.sqrt_nonneg _]
  have e : modeMargin γ b 0 (regularPolygonDoublingCoordinates γ b) =
      (c-33/50) * doublingSourceGamma γ b := by
    change c * (2*c*(((γ : ℝ)-1)/2) + (∑ _ : ZMod b, c)/2) +
      33/50 * (-doublingSourceGamma γ b) = _
    rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
    unfold doublingSourceGamma c
    ring
  rw [e]
  nlinarith [doublingSourceGamma_pos γ b]

theorem matched_margin :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d,
    z.val = input γ b (branchRadius γ b) d F →
    let A := ForceBallField.referenceData γ b d z
    doublingSourceGamma γ b / 25 < realizationCriticalParameter d * modeBase A +
      33/50 * doublingVarsigma (input γ b (branchRadius γ b) d 0) ∧
    (∀ i, Real.artanh (realizationCriticalParameter d) + 1/2 ≤ ((A.fullPole i).val.1 : ℝ)) ∧
    (∀ j, A.boundaryWeight j ∈ Icc (0:ℝ) (11/10)) ∧
    (∀ i, A.fullWeight i ∈ Icc (0:ℝ) (11/10)) := by
  let y := regularPolygonDoublingCoordinates γ b
  let m := fun x : ℝ × FiniteDoublingCoordinates (ZMod γ) (ZMod b) => modeMargin γ b x.1 x.2
  have hc : Continuous m := by
    unfold m modeMargin realizationCriticalParameter doublingBackground doublingBoundaryWeight doublingVarsigma
    fun_prop
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt (x := (0,y)) (lt_mem_nhds (modeMargin_limit γ b)))
  obtain ⟨e,he,hdata⟩ := reference_deviation γ b
  filter_upwards [hdata,he.eventually_lt_const hδ,he.eventually_lt_const (by norm_num : (0:ℝ)<1/10),
    high_centres one_pos,self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with d h hd' he' hh hd hdδ F hF z hz A
  change 0 < d at hd
  have hdev : ‖referenceCoordinates γ b d z.val - y‖ ≤ e d := h F hF z hz
  have hq := doublingCoordinateDifference_abs_le (referenceCoordinates γ b d z.val) y
  refine ⟨H (show (d,referenceCoordinates γ b d z.val) ∈ Metric.ball (0,y) δ by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hd,dist_eq_norm]
    exact max_lt hdδ (hdev.trans_lt hd')),?_,?_,?_⟩
  · intro i
    have ho := (hq.2.2.2.2.1 i).trans_lt (hdev.trans_lt he')
    change |doublingOffset z.val i - 0| < 1/10 at ho
    have hu : |((A.fullPole i).val.1 : ℝ) - realizationCriticalHeight d| ≤ 1 := by
      change |realizationCriticalHeight d + doublingOffset z.val i - realizationCriticalHeight d| ≤ 1
      rw [add_sub_cancel_left]
      rw [sub_zero] at ho
      linarith
    linarith [(hh _ hu).1]
  · intro j
    have hb := abs_lt.mp ((hq.2.2.2.1 j).trans_lt (hdev.trans_lt he'))
    change -(1/10) < A.boundaryWeight j - realizationCriticalParameter 0 ∧
      A.boundaryWeight j - realizationCriticalParameter 0 < 1/10 at hb
    have h0 := realizationCriticalParameter_ge_half (by norm_num : (0:ℝ) ≤ 1/2)
    have hs : realizationCriticalParameter 0 ^ 2 = (1-0)/2 := Real.sq_sqrt (by norm_num)
    constructor <;> nlinarith
  intro i
  have hf := abs_lt.mp ((hq.2.2.1 i).trans_lt (hdev.trans_lt he'))
  change -(1/10) < A.fullWeight i - 1 ∧ A.fullWeight i - 1 < 1/10 at hf
  constructor <;> linarith

theorem mode_error_small {G : ℝ} (hG : 0 < G) (L K : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, d*L*(1 + (realizationCriticalHeight d + 2 -
      Real.artanh (realizationCriticalParameter d))) + d*K < G/50 := by
  have hlog : Tendsto (fun d : ℝ => Real.log d * d) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1))
  have h : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim := (h.mul_const (3*L+K)).sub (hlog.mul_const (10*L))
  rw [zero_mul,zero_mul,sub_zero] at lim
  filter_upwards [lim.eventually_lt_const (show 0 < G/50 by positivity)] with d hd
  rw [realizationCriticalHeight,one_div,Real.log_inv]
  linarith

end SteklovLean.Realization.Finite.BridgeScale

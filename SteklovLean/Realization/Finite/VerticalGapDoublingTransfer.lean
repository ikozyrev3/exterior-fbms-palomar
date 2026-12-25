module

public import SteklovLean.Realization.Finite.BoundaryArticleMatchingScales
public import SteklovLean.Realization.Finite.VerticalGapArea
public import SteklovLean.Realization.Finite.VerticalGapCriticalArea
public import SteklovLean.Realization.Finite.VerticalGapLeading

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- Insert the base area density in either doubling window. The logarithm
of the actual waist is measured against the zero-force scale. -/
theorem doubling_halfGap_area_window {α C : ℝ} (hα : 0 < α) (hα1 : α < 1) (hC : 0 < C) :
    ∃ t E : ℝ, 0 < t ∧ 0 < E ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∃ B : ℂ → ℝ, B 0 = 0 ∧ fderiv ℝ B 0 = 0 ∧
        (∀ z : ℂ, ‖z‖ < t → ContDiffAt ℝ 6 B z ∧
          ∀ θ : Real.Angle, ∀ w : ℝ × ℝ, ‖w‖ ≤ 4*‖(z.re,z.im)‖ →
            nativeBoundaryHorizontal c θ.toReal w = (z.re,z.im) →
            B z = nativeBoundaryChartHeight c θ.toReal w) ∧
        ∀ (τ a β r L : ℝ) (v : ℂ → ℝ), 0 < τ → 1 ≤ |Real.log τ| → 0 < a →
          |Real.log (2/a)| ≤ 4*|Real.log τ|+Real.log 8 → |β| ≤ 2*a →
          1 ≤ L → articleInitialErrorMatchingRadius τ/L ≤ r → 0 < r → r ≤ 1 → r < t →
          let S := complexHalfAnnulus r (2*r)
          let Q := fun z => v z-articleHalfGapPrincipal a β z
          let U := fun z => heightGraphAreaDensity B z*v z-articleHalfGapPrincipal a β z
          MemScaledHolder S 4 α r Q →
          scaledHolderNorm S 4 α r Q ≤ a*(C*(4+2*Real.log L)*|Real.log τ|^2*r^2) →
          MemScaledHolder S 4 α r U ∧
          scaledHolderNorm S 4 α r U ≤ a*(E*(4+2*Real.log L)*|Real.log τ|^2*r^2) := by
  obtain ⟨t,A,ht,hA,harea⟩ := criticalBranch_area_halfAnnulus hα hα1
  obtain ⟨P,hP,hprincipal⟩ := articleHalfGapPrincipal_holder 4 hα hα1
  let T := (2:ℝ)^(2*(4+1))*(chartProductConstant 4 : ℝ)
  let M := P*(7+|Real.log 8|)
  have hT : 0 ≤ T := by unfold T; positivity
  have hM : 0 < M := by unfold M; positivity
  refine ⟨t,C+T*A*(C+M),ht,by positivity,?_⟩
  filter_upwards [harea] with d hd
  intro c
  obtain ⟨B,h0,hder,hgraph,hbound⟩ := hd
  refine ⟨B,h0,hder,hgraph,?_⟩
  intro τ a β r L v hτ hs ha hlog hβ hL hlo hr hr1 hrt S Q U hq hqn
  let X := (4+2*Real.log L)*|Real.log τ|^2
  have hx := articleMatchingRadius_log_loss hτ hs hL hlo hr1
  have h1 : 1+|Real.log r| ≤ X :=
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ 1+|Real.log τ| by simp)).trans hx
  have h2 : |Real.log τ| ≤ X := (show |Real.log τ| ≤ 1+|Real.log τ| by linarith).trans
    ((le_mul_of_one_le_right (by positivity) (show 1 ≤ 1+|Real.log r| by simp)).trans hx)
  have h3 := hs.trans h2
  have h4 : 1+|Real.log (2/a*r)| ≤ (5+|Real.log 8|)*X := by
    rw [Real.log_mul (by positivity) hr.ne']
    linarith [abs_add_le (Real.log (2/a)) (Real.log r),le_abs_self (Real.log 8),
      le_mul_of_one_le_right (abs_nonneg (Real.log 8)) h3]
  obtain ⟨hp,hpn⟩ := hprincipal a β r ha hr hr1
  have hm : scaledHolderNorm S 4 α r (articleHalfGapPrincipal a β) ≤ M*a*X := by
    apply hpn.trans
    have hb := (mul_le_of_le_one_right (abs_nonneg β) hr1).trans
      (hβ.trans (le_mul_of_one_le_right (by positivity) h3))
    apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h4 ha.le) hb) hP.le).trans
    unfold M
    exact le_of_eq (by ring)
  obtain ⟨hw,hwn⟩ := hbound r hr hrt
  have hn : scaledHolderNorm S 4 α r Q ≤ C*a*X*r^2 :=
    hqn.trans_eq (by unfold X; ring)
  obtain ⟨hu,hun⟩ := halfGap_area_transfer hr hr1 hA.le hw hwn hp hm hq hn
  refine ⟨hu,hun.trans_eq ?_⟩
  unfold X T
  ring

end SteklovLean.Realization.Finite

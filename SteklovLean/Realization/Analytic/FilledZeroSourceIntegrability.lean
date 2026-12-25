module

public import SteklovLean.Realization.Analytic.FilledZeroRepresentation

@[expose] public section

/-! Derive the representation's two integrability hypotheses from actual
exponential source decay on the half-line. -/
noncomputable section
namespace Steklov.Realization.Analytic
open MeasureTheory Set Neck

theorem integrable_zeroField_source {δ A t₀ : ℝ} (hδ : 0<δ) (hA : 0≤A)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    IntegrableOn (fun s => zeroField s*q s) (Ioi t₀) := by
  have hc := continuous_filledZeroField.mul hq
  apply (integrable_halfLine_translation hc t₀).mp
  have hg := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) (0:ℝ)).const_mul
    (A*Real.exp (-δ*t₀))
  apply hg.mono' (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  change ‖zeroField (t₀+x)*q (t₀+x)‖ ≤ A*Real.exp (-δ*t₀)*Real.exp (-δ*x)
  rw [Real.norm_eq_abs,abs_mul]
  have h := mul_le_mul (Real.abs_tanh_lt_one (t₀+x)).le
    (hdecay (t₀+x) (by have hh : 0<x := hx; linarith)) (abs_nonneg (q (t₀+x))) zero_le_one
  change |Real.tanh (t₀+x)| * |q (t₀+x)|≤_
  refine h.trans_eq ?_
  rw [one_mul,show -δ*(t₀+x)=(-δ*t₀)+(-δ*x) by ring,Real.exp_add]
  ring

theorem integrable_filledRadialField_source {c d δ A t₀ : ℝ} (hd : d≠0) (hc : |c|≤1)
    (hδ : 0<δ) (hA : 0≤A) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    IntegrableOn (fun s => filledRadialField c d t₀ s*q s) (Ioi t₀) := by
  have h := (filledZeroEndConstant_bound hd hc hδ hA q hq
    (fun x hx => hdecay (t₀+x) (by linarith))).1
  have hm := h.const_mul d
  have hi : IntegrableOn (fun x => filledRadialField c d t₀ (t₀+x)*q (t₀+x)) (Ioi 0) := by
    have he : (fun x => filledRadialField c d t₀ (t₀+x)*q (t₀+x)) =
        (fun x => d*((filledRadialField c d t₀ (t₀+x)/d)*q (t₀+x))) := by
      funext x
      field_simp
    rw [he]
    exact hm
  exact (integrable_halfLine_translation ((continuous_filledRadialField c d t₀).mul hq) t₀).mp hi

theorem filledZeroCandidate_eq_primitive_of_decay {c d δ A t₀ t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A) (htt : t₀≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    filledZeroCandidate c d t₀ q t =
      filledZeroPrimitiveSolution c d t₀ (∫ s : ℝ in Ioi t₀, zeroField s*q s) q t :=
  filledZeroCandidate_eq_primitive hd htt hq
    (integrable_filledRadialField_source hd hc hδ hA hq hdecay)
    (integrable_zeroField_source hδ hA hq hdecay)

theorem zeroJacobi_filledZeroCandidate_of_decay {c d δ A t₀ t : ℝ}
    (hd : d≠0) (hc : |c|≤1) (hδ : 0<δ) (hA : 0≤A) (htt : t₀<t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, t₀≤s → |q s|≤A*Real.exp (-δ*s)) :
    zeroJacobi (filledZeroCandidate c d t₀ q) t=q t := by
  have he : filledZeroCandidate c d t₀ q =ᶠ[nhds t]
      filledZeroPrimitiveSolution c d t₀ (∫ s : ℝ in Ioi t₀, zeroField s*q s) q := by
    filter_upwards [eventually_gt_nhds htt] with s hs
    exact filledZeroCandidate_eq_primitive_of_decay hd hc hδ hA hs.le hq hdecay
  unfold zeroJacobi
  rw [he.deriv.deriv_eq,he.eq_of_nhds]
  exact zeroJacobi_filledZeroPrimitiveSolution hd c t₀ _ hq t

end Steklov.Realization.Analytic

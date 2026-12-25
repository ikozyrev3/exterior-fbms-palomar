module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import SteklovLean.Realization.Finite.ArticleVerticalCuts

@[expose] public section

/-! The sign of the polygon field throughout the unbounded cut domain. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)
variable {b : ℕ} [NeZero b] {c d ε : ℝ}

omit [NeZero b] in
theorem polygon_zero_mode_lower (hd : 0 < d) (hd1 : d < 1/2)
    (hm : 0 < genusZeroMeanBoundaryValue b d) (hg : genusZeroBackground b d < 0)
    {t : ℝ} (ht : Real.artanh (realizationCriticalParameter d) ≤ t) :
    genusZeroMeanBoundaryValue b d / genusZeroWaist b d ≤
      genusZeroBackground b d / d * upsilon (realizationCriticalParameter d) t +
        b * (radialW t / (2*d)) := by
  let a := realizationCriticalParameter d
  let B := genusZeroBackground b d
  have hc : a ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo
    (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hcrit : criticality a = d := realizationCriticalParameter_criticality (by linarith)
  have hd' : 1 - 2*a^2 = d := hcrit
  have hpos : 0 ≤ 2*a*B + b/2 := by
    have e : 2*a*B + b/2 =
        2*a*(d*genusZeroMeanBoundaryValue b d/genusZeroWaist b d) + b*d/2 := by
      unfold B genusZeroBackground
      change 2*a*(_ - (b:ℝ)*a/2) + b/2 = _
      linear_combination (b:ℝ)/2 * hd'
    rw [e]
    have := hc.1
    have := genusZeroWaist_pos b d
    positivity
  have hr : a ≤ radialW t := (radialW_boundary hc.1 hc.2).symm.le.trans
    (radialW_strictMono.monotone ht)
  have hs := mul_nonneg hpos (sub_nonneg.mpr hr)
  have hu := mul_nonneg (neg_nonneg.mpr hg.le)
    (mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr ht) (hc.1.le.trans hr)))
  have e : d * (genusZeroMeanBoundaryValue b d / genusZeroWaist b d) = B + b*a/2 := by
    unfold B genusZeroBackground a
    ring
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [e,mul_add,← mul_assoc,mul_div_cancel₀ _ hd.ne']
  change _ ≤ B * upsilon a t + d * (b * (radialW t / (2*d)))
  rw [upsilon,hcrit,show d * (b * (radialW t / (2*d))) = b*radialW t/2 by field_simp]
  change 0 ≤ -B * (d * ((t - Real.artanh a) * radialW t)) at hu
  linear_combination hs + hu + B * hd'

theorem polygon_pole_lower (hc : 1/2 ≤ c) (hc1 : c < 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (φ : Real.Angle) (q : HalfCylinder (Real.artanh c))
    (hs : ε ≤ cylinderPoleChordSeparation (boundaryCylinderPoint c φ) q) :
    radialW q.1 / (2 * criticality c) - (|Real.log ε| + modeConstant) ≤
      boundaryCylinderPoleFieldExtension c φ q := by
  have h0 : 0 < c := by linarith
  have ne : q ≠ boundaryCylinderPoint c φ :=
    mt (cylinderPoleChordSeparation_eq_zero_iff _ _).mpr (he.trans_le hs).ne'
  have H := greenAngleNonzeroSum_away_log_uniform_bound_of_half_le hc hc1
    le_rfl he he1 q.1 (q.2 - (show AddCircle (2*Real.pi) from φ)) q.1.property hs
  unfold boundaryCylinderPoleFieldExtension
  rw [dite_eq_right ne,boundaryCylinderPoleField,
    (boundaryCylinderPoleField_modes_hasSum h0 hc1 φ ⟨q,ne⟩).tsum_eq]
  unfold modeConstant
  linarith [(abs_le.mp H).1]

theorem polygon_field_lower (hd : 0 < d) (hd1 : d < 1/2)
    (hm : 0 < genusZeroMeanBoundaryValue b d) (hb : genusZeroBackground b d < 0)
    (he : 0 < ε) (he1 : ε ≤ 1) (hg : seamGap (genusZeroNativeData b d) ε)
    (hw : Real.sqrt (genusZeroWaist b d) ≤ 1)
    (q : HalfCylinder (Real.artanh (realizationCriticalParameter d)))
    (hq : q ∈ baseAway (genusZeroNativeData b d) (Real.sqrt (genusZeroWaist b d))) :
    genusZeroMeanBoundaryValue b d / genusZeroWaist b d -
      b * (|Real.log ε| + modeConstant) - |Real.log (Real.sqrt (genusZeroWaist b d)/4)| ≤
        normalizedFiniteDoublingField d (genusZeroNativeData b d) q := by
  let A := genusZeroNativeData b d
  let c := realizationCriticalParameter d
  let ρ := Real.sqrt (genusZeroWaist b d) / 4
  have hp : 0 < ρ := div_pos (Real.sqrt_pos.mpr (genusZeroWaist_pos b d)) (by norm_num)
  have hw' : ρ ≤ 1 := by unfold ρ; linarith
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hc2 := realizationCriticalParameter_ge_half hd1.le
  let D (j : ZMod b) := cylinderPoleChordSeparation (seamPole A (.inr j)) q
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ D Finset.univ_nonempty
  have away (k : ZMod b) (hne : k ≠ j) : ε ≤ D k := by
    have l := hg.2 (.inr j) (.inr k) (by simpa using hne.symm)
    have u := cylinder_chord_triangle (seamPole A (.inr j)) (seamPole A (.inr k)) q
    change _ ≤ 3 * (D j + D k) at u
    linarith [hj k (Finset.mem_univ k)]
  have near : ρ ≤ D j := by
    by_contra! h
    have hh := ambient_chord_upper (neckScale_pos hc.1 hc.2) (seamPole A (.inr j)) q hw' h.le
    change centreDistance (seamPole A (.inr j)) q ≤ 3 * annulusRadius c (Real.artanh c) * ρ at hh
    rw [annulusRadius_boundary (show 0 < c from hc.1) hc.2] at hh
    have hl : 4*ρ ≤ centreDistance (seamPole A (.inr j)) q := by
      unfold ρ
      rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact hq _
    nlinarith [show c < 1 from hc.2]
  let K := |Real.log ε| + modeConstant
  have L (k : ZMod b) :
      radialW q.1 / (2*d) - K - (if k = j then |Real.log ρ| else 0) ≤
        boundaryCylinderPoleFieldExtension c (A.boundaryAngle k) q := by
    have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith)
    by_cases h : k = j
    · subst k
      rw [ite_eq_left rfl]
      have l := polygon_pole_lower hc2 hc.2 hp hw' (A.boundaryAngle j) q near
      rw [hcrit] at l
      unfold K
      linarith [abs_nonneg (Real.log ε)]
    rw [ite_eq_right h,sub_zero]
    have l := polygon_pole_lower hc2 hc.2 he he1 (A.boundaryAngle k) q (away k h)
    rw [hcrit] at l
    exact l
  have H := Finset.sum_le_sum (s := Finset.univ) (fun k _ => L k)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ j),
    Finset.card_univ,ZMod.card,nsmul_eq_mul] at H
  unfold normalizedFiniteDoublingField
  simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change _ ≤ genusZeroBackground b d / d * upsilon c q.1 +
    ∑ k, 1 * boundaryCylinderPoleFieldExtension c (A.boundaryAngle k) q
  simp only [one_mul]
  have h₀ := polygon_zero_mode_lower hd hd1 hm hb (t := q.1) q.1.property
  change _ ≤ genusZeroBackground b d / d * upsilon c q.1 + _ at h₀
  change genusZeroMeanBoundaryValue b d / genusZeroWaist b d - b*K - |Real.log ρ| ≤ _
  linarith

theorem genusZero_field_positive (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ q ∈ baseAway A (Real.sqrt τ),
        τ * (genusZeroGamma b / (4*d)) < finiteDoublingField τ d A q := by
  obtain ⟨ε,he,he1,H⟩ := genusZero_seam_gap b
  let K := b * (|Real.log ε| + modeConstant) + |Real.log 4|
  have hg := genusZeroGamma_pos b
  have ht := (genusZeroMeanBoundaryValue_scaled_tendsto b).sub
    ((show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const K)
  rw [zero_mul,sub_zero] at ht
  filter_upwards [H,ht.eventually_const_lt (show 3*genusZeroGamma b/4 < genusZeroGamma b by linarith),
    genusZeroMeanBoundaryValue_eventually_pos b,genusZeroBackground_eventually_neg b,
    genusZero_window_height b one_pos one_pos,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d he' hb hm hbg hw hd hd1 A τ q hq
  change 0 < d at hd
  have h := polygon_field_lower hd hd1 hm hbg he he1 he'.1 hw.1 q hq
  have hp := genusZeroWaist_pos b d
  have hl : |Real.log (Real.sqrt τ)| = genusZeroGamma b / (2*d) := by
    unfold τ
    rw [Real.log_sqrt hp.le,genusZeroWaist_log,abs_of_neg (div_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (neg_neg_of_pos hg) hd) (by norm_num))]
    ring
  unfold finiteDoublingField
  apply mul_lt_mul_of_pos_left _ hp
  refine lt_of_lt_of_le ?_ h
  rw [Real.log_div (Real.sqrt_pos.mpr hp).ne' (by norm_num : (4:ℝ) ≠ 0)]
  suffices haux : genusZeroGamma b / (4*d) <
      genusZeroMeanBoundaryValue b d / τ - K - |Real.log (Real.sqrt τ)| by
    unfold K τ at haux
    linarith [abs_sub (Real.log (Real.sqrt (genusZeroWaist b d))) (Real.log 4)]
  rw [hl]
  change _ < d * genusZeroMeanBoundaryValue b d / τ - d*K at hb
  apply (mul_lt_mul_iff_right₀ hd).mp
  rw [mul_sub,mul_sub,← mul_div_assoc d (genusZeroMeanBoundaryValue b d)]
  have heq (a : ℝ) (ha : a ≠ 0) : d * (genusZeroGamma b / (a*d)) = genusZeroGamma b / a := by
    field_simp
  rw [heq 4 (by norm_num),heq 2 (by norm_num)]
  linarith

end SteklovLean.Realization.Finite.BridgeScale

module

public import SteklovLean.Realization.Analytic.ArticleDoublingCentreSeparation

@[expose] public section

/-! Separation between a full centre and a half centre in the exact-doubling
configuration. The vertical centre gap dominates the exponentially small cut
radius even after converting between the two actual catenoid scales. -/

open Filter Topology

noncomputable section
namespace Steklov.Realization.Analytic

open Steklov.Realization.Analytic.Interface
local instance localInstance_ac527e79_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- At the article boundary height, the filled metric scale is exactly the
boundary radius `c(d)`. -/
theorem filledDoublingScale_at_boundary_height {d : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1 / 2) :
    filledDoublingScale d (filledDoublingA d) = filledDoublingC d := by
  unfold filledDoublingScale
  rw [filledDoubling_sech_eq hd0 hd, mul_assoc,
    inv_mul_cancel₀ (Real.cosh_pos _).ne', mul_one]

/-- The polynomial full-to-half scale ratio times the article cut radius
vanishes: the zero-force waist has an exponential rate in `1/d`, while the
centre scale grows at most like `d⁻¹⁰`. -/
theorem exact_doubling_full_half_scaled_cut_radius_tendsto_zero
    {ι : Type*} (data : ExactDoublingCentreOffsets ι) :
    Tendsto (fun d : ℝ => (1 / d) ^ (10 : ℝ) *
      (2 * articleDoublingCutRadius data d)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hinv : Tendsto (fun d : ℝ => 1 / d) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  let a := data.coupling / 4
  have ha : 0 < a := by dsimp [a]; exact div_pos data.coupling_pos (by norm_num)
  have hpoly := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 10 a ha
  have hcomp : Tendsto (fun d : ℝ => (1 / d) ^ (10 : ℝ) *
      Real.exp (-((data.coupling / 4) * (1 / d))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply (tendsto_congr' ?_).2 (hpoly.comp hinv)
    filter_upwards [] with d
    simp only [Function.comp_apply]
    congr 1; dsimp [a]; ring_nf
  have hexpRate : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      data.waistScale d ≤ Real.exp (-((data.coupling / 2) * (1 / d))) := by
    simpa only [one_div] using exact_doubling_waist_scale_eventually_le_exp data
  have hradBound : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      2 * articleDoublingCutRadius data d ≤
        5 * Real.exp (-((data.coupling / 4) * (1 / d))) := by
    filter_upwards [hexpRate, data.waistScale_pos] with d hτ hτpos
    have hsqrt : Real.sqrt (data.waistScale d) ≤
        Real.exp (-((data.coupling / 4) * (1 / d))) := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · exact (Real.exp_pos _).le
      · calc
          data.waistScale d ≤ Real.exp (-((data.coupling / 2) * (1 / d))) := hτ
          _ = (Real.exp (-((data.coupling / 4) * (1 / d)))) ^ 2 := by
            calc
              _ = Real.exp (-((data.coupling / 4) * (1 / d)) +
                  -((data.coupling / 4) * (1 / d))) := by congr 1; ring_nf
              _ = Real.exp (-((data.coupling / 4) * (1 / d))) *
                  Real.exp (-((data.coupling / 4) * (1 / d))) := Real.exp_add _ _
              _ = _ := by rw [pow_two]
    dsimp [articleDoublingCutRadius]
    nlinarith
  apply (tendsto_order).2
  constructor
  · intro b hb
    have hnonneg : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ (1 / d) ^ (10 : ℝ) *
          (2 * articleDoublingCutRadius data d) := by
      filter_upwards [self_mem_nhdsWithin] with d hd
      change 0 < d at hd
      dsimp [articleDoublingCutRadius]
      positivity
    exact hnonneg.mono (fun _ h => lt_of_lt_of_le hb h)
  · intro b hb
    have hcomp5 : Tendsto (fun d : ℝ => 5 * ((1 / d) ^ (10 : ℝ) *
        Real.exp (-((data.coupling / 4) * (1 / d)))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hcomp.const_mul 5
    have hcmp := (tendsto_order.mp hcomp5).2 b hb
    filter_upwards [hradBound, hcmp, self_mem_nhdsWithin] with d hrad hcmp hd
    change 0 < d at hd
    have hpower : 0 ≤ (1 / d) ^ (10 : ℝ) := by positivity
    have hradle : (1 / d) ^ (10 : ℝ) *
        (2 * articleDoublingCutRadius data d) ≤
        5 * ((1 / d) ^ (10 : ℝ) *
          Real.exp (-((data.coupling / 4) * (1 / d)))) := by
      calc
        _ ≤ (1 / d) ^ (10 : ℝ) *
            (5 * Real.exp (-((data.coupling / 4) * (1 / d)))) :=
              mul_le_mul_of_nonneg_left hrad hpower
        _ = _ := by ring
    exact hradle.trans_lt hcmp


/-- The exact separation condition consumed by the finite correction-trace
adapter: a full-centre source's radius-two support disk misses every boundary
receiver circle of radius at most the article cut radius. -/
theorem exact_doubling_full_to_half_eventually_correction_support_separated
    {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (angles : ExactDoublingFullCentreAngles γ)
    (halfAngle : ℝ → Fin β → AddCircle (2 * Real.pi)) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin γ, ∀ j : Fin β,
      ∀ S : ℝ, 0 ≤ S → S ≤ articleDoublingCutRadius offsets d →
        2 +
          (filledDoublingScale d (filledDoublingT d + offsets.shift d i) /
            filledDoublingScale d (filledDoublingA d)) * S <
        filledDoublingScale d (filledDoublingT d + offsets.shift d i) *
          dist (filledDoublingA d, halfAngle d j)
            (filledDoublingT d + offsets.shift d i, angles.angle d i) := by
  have hlocal := exact_doubling_centres_eventually_unit_bounded offsets
  have hscaled := exact_doubling_full_half_scaled_cut_radius_tendsto_zero offsets
  have hsmallRate : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      (6 * Real.exp 1) * ((1 / d) ^ 10 *
        (2 * articleDoublingCutRadius offsets d)) < 1 := by
    have hpow : Tendsto (fun d : ℝ => (1 / d) ^ 10 *
        (2 * articleDoublingCutRadius offsets d))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hpow' (d : ℝ) : (1 / d) ^ (10 : ℝ) = (1 / d) ^ 10 := by
        calc
          (1 / d) ^ (10 : ℝ) = (1 / d) ^ ((10 : ℕ) : ℝ) := by norm_num
          _ = (1 / d) ^ (10 : ℕ) := Real.rpow_natCast _ _
      apply (tendsto_congr' ?_).2 hscaled
      filter_upwards [] with d
      rw [hpow']
    exact (tendsto_order.mp (hpow.const_mul (6 * Real.exp 1))).2 1 (by norm_num)
  have hdlog : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      1 ≤ Real.log (1 / d) := by
    have hthreshold : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < Real.exp (-1) :=
      (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hthreshold, self_mem_nhdsWithin] with d hd hd0
    change 0 < d at hd0
    have hlog : Real.log d < -1 := by
      calc
        Real.log d < Real.log (Real.exp (-1)) := Real.log_lt_log hd0 hd
        _ = -1 := Real.log_exp (-1)
    rw [one_div, Real.log_inv]
    linarith
  have hdhalf : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlocal, hsmallRate, hdlog, hdhalf, self_mem_nhdsWithin]
    with d hlocal hsmallRate hdlog hdhalf hd0
  change 0 < d at hd0
  have hboundaryScale : filledDoublingScale d (filledDoublingA d) =
      filledDoublingC d := filledDoublingScale_at_boundary_height hd0.le hdhalf
  have hboundaryLower : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [hboundaryScale]
    exact filledDoublingC_lower hdhalf
  have hboundaryPos : 0 < filledDoublingScale d (filledDoublingA d) := by
    rw [hboundaryScale]
    exact filledDoublingC_pos hdhalf
  intro i j S hS hSR
  let tfull := filledDoublingT d + offsets.shift d i
  let kfull := filledDoublingScale d tfull
  let kboundary := filledDoublingScale d (filledDoublingA d)
  have hlocali := hlocal i
  have hheight : 9 ≤ tfull - filledDoublingA d := by
    have hformula : tfull - filledDoublingA d =
        10 * Real.log (1 / d) + offsets.shift d i := by
      dsimp [tfull, filledDoublingT]
      ring
    rw [hformula]
    linarith [hdlog, (abs_le.mp hlocali).1]
  have htupper : tfull ≤ filledDoublingT d + 1 := by
    dsimp [tfull]
    linarith [(abs_le.mp hlocali).2]
  have htlower : filledDoublingA d ≤ tfull := by linarith [hheight]
  have hk := filledDoublingScale_truncated_bound hd0 hdhalf htlower htupper
  rw [abs_of_pos hd0] at hk
  have hkupper : kfull ≤ (3 * Real.exp 1) * (1 / d) ^ 10 := by
    exact hk.2
  have hratio : kfull / kboundary ≤ 2 * kfull := by
    apply (div_le_iff₀ hboundaryPos).2
    rw [hboundaryScale]
    have hkfull : 0 ≤ kfull := (filledDoublingScale_pos hd0.le hdhalf htlower).le
    nlinarith [hboundaryLower, hkfull]
  have hRnonneg : 0 ≤ 2 * articleDoublingCutRadius offsets d := by
    dsimp [articleDoublingCutRadius]
    positivity
  have hratioR : (kfull / kboundary) *
      (2 * articleDoublingCutRadius offsets d) < 1 := by
    calc
      _ ≤ (2 * kfull) * (2 * articleDoublingCutRadius offsets d) :=
        mul_le_mul_of_nonneg_right hratio hRnonneg
      _ ≤ (6 * Real.exp 1) * (1 / d) ^ 10 *
          (2 * articleDoublingCutRadius offsets d) := by
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [hkupper]) hRnonneg
      _ < 1 := by
        simpa only [mul_assoc] using hsmallRate
  have hkfullNonneg : 0 ≤ kfull := (filledDoublingScale_pos hd0.le hdhalf htlower).le
  have hratioNonneg : 0 ≤ kfull / kboundary :=
    div_nonneg hkfullNonneg hboundaryPos.le
  have hratioS : (kfull / kboundary) * S < 1 := by
    calc
      _ ≤ (kfull / kboundary) *
          (2 * articleDoublingCutRadius offsets d) :=
        mul_le_mul_of_nonneg_left (by linarith [hSR]) hratioNonneg
      _ < 1 := hratioR
  have hdist : 9 ≤ dist (filledDoublingA d, halfAngle d j)
      (tfull, angles.angle d i) := by
    change 9 ≤ max (dist (filledDoublingA d) tfull)
      (dist (halfAngle d j) (angles.angle d i))
    have hreal : 9 ≤ |filledDoublingA d - tfull| := by
      rw [abs_of_nonpos (by linarith [hheight])]
      linarith [hheight]
    exact hreal.trans (le_max_left _ _)
  have hlarge : 4 ≤ kfull * dist (filledDoublingA d, halfAngle d j)
      (tfull, angles.angle d i) := by
    have hscale : 1 / 2 ≤ kfull := by
      exact (filledDoublingC_lower hdhalf).trans
        (filledDoublingScale_lower hd0.le hdhalf htlower)
    nlinarith [hscale, hdist]
  change 2 + (kfull / kboundary) * S <
    kfull * dist (filledDoublingA d, halfAngle d j)
      (tfull, angles.angle d i)
  have hsmall : 2 + (kfull / kboundary) * S < 4 := by linarith [hratioS]
  exact hsmall.trans_le hlarge

/-- The reverse mixed orientation has the same correction-support separation:
a boundary source's radius-two support disk misses every full receiver circle
of radius at most the article cut radius. -/
theorem exact_doubling_half_to_full_eventually_correction_support_separated
    {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (angles : ExactDoublingFullCentreAngles γ)
    (halfAngle : ℝ → Fin β → AddCircle (2 * Real.pi)) :
    ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin γ, ∀ j : Fin β,
      ∀ S : ℝ, 0 ≤ S → S ≤ articleDoublingCutRadius offsets d →
        2 +
          (filledDoublingScale d (filledDoublingA d) /
            filledDoublingScale d (filledDoublingT d + offsets.shift d i)) * S <
        filledDoublingScale d (filledDoublingA d) *
          dist (filledDoublingT d + offsets.shift d i, angles.angle d i)
            (filledDoublingA d, halfAngle d j) := by
  have hlocal := exact_doubling_centres_eventually_unit_bounded offsets
  have hsmallR := exact_doubling_cut_radius_eventually_lt offsets
    (ε := 1 / 2) (by norm_num)
  have hdlog : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      1 ≤ Real.log (1 / d) := by
    have hthreshold : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d < Real.exp (-1) :=
      (eventually_lt_nhds (Real.exp_pos (-1))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hthreshold, self_mem_nhdsWithin] with d hd hd0
    change 0 < d at hd0
    have hlog : Real.log d < -1 := by
      calc
        Real.log d < Real.log (Real.exp (-1)) := Real.log_lt_log hd0 hd
        _ = -1 := Real.log_exp (-1)
    rw [one_div, Real.log_inv]
    linarith
  have hdhalf : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), d ≤ 1 / 2 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlocal, hsmallR, hdlog, hdhalf, self_mem_nhdsWithin]
    with d hlocal hsmallR hdlog hdhalf hd0
  change 0 < d at hd0
  have hboundaryScale : filledDoublingScale d (filledDoublingA d) =
      filledDoublingC d := filledDoublingScale_at_boundary_height hd0.le hdhalf
  have hboundaryLower : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [hboundaryScale]
    exact filledDoublingC_lower hdhalf
  have hboundaryPos : 0 < filledDoublingScale d (filledDoublingA d) := by
    rw [hboundaryScale]
    exact filledDoublingC_pos hdhalf
  intro i j S hS hSR
  let tfull := filledDoublingT d + offsets.shift d i
  let kboundary := filledDoublingScale d (filledDoublingA d)
  let kfull := filledDoublingScale d tfull
  have hheight : 9 ≤ tfull - filledDoublingA d := by
    dsimp [tfull, filledDoublingT]
    have hshift := (abs_le.mp (hlocal i)).1
    linarith [hdlog]
  have htlower : filledDoublingA d ≤ tfull := by linarith [hheight]
  have hkfullPos : 0 < kfull := filledDoublingScale_pos hd0.le hdhalf htlower
  have hscaleOrder : kboundary ≤ kfull := by
    dsimp [kboundary, kfull, tfull]
    rw [filledDoublingScale_at_boundary_height hd0.le hdhalf]
    exact filledDoublingScale_lower hd0.le hdhalf htlower
  have hratio : kboundary / kfull ≤ 1 := by
    apply (div_le_iff₀ hkfullPos).2
    nlinarith
  have hratioS : (kboundary / kfull) * S ≤ S :=
    mul_le_of_le_one_left hS hratio
  have hRsmall : articleDoublingCutRadius offsets d < 1 / 4 := by
    nlinarith [hsmallR]
  have hSlt : S < 1 / 4 := lt_of_le_of_lt hSR hRsmall
  have hdist : 9 ≤ dist (filledDoublingT d + offsets.shift d i, angles.angle d i)
      (filledDoublingA d, halfAngle d j) := by
    change 9 ≤ max (dist (filledDoublingT d + offsets.shift d i)
      (filledDoublingA d)) (dist (angles.angle d i) (halfAngle d j))
    have hreal : 9 ≤ |(filledDoublingT d + offsets.shift d i)-filledDoublingA d| := by
      rw [abs_of_nonneg (by linarith [hheight])]
      linarith [hheight]
    exact hreal.trans (le_max_left _ _)
  have hlarge : 4 ≤ kboundary *
      dist (filledDoublingT d + offsets.shift d i, angles.angle d i)
        (filledDoublingA d, halfAngle d j) := by
    nlinarith [hboundaryLower, hdist]
  change 2 + (kboundary / kfull) * S <
    kboundary * dist (filledDoublingT d + offsets.shift d i, angles.angle d i)
      (filledDoublingA d, halfAngle d j)
  have : 2 + (kboundary / kfull) * S < 4 := by nlinarith
  exact this.trans_le hlarge

end Steklov.Realization.Analytic

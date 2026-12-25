module

public import SteklovLean.Realization.Analytic.LiftCornerCondition

@[expose] public section

/-! The corner condition for the lifts at their own half cut. The Neumann condition is given strictly outside the hole; the
bounds hold up to the cut, and the condition at the endpoints of the cut follows by continuity in the radius. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_66a51b70_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem abs_le_abs_add_period {y : ℝ} (hy : |y| ≤ Real.pi) (n : ℤ) : |y| ≤ |y + n * (2 * Real.pi)| := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h2 : |(n : ℝ) * (2 * Real.pi)| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h3 : 2 * Real.pi ≤ |(n : ℝ) * (2 * Real.pi)| := by
      rw [h2]
      exact le_mul_of_one_le_left (by positivity) h1
    have h4 : |(n : ℝ) * (2 * Real.pi)| ≤ |y + n * (2 * Real.pi)| + |y| := by
      have h5 := abs_sub (y + n * (2 * Real.pi)) y
      rwa [add_sub_cancel_left] at h5
    linarith

/-- Points of the boundary line at distance `r > R` from the centre lie outside the hole. -/
theorem outsideHole_own_boundary {d θ0 y R : ℝ} (hk : 0 < filledDoublingScale d (filledDoublingA d)) (hy : |y| ≤ Real.pi)
    (hR : R < filledDoublingScale d (filledDoublingA d) * |y|) (s : ℝ) :
    OutsideHole d (filledDoublingA d) θ0 R (s, θ0 + y) := by
  intro n
  set k := filledDoublingScale d (filledDoublingA d) with hkdef
  refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
  have h2 : ((⟨k * (s - filledDoublingA d), k * (θ0 + y - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I).im = k * (y + n * (2 * Real.pi)) := by
    simp
    ring
  dsimp only
  rw [h2, abs_mul, abs_of_pos hk]
  exact hR.trans_le (mul_le_mul_of_nonneg_left (abs_le_abs_add_period hy n) hk.le)

/-- **Corner condition at the own half cut.** Here `F` is the datum. -/
theorem homogeneousLift_own_value_mem_neumann {α : ℝ≥0} {d θ0 R κ M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hR : 0 < R) (hRκ : R < κ) (hκ : κ ≤ 1) {u : ℝ × ℝ → ℝ}
    (hu : IsHomogeneousLift hd0 hd (filledDoublingA d) θ0 R u)
    (hb : PatchC2Bound α (liftAnnulus (filledDoublingScale d (filledDoublingA d)) R κ)
      (fun z => u (centrePolar (filledDoublingA d) θ0 z)) M)
    (F V : HalfIntervalC2Jet α) (hF : F ∈ halfNeumannC2Submodule α)
    (hV : ∀ x : NeckHalfAngle, u (filledPhysicalRadialCurve (filledDoublingScale d (filledDoublingA d))
      (filledDoublingA d, θ0) (x.val : AddCircle (2 * Real.pi)) R) = F.val.1 x + V.val.1 x) :
    V ∈ halfNeumannC2Submodule α := by
  have hk : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [filledDoublingScale_at_boundary_height hd0.le hd]
    exact filledDoublingC_lower hd
  set k := filledDoublingScale d (filledDoublingA d) with hkdef
  have hk0 : 0 < k := by linarith
  have hexp (r : ℝ) (hr : 0 < r) : Real.exp (-(-Real.log (r / k))) = r / k := by
    rw [neg_neg, Real.exp_log (div_pos hr hk0)]
  have hkr (r : ℝ) : k * (r / k) = r := mul_div_cancel₀ r hk0.ne'
  have hmem (r y : ℝ) (hr : R ≤ r) (hr2 : r ≤ κ) (hy : 0 ≤ Real.cos y) : (-Real.log (r / k), y) ∈ liftAnnulus k R κ := by
    have h1 := hexp r (hR.trans_le hr)
    refine ⟨hy, ?_, ?_⟩
    · change R ≤ k * Real.exp (-(-Real.log (r / k)))
      rwa [h1, hkr]
    · change k * Real.exp (-(-Real.log (r / k))) ≤ κ
      rwa [h1, hkr]
  have hcosε (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : Real.cos (ε * (Real.pi / 2)) = 0 := by
    rcases hε with rfl | rfl <;> simp
  have hadd : F + V ∈ halfNeumannC2Submodule α := by
    refine halfCut_value_mem_neumann_of_corner (x0 := -Real.log (R / k)) (c := 0) hb ?_ ?_ (F + V) ?_
    · intro x
      exact hmem R x.val le_rfl hRκ.le (Real.cos_nonneg_of_mem_Icc x.property)
    · intro G hG ε hε
      have hin : ∀ r ∈ Ioo R κ, G 2 (-Real.log (r / k), ε * (Real.pi / 2)) = 0 := by
        intro r hr
        have hr0 : 0 < r := hR.trans hr.1
        refine patchJet_angular_corner hε hG ?_ ?_
        · have hc1 : Tendsto (fun η : ℝ => r / Real.cos η) (𝓝 0) (𝓝 r) := by
            have h : ContinuousAt (fun η : ℝ => r / Real.cos η) 0 :=
              continuousAt_const.div Real.continuous_cos.continuousAt (by simp)
            simpa using h.tendsto
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc1 (Iio_mem_nhds hr.2)),
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))] with η h1 h2 h3
          have hη0 : (0 : ℝ) ≤ η := h1
          have hη1 : η < Real.pi / 2 := h3
          have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hη1⟩
          have hrad : k * Real.exp (-(-Real.log (r / k) + Real.log (Real.cos η))) = r / Real.cos η := by
            rw [neg_add, Real.exp_add, hexp r hr0, Real.exp_neg, Real.exp_log hcos, ← mul_assoc, hkr, div_eq_mul_inv]
          refine ⟨?_, ?_, ?_⟩
          · change 0 ≤ Real.cos (ε * (Real.pi / 2 - η))
            have h5 : Real.cos (ε * (Real.pi / 2 - η)) = Real.sin η := by
              rcases hε with rfl | rfl
              · rw [one_mul, Real.cos_pi_div_two_sub]
              · rw [neg_one_mul, Real.cos_neg, Real.cos_pi_div_two_sub]
            rw [h5]
            exact Real.sin_nonneg_of_nonneg_of_le_pi hη0 (by linarith [Real.pi_pos])
          · change R ≤ k * Real.exp (-(-Real.log (r / k) + Real.log (Real.cos η)))
            rw [hrad, le_div_iff₀ hcos]
            nlinarith [Real.cos_le_one η, hr.1]
          · change k * Real.exp (-(-Real.log (r / k) + Real.log (Real.cos η))) ≤ κ
            rw [hrad]
            exact le_of_lt h2
        · have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
          have hya : |ε * (r / k)| = r / k := by rw [abs_mul, hεa, one_mul, abs_of_pos (div_pos hr0 hk0)]
          rw [hexp r hr0]
          refine hu.2 _ (outsideHole_own_boundary hk0 ?_ ?_ _)
          · rw [hya, div_le_iff₀ hk0]
            nlinarith [Real.pi_gt_three, hr.2]
          · rw [hya]
            change R < k * (r / k)
            rw [hkr]
            exact hr.1
      have hcont : ContinuousWithinAt (fun r : ℝ => G 2 (-Real.log (r / k), ε * (Real.pi / 2))) (Ioo R κ) R := by
        have h1 : ContinuousWithinAt (G 2) (liftAnnulus k R κ) (-Real.log (R / k), ε * (Real.pi / 2)) :=
          (hG.2.2.2 _ (hmem R _ le_rfl hRκ.le (hcosε ε hε).ge)).continuousWithinAt
        have h2 : ContinuousAt (fun r : ℝ => ((-Real.log (r / k), ε * (Real.pi / 2)) : ℝ × ℝ)) R :=
          (((continuousAt_id.div_const k).log (div_pos hR hk0).ne').neg).prodMk continuousAt_const
        exact ContinuousWithinAt.comp (f := fun r : ℝ => ((-Real.log (r / k), ε * (Real.pi / 2)) : ℝ × ℝ)) h1
          h2.continuousWithinAt (fun r hr => hmem r _ hr.1.le hr.2.le (hcosε ε hε).ge)
      have hne : (𝓝[Ioo R κ] R).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hRκ.ne]
        exact left_mem_Icc.mpr hRκ.le
      refine tendsto_nhds_unique hcont.tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with r hr using (hin r hr).symm
    · intro x
      rw [sub_zero, ← filledPhysicalRadialCurve_eq_centrePolar hk0 hR, hV x]
      rfl
  have h := (halfNeumannC2Submodule α).sub_mem hadd hF
  rwa [add_sub_cancel_left] at h


end Steklov.Realization.Analytic

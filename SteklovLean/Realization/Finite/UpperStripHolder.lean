module

public import SteklovLean.Realization.Finite.UpperStripJacobi

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.UpperStrip
open StripJacobi (translated)
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {I J : Type*} [Fintype I] [Fintype J]

theorem uniform (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c I J,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L → (∑ i, |A.fullWeight i|) ≤ L →
      ∀ t θ : ℝ, realizationCriticalHeight d + 3 ≤ t → ∀ x ∈ ball (t,θ) 1,
        AnnulusGraph.EndJacobiAt c t (translated d A) x ∧
        ContDiffAt ℝ ∞ (translated d A) x ∧
        ‖iteratedFDeriv ℝ n (translated d A) x‖ ≤ M/d*(1+t) := by
  obtain ⟨U,B,C,D,hu,hb,hc,hD,h⟩ := jets (I := I) (J := J) n
  refine ⟨L*U*2+L*(B+C)+L*D*2,by positivity,?_⟩
  filter_upwards [h, StripJacobi.translated_solution (I := I) (J := J),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with d hh hj hd hd1
  intro c A hA back bd iw t θ ht x hx
  change 0 < d at hd
  change d < 1/2 at hd1
  have hx' : |x.1-t| < 1 := by
    rw [← Real.dist_eq]
    exact lt_of_le_of_lt (le_max_left _ _) (show max (dist x.1 t) (dist x.2 θ) < 1 from mem_ball.mp hx)
  have hp : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hT : Real.artanh c ≤ realizationCriticalHeight d := by
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))))
  have hxt : realizationCriticalHeight d + 2 < x.1 := by linarith [(abs_lt.mp hx').1]
  have hlow : Real.artanh c < x.1 := by linarith
  have hsol := hj A hA x.1 x.2 hlow (fun i => Or.inl (by linarith [(abs_le.mp (hA i)).2]))
  obtain ⟨he,hbnd⟩ := hh A hA t ht x hx'
  refine ⟨he,hsol.1,hbnd.trans ?_⟩
  have hx0 := (Real.artanh_nonneg hp.1.le).trans hlow.le
  have ht0 : 0 ≤ t := by linarith [Real.artanh_nonneg hp.1.le]
  have hg : 1+x.1 ≤ 2*(1+t) := by linarith [(abs_lt.mp hx').2]
  have hi : 1 ≤ d⁻¹ := one_le_inv₀ hd |>.mpr (by linarith)
  have hbc : B/(2*d)+C ≤ (B+C)*d⁻¹*(1+t) := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (show 1 ≤ 1+t by linarith))
    rw [add_mul,← div_eq_mul_inv]
    exact add_le_add (div_le_div_of_nonneg_left hb.le hd (by linarith))
      (le_mul_of_one_le_right hc.le hi)
  calc
    _ ≤ L/d*U*(2*(1+t)) + L*((B+C)*d⁻¹*(1+t)) + L*(D*(2*(1+t))) :=
      add_le_add (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right back hd.le) hu.le) hg (by positivity) (by positivity))
        (mul_le_mul bd hbc (by positivity) hL.le))
        (mul_le_mul iw (mul_le_mul_of_nonneg_left hg hD.le) (by positivity) hL.le)
    _ ≤ L/d*U*(2*(1+t)) + L*((B+C)*d⁻¹*(1+t)) + L*(D*(2*(1+t)))*d⁻¹ :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hi)
    _ = _ := by ring



module

public import SteklovLean.Realization.Finite.BoundarySeriesDerivative
public import SteklovLean.Realization.Finite.InteriorBoundaryBranchDecay
public import SteklovLean.Realization.Finite.InteriorRobinEstimates

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The absolutely convergent higher-mode series below the source. -/
def interiorBoundaryHigherSeries (c s φ t : ℝ) : ℝ :=
  ∑' k : ℕ, 2 * robinGreenLeftBranch c (k+2) s t *
    Real.cos (((k+2 : ℕ) : ℝ)*φ)

theorem interiorBoundaryHigherSeries_hasDerivWithinAt {c s φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hs : Real.artanh c < s) :
    HasDerivWithinAt (interiorBoundaryHigherSeries c s φ)
      (∑' k : ℕ, 2 * deriv (robinGreenLeftBranch c (k+2) s) (Real.artanh c) *
        Real.cos (((k+2 : ℕ) : ℝ)*φ)) (Ici (Real.artanh c)) (Real.artanh c) := by
  let a := Real.artanh c
  let b := (a+s)/2
  have hab : a < b := by dsimp [b,a]; linarith
  have hbs : b < s := by dsimp [b,a]; linarith
  let f := fun k t => 2 * robinGreenLeftBranch c (k+2) s t * Real.cos (((k+2 : ℕ) : ℝ)*φ)
  let f' := fun k t => 2 * deriv (robinGreenLeftBranch c (k+2) s) t * Real.cos (((k+2 : ℕ) : ℝ)*φ)
  let u := fun k : ℕ => 80 * Real.exp (-((k+2 : ℕ) : ℝ)*(s-b))
  have hu : Summable u := by
    have h := (Real.summable_exp_nat_mul_iff.mpr (show -(s-b) < 0 by linarith)).mul_left 80
    have hh := h.comp_injective (show Function.Injective (fun k : ℕ => k+2) from
      fun _ _ h => Nat.add_right_cancel h)
    have he : (fun k : ℕ => 80 * Real.exp (↑(k+2) * (-(s-b)))) = u := by
      funext k
      dsimp [u]
      congr 2
      ring
    exact he ▸ hh
  have hb (k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      |robinGreenLeftBranch c (k+2) s t| ≤ 40 * Real.exp (-((k+2 : ℕ) : ℝ)*(s-b)) ∧
      |deriv (robinGreenLeftBranch c (k+2) s) t| ≤ 40 * Real.exp (-((k+2 : ℕ) : ℝ)*(s-b)) := by
    have hh := robinGreenLeftBranch_value_deriv_decay (n := k+2) hc hc1 (by omega) ht.1
      (ht.2.trans hbs.le)
    have he : 40 * Real.exp (-((k+2 : ℕ) : ℝ)*(s-t)) ≤ 40 * Real.exp (-((k+2 : ℕ) : ℝ)*(s-b)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hh : (0 : ℝ) ≤ (k+2 : ℕ) := by positivity
      nlinarith [mul_nonneg hh (show 0 ≤ b-t by linarith [ht.2])]
    exact ⟨hh.1.trans he, hh.2.trans he⟩
  have hbound (k : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : ‖f' k t‖ ≤ u k := by
    dsimp [f',u]
    rw [abs_mul, abs_mul]
    calc
      _ ≤ 2 * (40 * Real.exp (-((k+2 : ℕ) : ℝ)*(s-b))) * 1 := by
        gcongr
        · norm_num
        · exact (hb k t ht).2
        · exact Real.abs_cos_le_one _
      _ = _ := by ring
  have hsumm : Summable (fun k => f k a) := by
    apply Summable.of_norm_bounded hu
    intro k
    dsimp [f,u]
    rw [abs_mul, abs_mul]
    calc
      _ ≤ 2 * (40 * Real.exp (-((k+2 : ℕ) : ℝ)*(s-b))) * 1 := by
        gcongr
        · norm_num
        · exact (hb k a ⟨le_rfl,hab.le⟩).1
        · exact Real.abs_cos_le_one _
      _ = _ := by ring
  have hf (k : ℕ) (t : ℝ) : HasDerivAt (f k) (f' k t) t := by
    exact ((((robinGreenLeftBranch_contDiff c (k+2) s).differentiable (by simp)) t).hasDerivAt.const_mul 2).mul_const _
  have hc' (k : ℕ) : ContinuousWithinAt (f' k) (Icc a b) a := by
    have hh := (contDiff_infty_iff_deriv.mp (robinGreenLeftBranch_contDiff c (k+2) s)).2.continuous
    exact ((continuous_const.mul hh).mul continuous_const).continuousWithinAt
  exact hasDerivWithinAt_tsum_Ici_of_bounds hab hu (fun k t _ => hf k t)
    hbound hc' hsumm

/-- Ordinary absolute sums agree with the source's ordered sums. -/
theorem boundarySeries_ordered {f : ℕ → ℝ} (hf : Summable f) :
    HasSum f (∑' n, f n) (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
  exact hf.hasSum.tendsto_sum_nat

/-- The actual interior field on a closed boundary interval is the sum
of its first and higher modes in the original order. -/
theorem interiorCylinderPolePullback_below_series {c t : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p : InteriorCylinderPole c) (ht : Real.artanh c ≤ t) (hts : t < (p.1.1 : ℝ)) (φ : ℝ) :
    interiorCylinderPolePullback c p t φ =
      2 * robinGreenLeftBranch c 1 p.1.1 t * Real.cos φ +
        interiorBoundaryHigherSeries c p.1.1 φ t := by
  have hq : (⟨t,ht⟩,p.1.2 + (φ : AddCircle (2*Real.pi))) ≠ p.1 := by
    intro he
    exact hts.ne (congrArg (fun q : FraserSargentProperEmbedding.HalfCylinder (Real.artanh c) =>
      (q.1 : ℝ)) he)
  rw [interiorCylinderPolePullback, dite_eq_left ht, interiorCylinderPoleFieldExtension,
    dite_eq_right hq, interiorCylinderPoleField_below_eq_nonzero_modes c p ⟨_, hq⟩ hts.le]
  have ha : ((p.1.2 + (φ : AddCircle (2*Real.pi)) : AddCircle (2*Real.pi)) : Real.Angle) -
      (p.1.2 : Real.Angle) = (φ : Real.Angle) := by
    change (p.1.2 + (φ : AddCircle (2*Real.pi))) - p.1.2 = (φ : AddCircle (2*Real.pi))
    abel
  change greenAngleNonzeroSum c t p.1.1 _ = _
  rw [ha]
  have hs (k : ℕ) : |robinGreenLeftBranch c (k+2) p.1.1 t| ≤
      40 * Real.exp (-((k+2 : ℕ) : ℝ)*((p.1.1 : ℝ)-t)) :=
    (robinGreenLeftBranch_value_deriv_decay hc hc1 (by omega) ht hts.le).1
  have hsum : Summable (fun k : ℕ => 2 * robinGreenLeftBranch c (k+2) p.1.1 t *
      Real.cos (((k+2 : ℕ) : ℝ)*φ)) := by
    have hb : Summable (fun k : ℕ => 80 * Real.exp (-((k+2 : ℕ) : ℝ)*((p.1.1 : ℝ)-t))) := by
      have hh := (Real.summable_exp_nat_mul_iff.mpr (show -((p.1.1 : ℝ)-t) < 0 by linarith)).mul_left 80
      have hh' := hh.comp_injective (show Function.Injective (fun k : ℕ => k+2) from
        fun _ _ h => Nat.add_right_cancel h)
      simpa only [Function.comp_def, neg_mul, mul_neg, mul_comm (a := -_) ] using hh'
    apply Summable.of_norm_bounded hb
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ 2 * (40 * Real.exp (-((k+2 : ℕ) : ℝ)*((p.1.1 : ℝ)-t))) * 1 := by
        gcongr
        · exact hs k
        · exact Real.abs_cos_le_one _
      _ = _ := by ring
  have hall : Summable (fun k : ℕ => 2 * robinGreenCoefficient c (k+1) t p.1.1 *
      Real.cos (((k+1 : ℕ) : ℝ)*φ)) := by
    apply (summable_nat_add_iff 1).mp
    have he (k : ℕ) : robinGreenCoefficient c (k+1+1) t p.1.1 =
        robinGreenLeftBranch c (k+2) p.1.1 t := by
      rw [show k+1+1=k+2 by omega, robinGreenLeftBranch_agrees c (k+2) hts.le]
    have heq : (fun k : ℕ => 2 * robinGreenCoefficient c (k+1+1) t p.1.1 *
        Real.cos (((k+1+1 : ℕ) : ℝ)*φ)) =
        (fun k : ℕ => 2 * robinGreenLeftBranch c (k+2) p.1.1 t * Real.cos (((k+2 : ℕ) : ℝ)*φ)) := by
      funext k
      rw [he k, show k+1+1=k+2 by omega]
    rw [heq]
    exact hsum
  have hh := boundarySeries_ordered hall
  have he : greenAngleNonzeroSum c t p.1.1 (φ : Real.Angle) =
      ∑' k : ℕ, 2 * robinGreenCoefficient c (k+1) t p.1.1 * Real.cos (((k+1 : ℕ) : ℝ)*φ) := by
    apply HasSum.tsum_eq at hh
    simpa only [greenAngleNonzeroSum_coe, ← hh]
  rw [he, hall.tsum_eq_zero_add]
  unfold interiorBoundaryHigherSeries
  rw [robinGreenLeftBranch_agrees c 1 hts.le]
  congr 1
  · simp
  · apply tsum_congr
    intro k
    rw [show k+1+1=k+2 by omega, robinGreenLeftBranch_agrees c (k+2) hts.le]

/-- The original interior pole field satisfies the actual one-sided
Robin condition at every boundary angle. -/
theorem interiorCylinderPolePullback_hasDerivWithinAt_robin {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (p : InteriorCylinderPole c) (φ : ℝ) :
    HasDerivWithinAt (fun t => interiorCylinderPolePullback c p t φ)
      (c * interiorCylinderPolePullback c p (Real.artanh c) φ)
      (Ici (Real.artanh c)) (Real.artanh c) := by
  let a := Real.artanh c
  let s := (p.1.1 : ℝ)
  have h1 := ((((robinGreenLeftBranch_contDiff c 1 s).differentiable (by simp))
    a).hasDerivAt.const_mul 2).mul_const (Real.cos φ)
  have h2 := interiorBoundaryHigherSeries_hasDerivWithinAt (φ := φ) hc hc1 p.2
  have h := h1.hasDerivWithinAt.add h2
  have hder : (2 * deriv (robinGreenLeftBranch c 1 s) a * Real.cos φ +
      ∑' k : ℕ, 2 * deriv (robinGreenLeftBranch c (k+2) s) a * Real.cos (((k+2 : ℕ) : ℝ)*φ)) =
      c * (2 * robinGreenLeftBranch c 1 s a * Real.cos φ + interiorBoundaryHigherSeries c s φ a) := by
    have hr (n : ℕ) : deriv (robinGreenLeftBranch c n s) a =
        c * robinGreenLeftBranch c n s a := by
      have hh := robinGreenLeftBranch_robin hc hc1 n p.2
      dsimp only [radialRobin] at hh
      linarith
    rw [hr 1]
    unfold interiorBoundaryHigherSeries
    have he : (fun k : ℕ => 2 * deriv (robinGreenLeftBranch c (k+2) s) a *
        Real.cos (((k+2 : ℕ) : ℝ)*φ)) =
        (fun k : ℕ => c * (2 * robinGreenLeftBranch c (k+2) s a *
          Real.cos (((k+2 : ℕ) : ℝ)*φ))) := by
      funext k
      rw [hr]
      ring
    rw [he, tsum_mul_left]
    ring
  have he : (fun t => interiorCylinderPolePullback c p t φ) =ᶠ[𝓝[≥] a]
      (fun t => 2 * robinGreenLeftBranch c 1 s t * Real.cos φ +
        interiorBoundaryHigherSeries c s φ t) := by
    filter_upwards [self_mem_nhdsWithin, (show ∀ᶠ t in 𝓝[≥] a, t < s from (show ∀ᶠ t in 𝓝 (Real.artanh c), t < (p.1.1 : ℝ) from Iio_mem_nhds p.2).filter_mono nhdsWithin_le_nhds)]
      with t ht hts
    exact interiorCylinderPolePullback_below_series hc hc1 p ht hts φ
  have ha := interiorCylinderPolePullback_below_series hc hc1 p
    (le_refl (Real.artanh c)) p.2 φ
  change interiorCylinderPolePullback c p a φ = _ at ha
  rw [ha, ← hder]
  exact h.congr_of_eventuallyEq_of_mem he (self_mem_Ici)

end SteklovLean.Realization.Finite



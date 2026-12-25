module

public import SteklovLean.Realization.Analytic.DoublingLiftCollected
public import SteklovLean.Realization.Analytic.HalfCutCornerCondition
public import SteklovLean.Realization.Analytic.LogPoleMonopoleCrossTrace

@[expose] public section

/-! The corner condition for the lifts at the other half cuts: the value trace of a homogeneous lift on the half cut around
another half centre belongs to the Neumann trace space. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_7dd66615_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The cut of radius `R` in log-polar coordinates. -/
theorem filledPhysicalRadialCurve_eq_centrePolar {k R : ℝ} (hk : 0 < k) (hR : 0 < R) (a θ1 x : ℝ) :
    filledPhysicalRadialCurve k (a, θ1) (x : AddCircle (2 * Real.pi)) R =
      centrePolar a θ1 (-Real.log (R / k), x) := by
  change (a + R * 1 * circleCosine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)) / k,
    θ1 + R * 1 * circleSine (2 * Real.pi) 1 (x : AddCircle (2 * Real.pi)) / k) = _
  unfold centrePolar
  rw [circleFirstCosine_real, circleFirstSine_real]
  dsimp only
  rw [neg_neg, Real.exp_log (div_pos hR hk)]
  refine Prod.ext ?_ ?_ <;> (dsimp only; ring)

/-- Points of the boundary line near another centre lie outside the hole. -/
theorem outsideHole_near_other_centre {d gap θ0 θ1 y R : ℝ} (hk : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d))
    (hgap0 : 0 < gap) (hgap : gap ≤ dist (θ1 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi)))
    (hy : |y - θ1| ≤ gap / 4) (hR : 4 * R ≤ gap) (s : ℝ) :
    OutsideHole d (filledDoublingA d) θ0 R (s, y) := by
  intro n
  set k := filledDoublingScale d (filledDoublingA d) with hkdef
  have hk0 : 0 < k := by linarith
  have h1 := angular_lift_separation hgap hy n
  refine lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _)
  have h2 : ((⟨k * (s - filledDoublingA d), k * (y - θ0)⟩ : ℂ) +
      (((n : ℝ) * (2 * Real.pi * k) : ℝ) : ℂ) * Complex.I).im = k * (y - θ0 + n * (2 * Real.pi)) := by
    simp
    ring
  have h3 : R < k * (3 / 4 * gap) := by nlinarith
  refine h3.trans_le ?_
  dsimp only
  rw [h2, abs_mul, abs_of_pos hk0]
  exact mul_le_mul_of_nonneg_left h1 hk0.le

/-- The corner condition on a half cut, from the bound in log-polar coordinates and the Neumann condition at the two end
points of the cut. -/
theorem value_mem_neumann_of_patch {α : ℝ≥0} {d g θ1 R M : ℝ} (hk : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d))
    (hR : 0 < R) (hRg : 8 * R < g) {u : ℝ × ℝ → ℝ} (hb : OtherCentreBound α d g (filledDoublingA d) θ1 u M)
    (hN : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → HasDerivWithinAt
      (fun s => u (s, θ1 + ε * (R / filledDoublingScale d (filledDoublingA d)))) 0 (Ici (filledDoublingA d)) (filledDoublingA d))
    (V : HalfIntervalC2Jet α)
    (hV : ∀ x : NeckHalfAngle, u (filledPhysicalRadialCurve (filledDoublingScale d (filledDoublingA d))
      (filledDoublingA d, θ1) (x.val : AddCircle (2 * Real.pi)) R) = V.val.1 x) :
    V ∈ halfNeumannC2Submodule α := by
  set k := filledDoublingScale d (filledDoublingA d) with hkdef
  have hk0 : 0 < k := by linarith
  have hrho : 0 < R / k := div_pos hR hk0
  have hexp : Real.exp (-(-Real.log (R / k))) = R / k := by rw [neg_neg, Real.exp_log hrho]
  have hsmall : R / k < g / 4 := by
    rw [div_lt_iff₀ hk0]
    nlinarith
  refine halfCut_value_mem_neumann (x0 := -Real.log (R / k)) (c := 0) hb ?_ ?_ ?_ V ?_
  · intro x
    refine ⟨?_, ?_⟩
    · change filledDoublingA d ≤ filledDoublingA d + Real.exp _ * Real.cos x.val
      exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc x.property))
    · change Real.exp (-(-Real.log (R / k))) ≤ g / 4
      rw [hexp]
      exact hsmall.le
  · intro ε hε
    have hc1 : Tendsto (fun η : ℝ => R / k / Real.cos η) (𝓝 0) (𝓝 (R / k)) := by
      have h : ContinuousAt (fun η : ℝ => R / k / Real.cos η) 0 :=
        continuousAt_const.div Real.continuous_cos.continuousAt (by simp)
      simpa using h.tendsto
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hc1 (Iio_mem_nhds hsmall)),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))] with η h1 h2 h3
    have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith [mem_Ici.mp h1, Real.pi_pos], h3⟩
    refine ⟨?_, ?_⟩
    · rw [centrePolar_cornerPath _ _ _ hε hcos]
      exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le
        (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h1 (le_of_lt h3)))
    · change Real.exp (-(-Real.log (R / k) + Real.log (Real.cos η))) ≤ g / 4
      rw [neg_add, Real.exp_add, hexp, Real.exp_neg, Real.exp_log hcos, ← div_eq_mul_inv]
      exact le_of_lt h2
  · intro ε hε
    rw [hexp]
    exact hN ε hε
  · intro x
    rw [sub_zero, ← hV x, filledPhysicalRadialCurve_eq_centrePolar hk0 hR]

/-- **Corner condition at another half cut.** -/
theorem homogeneousLift_other_value_mem_neumann {α : ℝ≥0} {d g gap θ0 θ1 R M : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2)
    (hR : 0 < R) (hRg : 8 * R < g) (hg : g ≤ gap)
    (hgap : gap ≤ dist (θ1 : AddCircle (2 * Real.pi)) (θ0 : AddCircle (2 * Real.pi))) {u : ℝ × ℝ → ℝ}
    (hu : IsHomogeneousLift hd0 hd (filledDoublingA d) θ0 R u)
    (hb : OtherCentreBound α d g (filledDoublingA d) θ1 u M) (V : HalfIntervalC2Jet α)
    (hV : ∀ x : NeckHalfAngle, u (filledPhysicalRadialCurve (filledDoublingScale d (filledDoublingA d))
      (filledDoublingA d, θ1) (x.val : AddCircle (2 * Real.pi)) R) = V.val.1 x) :
    V ∈ halfNeumannC2Submodule α := by
  have hk : 1 / 2 ≤ filledDoublingScale d (filledDoublingA d) := by
    rw [filledDoublingScale_at_boundary_height hd0.le hd]
    exact filledDoublingC_lower hd
  have hk0 : 0 < filledDoublingScale d (filledDoublingA d) := by linarith
  refine value_mem_neumann_of_patch hk hR hRg hb (fun ε hε => ?_) V hV
  refine hu.2 _ (outsideHole_near_other_centre hk (by linarith) hgap ?_ (by linarith) _)
  have hrho : 0 < R / filledDoublingScale d (filledDoublingA d) := div_pos hR hk0
  have hsmall : R / filledDoublingScale d (filledDoublingA d) < g / 4 := by
    rw [div_lt_iff₀ hk0]
    nlinarith
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hrho]
  have : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  rw [this, one_mul]
  linarith


end Steklov.Realization.Analytic

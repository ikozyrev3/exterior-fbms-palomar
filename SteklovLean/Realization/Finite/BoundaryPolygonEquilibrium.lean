module

public import SteklovLean.Realization.Finite.BoundaryTraceSmoothness
public import SteklovLean.Realization.Finite.RegularPolygonForceEquilibrium

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Evenness of the ORIGINAL conditional Fourier kernel, not a replacement
closed form. Equality is termwise and preserves the summation order. -/
theorem boundaryShiftKernel_even (a theta : ℝ) :
    boundaryShiftKernel a (-theta) = boundaryShiftKernel a theta := by
  unfold boundaryShiftKernel
  apply tsum_congr
  intro k
  rw [mul_neg, Real.cos_neg]

theorem boundaryStarKernel_even (theta : ℝ) :
    boundaryStarKernel (-theta) = boundaryStarKernel theta := by
  simp only [boundaryStarKernel, boundaryShiftKernel_even]

/-- The actual K_* is a function of the ORIGINAL angular quotient. -/
theorem boundaryStarKernel_eq_of_coe_eq (theta psi : ℝ)
    (h : (theta : Real.Angle) = (psi : Real.Angle)) :
    boundaryStarKernel theta = boundaryStarKernel psi := by
  simp only [boundaryStarKernel, boundaryShiftKernel_eq_of_coe_eq _ _ _ h]

/-- Oddness of the derivative of the original even kernel. -/
theorem boundaryStarKernel_deriv_neg (theta : ℝ) :
    deriv boundaryStarKernel (-theta) = -deriv boundaryStarKernel theta := by
  have he : (fun x : ℝ => boundaryStarKernel (-x)) = boundaryStarKernel :=
    funext boundaryStarKernel_even
  have hd := deriv_comp_neg boundaryStarKernel theta
  rw [he] at hd
  linarith

/-- The original derivative is also independent of the representative.
Translation invariance of deriv proves this without assuming regularity. -/
theorem boundaryStarKernel_deriv_eq_of_coe_eq (theta psi : ℝ)
    (h : (theta : Real.Angle) = (psi : Real.Angle)) :
    deriv boundaryStarKernel theta = deriv boundaryStarKernel psi := by
  have he : (fun x : ℝ => boundaryStarKernel (theta+x)) =
      (fun x : ℝ => boundaryStarKernel (psi+x)) := by
    funext x
    apply boundaryStarKernel_eq_of_coe_eq
    simp only [Real.Angle.coe_add, h]
  have hd := congrArg (fun f : ℝ → ℝ => deriv f 0) he
  simpa only [deriv_comp_const_add, add_zero] using hd

/-- Genuine C-infinity of the ORIGINAL K_* on its entire punctured angular
carrier, including all representatives across the canonical branch cut. -/
theorem boundaryStarKernel_contDiffAt_native (theta : ℝ) (hn : (theta : Real.Angle) ≠ 0) :
    ContDiffAt ℝ ∞ boundaryStarKernel theta := by
  obtain ⟨r,hr,ha⟩ := angle_exists_positive_representative (theta : Real.Angle) hn
  have hk : ContDiffAt ℝ ∞ boundaryStarKernel r := by
    exact contDiffAt_const.mul
      ((boundaryShiftKernel_contDiffAt (by norm_num : (-1 : ℝ) < 0) hr.1 hr.2).add
        (boundaryShiftKernel_contDiffAt (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Real.sqrt_nonneg 2)) hr.1 hr.2))
  have hg : ContDiffAt ℝ ∞ (fun x : ℝ => r+(x-theta)) theta := by fun_prop
  have hk' : ContDiffAt ℝ ∞ boundaryStarKernel (r+(theta-theta)) := by simpa using hk
  have he : (fun x : ℝ => boundaryStarKernel (r+(x-theta))) = boundaryStarKernel := by
    funext x
    apply boundaryStarKernel_eq_of_coe_eq
    rw [Real.Angle.coe_add, Real.Angle.coe_sub, ha]
    abel
  have hc := hk'.comp theta hg
  change ContDiffAt ℝ ∞ (fun x : ℝ => boundaryStarKernel (r+(x-theta))) theta at hc
  rw [he] at hc
  exact hc

/-- Every interaction used in polygon equilibrium is at an ACTUAL smooth
point of K_*. Thus the force proof does not exploit deriv's default at
nondifferentiable or singular points. -/
theorem regularPolygon_boundary_interaction_smooth (n : ℕ) [NeZero n] (i k : ZMod n)
    (h : i ≠ k) : ContDiffAt ℝ ∞ boundaryStarKernel
      (regularPolygonPhase n i-regularPolygonPhase n k) := by
  apply boundaryStarKernel_contDiffAt_native
  rw [Real.Angle.coe_sub]
  exact sub_ne_zero.mpr (fun hh => h (regularPolygonPhase_injective n hh))

/-- Reflection about ANY original polygon vertex negates its native relative
angle, even when the real representatives cross the chosen angular cut. -/
theorem regularPolygonPhase_mirror_relative (n : ℕ) [NeZero n] (i k : ZMod n) :
    ((regularPolygonPhase n i-regularPolygonPhase n (i+i-k) : ℝ) : Real.Angle) =
      ((-(regularPolygonPhase n i-regularPolygonPhase n k) : ℝ) : Real.Angle) := by
  have h (j : ZMod n) : (regularPolygonPhase n j : Real.Angle) = regularPolygonCircleHom n j :=
    regularPolygonPhase_coe n j
  rw [Real.Angle.coe_sub, Real.Angle.coe_neg, Real.Angle.coe_sub,
    h i, h (i+i-k), h k]
  rw [map_sub, map_add]
  abel

/-- Individual boundary equilibrium for EVERY polygon, including n=1,2.
Pair cancellation uses the original kernel derivative and cyclic reflection. -/
theorem regularPolygon_boundary_derivative_sum_zero (n : ℕ) [NeZero n] (i : ZMod n) :
    (∑ k : ZMod n, if i = k then (0 : ℝ) else deriv boundaryStarKernel
      (regularPolygonPhase n i-regularPolygonPhase n k)) = 0 := by
  classical
  let e : ZMod n ≃ ZMod n := Function.Involutive.toPerm
    (fun k => i+i-k) (by intro k; dsimp; abel)
  let f : ZMod n → ℝ := fun k => if i = k then 0 else deriv boundaryStarKernel
    (regularPolygonPhase n i-regularPolygonPhase n k)
  have he (k : ZMod n) : i = e k ↔ i = k := by
    change i = i+i-k ↔ i = k
    constructor
    · intro h; linear_combination -h
    · intro h; subst k; abel
  have hf (k : ZMod n) : f (e k) = -f k := by
    by_cases h : i = k
    · simp only [f, ite_eq_left h, ite_eq_left ((he k).mpr h), neg_zero]
    · simp only [f, ite_eq_right h, ite_eq_right ((he k).not.mpr h)]
      exact (boundaryStarKernel_deriv_eq_of_coe_eq _ _
        (regularPolygonPhase_mirror_relative n i k)).trans (boundaryStarKernel_deriv_neg _)
  have hs := e.sum_comp f
  simp only [hf, Finset.sum_neg_distrib] at hs
  change (∑ k, f k) = 0
  linarith

/-- Exact erased-diagonal version of the source boundary sum. -/
theorem regularPolygon_boundary_derivative_sum_erase_zero (n : ℕ) [NeZero n] (i : ZMod n) :
    (∑ k ∈ Finset.univ.erase i, deriv boundaryStarKernel
      (regularPolygonPhase n i-regularPolygonPhase n k)) = 0 := by
  classical
  have h := regularPolygon_boundary_derivative_sum_zero n i
  have he : (∑ k ∈ Finset.univ.erase i, if i = k then (0 : ℝ) else
      deriv boundaryStarKernel (regularPolygonPhase n i-regularPolygonPhase n k)) =
      ∑ k : ZMod n, if i = k then (0 : ℝ) else
      deriv boundaryStarKernel (regularPolygonPhase n i-regularPolygonPhase n k) := by
    simpa using Finset.sum_erase_add Finset.univ
      (fun k => if i = k then (0 : ℝ) else
        deriv boundaryStarKernel (regularPolygonPhase n i-regularPolygonPhase n k))
      (Finset.mem_univ i)
  rw [← he] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hk))]

/-- The ORIGINAL limiting boundary forces vanish for every positive count. -/
theorem regularPolygon_limiting_boundary_force_zero (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (j : ZMod b) :
    limitingDoublingBoundaryForce (regularPolygonDoublingCoordinates gamma b) j = 0 := by
  classical
  simp only [limitingDoublingBoundaryForce, regularPolygonDoublingCoordinates,
    doublingBoundaryWeight, doublingBoundaryAngle]
  rw [← Finset.mul_sum, regularPolygon_boundary_derivative_sum_erase_zero]
  simp

/-- The EXACT source limiting map vanishes at the exact source point, for
ALL gamma,b>=1. All five original residual families have been proved zero;
no equilibrium assumption or conclusion-bearing input structure is used. -/
theorem regularPolygon_limiting_residual_map_zero (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    limitingDoublingResidualMap gamma b (regularPolygonDoublingCoordinates gamma b) = 0 := by
  have hh := regularPolygon_limiting_heights_zero gamma b
  apply Prod.ext
  · funext i
    exact hh.1 i.1
  · apply Prod.ext
    · funext j
      exact hh.2 j.1
    · apply Prod.ext
      · funext i
        change (limitingDoublingFullForce (regularPolygonDoublingCoordinates gamma b) i.1).re = 0
        rw [regularPolygon_limiting_full_force_zero, Complex.zero_re]
      · apply Prod.ext
        · funext i
          change -(limitingDoublingFullForce (regularPolygonDoublingCoordinates gamma b) i.1).im = 0
          rw [regularPolygon_limiting_full_force_zero, Complex.zero_im, neg_zero]
        · funext j
          exact regularPolygon_limiting_boundary_force_zero gamma b j.1

end SteklovLean.Realization.Finite



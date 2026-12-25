module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import SteklovLean.Realization.Finite.BoundaryKernelDiagonalLipschitz
public import SteklovLean.Realization.Finite.BoundaryPoleTwoVariableModes
public import SteklovLean.Realization.Finite.PoleFieldContinuity

@[expose] public section

noncomputable section
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The universal inverse-square series is continuous up to every point of
the physical closed half-plane, including the source itself. -/
theorem boundaryDampedSquareSeries_continuousWithinAt {h φ : ℝ} (hh : 0 ≤ h) :
    ContinuousWithinAt (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2)
      {q : ℝ × ℝ | 0 ≤ q.1} (h,φ) := by
  have hu : Summable (fun k : ℕ => 1/(((k+1:ℕ):ℝ)^2)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  have ht := tendsto_tsum_of_dominated_convergence
    (𝓕 := 𝓝[{q : ℝ × ℝ | 0 ≤ q.1}] (h,φ))
    (f := fun q : ℝ × ℝ => fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*q.1) *
      Real.cos (((k+1:ℕ):ℝ)*q.2) / (((k+1:ℕ):ℝ)^2))
    (g := fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*h) *
      Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^2)) hu
    (fun k => by
      have hc : Continuous (fun q : ℝ × ℝ => Real.exp (-(((k+1:ℕ):ℝ))*q.1) *
          Real.cos (((k+1:ℕ):ℝ)*q.2) / (((k+1:ℕ):ℝ)^2)) := by fun_prop
      exact (hc.tendsto (h,φ)).mono_left nhdsWithin_le_nhds)
    (by
      filter_upwards [self_mem_nhdsWithin] with q hq k
      have hq' : 0 ≤ q.1 := hq
      have hn : 0 < (((k+1:ℕ):ℝ)) := by positivity
      have he : Real.exp (-(((k+1:ℕ):ℝ))*q.1) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn.le) hq')
      simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (sq_nonneg (((k+1:ℕ):ℝ)))]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have hc := Real.abs_cos_le_one (((k+1:ℕ):ℝ)*q.2)
      nlinarith [mul_nonneg (sub_nonneg.mpr he) (abs_nonneg (Real.cos (((k+1:ℕ):ℝ)*q.2)))])
  exact ht

/-- Radial differentiation of the universal square series gives exactly
the actual damped logarithmic kernel, with absolute convergence for h>0. -/
theorem boundaryDampedSquareSeries_hasDerivAt_radial {h : ℝ} (hh : 0 < h) (φ : ℝ) :
    HasDerivAt (fun t => boundaryDampedSquareSeries t φ) (dampedLogKernel h φ) h := by
  let ε := h/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let f : ℕ → ℝ → ℝ := fun k t => Real.exp (-(((k+1:ℕ):ℝ))*t) *
    Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^2)
  let f' : ℕ → ℝ → ℝ := fun k t => -Real.exp (-(((k+1:ℕ):ℝ))*t) *
    Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ))
  let u : ℕ → ℝ := fun k => Real.exp (-ε*(((k+1:ℕ):ℝ)))
  have hu : Summable u := by
    have hs := (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hε)).comp_injective
      (show Function.Injective (fun k : ℕ => k+1) from fun _ _ he => Nat.add_right_cancel he)
    have he : (fun k : ℕ => Real.exp (((k+1:ℕ):ℝ)*(-ε))) = u := by
      funext k
      dsimp [u]
      congr 1
      ring
    simpa only [Function.comp_def,he] using hs
  have hder (k : ℕ) (t : ℝ) (_ : t ∈ Ioi ε) : HasDerivAt (f k) (f' k t) t := by
    let n : ℝ := ((k+1:ℕ):ℝ)
    have hn : n ≠ 0 := by dsimp [n]; positivity
    have he := ((hasDerivAt_id t).const_mul (-n)).exp
    have hh := (he.mul_const (Real.cos (n*φ))).div_const (n^2)
    convert hh using 1 <;> simp [f,f',n] <;> field_simp <;> ring
  have hbound (k : ℕ) (t : ℝ) (ht : t ∈ Ioi ε) : ‖f' k t‖ ≤ u k := by
    let n : ℝ := ((k+1:ℕ):ℝ)
    have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hn0 : 0 < n := by linarith
    have he : Real.exp (-n*t) ≤ Real.exp (-ε*n) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hn0.le (sub_nonneg.mpr ht.le)])
    change |(-Real.exp (-n*t)*Real.cos (n*φ))/n| ≤ Real.exp (-ε*n)
    rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos hn0]
    calc
      _ ≤ Real.exp (-n*t)/n := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)) hn0.le
      _ ≤ Real.exp (-n*t) := div_le_self (Real.exp_pos _).le hn
      _ ≤ _ := he
  have hsum : Summable (fun k => f k h) :=
    (boundaryPole_twoVariable_series_summable (c := (1/2:ℝ)) (by norm_num) (by norm_num) hh.le φ).1
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi (convex_Ioi ε).isPreconnected
    (g := f) (g' := f') hder hbound (show h ∈ Ioi ε by change ε < h; dsimp [ε]; linarith) hsum
    (show h ∈ Ioi ε by change ε < h; dsimp [ε]; linarith)
  have hs : (∑' k, f' k h) = dampedLogKernel h φ := (hasSum_dampedCosine_log hh φ).tsum_eq
  rw [hs] at hd
  exact hd

/-- The boundary value is the exact quadratic cosine-defect formula on the
full fundamental period, with no omitted first mode. -/
theorem boundaryDampedSquareSeries_boundary_value {φ : ℝ} (hφ : |φ| ≤ 2*Real.pi) :
    boundaryDampedSquareSeries 0 φ = boundaryDampedSquareSeries 0 0 -
      (Real.pi*|φ|/2-φ^2/4) := by
  have h0 : Summable (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*(0:ℝ)) *
      Real.cos (((k+1:ℕ):ℝ)*(0:ℝ)) / (((k+1:ℕ):ℝ)^2)) :=
    (boundaryPole_twoVariable_series_summable (c := (1/2:ℝ)) (by norm_num) (by norm_num) le_rfl 0).1
  have hφs := (boundaryPole_twoVariable_series_summable (c := (1/2:ℝ)) (by norm_num) (by norm_num) le_rfl φ).1
  have hh := h0.tsum_sub hφs
  have hdiff : (fun k : ℕ => Real.exp (-(((k+1:ℕ):ℝ))*(0:ℝ)) *
      Real.cos (((k+1:ℕ):ℝ)*(0:ℝ)) / (((k+1:ℕ):ℝ)^2) -
      Real.exp (-(((k+1:ℕ):ℝ))*(0:ℝ)) * Real.cos (((k+1:ℕ):ℝ)*φ) / (((k+1:ℕ):ℝ)^2)) =
      (fun k : ℕ => (1-Real.cos (((k+1:ℕ):ℝ)*φ))/(((k+1:ℕ):ℝ)^2)) := by
    funext k
    simp only [mul_zero,neg_zero,Real.exp_zero,Real.cos_zero,one_mul]
    ring
  rw [hdiff,boundary_cosine_defect_sum hφ] at hh
  change Real.pi*|φ|/2-φ^2/4 = boundaryDampedSquareSeries 0 0-boundaryDampedSquareSeries 0 φ at hh
  linarith
/-- Exact integral representation of the universal square series away from
the boundary pole, with the complete physical edge value. -/
theorem boundaryDampedSquareSeries_integral_from_boundary {h φ : ℝ}
    (hh : 0 ≤ h) (hφ : (φ : Real.Angle) ≠ 0) (hstrip : |φ| ≤ 2*Real.pi) :
    boundaryDampedSquareSeries h φ = boundaryDampedSquareSeries 0 0 -
      (Real.pi*|φ|/2-φ^2/4) + ∫ t in (0:ℝ)..h, dampedLogKernel t φ := by
  have hS : ContinuousOn (fun q : ℝ × ℝ => boundaryDampedSquareSeries q.1 q.2)
      {q : ℝ × ℝ | 0 ≤ q.1} := by
    intro q hq
    exact boundaryDampedSquareSeries_continuousWithinAt hq
  have hSon : ContinuousOn (fun t : ℝ => boundaryDampedSquareSeries t φ) (Icc 0 h) := by
    have hm : MapsTo (fun t : ℝ => (t,φ)) (Icc 0 h) {q : ℝ × ℝ | 0 ≤ q.1} := by
      intro t ht
      exact ht.1
    simpa only [Function.comp_def] using hS.comp
      (show ContinuousOn (fun t : ℝ => (t,φ)) (Icc 0 h) by fun_prop) hm
  have hK : ContinuousOn (fun t : ℝ => dampedLogKernel t φ) (Icc 0 h) := by
    intro t ht
    have h := (dampedLogKernel_continuousAt_regular ht.1 (Or.inr hφ)).comp
      (x := t) (f := fun t : ℝ => (t,φ)) (by fun_prop)
    exact h.continuousWithinAt
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hh hSon
    (fun t ht => boundaryDampedSquareSeries_hasDerivAt_radial ht.1 φ)
    (hK.intervalIntegrable_of_Icc hh)
  rw [boundaryDampedSquareSeries_boundary_value hstrip] at hI
  linarith

end SteklovLean.Realization.Finite



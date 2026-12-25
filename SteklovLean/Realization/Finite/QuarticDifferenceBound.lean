module

public import Mathlib.Analysis.Calculus.Taylor
public import SteklovLean.Realization.Finite.BridgeAnnulusHolderFromJets

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Four samples separate the linear term of the cubic Taylor polynomial. -/
theorem cubicTaylor_linear_difference {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) {r : ℝ} (hr : 0 < r) (hf : ContDiffAt ℝ 4 f 0) :
    let T := taylorWithinEval f 3 (Icc 0 (3*r)) 0
    (6*r) • deriv f 0 = (18:ℝ) • T r - (9:ℝ) • T (2*r) +
      (2:ℝ) • T (3*r) - (11:ℝ) • T 0 := by
  have hu := uniqueDiffOn_Icc (by positivity : (0:ℝ) < 3*r)
  have h1 := iteratedDerivWithin_eq_iteratedDeriv hu
    (hf.of_le (by norm_num : (1:ℕ∞ω) ≤ 4) : ContDiffAt ℝ (1:ℕ) f 0)
    (left_mem_Icc.mpr (by positivity))
  dsimp only
  simp only [taylor_within_apply,Finset.sum_range_succ,Finset.sum_range_zero,
    h1,iteratedDeriv_one]
  norm_num [Nat.factorial]
  module

/-- A finite difference bound, valid also for operator-valued derivatives. -/
theorem fourth_order_difference_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) {r M B : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ x ∈ Icc 0 (3*r), ContDiffAt ℝ 4 f x)
    (hb : ∀ x ∈ Icc 0 (3*r), ‖f x‖ ≤ M)
    (hd : ∀ x ∈ Icc 0 (3*r), ‖iteratedDeriv 4 f x‖ ≤ B) :
    r*‖deriv f 0‖ ≤ 7*(M+14*B*r^4) := by
  let S := Icc 0 (3*r)
  let T := taylorWithinEval f 3 S 0
  let A := M+14*B*r^4
  have hu := uniqueDiffOn_Icc (by positivity : (0:ℝ) < 3*r)
  have h0 : 0 ∈ S := left_mem_Icc.mpr (by positivity)
  have ht (x : ℝ) (hx : x ∈ S) : ‖T x‖ ≤ A := by
    have hh := taylor_mean_remainder_bound (n := 3) (f := f) (C := B)
      (by positivity : (0:ℝ) ≤ 3*r) (fun y hy => (hf y hy).contDiffWithinAt) hx
      (fun y hy => by
        rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf y hy) hy]
        exact hd y hy)
    have he : ‖f x - T x‖ ≤ 14*B*r^4 := by
      apply hh.trans
      norm_num [Nat.factorial]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 4) hB,
        mul_nonneg hB (show 0 ≤ r^4 by positivity)]
    have h := norm_sub_le (f x) (f x-T x)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add (hb x hx) he)
  have h := cubicTaylor_linear_difference f hr (hf 0 h0)
  change (6*r) • deriv f 0 = (18:ℝ) • T r - (9:ℝ) • T (2*r) +
      (2:ℝ) • T (3*r) - (11:ℝ) • T 0 at h
  have hn := (congrArg norm h).le.trans ((norm_sub_le _ _).trans
    (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 6*r)] at hn
  norm_num at hn
  change _ ≤ 7*A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  linarith [ht 0 h0,ht r ⟨hr.le,by linarith⟩,ht (2*r) ⟨by positivity,by linarith⟩,
    ht (3*r) ⟨by positivity,le_rfl⟩]

/-- The same estimate in operator norm on a ball enlarged by three steps. -/
theorem fourth_order_ball_derivative_bound
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) {r M B : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hf : ∀ y ∈ Metric.closedBall (0:E) (4*r), ContDiffAt ℝ 4 f y)
    (hb : ∀ y ∈ Metric.closedBall (0:E) (4*r), ‖f y‖ ≤ M)
    (hd : ∀ y ∈ Metric.closedBall (0:E) (4*r), ‖iteratedFDeriv ℝ 4 f y‖ ≤ B)
    (x : E) (hx : ‖x‖ ≤ r) :
    r*‖fderiv ℝ f x‖ ≤ 7*(M+14*B*r^4) := by
  rw [mul_comm,← le_div_iff₀ hr]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let L := (1 : ℝ →L[ℝ] ℝ).smulRight v
  let g := fun t : ℝ => f (x+t • v)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro t
    simp [L,norm_smul,hv]
  have hy (t : ℝ) (ht : t ∈ Icc 0 (3*r)) : x+t • v ∈ Metric.closedBall (0:E) (4*r) := by
    rw [mem_closedBall,dist_zero_right]
    apply (norm_add_le _ _).trans
    rw [norm_smul,hv,Real.norm_eq_abs,abs_of_nonneg ht.1]
    linarith [ht.2]
  have hG (t : ℝ) (ht : t ∈ Icc 0 (3*r)) : ContDiffAt ℝ 4 g t :=
    (hf _ (hy t ht)).comp t (show ContDiffAt ℝ 4 (fun s : ℝ => x+s • v) t by fun_prop)
  have hD (t : ℝ) (ht : t ∈ Icc 0 (3*r)) : ‖iteratedDeriv 4 g t‖ ≤ B := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have ht' : ContDiffAt ℝ 4 (fun y => f (x+y)) (L t) :=
      (hf _ (hy t ht)).comp (L t) (contDiffAt_const.add contDiffAt_id)
    have h := BridgeScale.finite_linear_pullback_jet_bound L 4 t ht'
    rw [iteratedFDeriv_comp_add_left] at h
    exact h.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg L) hL)).trans
      (hd _ (hy t ht)))
  have h0 : ContDiffAt ℝ 4 f x := hf x (by rw [mem_closedBall,dist_zero_right]; linarith)
  have hline : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hder : HasDerivAt g (fderiv ℝ f x v) 0 :=
    ((h0.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp))
  rw [le_div_iff₀ hr,mul_comm,← hder.deriv]
  exact fourth_order_difference_bound g hr hM hB hG (fun t ht => hb _ (hy t ht)) hD

/-- Iterating along unit directions gives the weighted estimates for
all derivatives of a uniformly fourth-order small family. -/
theorem quartic_weighted_jet_bound (j : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) {r A : ℝ},
      0 < r → r ≤ 1 → 0 < A →
      (∀ y ∈ Metric.closedBall (0:E) (4^j*r), ContDiffAt ℝ (j+4) f y ∧
        ‖f y‖ ≤ A*‖y‖^4 ∧ ∀ i ≤ j+4, ‖iteratedFDeriv ℝ i f y‖ ≤ A) →
      ∀ x : E, ‖x‖ ≤ r → r^j * ‖iteratedFDeriv ℝ j f x‖ ≤ K*A*r^4 := by
  induction j with
  | zero =>
    refine ⟨1,by norm_num,?_⟩
    intro E F _ _ _ _ f r A hr _ hA hf x hx
    simp only [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact (hf x (by simpa [mem_closedBall] using hx)).2.1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 4) hA.le)
  | succ j ih =>
    obtain ⟨K,hK,ih⟩ := ih
    refine ⟨7*(K*4^4+14)+4^4,by positivity,?_⟩
    intro E F _ _ _ _ f r A hr hr1 hA hf x hx
    have hsub (y : E) (hy : y ∈ Metric.closedBall (0:E) (4*r)) :=
      hf y (closedBall_subset_closedBall (show 4*r ≤ 4^(j+1)*r from
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) hr.le) hy)
    by_cases hsmall : 4*r ≤ 1
    · let G := iteratedFDeriv ℝ j f
      have hval (y : E) (hy : y ∈ Metric.closedBall (0:E) (4*r)) :
          ‖G y‖ ≤ K*A*(4*r)^4/r^j := by
        have hh := ih f (r := 4*r) (A := A) (by positivity) hsmall hA
          (fun z hz => by
            rw [← mul_assoc,← pow_succ] at hz
            have h := hf z hz
            exact ⟨h.1.of_le (by norm_cast; omega),h.2.1,fun i hi => h.2.2 i (by omega)⟩)
          y (by simpa [mem_closedBall] using hy)
        rw [le_div_iff₀ (by positivity),mul_comm]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (by linarith : r ≤ 4*r) j)
          (norm_nonneg _)).trans hh
      have hg (y : E) (hy : y ∈ Metric.closedBall (0:E) (4*r)) : ContDiffAt ℝ 4 G y :=
        (hsub y hy).1.iteratedFDeriv_right (by norm_cast; omega)
      have h4 (y : E) (hy : y ∈ Metric.closedBall (0:E) (4*r)) :
          ‖iteratedFDeriv ℝ 4 G y‖ ≤ A := by
        have he (n m : ℕ) (g : E → F) :
            ‖iteratedFDeriv ℝ n (iteratedFDeriv ℝ m g) y‖ =
              ‖iteratedFDeriv ℝ (m+n) g y‖ := by
          induction n generalizing m with
          | zero => simp [norm_iteratedFDeriv_zero]
          | succ n hn =>
            rw [← norm_iteratedFDeriv_fderiv,← LinearIsometryEquiv.norm_iteratedFDeriv_comp_left
              (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F).symm]
            rw [show m + (n+1) = m+1+n by omega]
            exact hn (m+1)
        dsimp only [G]
        rw [he]
        exact (hsub y hy).2.2 _ (by omega)
      have hb := fourth_order_ball_derivative_bound G hr (by positivity) hA.le hg hval h4 x hx
      dsimp only [G] at hb
      rw [norm_fderiv_iteratedFDeriv] at hb
      rw [pow_succ,mul_assoc]
      apply (mul_le_mul_of_nonneg_left hb (pow_nonneg hr.le j)).trans
      have hpow := pow_le_one₀ hr.le hr1 (n := j)
      have hcancel : r^j*(K*A*(4*r)^4/r^j) = K*A*(4*r)^4 := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right hpow (show 0 ≤ A*r^4 by positivity),
        show 0 ≤ A*r^4 by positivity]
    · have hh := (hsub x (by rw [mem_closedBall,dist_zero_right]; linarith)).2.2 (j+1) (by omega)
      have hp : (1:ℝ) ≤ (4*r)^4 := one_le_pow₀ (by linarith)
      apply (mul_le_mul (pow_le_one₀ hr.le hr1) hh (norm_nonneg _) zero_le_one).trans
      nlinarith [mul_le_mul_of_nonneg_right hp hA.le,show 0 ≤ K*A*r^4 by positivity]


end SteklovLean.Realization.Finite

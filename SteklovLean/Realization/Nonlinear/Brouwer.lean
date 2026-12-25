module

public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-! **Brouwer's fixed point theorem** (`tool:brouwer`), for closed balls of a finite dimensional real normed space, and the form used for finite dimensional reductions: a map of the ball at distance
at most `r` from the identity has a zero.

First there is no regular retraction of the ball to the sphere (Milnor, Rogers). Let `g` be Lipschitz, zero outside the open unit ball and differentiable inside, and suppose `|x + g x| = 1` in the ball.
For small `t` the map `x + t g x` is a bijection of the ball, so `∫ det(1 + t g') = vol`. The integral is a polynomial in `t`, so the equality holds for `t = 1`; but there the determinant is zero.
A `C¹` map without fixed points gives such a `g`; continuous maps are approximated, and a convex body is homeomorphic to the ball. -/
noncomputable section
namespace Steklov.Realization.Nonlinear.Brouwer
open Set Metric MeasureTheory Filter
open scoped Topology NNReal RealInnerProductSpace Polynomial
set_option autoImplicit false

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `det (1 + t A)` is the value at `t` of a polynomial of degree at most `n`. -/
theorem exists_det_polynomial (A : E →L[ℝ] E) : ∃ q : ℝ[X], q.degree < (n + 1 : ℕ) ∧ ∀ t : ℝ, q.eval t = (ContinuousLinearMap.id ℝ E + t • A).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  let N : Matrix (Fin n) (Fin n) ℝ[X] := (Polynomial.X : ℝ[X]) • M.map Polynomial.C + (1 : Matrix (Fin n) (Fin n) ℝ).map Polynomial.C
  refine ⟨N.det, ?_, fun t => ?_⟩
  · have h := Polynomial.natDegree_det_X_add_C_le M 1
    rw [Fintype.card_fin] at h
    exact (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr h)).trans_lt (Nat.cast_lt.mpr n.lt_succ_self)
  · have e : (Polynomial.evalRingHom t).mapMatrix N = LinearMap.toMatrix b b ((ContinuousLinearMap.id ℝ E + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
      have e1 : ((ContinuousLinearMap.id ℝ E + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id + t • (A : E →ₗ[ℝ] E) := rfl
      have e2 : LinearMap.toMatrix b b (LinearMap.id + t • (A : E →ₗ[ℝ] E)) = 1 + t • M := by simp only [map_add, map_smul, LinearMap.toMatrix_id, M]
      rw [e1, e2]
      ext i j
      by_cases h : i = j <;> simp [N, h, add_comm, mul_comm t]
    change Polynomial.evalRingHom t N.det = _
    rw [RingHom.map_det, e, LinearMap.det_toMatrix]

/-- The volume of the ball from the Jacobian, for small `t`. -/
theorem integral_det_small {g : E → E} {C : ℝ≥0} (hL : LipschitzWith C g) (h0 : ∀ x, 1 ≤ ‖x‖ → g x = 0) (hd : ∀ x ∈ ball (0 : E) 1, DifferentiableAt ℝ g x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → IntegrableOn (fun x => (ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x).det) (ball 0 1) ∧
      ∫ x in ball (0 : E) 1, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x).det = volume.real (ball (0 : E) 1) := by
  have dn (x : E) : ‖fderiv ℝ g x‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ hL
  have pos : ∀ᶠ B : E →L[ℝ] E in 𝓝 (ContinuousLinearMap.id ℝ E), 0 < B.det :=
    (ContinuousLinearMap.continuous_det : Continuous fun B : E →L[ℝ] E => B.det).continuousAt.eventually (lt_mem_nhds (by simp [ContinuousLinearMap.det]))
  obtain ⟨ε, hε, hpos⟩ := Metric.eventually_nhds_iff.mp pos
  have C1 : (0 : ℝ) < C + 1 := by positivity
  refine ⟨min (ε / (2 * (C + 1))) (1 / (2 * (C + 1))), by positivity, fun t ht hδ => ?_⟩
  have t1 : t * (C + 1) ≤ ε / 2 := (mul_le_mul_of_nonneg_right (hδ.trans (min_le_left _ _)) C1.le).trans_eq (by field_simp)
  have t2 : t * (C + 1) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right (hδ.trans (min_le_right _ _)) C1.le).trans_eq (by field_simp)
  let f : E → E := fun x => x + t • g x
  have tn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have ap : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ (t.toNNReal * C) := by
    intro x _ y _
    have e : f x - f y - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (x - y) = t • (g x - g y) := by
      simp only [f, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply]
      module
    rw [e, norm_smul, Real.norm_of_nonneg ht.le, NNReal.coe_mul, tn, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL.norm_sub_le x y) ht.le
  have hc : Subsingleton E ∨ (t.toNNReal * C : ℝ≥0) < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact .inl h
    · refine .inr ?_
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := NNReal.eq (ContinuousLinearMap.norm_id : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ = 1)
      rw [this, inv_one, ← NNReal.coe_lt_coe, NNReal.coe_mul, tn, NNReal.coe_one]
      nlinarith
  have inj : Function.Injective f := fun x y h => congrArg Subtype.val (ap.injective hc (a₁ := ⟨x, trivial⟩) (a₂ := ⟨y, trivial⟩) h)
  have sur : Function.Surjective f := ap.surjective hc
  have fix {x : E} (hx : x ∉ ball (0 : E) 1) : f x = x := by
    have : 1 ≤ ‖x‖ := by simpa using hx
    simp [f, h0 x this]
  have im : f '' ball 0 1 = ball 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      by_contra h
      exact h ((inj (fix h)).symm ▸ hx)
    · intro y hy
      obtain ⟨x, rfl⟩ := sur y
      by_cases hx : x ∈ ball (0 : E) 1
      · exact ⟨x, hx, rfl⟩
      · rw [fix hx] at hy
        exact absurd hy hx
  have df (x : E) (hx : x ∈ ball (0 : E) 1) : HasFDerivWithinAt f (ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x) (ball 0 1) x :=
    ((hasFDerivAt_id x).add ((hd x hx).hasFDerivAt.const_smul t)).hasFDerivWithinAt
  have dp (x : E) : 0 < (ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x).det := by
    refine hpos ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    have := mul_le_mul_of_nonneg_left (dn x) ht.le
    linarith
  have i1 := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball df inj.injOn (fun _ => (1 : ℝ))
  have i2 := integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball df inj.injOn (fun _ => (1 : ℝ))
  simp only [im, smul_eq_mul, mul_one, abs_of_pos (dp _)] at i1 i2
  refine ⟨i1.mp (integrableOn_const measure_ball_lt_top.ne), i2.symm.trans ?_⟩
  simp

/-- **No regular retraction.** -/
theorem no_retraction {g : E → E} {C : ℝ≥0} (hL : LipschitzWith C g) (h0 : ∀ x, 1 ≤ ‖x‖ → g x = 0) (hd : ∀ x ∈ ball (0 : E) 1, DifferentiableAt ℝ g x)
    (hs : ∀ x ∈ ball (0 : E) 1, ‖x + g x‖ = 1) : False := by
  obtain ⟨δ, hδ, small⟩ := integral_det_small hL h0 hd
  let J (t : ℝ) (x : E) : ℝ := (ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x).det
  let s := Finset.range (n + 1)
  let v : ℕ → ℝ := fun i => δ / (i + 1)
  have vpos (i : ℕ) : 0 < v i := by positivity
  have vle (i : ℕ) : v i ≤ δ := div_le_self hδ.le (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have vinj : Set.InjOn v s := by
    intro i _ j _ h
    have h' : δ / ((i : ℝ) + 1) = δ / ((j : ℝ) + 1) := h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h'
    have := mul_left_cancel₀ hδ.ne' h'
    exact_mod_cast (by linarith : (i : ℝ) = j)
  let c (i : ℕ) : ℝ := (Lagrange.basis s v i).eval 1
  have csum : ∑ i ∈ s, c i = 1 := by
    have := congrArg (Polynomial.eval 1) (Lagrange.sum_basis vinj ⟨0, Finset.mem_range.mpr n.succ_pos⟩)
    rwa [Polynomial.eval_finsetSum, Polynomial.eval_one] at this
  have interp (x : E) : J 1 x = ∑ i ∈ s, c i * J (v i) x := by
    obtain ⟨q, q1, q2⟩ := exists_det_polynomial (fderiv ℝ g x)
    have e := congrArg (Polynomial.eval 1) (Lagrange.eq_interpolate (s := s) (v := v) vinj (f := q) (by rwa [Finset.card_range]))
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at e
    change (ContinuousLinearMap.id ℝ E + (1 : ℝ) • fderiv ℝ g x).det = _
    rw [← q2 1, e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, q2, mul_comm]
  have total : ∫ x in ball (0 : E) 1, J 1 x = volume.real (ball (0 : E) 1) := by
    simp only [interp]
    rw [integral_finsetSum _ fun i _ => ((small (v i) (vpos i) (vle i)).1).const_mul (c i)]
    simp only [integral_const_mul]
    rw [Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (small (v i) (vpos i) (vle i)).2, ← Finset.sum_mul, csum, one_mul]
  have zero : ∀ x ∈ ball (0 : E) 1, J 1 x = 0 := by
    intro x hx
    by_contra h
    let B : E →L[ℝ] E := ContinuousLinearMap.id ℝ E + (1 : ℝ) • fderiv ℝ g x
    have dB : HasFDerivAt (fun x => x + g x) B x := ((hasFDerivAt_id x).add (hd x hx).hasFDerivAt).congr_fderiv (by simp [B])
    have k : ∀ᶠ y in 𝓝 x, ⟪y + g y, y + g y⟫ = 1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [real_inner_self_eq_norm_sq, hs y hy, one_pow]
    have o (w : E) : ⟪x + g x, B w⟫ = 0 := by
      have e := (dB.inner ℝ dB).unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq k)
      have e' := congrArg (fun L : E →L[ℝ] ℝ => L w) e
      simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, zero_apply] at e'
      have c := real_inner_comm (x + g x) (B w)
      linarith
    have u : IsUnit (B : E →ₗ[ℝ] E) := LinearMap.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr h)
    obtain ⟨w, hw⟩ := ((Module.End.isUnit_iff _).mp u).surjective (x + g x)
    have := o w
    rw [show B w = x + g x from hw, real_inner_self_eq_norm_sq, hs x hx] at this
    norm_num at this
  rw [setIntegral_congr_fun measurableSet_ball zero, integral_zero] at total
  exact (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne).ne total

/-- A segment from the closed ball to the outside meets the sphere. -/
theorem exists_crossing {x y : E} (hx : ‖x‖ ≤ 1) (hy : 1 ≤ ‖y‖) : ∃ z : E, ‖z‖ = 1 ∧ ‖x - z‖ ≤ ‖x - y‖ := by
  have c : Continuous fun t : ℝ => ‖x + t • (y - x)‖ := by fun_prop
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one c.continuousOn (show (1 : ℝ) ∈ _ by simpa using ⟨hx, hy⟩)
  refine ⟨_, e, ?_⟩
  rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev y x]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- Brouwer's theorem for `C¹` maps of the unit ball. -/
theorem fixed_of_contDiff {Q : E → E} (hQ : ContDiff ℝ 1 Q) (hb : ∀ x, ‖x‖ ≤ 1 → ‖Q x‖ ≤ 1) : ∃ x, ‖x‖ ≤ 1 ∧ Q x = x := by
  by_contra! h
  let u : E → E := fun x => x - Q x
  let p : E → ℝ := fun x => ⟪x, u x⟫
  let D : E → ℝ := fun x => p x ^ 2 + ‖u x‖ ^ 2 * (1 - ‖x‖ ^ 2)
  let G : E → E := fun x => ((‖u x‖ ^ 2)⁻¹ * (√(D x) - p x)) • u x
  have upos (x : E) (hx : ‖x‖ ≤ 1) : 0 < ‖u x‖ ^ 2 := by
    have : u x ≠ 0 := sub_ne_zero.mpr (h x hx).symm
    positivity
  have ppos (x : E) (hx : ‖x‖ = 1) : 0 < p x := by
    have a := upos x hx.le
    have b : ‖u x‖ ^ 2 = 2 * p x - 1 + ‖Q x‖ ^ 2 := by
      simp only [u, p, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hx]
      ring
    have c := hb x hx.le
    nlinarith [norm_nonneg (Q x)]
  have Dpos (x : E) (hx : ‖x‖ ≤ 1) : 0 < D x := by
    rcases hx.lt_or_eq with l | l
    · have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have := mul_pos (upos x hx) this
      positivity
    · have := ppos x l
      simp only [D, l]
      positivity
  have hu : ContDiff ℝ 1 u := contDiff_id.sub hQ
  have hp : ContDiff ℝ 1 p := contDiff_id.inner ℝ hu
  have hD : ContDiff ℝ 1 D := (hp.pow 2).add ((hu.norm_sq ℝ).mul (contDiff_const.sub (contDiff_id.norm_sq ℝ)))
  have hG (x : E) (hx : ‖x‖ ≤ 1) : ContDiffAt ℝ 1 G x :=
    (((hu.norm_sq ℝ).contDiffAt.inv (upos x hx).ne').mul ((hD.contDiffAt.sqrt (Dpos x hx).ne').sub hp.contDiffAt)).smul hu.contDiffAt
  have Gs (x : E) (hx : ‖x‖ = 1) : G x = 0 := by
    have : √(D x) = p x := by simp only [D, hx]; rw [one_pow, sub_self, mul_zero, add_zero, Real.sqrt_sq (ppos x hx).le]
    simp only [G, this, sub_self, mul_zero, zero_smul]
  have G1 (x : E) (hx : ‖x‖ ≤ 1) : ‖x + G x‖ = 1 := by
    have a := (upos x hx).ne'
    have b := Real.sq_sqrt (Dpos x hx).le
    have e : ‖x + G x‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
      change ‖x‖ ^ 2 + 2 * ((‖u x‖ ^ 2)⁻¹ * (√(D x) - p x) * p x) + ((‖u x‖ ^ 2)⁻¹ * (√(D x) - p x)) ^ 2 * ‖u x‖ ^ 2 = 1
      have b' : √(D x) ^ 2 = p x ^ 2 + ‖u x‖ ^ 2 * (1 - ‖x‖ ^ 2) := b
      generalize √(D x) = s at b' ⊢
      generalize ‖u x‖ ^ 2 = U at a b' ⊢
      field_simp
      linear_combination b'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp e
  have fc : ContinuousOn (fderiv ℝ G) (closedBall 0 1) := fun x hx =>
    ((hG x (by simpa using hx)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn fc
  have lip : LipschitzOnWith C.toNNReal G (closedBall 0 1) :=
    (convex_closedBall (0 : E) 1).lipschitzOnWith_of_nnnorm_fderiv_le (fun x hx => (hG x (by simpa using hx)).differentiableAt (by norm_num))
      fun x hx => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact (hC x hx).trans (Real.le_coe_toNNReal C)
  let g : E → E := fun x => if ‖x‖ < 1 then G x else 0
  have gG (x : E) (hx : ‖x‖ ≤ 1) : g x = G x := by
    rcases hx.lt_or_eq with l | l
    · exact ite_eq_left l
    · rw [Gs x l]; exact ite_eq_right l.not_lt
  have g0 (x : E) (hx : 1 ≤ ‖x‖) : g x = 0 := ite_eq_right hx.not_gt
  have mixed (x y : E) (hx : ‖x‖ ≤ 1) (hy : 1 ≤ ‖y‖) : ‖g x - g y‖ ≤ C.toNNReal * ‖x - y‖ := by
    obtain ⟨z, z1, z2⟩ := exists_crossing hx hy
    have := lip.norm_sub_le (x := x) (y := z) (by simpa using hx) (by simpa using z1.le)
    rw [Gs z z1] at this
    rw [g0 y hy, gG x hx]
    exact this.trans (mul_le_mul_of_nonneg_left z2 C.toNNReal.2)
  have gL : LipschitzWith C.toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm]
    rcases le_total ‖x‖ 1 with hx | hx <;> rcases le_total ‖y‖ 1 with hy | hy
    · rw [gG x hx, gG y hy]
      exact lip.norm_sub_le (by simpa using hx) (by simpa using hy)
    · exact mixed x y hx hy
    · rw [norm_sub_rev, norm_sub_rev x]
      exact mixed y x hy hx
    · rw [g0 x hx, g0 y hy, sub_zero, norm_zero]
      positivity
  refine no_retraction gL g0 (fun x hx => ?_) fun x hx => ?_
  · have hx' : ‖x‖ < 1 := by simpa using hx
    refine ((hG x hx'.le).differentiableAt (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact gG y (by simpa using (mem_ball_zero_iff.mp hy).le)
  · have hx' : ‖x‖ < 1 := by simpa using hx
    rw [gG x hx'.le, G1 x hx'.le]

/-- Brouwer's theorem for the Euclidean unit ball. -/
theorem fixed_unitBall {P : E → E} (hP : ContinuousOn P (closedBall 0 1)) (hm : MapsTo P (closedBall 0 1) (closedBall 0 1)) : ∃ x ∈ closedBall (0 : E) 1, P x = x := by
  by_contra! h
  let π : E → E := fun x => (max 1 ‖x‖)⁻¹ • x
  have m1 (x : E) : 0 < max 1 ‖x‖ := lt_max_of_lt_left one_pos
  have hπ : Continuous π := ((continuous_const.max continuous_norm).inv₀ fun x => (m1 x).ne').smul continuous_id
  have π1 (x : E) : π x ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (m1 x).le, inv_mul_le_one₀ (m1 x)]
    exact le_max_right _ _
  have πe (x : E) (hx : ‖x‖ ≤ 1) : π x = x := by simp [π, max_eq_left hx]
  have hf : Continuous fun x => P (π x) := hP.comp_continuous hπ π1
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_closedBall (0 : E) 1).exists_isMinOn ⟨0, by simp⟩ (hP.sub continuousOn_id).norm
  have hm0 : 0 < ‖P x₀ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h x₀ hx₀))
  let ε := ‖P x₀ - x₀‖ / 4
  have hε : 0 < ε := by positivity
  obtain ⟨q, q1, q2, -⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => ε) continuous_const fun _ => hε
  have q3 (x : E) : ‖q x‖ ≤ 1 + ε := by
    have a := (q2 x).le
    rw [dist_eq_norm] at a
    have b := mem_closedBall_zero_iff.mp (hm (π1 x))
    linarith [norm_le_norm_add_norm_sub (P (π x)) (q x), norm_sub_rev (P (π x)) (q x)]
  have e1 : 0 < 1 + ε := by positivity
  have q4 : ContDiff ℝ 1 q := by exact_mod_cast q1
  obtain ⟨x, hx, fx⟩ := fixed_of_contDiff (Q := fun x => (1 + ε)⁻¹ • q x) (q4.const_smul (1 + ε)⁻¹) fun x _ => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg e1.le, inv_mul_le_one₀ e1]
    exact q3 x
  have qx : q x = (1 + ε) • x := by rw [← fx, smul_smul, mul_inv_cancel₀ e1.ne', one_smul, fx]
  have a := (q2 x).le
  rw [dist_eq_norm, qx, πe x hx] at a
  have b : ‖P x - x‖ ≤ ε + ε := by
    have : P x - x = ε • x - ((1 + ε) • x - P x) := by module
    rw [this]
    refine (norm_sub_le _ _).trans (add_le_add ?_ a)
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le hx
  have c : ‖P x₀ - x₀‖ ≤ ‖P x - x‖ := hmin (mem_closedBall_zero_iff.mpr hx)
  have d : ε = ‖P x₀ - x₀‖ / 4 := rfl
  linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Brouwer's theorem for convex bodies. -/
theorem fixed_convexBody {K : Set V} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) {P : V → V} (hP : ContinuousOn P K) (hm : MapsTo P K K) : ∃ x ∈ K, P x = x := by
  let L : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
  have cL : IsCompact (L '' K) := hK.image L.continuous
  have iL : (interior (L '' K)).Nonempty := by
    have := L.toHomeomorph.image_interior K
    exact this ▸ hi.image _
  have vL : Convex ℝ (L '' K) := hc.linear_image (L : V →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V))).toLinearMap
  obtain ⟨h, -, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall vL iL cL.isBounded
  let φ := L.toHomeomorph.trans h
  have im : φ '' K = closedBall 0 1 := by
    rw [← h2, cL.isClosed.closure_eq, image_image]
    rfl
  have back {y} (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) 1) : φ.symm y ∈ K := by
    rw [← im] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rwa [φ.symm_apply_apply]
  obtain ⟨y, hy, e⟩ := fixed_unitBall (P := fun y => φ (P (φ.symm y))) (φ.continuous.comp_continuousOn (hP.comp φ.symm.continuous.continuousOn fun y hy => back hy))
    fun y hy => im ▸ mem_image_of_mem φ (hm (back hy))
  exact ⟨φ.symm y, back hy, by rw [← φ.symm_apply_apply (P (φ.symm y)), e]⟩

/-- **Brouwer's fixed point theorem** for a closed ball of a finite dimensional real normed space. -/
theorem brouwer {c : V} {r : ℝ} (hr : 0 ≤ r) {P : V → V} (hP : ContinuousOn P (closedBall c r)) (hm : MapsTo P (closedBall c r) (closedBall c r)) : ∃ x ∈ closedBall c r, P x = x := by
  rcases hr.eq_or_lt with rfl | hr
  · have := hm (mem_closedBall_self le_rfl)
    exact ⟨c, mem_closedBall_self le_rfl, by simpa using this⟩
  · have : ProperSpace V := FiniteDimensional.proper_real V
    exact fixed_convexBody (isCompact_closedBall c r) (convex_closedBall c r) ⟨c, ball_subset_interior_closedBall (mem_ball_self hr)⟩ hP hm

/-- **A continuous map of the ball at distance at most `r` from the identity has a zero** `F`, and `|F| ≤ sup |P F - F|`. -/
theorem exists_zero_of_near_id {r : ℝ} (hr : 0 ≤ r) {P : V → V} (hP : ContinuousOn P (closedBall 0 r)) (h : ∀ F ∈ closedBall (0 : V) r, ‖P F - F‖ ≤ r) :
    ∃ F ∈ closedBall (0 : V) r, P F = 0 ∧ ‖F‖ ≤ sSup ((fun F => ‖P F - F‖) '' closedBall 0 r) := by
  obtain ⟨F, hF, e⟩ := brouwer hr (P := fun F => F - P F) (continuousOn_id.sub hP) fun F hF => by
    rw [mem_closedBall_zero_iff, norm_sub_rev]
    exact h F hF
  have z : P F = 0 := by simpa using e
  refine ⟨F, hF, z, ?_⟩
  have : ‖P F - F‖ = ‖F‖ := by rw [z, zero_sub, norm_neg]
  rw [← this]
  exact le_csSup ⟨r, by rintro _ ⟨G, hG, rfl⟩; exact h G hG⟩ (mem_image_of_mem _ hF)


end Steklov.Realization.Nonlinear.Brouwer

module

public import SteklovLean.Realization.Finite.BoundaryPolygonEquilibrium

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The actual second derivative of K_* is native-angle invariant. -/
theorem boundaryStarKernel_second_eq_of_coe_eq (theta psi : ℝ)
    (h : (theta : Real.Angle) = (psi : Real.Angle)) :
    deriv (deriv boundaryStarKernel) theta = deriv (deriv boundaryStarKernel) psi := by
  have he : (fun x : ℝ => deriv boundaryStarKernel (theta+x)) =
      (fun x : ℝ => deriv boundaryStarKernel (psi+x)) := by
    funext x
    apply boundaryStarKernel_deriv_eq_of_coe_eq
    simp only [Real.Angle.coe_add, h]
  have hd := congrArg (fun f : ℝ → ℝ => deriv f 0) he
  simpa only [deriv_comp_const_add, add_zero] using hd

/-- Strict negativity of the ORIGINAL K_*'' on its ENTIRE punctured native
circle, not just representatives in (0,2*pi). -/
theorem boundaryStarKernel_second_neg_native (theta : ℝ) (hn : (theta : Real.Angle) ≠ 0) :
    deriv (deriv boundaryStarKernel) theta < 0 := by
  obtain ⟨r,hr,ha⟩ := angle_exists_positive_representative (theta : Real.Angle) hn
  rw [boundaryStarKernel_second_eq_of_coe_eq theta r ha.symm]
  exact boundaryStarKernel_second_neg hr.1 hr.2

/-- Literal source coefficient in the boundary phase linearization. -/
def boundaryPolygonShapeWeight (n : ℕ) [NeZero n] (i k : ZMod n) : ℝ :=
  deriv (deriv boundaryStarKernel) (regularPolygonPhase n i-regularPolygonPhase n k)

theorem boundaryPolygonShapeWeight_neg (n : ℕ) [NeZero n] (i k : ZMod n) (h : i ≠ k) :
    boundaryPolygonShapeWeight n i k < 0 := by
  apply boundaryStarKernel_second_neg_native
  rw [Real.Angle.coe_sub]
  exact sub_ne_zero.mpr (fun hh => h (regularPolygonPhase_injective n hh))

/-- General finite strict maximum principle for the complete weighted
Laplacian. Only actual negative off-diagonal weights are hypotheses;
no symmetry or desired kernel conclusion is assumed. -/
theorem negativeWeightLaplacian_kernel_constant {I : Type*} [Fintype I] [Nonempty I]
    (w : I → I → ℝ) (hw : ∀ i k, i ≠ k → w i k < 0) (v : I → ℝ)
    (hv : ∀ i, ∑ k, w i k * (v i-v k) = 0) : ∃ c : ℝ, ∀ i, v i = c := by
  classical
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨v i, fun k => ?_⟩
  have hnonpos (k : I) (_ : k ∈ Finset.univ) : w i k * (v i-v k) ≤ 0 := by
    by_cases h : i = k
    · subst k; simp
    · exact mul_nonpos_of_nonpos_of_nonneg (hw i k h).le (sub_nonneg.mpr (hm k (Finset.mem_univ k)))
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp (hv i) k (Finset.mem_univ k)
  by_cases h : i = k
  · rw [h]
  · have hd : v i-v k = 0 := (mul_eq_zero.mp hz).resolve_left (hw i k h).ne
    linarith

/-- The actual source boundary shape operator; diagonal terms are exactly
zero because their phase variation is zero. -/
def boundaryPolygonShapeOperator (n : ℕ) [NeZero n] :
    (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun v i := ∑ k, boundaryPolygonShapeWeight n i k * (v i-v k)
  map_add' v u := by
    funext i
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  map_smul' a v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro k hk
    ring

/-- EXACT kernel: rotations and only rotations, for every positive n. -/
theorem boundaryPolygonShapeOperator_kernel (n : ℕ) [NeZero n] (v : ZMod n → ℝ) :
    boundaryPolygonShapeOperator n v = 0 ↔ ∃ c : ℝ, ∀ i, v i = c := by
  constructor
  · intro h
    apply negativeWeightLaplacian_kernel_constant (boundaryPolygonShapeWeight n)
      (boundaryPolygonShapeWeight_neg n) v
    intro i
    exact congrFun h i
  · rintro ⟨c,hc⟩
    funext i
    change (∑ k, boundaryPolygonShapeWeight n i k * (v i-v k)) = 0
    simp only [hc, sub_self, mul_zero, Finset.sum_const_zero]

/-- Reflection excludes every constant infinitesimal rotation. This gives
injectivity on the ORIGINAL odd cyclic phase variations, for all n>=1. -/
theorem boundaryPolygonShapeOperator_reflected_kernel_zero (n : ℕ) [NeZero n]
    (v : ZMod n → ℝ) (href : ∀ i, v (-i) = -v i)
    (hv : boundaryPolygonShapeOperator n v = 0) : v = 0 := by
  obtain ⟨c,hc⟩ := (boundaryPolygonShapeOperator_kernel n v).mp hv
  have hh := href 0
  rw [hc, hc] at hh
  have hz : c = 0 := by linarith
  funext i
  simpa only [hc, hz, Pi.zero_apply]

/-- Original source data with only boundary phases varied along v. -/
def polygonBoundaryPhasePath (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : ZMod b → ℝ) (t : ℝ) : FiniteDoublingCoordinates (ZMod gamma) (ZMod b) :=
  (-doublingSourceGamma gamma b, ((gamma : ℝ)-1)/2,
    (fun _ => 1), (fun _ => realizationCriticalParameter 0), (fun _ => 0),
    regularPolygonPhase gamma, (fun j => regularPolygonPhase b j+t*v j))

/-- Exact reduction of the ORIGINAL limiting force along this source path. -/
theorem polygonBoundaryPhasePath_force (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : ZMod b → ℝ) (t : ℝ) (j : ZMod b) :
    limitingDoublingBoundaryForce (polygonBoundaryPhasePath gamma b v t) j =
      ∑ k ∈ Finset.univ.erase j, deriv boundaryStarKernel
        ((regularPolygonPhase b j+t*v j)-(regularPolygonPhase b k+t*v k)) := by
  have hc : realizationCriticalParameter 0 ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2)
      (realizationCriticalParameter_ge_half (by norm_num)))
  simp only [limitingDoublingBoundaryForce, polygonBoundaryPhasePath,
    doublingBoundaryWeight, doublingBoundaryAngle]
  rw [← Finset.mul_sum]
  exact mul_div_cancel_left₀ _ hc

/-- ACTUAL directional derivative of the ORIGINAL source limiting boundary
force, with all waists fixed at c_*. The operator is a proved derivative,
not an input field or an asserted Hessian. -/
theorem polygonBoundaryPhasePath_force_hasDerivAt (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (v : ZMod b → ℝ) (j : ZMod b) :
    HasDerivAt (fun t : ℝ => limitingDoublingBoundaryForce
      (polygonBoundaryPhasePath gamma b v t) j) (boundaryPolygonShapeOperator b v j) 0 := by
  classical
  have hj (k : ZMod b) (hk : k ∈ Finset.univ.erase j) :
      HasDerivAt (fun t : ℝ => deriv boundaryStarKernel
        ((regularPolygonPhase b j+t*v j)-(regularPolygonPhase b k+t*v k)))
        (boundaryPolygonShapeWeight b j k*(v j-v k)) 0 := by
    have hn : j ≠ k := Ne.symm (Finset.ne_of_mem_erase hk)
    have hd : DifferentiableAt ℝ (deriv boundaryStarKernel)
        (regularPolygonPhase b j-regularPolygonPhase b k) :=
      ((regularPolygon_boundary_interaction_smooth b j k hn).derivWithin
        (m := 1) (by simp)).differentiableAt (by norm_num)
    have hi : HasDerivAt (fun t : ℝ =>
        (regularPolygonPhase b j+t*v j)-(regularPolygonPhase b k+t*v k)) (v j-v k) 0 := by
      convert! ((hasDerivAt_const (0 : ℝ) (regularPolygonPhase b j)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v j))).sub
        ((hasDerivAt_const (0 : ℝ) (regularPolygonPhase b k)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v k))) using 1 <;> simp
    have hd' : HasDerivAt (deriv boundaryStarKernel)
        (boundaryPolygonShapeWeight b j k)
        ((regularPolygonPhase b j+0*v j)-(regularPolygonPhase b k+0*v k)) := by
      simpa only [zero_mul, add_zero, boundaryPolygonShapeWeight] using hd.hasDerivAt
    convert! hd'.comp 0 hi using 1
  have hs := HasDerivAt.sum hj
  have he : (∑ k ∈ Finset.univ.erase j, boundaryPolygonShapeWeight b j k*(v j-v k)) =
      boundaryPolygonShapeOperator b v j := by
    change _ = ∑ k, boundaryPolygonShapeWeight b j k*(v j-v k)
    simpa using Finset.sum_erase_add Finset.univ
      (fun k => boundaryPolygonShapeWeight b j k*(v j-v k)) (Finset.mem_univ j)
  rw [he] at hs
  convert! hs using 1
  funext t
  simpa only [Finset.sum_apply] using polygonBoundaryPhasePath_force gamma b v t j


end SteklovLean.Realization.Finite



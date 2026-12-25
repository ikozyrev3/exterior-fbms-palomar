module

public import SteklovLean.Realization.Finite.BoundaryShapeKernel

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

theorem boundaryStarKernel_second_even (theta : ℝ) :
    deriv (deriv boundaryStarKernel) (-theta) = deriv (deriv boundaryStarKernel) theta := by
  have he : (fun x : ℝ => deriv boundaryStarKernel (-x)) =
      (fun x : ℝ => -deriv boundaryStarKernel x) := funext boundaryStarKernel_deriv_neg
  have hd := congrArg (fun f : ℝ → ℝ => deriv f theta) he
  rw [deriv_comp_neg] at hd
  have hn : deriv (fun x : ℝ => -deriv boundaryStarKernel x) theta =
      -deriv (deriv boundaryStarKernel) theta := by
    convert! (deriv.neg (f := deriv boundaryStarKernel) (x := theta)) using 1
  rw [hn] at hd
  linarith

/-- Actual source coefficient reflection, derived from the original kernel. -/
theorem boundaryPolygonShapeWeight_reflection (n : ℕ) [NeZero n] (i k : ZMod n) :
    boundaryPolygonShapeWeight n (-i) (-k) = boundaryPolygonShapeWeight n i k := by
  unfold boundaryPolygonShapeWeight
  have ha : ((regularPolygonPhase n (-i)-regularPolygonPhase n (-k) : ℝ) : Real.Angle) =
      ((-(regularPolygonPhase n i-regularPolygonPhase n k) : ℝ) : Real.Angle) := by
    have h (j : ZMod n) : (regularPolygonPhase n (-j) : Real.Angle) =
        -(regularPolygonPhase n j : Real.Angle) := regularPolygonPhase_neg n j
    rw [Real.Angle.coe_sub, Real.Angle.coe_neg, Real.Angle.coe_sub, h i, h k]
    abel
  rw [boundaryStarKernel_second_eq_of_coe_eq _ _ ha, boundaryStarKernel_second_even]

/-- The ORIGINAL operator preserves odd reflection variations, by reindexing
its actual native coefficient sum. -/
theorem boundaryPolygonShapeOperator_reflection (n : ℕ) [NeZero n]
    (v : ZMod n → ℝ) (hv : ∀ i, v (-i) = -v i) (i : ZMod n) :
    boundaryPolygonShapeOperator n v (-i) = -boundaryPolygonShapeOperator n v i := by
  change (∑ k, boundaryPolygonShapeWeight n (-i) k*(v (-i)-v k)) =
    -(∑ k, boundaryPolygonShapeWeight n i k*(v i-v k))
  rw [← Equiv.sum_comp (Equiv.neg (ZMod n))
    (fun k => boundaryPolygonShapeWeight n (-i) k*(v (-i)-v k))]
  simp only [Equiv.neg_apply, boundaryPolygonShapeWeight_reflection, hv]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The original real vector space of infinitesimal reflected boundary phases. -/
def ReflectedBoundaryPhases (n : ℕ) [NeZero n] : Submodule ℝ (ZMod n → ℝ) where
  carrier := {v | ∀ i, v (-i) = -v i}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro v w hv hw i
    change v (-i)+w (-i) = -(v i+w i)
    rw [hv i, hw i, neg_add]
  smul_mem' := by
    intro a v hv i
    change a*v (-i) = -(a*v i)
    rw [hv i, mul_neg]

/-- The actual boundary shape derivative restricted to its original reflected
input and output space. Preservation is a theorem, not an assumed field. -/
def reflectedBoundaryShapeOperator (n : ℕ) [NeZero n] :
    ReflectedBoundaryPhases n →ₗ[ℝ] ReflectedBoundaryPhases n :=
  (boundaryPolygonShapeOperator n).restrict (fun v hv =>
    boundaryPolygonShapeOperator_reflection n v hv)

theorem reflectedBoundaryShapeOperator_injective (n : ℕ) [NeZero n] :
    Function.Injective (reflectedBoundaryShapeOperator n) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  have hh : boundaryPolygonShapeOperator n v.1 = 0 := congrArg Subtype.val hv
  have hz := boundaryPolygonShapeOperator_reflected_kernel_zero n v.1 v.2 hh
  exact Subtype.ext hz

/-- Bijectivity on the EXACT reflected phase space, including its zero-dimensional
cases n=1,2. This uses finite dimensionality of the original function space. -/
theorem reflectedBoundaryShapeOperator_bijective (n : ℕ) [NeZero n] :
    Function.Bijective (reflectedBoundaryShapeOperator n) :=
  ⟨reflectedBoundaryShapeOperator_injective n,
    LinearMap.injective_iff_surjective.mp (reflectedBoundaryShapeOperator_injective n)⟩

/-- The inverse is of the proved original derivative, not a model operator. -/
def reflectedBoundaryShapeEquiv (n : ℕ) [NeZero n] :
    ReflectedBoundaryPhases n ≃ₗ[ℝ] ReflectedBoundaryPhases n :=
  LinearEquiv.ofBijective (reflectedBoundaryShapeOperator n)
    (reflectedBoundaryShapeOperator_bijective n)


end SteklovLean.Realization.Finite



module

public import SteklovLean.Realization.Finite.StackingKernelCurvature

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Original c=4/5 cross-interface curvature at native centres. -/
def stackingCrossWeight {I J : Type*} (v : I → Real.Angle) (w : J → Real.Angle)
    (i : J) (k : I) : ℝ :=
  deriv (deriv (boundaryArticleKernel (4/5)))
    (Real.Angle.toReal (w i)-Real.Angle.toReal (v k))

/-- Literal later-interface q=0 normalized source force. Both preceding
and current native phases vary, with the source factor -1/2 retained. -/
def stackingNextJointForce {I J : Type*} [Fintype I]
    (v : I → Real.Angle) (w : J → Real.Angle) (p : (I → ℝ) × (J → ℝ)) (i : J) : ℝ :=
  (-1/2 : ℝ) * ∑ k, deriv (boundaryArticleKernel (4/5))
    ((Real.Angle.toReal (w i)+p.2 i)-(Real.Angle.toReal (v k)+p.1 k))

/-- Actual cross-interface derivative; its two coordinate groups explicitly
record the below-diagonal coupling and the current-interface diagonal. -/
def stackingNextJointDerivative {I J : Type*} [Fintype I] [Fintype J]
    (v : I → Real.Angle) (w : J → Real.Angle) :
    ((I → ℝ) × (J → ℝ)) →L[ℝ] (J → ℝ) :=
  ContinuousLinearMap.pi (fun i => (-1/2 : ℝ) • ∑ k, stackingCrossWeight v w i k •
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ))-
      (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ))))

theorem stackingNextJointForce_hasFDerivAt {I J : Type*} [Fintype I] [Fintype J]
    (v : I → Real.Angle) (w : J → Real.Angle) (hsep : ∀ i k, w i ≠ v k) :
    HasFDerivAt (stackingNextJointForce v w) (stackingNextJointDerivative v w) 0 := by
  classical
  apply hasFDerivAt_pi.mpr
  intro i
  unfold stackingNextJointForce
  have hsum : HasFDerivAt (fun p : (I → ℝ) × (J → ℝ) =>
      ∑ k, deriv (boundaryArticleKernel (4/5))
        ((Real.Angle.toReal (w i)+p.2 i)-(Real.Angle.toReal (v k)+p.1 k)))
      (∑ k, stackingCrossWeight v w i k •
        ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ))-
          (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ)))) 0 := by
    apply HasFDerivAt.fun_sum
    intro k hk
    let A : ((I → ℝ) × (J → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ))
    let B : ((I → ℝ) × (J → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ))
    have hne : ((Real.Angle.toReal (w i)-Real.Angle.toReal (v k) : ℝ) : Real.Angle) ≠ 0 := by
      rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
      exact sub_ne_zero.mpr (hsep i k)
    have hs := (boundaryArticleKernel_contDiffAt_native
      (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) hne).derivWithin (m := ∞) (by simp)
    have hd := (hs.differentiableAt (by simp)).hasDerivAt
    have hi := ((A.hasFDerivAt (x := 0)).const_add (Real.Angle.toReal (w i))).sub
      ((B.hasFDerivAt (x := 0)).const_add (Real.Angle.toReal (v k)))
    have hd' : HasDerivAt (deriv (boundaryArticleKernel (4/5)))
        (stackingCrossWeight v w i k)
        ((Real.Angle.toReal (w i)+A 0)-(Real.Angle.toReal (v k)+B 0)) := by
      simpa only [map_zero,add_zero,stackingCrossWeight] using hd
    exact hd'.comp_hasFDerivAt 0 hi
  convert! hsum.const_smul (-1/2 : ℝ) using 1

/-- Actual diagonal slope, including the source normalization -1/2. -/
def stackingNextDiagonal {I J : Type*} [Fintype I]
    (v : I → Real.Angle) (w : J → Real.Angle) (i : J) : ℝ :=
  (-1/2 : ℝ) * ∑ k, stackingCrossWeight v w i k

theorem stackingNextDiagonal_pos {I J : Type*} [Fintype I] [Nonempty I]
    (v : I → Real.Angle) (w : J → Real.Angle) (hsep : ∀ i k, w i ≠ v k) (i : J) :
    0 < stackingNextDiagonal v w i := by
  have hh := stacking_preceding_force_slope_neg v (w i) (hsep i)
  change 0 < (-1/2 : ℝ) * _
  exact mul_pos_of_neg_of_neg (by norm_num) hh

/-- Restricting the genuine joint derivative to current phase velocities
is exactly a diagonal map, with no cross-current couplings. -/
theorem stackingNextJointDerivative_current {I J : Type*} [Fintype I] [Fintype J]
    (v : I → Real.Angle) (w : J → Real.Angle) (y : J → ℝ) (i : J) :
    stackingNextJointDerivative v w (0,y) i = stackingNextDiagonal v w i * y i := by
  simp [stackingNextJointDerivative,stackingNextDiagonal,← Finset.sum_mul,mul_assoc]

/-- The original normalized current-interface diagonal block. -/
def stackingNextCurrentDerivative {I J : Type*} [Fintype I] [Fintype J]
    (v : I → Real.Angle) (w : J → Real.Angle) : (J → ℝ) →L[ℝ] (J → ℝ) :=
  (stackingNextJointDerivative v w).comp (ContinuousLinearMap.inr ℝ (I → ℝ) (J → ℝ))

theorem stackingNextCurrentDerivative_bijective {I J : Type*}
    [Fintype I] [Nonempty I] [Fintype J]
    (v : I → Real.Angle) (w : J → Real.Angle) (hsep : ∀ i k, w i ≠ v k) :
    Function.Bijective (stackingNextCurrentDerivative v w) := by
  classical
  have he (y : J → ℝ) (i : J) :
      stackingNextCurrentDerivative v w y i = stackingNextDiagonal v w i * y i :=
    stackingNextJointDerivative_current v w y i
  constructor
  · intro x y h
    funext i
    have hh := congrFun h i
    rw [he,he] at hh
    exact mul_left_cancel₀ (stackingNextDiagonal_pos v w hsep i).ne' hh
  · intro f
    refine ⟨fun i => f i / stackingNextDiagonal v w i, ?_⟩
    funext i
    rw [he]
    exact mul_div_cancel₀ _ (stackingNextDiagonal_pos v w hsep i).ne'


/-- Actual joint infinite smoothness follows from separation of original
adjacent centres; no nonadjacent-interface separation is required. -/
theorem stackingNextJointForce_contDiffAt {I J : Type*} [Fintype I] [Fintype J]
    (v : I → Real.Angle) (w : J → Real.Angle) (hsep : ∀ i k, w i ≠ v k) :
    ContDiffAt ℝ ∞ (stackingNextJointForce v w) 0 := by
  classical
  apply contDiffAt_pi.mpr
  intro i
  unfold stackingNextJointForce
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro k hk
  let A : ((I → ℝ) × (J → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ))
  let B : ((I → ℝ) × (J → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ))
  have hne : ((Real.Angle.toReal (w i)-Real.Angle.toReal (v k) : ℝ) : Real.Angle) ≠ 0 := by
    rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
    exact sub_ne_zero.mpr (hsep i k)
  have hs := (boundaryArticleKernel_contDiffAt_native
    (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) hne).derivWithin (m := ∞) (by simp)
  have hi : ContDiff ℝ ∞ (fun p =>
      (Real.Angle.toReal (w i)+A p)-(Real.Angle.toReal (v k)+B p)) :=
    (contDiff_const.add A.contDiff).sub (contDiff_const.add B.contDiff)
  have hs' : ContDiffAt ℝ ∞ (deriv (boundaryArticleKernel (4/5)))
      ((Real.Angle.toReal (w i)+A 0)-(Real.Angle.toReal (v k)+B 0)) := by
    simpa only [map_zero,add_zero] using hs
  exact hs'.comp 0 hi.contDiffAt

end SteklovLean.Realization.Finite



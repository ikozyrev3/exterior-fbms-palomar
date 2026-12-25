module

public import SteklovLean.Realization.Finite.StackingFiniteForce

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Original-kernel finite sum smoothness in arbitrary real linear charts.
The only permitted singular term is identically constant with equal charts. -/
theorem stackingKernelSum_contDiffAt {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype I] (a : ℝ) (b : I → ℝ)
    (A : E →L[ℝ] ℝ) (B : I → E →L[ℝ] ℝ)
    (h : ∀ k, (a=b k ∧ A=B k) ∨ ((a-b k : ℝ) : Real.Angle) ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => ∑ k, deriv (boundaryArticleKernel (4/5))
      ((a+A x)-(b k+B k x))) 0 := by
  classical
  apply ContDiffAt.sum
  intro k hk
  rcases h k with ⟨ha,hA⟩ | hne
  · simp only [ha,hA,sub_self]
    exact contDiffAt_const
  · have hs := (boundaryArticleKernel_contDiffAt_native
      (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) hne).derivWithin (m := ∞) (by simp)
    have hi : ContDiff ℝ ∞ (fun x => (a+A x)-(b k+B k x)) :=
      (contDiff_const.add A.contDiff).sub (contDiff_const.add (B k).contDiff)
    have hs' : ContDiffAt ℝ ∞ (deriv (boundaryArticleKernel (4/5)))
        ((a+A 0)-(b k+B k 0)) := by simpa only [map_zero,add_zero] using hs
    exact hs'.comp 0 hi.contDiffAt

/-- Literal original self-interaction sum; its diagonal term is constant. -/
def stackingFiniteSelfInteraction (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (x : (i : Fin (m+1)) → Fin (n i.val+1) → ℝ)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) : ℝ :=
  ∑ k, deriv (boundaryArticleKernel (4/5))
    ((Real.Angle.toReal (v i.val j)+x i j)-(Real.Angle.toReal (v i.val k)+x i k))

/-- Literal interaction with the next interface; zero beyond the last
interface, so no nonexistent endpoint poles enter the finite source map. -/
def stackingFiniteNextInteraction (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (x : (i : Fin (m+1)) → Fin (n i.val+1) → ℝ)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) : ℝ :=
  if h : i.val+1<m+1 then
    ∑ k, deriv (boundaryArticleKernel (4/5))
      ((Real.Angle.toReal (v i.val j)+x i j)-
        (Real.Angle.toReal (v (i.val+1) k)+x ⟨i.val+1,h⟩ k))
  else 0

/-- The exact positive-ratio phase corrections in the source normalization.
Only the omitted equation is removed later by the gauge projection. -/
def stackingFiniteRatioCorrection (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (p : ℝ × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ))
    (i : Fin (m+1)) (j : Fin (n i.val+1)) : ℝ :=
  if i=0 then -(p.1/2)*stackingFiniteNextInteraction n m v p.2 i j
  else p.1*stackingFiniteSelfInteraction n m v p.2 i j-
    (p.1^2/2)*stackingFiniteNextInteraction n m v p.2 i j

/-- Actual finite q-dependent force map. First-interface consistency is
v(0)=the literal polygon, as in the constructed source configuration. -/
def stackingFiniteRatioAmbientForce (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (p : ℝ × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)) :=
  stackingFiniteAmbientForce n m v p.2+stackingFiniteRatioCorrection n m v p

/-- Exact finite source ratio-force map on the original gauge-fixed space. -/
def stackingFiniteRatioForce (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (p : ℝ × StackingFinitePhases n m) : StackingFinitePhases n m :=
  stackingFiniteGaugeProjection n m (stackingFiniteRatioAmbientForce n m v (p.1,p.2.val))

theorem stackingFiniteRatioCorrection_zero (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (x : (i : Fin (m+1)) → Fin (n i.val+1) → ℝ) :
    stackingFiniteRatioCorrection n m v (0,x) = 0 := by
  funext i j
  simp [stackingFiniteRatioCorrection]

theorem stackingFiniteRatioForce_zero_ratio (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (x : StackingFinitePhases n m) :
    stackingFiniteRatioForce n m v (0,x) = stackingFiniteForce n m v x := by
  simp [stackingFiniteRatioForce,stackingFiniteRatioAmbientForce,
    stackingFiniteRatioCorrection_zero,stackingFiniteForce]

/-- Self interactions are genuinely smooth at distinct original native
centres, with no smoothness assumption at the constant diagonal pole. -/
theorem stackingFiniteSelfInteraction_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) =>
      stackingFiniteSelfInteraction n m v p.2 i j) 0 := by
  classical
  let P : (ℝ × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)) →L[ℝ]
      ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) := ContinuousLinearMap.snd _ _ _
  let A (k : Fin (n i.val+1)) := (ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.proj i).comp P)
  apply stackingKernelSum_contDiffAt (Real.Angle.toReal (v i.val j))
    (fun k => Real.Angle.toReal (v i.val k)) (A j) A
  intro k
  by_cases hjk : j=k
  · exact Or.inl ⟨by rw [hjk],by rw [hjk]⟩
  · apply Or.inr
    rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
    exact sub_ne_zero.mpr (fun h => hjk (hinj i.val h))

/-- Only adjacent native separation is needed for the next-interface sum. -/
theorem stackingFiniteNextInteraction_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hsep : ∀ i j k, v (i+1) j ≠ v i k)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) =>
      stackingFiniteNextInteraction n m v p.2 i j) 0 := by
  classical
  unfold stackingFiniteNextInteraction
  split_ifs with h
  · let P : (ℝ × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)) →L[ℝ]
        ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) := ContinuousLinearMap.snd _ _ _
    let A := (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp P)
    let B (k : Fin (n (i.val+1)+1)) := (ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.proj (⟨i.val+1,h⟩ : Fin (m+1))).comp P)
    apply stackingKernelSum_contDiffAt (Real.Angle.toReal (v i.val j))
      (fun k => Real.Angle.toReal (v (i.val+1) k)) A B
    intro k
    apply Or.inr
    rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
    exact sub_ne_zero.mpr (Ne.symm (hsep i.val k j))
  · exact contDiffAt_const

theorem stackingFiniteRatioCorrection_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ContDiffAt ℝ ∞ (stackingFiniteRatioCorrection n m v) 0 := by
  classical
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  unfold stackingFiniteRatioCorrection
  split_ifs
  · exact (contDiffAt_fst.div_const 2).neg.mul
      (stackingFiniteNextInteraction_contDiffAt n m v hsep i j)
  · exact (contDiffAt_fst.mul (stackingFiniteSelfInteraction_contDiffAt n m v hinj i j)).sub
      (((contDiffAt_fst.pow 2).div_const 2).mul
        (stackingFiniteNextInteraction_contDiffAt n m v hsep i j))

theorem stackingFiniteRatioAmbientForce_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ContDiffAt ℝ ∞ (stackingFiniteRatioAmbientForce n m v) 0 := by
  have hd : ContDiffAt ℝ ∞ (stackingFiniteAmbientForce n m v)
      ((0 : ℝ × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)).2) :=
    stackingFiniteAmbientForce_contDiffAt n m v hsep
  exact (hd.comp 0 contDiffAt_snd).add
    (stackingFiniteRatioCorrection_contDiffAt n m v hinj hsep)

/-- Genuine joint smoothness in ratio and ALL source free phases near
zero ratio; the finite endpoints and constant self terms are included. -/
theorem stackingFiniteRatioForce_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (hinj : ∀ i, Function.Injective (v i))
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ContDiffAt ℝ ∞ (stackingFiniteRatioForce n m v) 0 := by
  let P := (stackingFiniteGaugeProjection n m).toContinuousLinearMap
  let T : (ℝ × StackingFinitePhases n m) →L[ℝ]
      (ℝ × ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ)) :=
    (ContinuousLinearMap.fst _ _ _).prod
      ((StackingFinitePhases n m).subtypeL.comp (ContinuousLinearMap.snd _ _ _))
  have hd : ContDiffAt ℝ ∞ (stackingFiniteRatioAmbientForce n m v) (T 0) := by
    simpa only [map_zero] using stackingFiniteRatioAmbientForce_contDiffAt n m v hinj hsep
  exact P.contDiff.contDiffAt.comp 0 (hd.comp 0 T.contDiff.contDiffAt)

/-- The phase partial derivative of the genuine ratio-force map at q=0
is the already proved complete native continuous linear equivalence. -/
theorem stackingFiniteRatioForce_phase_hasFDerivAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    HasFDerivAt (fun x => stackingFiniteRatioForce n m v (0,x))
      (stackingFinitePhaseEquiv n m v hsep).toContinuousLinearMap 0 := by
  have he : (fun x => stackingFiniteRatioForce n m v (0,x)) = stackingFiniteForce n m v :=
    funext (stackingFiniteRatioForce_zero_ratio n m v)
  rw [he]
  exact stackingFiniteForce_hasFDerivAt n m v hsep

end SteklovLean.Realization.Finite



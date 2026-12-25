module

public import SteklovLean.Realization.Finite.StackingFiniteJacobian

@[expose] public section

noncomputable section
open scoped BigOperators ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Full finite q=0 source force in real phase coordinates. The first
interface is the literal regular polygon, and the later interfaces use v.
For one consistent native base configuration v(0) must equal that polygon.
The first equation is omitted; its output coordinate is set to zero. -/
def stackingFiniteAmbientForce (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (x : (i : Fin (m+1)) → Fin (n i.val+1) → ℝ)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) : ℝ :=
  if hi : i=0 then
    if j=0 then 0 else
      ∑ k, deriv (boundaryArticleKernel (4/5))
        ((Real.Angle.toReal (stackingFirstPolygon (n i.val+1) j)+x i j)-
          (Real.Angle.toReal (stackingFirstPolygon (n i.val+1) k)+x i k))
  else stackingNextJointForce (v (i.val-1)) (v i.val)
    (x ⟨i.val-1,by omega⟩,x i) j

/-- Full Frechet identification of the assembled finite coefficient
operator with the original finite q=0 force map. -/
theorem stackingFiniteAmbientForce_hasFDerivAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    HasFDerivAt (stackingFiniteAmbientForce n m v)
      (stackingFiniteAmbientDerivative n m v) 0 := by
  classical
  let P (i : Fin (m+1)) :
      ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) →L[ℝ] (Fin (n i.val+1) → ℝ) :=
    ContinuousLinearMap.proj i
  apply hasFDerivAt_pi.mpr
  intro i
  by_cases hi : i=0
  · simp only [dif_pos hi]
    apply hasFDerivAt_pi.mpr
    intro j
    by_cases hj : j=0
    · simpa only [stackingFiniteAmbientForce,stackingFiniteAmbientDerivative,
        dif_pos hi,if_pos hj,ContinuousLinearMap.pi_apply] using
        (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ)
          (0 : (i : Fin (m+1)) → Fin (n i.val+1) → ℝ))
    · simp only [stackingFiniteAmbientForce,stackingFiniteAmbientDerivative,
        dif_pos hi,if_neg hj,ContinuousLinearMap.pi_apply]
      apply HasFDerivAt.fun_sum
      intro k hk
      by_cases hjk : j=k
      · subst k
        simpa only [sub_self,smul_zero] using
          (hasFDerivAt_const (𝕜 := ℝ) (deriv (boundaryArticleKernel (4/5)) 0)
            (0 : (i : Fin (m+1)) → Fin (n i.val+1) → ℝ))
      · let A := (ContinuousLinearMap.proj j).comp (P i)
        let B := (ContinuousLinearMap.proj k).comp (P i)
        have hne : ((Real.Angle.toReal (stackingFirstPolygon (n i.val+1) j)-
            Real.Angle.toReal (stackingFirstPolygon (n i.val+1) k) : ℝ) : Real.Angle) ≠ 0 := by
          rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
          exact sub_ne_zero.mpr (fun h => hjk (stackingFirstPolygon_injective _ h))
        have hs := (boundaryArticleKernel_contDiffAt_native
          (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) hne).derivWithin (m := ∞) (by simp)
        have hd := (hs.differentiableAt (by simp)).hasDerivAt
        have hin := ((A.hasFDerivAt (x := 0)).const_add
          (Real.Angle.toReal (stackingFirstPolygon (n i.val+1) j))).sub
          ((B.hasFDerivAt (x := 0)).const_add
            (Real.Angle.toReal (stackingFirstPolygon (n i.val+1) k)))
        have hd' : HasDerivAt (deriv (boundaryArticleKernel (4/5)))
            (stackingFirstPhaseWeight (n i.val+1) j k)
            ((Real.Angle.toReal (stackingFirstPolygon (n i.val+1) j)+A 0)-
              (Real.Angle.toReal (stackingFirstPolygon (n i.val+1) k)+B 0)) := by
          simpa only [map_zero,add_zero,stackingFirstPhaseWeight] using hd
        exact hd'.comp_hasFDerivAt 0 hin
  · let p : Fin (m+1) := ⟨i.val-1,by omega⟩
    have hs : ∀ j k, v i.val j ≠ v (i.val-1) k := by
      have he : i.val-1+1=i.val := by
        have hn : i.val ≠ 0 := by simpa using hi
        omega
      have hh := hsep (i.val-1)
      rw [he] at hh
      exact hh
    have hd := stackingNextJointForce_hasFDerivAt (v (i.val-1)) (v i.val) hs
    have hd' : HasFDerivAt (stackingNextJointForce (v (i.val-1)) (v i.val))
        (stackingNextJointDerivative (v (i.val-1)) (v i.val))
        (((P p).prod (P i)) 0) := by simpa only [map_zero] using hd
    convert! hd'.comp 0 ((P p).prod (P i)).hasFDerivAt using 1 <;>
      simp [stackingFiniteAmbientForce,stackingFiniteAmbientDerivative,hi,P,p]
    funext x j
    simp [stackingFiniteAmbientForce,hi,P,p]

/-- Linear projection onto the source phase gauge, replacing only the
fixed first coordinate by zero. -/
def stackingFiniteGaugeProjection (n : ℕ → ℕ) (m : ℕ) :
    ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) →ₗ[ℝ] StackingFinitePhases n m where
  toFun x := ⟨fun i j => if i=0 ∧ j=0 then 0 else x i j, by
    change (if (0 : Fin (m+1))=0 ∧ (0 : Fin (n 0+1))=0 then (0:ℝ) else x 0 0)=0
    simp⟩
  map_add' x y := by
    apply Subtype.ext
    funext i j
    by_cases h : i=0 ∧ j=0 <;> simp [h]
  map_smul' a x := by
    apply Subtype.ext
    funext i j
    by_cases h : i=0 ∧ j=0 <;> simp [h]

/-- The full original finite q=0 force map on exactly the gauge-fixed
source phase space; projection implements the one omitted equation. -/
def stackingFiniteForce (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (x : StackingFinitePhases n m) : StackingFinitePhases n m :=
  stackingFiniteGaugeProjection n m (stackingFiniteAmbientForce n m v x.1)

/-- Full Frechet derivative on the exact source gauge space is the proved
continuous linear equivalence, including every finite interface count. -/
theorem stackingFiniteForce_hasFDerivAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    HasFDerivAt (stackingFiniteForce n m v)
      (stackingFinitePhaseEquiv n m v hsep).toContinuousLinearMap 0 := by
  let P := (stackingFiniteGaugeProjection n m).toContinuousLinearMap
  let S := (StackingFinitePhases n m).subtypeL
  have hd : HasFDerivAt (stackingFiniteAmbientForce n m v)
      (stackingFiniteAmbientDerivative n m v) (S 0) := by
    simpa only [map_zero] using stackingFiniteAmbientForce_hasFDerivAt n m v hsep
  have hh := P.hasFDerivAt.comp 0 (hd.comp 0 S.hasFDerivAt)
  apply hh.congr_fderiv
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  funext i j
  by_cases hij : i=0 ∧ j=0
  · obtain ⟨hi,hj⟩ := hij
    subst i
    subst j
    simp [P,S,stackingFiniteGaugeProjection,stackingFinitePhaseEquiv,
      stackingFinitePhaseDerivative,stackingFiniteAmbientDerivative]
  · simp [P,S,stackingFiniteGaugeProjection,hij,stackingFinitePhaseEquiv,
      stackingFinitePhaseDerivative]

/-- Infinite smoothness of the complete finite source force near its
separated native q=0 configuration. -/
theorem stackingFiniteAmbientForce_contDiffAt (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hsep : ∀ i j k, v (i+1) j ≠ v i k) :
    ContDiffAt ℝ ∞ (stackingFiniteAmbientForce n m v) 0 := by
  classical
  let P (i : Fin (m+1)) :
      ((i : Fin (m+1)) → Fin (n i.val+1) → ℝ) →L[ℝ] (Fin (n i.val+1) → ℝ) :=
    ContinuousLinearMap.proj i
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i=0
  · apply contDiffAt_pi.mpr
    intro j
    simp only [stackingFiniteAmbientForce,dif_pos hi]
    by_cases hj : j=0
    · simp only [if_pos hj]
      exact contDiffAt_const
    · simp only [if_neg hj]
      apply ContDiffAt.sum
      intro k hk
      by_cases hjk : j=k
      · subst k
        simpa only [sub_self] using
          (contDiffAt_const (𝕜 := ℝ) (n := ∞)
            (c := deriv (boundaryArticleKernel (4/5)) 0)
            (x := (0 : (i : Fin (m+1)) → Fin (n i.val+1) → ℝ)))
      · let A := (ContinuousLinearMap.proj j).comp (P i)
        let B := (ContinuousLinearMap.proj k).comp (P i)
        have hne : ((Real.Angle.toReal (stackingFirstPolygon (n i.val+1) j)-
            Real.Angle.toReal (stackingFirstPolygon (n i.val+1) k) : ℝ) : Real.Angle) ≠ 0 := by
          rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
          exact sub_ne_zero.mpr (fun h => hjk (stackingFirstPolygon_injective _ h))
        have hs := (boundaryArticleKernel_contDiffAt_native
          (by norm_num : (0:ℝ)<4/5) (by norm_num : (4/5:ℝ)<1) hne).derivWithin (m := ∞) (by simp)
        have hin : ContDiff ℝ ∞ (fun x =>
            (Real.Angle.toReal (stackingFirstPolygon (n i.val+1) j)+A x)-
              (Real.Angle.toReal (stackingFirstPolygon (n i.val+1) k)+B x)) :=
          (contDiff_const.add A.contDiff).sub (contDiff_const.add B.contDiff)
        have hs' : ContDiffAt ℝ ∞ (deriv (boundaryArticleKernel (4/5)))
            ((Real.Angle.toReal (stackingFirstPolygon (n i.val+1) j)+A 0)-
              (Real.Angle.toReal (stackingFirstPolygon (n i.val+1) k)+B 0)) := by
          simpa only [map_zero,add_zero] using hs
        exact hs'.comp 0 hin.contDiffAt
  · let p : Fin (m+1) := ⟨i.val-1,by omega⟩
    have hs : ∀ j k, v i.val j ≠ v (i.val-1) k := by
      have he : i.val-1+1=i.val := by
        have hn : i.val ≠ 0 := by simpa using hi
        omega
      have hh := hsep (i.val-1)
      rw [he] at hh
      exact hh
    have hd := stackingNextJointForce_contDiffAt (v (i.val-1)) (v i.val) hs
    have hd' : ContDiffAt ℝ ∞ (stackingNextJointForce (v (i.val-1)) (v i.val))
        (((P p).prod (P i)) 0) := by simpa only [map_zero] using hd
    convert! hd'.comp 0 ((P p).prod (P i)).contDiff.contDiffAt using 1
    funext x j
    simp [stackingFiniteAmbientForce,hi,P,p]


/-- Genuine q=0 force equilibrium on the complete finite ambient family,
from the actual preceding-interface force sums. First block equilibrium
is the already proved literal original-kernel regular polygon theorem. -/
theorem stackingFiniteAmbientForce_zero (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hforce : ∀ i j, (∑ k, deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (v (i+1) j)-Real.Angle.toReal (v i k))) = 0) :
    stackingFiniteAmbientForce n m v 0 = 0 := by
  classical
  funext i j
  by_cases hi : i=0
  · by_cases hj : j=0
    · simp [stackingFiniteAmbientForce,hi,hj]
    · simpa [stackingFiniteAmbientForce,hi,hj] using
        stackingFirstPolygon_force_zero (n i.val+1) j
  · have he : i.val-1+1=i.val := by
      have hn : i.val ≠ 0 := by simpa using hi
      omega
    have hf := hforce (i.val-1)
    rw [he] at hf
    simp [stackingFiniteAmbientForce,hi,stackingNextJointForce,hf j]

theorem stackingFiniteForce_zero (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
    (hforce : ∀ i j, (∑ k, deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (v (i+1) j)-Real.Angle.toReal (v i k))) = 0) :
    stackingFiniteForce n m v 0 = 0 := by
  unfold stackingFiniteForce
  rw [show (0 : StackingFinitePhases n m).val = 0 from rfl,
    stackingFiniteAmbientForce_zero n m v hforce,map_zero]


end SteklovLean.Realization.Finite



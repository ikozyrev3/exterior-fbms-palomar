module

public import SteklovLean.Realization.Finite.StackingForceFormula
public import SteklovLean.Realization.Finite.StackingWeightedForce

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false


/-- Changing real representatives preserves actual original kernel forces. -/
theorem stackingKernel_deriv_real_lifts (a b : ℝ) :
    deriv (boundaryArticleKernel (4/5))
      (Real.Angle.toReal (a : Real.Angle)-Real.Angle.toReal (b : Real.Angle)) =
      deriv (boundaryArticleKernel (4/5)) (a-b) := by
  apply boundaryArticleKernel_deriv_eq_of_coe_eq
  simp only [Real.Angle.coe_sub,Real.Angle.coe_toReal]

/-- Exact ORIGINAL native force in arbitrary original real lifts, using
full self sum whose diagonal is proved zero, not a singular derivative
smoothness assumption. -/
theorem stackingForce_eq_real_lifts (ell : ℕ) (n : ℕ → ℕ)
    (theta waist : (i : ℕ) → Fin (n i) → ℝ) (alpha : ℕ → ℝ)
    (i : ℕ) (j : Fin (n i)) (hi : 0 < i ∧ i < ell)
    (hself : ∀ k, k ≠ j → (theta i j : Real.Angle) ≠ (theta i k : Real.Angle))
    (hprev : 0 < i-1 ∧ i-1 < ell → ∀ k,
      (theta i j : Real.Angle) ≠ (theta (i-1) k : Real.Angle))
    (hnext : 0 < i+1 ∧ i+1 < ell → ∀ k,
      (theta i j : Real.Angle) ≠ (theta (i+1) k : Real.Angle)) :
    stackingForce ell n (fun r k => (theta r k : Real.Angle)) waist alpha i j =
      ((∑ k, waist i k*deriv (boundaryArticleKernel (4/5)) (theta i j-theta i k))-
        ((if 0 < i-1 ∧ i-1 < ell then ∑ k, waist (i-1) k*
          deriv (boundaryArticleKernel (4/5)) (theta i j-theta (i-1) k) else 0)+
         (if 0 < i+1 ∧ i+1 < ell then ∑ k, waist (i+1) k*
          deriv (boundaryArticleKernel (4/5)) (theta i j-theta (i+1) k) else 0))/2)/waist i j := by
  classical
  have hh := stackingForce_eq_kernel ell n (fun r k => (theta r k : Real.Angle))
    waist alpha i j hi hself hprev hnext
  simp_rw [stackingKernel_deriv_real_lifts] at hh
  have he := Finset.sum_erase_add Finset.univ
    (fun k => waist i k*deriv (boundaryArticleKernel (4/5)) (theta i j-theta i k)) (Finset.mem_univ j)
  simp only [sub_self,stackingKernel_deriv_zero,mul_zero,add_zero] at he
  rw [he] at hh
  exact hh

/-- Literal source native angle on the geometric one-based interface
indices, with exactly the already constructed normalized local chart. -/
def stackingPhysicalAngle (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (r : ℕ) (k : Fin (stackingHeightSourceCount n r)) : Real.Angle :=
  (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) r k
    (stackingNormalizedHeightEmbedding n m v p) : Real.Angle)

/-- ORIGINAL physical waists tau*q^(r-1)*exp(d*xi_rk), on original source
indices. The exponential factor remains positive for all finite data. -/
def stackingPhysicalWaist (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ)
    (p : StackingNormalizedHeightInput n m) (r : ℕ) (k : Fin (stackingHeightSourceCount n r)) : ℝ :=
  tau*(q^(r-1)*Real.exp (p.1*stackingHeightChartXi (stackingHeightSourceCount n) (m+2) r k
    (stackingNormalizedHeightEmbedding n m v p)))

/-- Exact coordinate, rather than only its zero-sum constraint. -/
theorem stackingPhysicalXi_active (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    stackingHeightChartXi (stackingHeightSourceCount n) (m+2) (i.val+1) j
      (stackingNormalizedHeightEmbedding n m v p) = (p.2.2 i).2.val j := by
  have hi : i.val+1 < m+2 := by have := i.isLt; omega
  have hpos : (0 : Fin (m+3)) < ⟨i.val+1,by omega⟩ := by change 0 < i.val+1; omega
  simp [stackingHeightChartXi,stackingNormalizedHeightEmbedding,stackingHeightSourceCount,hi,hpos,
    show i.val+1 < m+2+1 by omega]

theorem stackingPhysicalAngle_active (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (p : StackingNormalizedHeightInput n m)
    (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    stackingPhysicalAngle n m v p (i.val+1) j = stackingShiftedPhase n m v p.2.1 i j :=
  stackingNormalizedHeightEmbedding_native_angle n m v p i j

theorem stackingPhysicalWaist_active (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ)
    (p : StackingNormalizedHeightInput n m) (i : Fin (m+1)) (j : Fin (n i.val+1)) :
    stackingPhysicalWaist n m v q tau p (i.val+1) j =
      tau*(q^i.val*stackingForceWaistFactor n m i j p) := by
  simp only [stackingPhysicalWaist,stackingPhysicalXi_active,stackingForceWaistFactor,Nat.add_sub_cancel_right]

theorem stackingPhysicalWaist_ne_zero (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (hq : q ≠ 0) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (r : ℕ) (k : Fin (stackingHeightSourceCount n r)) :
    stackingPhysicalWaist n m v q tau p r k ≠ 0 :=
  mul_ne_zero ht (mul_ne_zero (pow_ne_zero _ hq) (Real.exp_ne_zero _))

/-- Exact native physical interaction sum at ANY pair of active source
interfaces. This is the actual field numerator in original real lifts,
with common tau and q-profile factored by a proved finite sum identity. -/
theorem stackingPhysicalInteraction_eq (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ)
    (p : StackingNormalizedHeightInput n m) (i r : Fin (m+1)) (j : Fin (n i.val+1)) :
    (∑ k : Fin (n r.val+1), stackingPhysicalWaist n m v q tau p (r.val+1) k *
      deriv (boundaryArticleKernel (4/5))
        (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (i.val+1) j
          (stackingNormalizedHeightEmbedding n m v p)-
         stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (r.val+1) k
          (stackingNormalizedHeightEmbedding n m v p))) =
      tau*q^r.val*stackingWeightedCrossForce n m v p i r j := by
  unfold stackingWeightedCrossForce
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [stackingPhysicalWaist_active,stackingNormalizedHeightEmbedding_angle,
    stackingNormalizedHeightEmbedding_angle]
  unfold stackingForceChartAngle
  ring

/-- Exact physical/native force numerator at an active bridge, BEFORE
simplifying q powers or translating neighbour indices. All original
self/adjacent field data and the original force are retained. -/
theorem stackingPhysicalForce_eq_lifted_profile (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ)
    (p : StackingNormalizedHeightInput n m) (alpha : ℕ → ℝ)
    (i : Fin (m+1)) (j : Fin (n i.val+1))
    (hself : ∀ k, k ≠ j → stackingPhysicalAngle n m v p (i.val+1) j ≠
      stackingPhysicalAngle n m v p (i.val+1) k)
    (hprev : 0 < (i.val+1)-1 ∧ (i.val+1)-1 < m+2 → ∀ k,
      stackingPhysicalAngle n m v p (i.val+1) j ≠ stackingPhysicalAngle n m v p ((i.val+1)-1) k)
    (hnext : 0 < (i.val+1)+1 ∧ (i.val+1)+1 < m+2 → ∀ k,
      stackingPhysicalAngle n m v p (i.val+1) j ≠ stackingPhysicalAngle n m v p ((i.val+1)+1) k) :
    let theta := fun r k => stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) r k
      (stackingNormalizedHeightEmbedding n m v p)
    let a := stackingPhysicalWaist n m v q tau p
    stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p) a alpha (i.val+1) j =
      ((tau*q^i.val*stackingWeightedCrossForce n m v p i i j)-
        ((if 0 < (i.val+1)-1 ∧ (i.val+1)-1 < m+2 then ∑ k,
            a ((i.val+1)-1) k * deriv (boundaryArticleKernel (4/5)) (theta (i.val+1) j-theta ((i.val+1)-1) k)
          else 0)+
         (if 0 < (i.val+1)+1 ∧ (i.val+1)+1 < m+2 then ∑ k,
            a ((i.val+1)+1) k * deriv (boundaryArticleKernel (4/5)) (theta (i.val+1) j-theta ((i.val+1)+1) k)
          else 0))/2)/(tau*(q^i.val*stackingForceWaistFactor n m i j p)) := by
  dsimp only
  have hi : 0 < i.val+1 ∧ i.val+1 < m+2 := by have := i.isLt; omega
  have hh := stackingForce_eq_real_lifts (m+2) (stackingHeightSourceCount n)
    (fun r k => stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) r k
      (stackingNormalizedHeightEmbedding n m v p)) (stackingPhysicalWaist n m v q tau p) alpha
      (i.val+1) j hi hself hprev hnext
  let own : ℝ := ∑ k : Fin (n i.val+1), stackingPhysicalWaist n m v q tau p (i.val+1) k *
    deriv (boundaryArticleKernel (4/5))
      (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (i.val+1) j
        (stackingNormalizedHeightEmbedding n m v p)-
       stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (i.val+1) k
        (stackingNormalizedHeightEmbedding n m v p))
  have he : own = tau*q^i.val*stackingWeightedCrossForce n m v p i i j :=
    stackingPhysicalInteraction_eq n m v q tau p i i j
  change stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
    (stackingPhysicalWaist n m v q tau p) alpha (i.val+1) j = (own-_)/_ at hh
  rw [he,stackingPhysicalWaist_active] at hh
  exact hh

/-- First-interface coordinate numerator is EXACTLY the original native
physical force times its observation waist factor. No previous interface
is introduced; the last-interface case m=0 is included. -/
theorem stackingPhysicalForce_first_normalization (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (alpha : ℕ → ℝ) (j : Fin (n 0+1))
    (hself : ∀ k, k ≠ j → stackingPhysicalAngle n m v p 1 j ≠ stackingPhysicalAngle n m v p 1 k)
    (hnext : 0 < m → ∀ k, stackingPhysicalAngle n m v p 1 j ≠ stackingPhysicalAngle n m v p 2 k) :
    stackingWeightedForceAmbient n m v q p 0 j =
      stackingForceWaistFactor n m 0 j p *
        stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
          (stackingPhysicalWaist n m v q tau p) alpha 1 j := by
  classical
  have hp : 0 < (0+1)-1 ∧ (0+1)-1 < m+2 → ∀ k,
      stackingPhysicalAngle n m v p (0+1) j ≠ stackingPhysicalAngle n m v p ((0+1)-1) k := by
    intro h
    omega
  have hn : 0 < (0+1)+1 ∧ (0+1)+1 < m+2 → ∀ k,
      stackingPhysicalAngle n m v p (0+1) j ≠ stackingPhysicalAngle n m v p ((0+1)+1) k := by
    intro h
    exact hnext (by omega)
  have hF := stackingPhysicalForce_eq_lifted_profile n m v q tau p alpha 0 j hself hp hn
  dsimp only at hF
  have hb : stackingForceWaistFactor n m 0 j p ≠ 0 := Real.exp_ne_zero _
  by_cases hm : 0 < m
  · let r : Fin (m+1) := ⟨1,by omega⟩
    let S : ℝ := ∑ k : Fin (n 1+1), stackingPhysicalWaist n m v q tau p 2 k *
      deriv (boundaryArticleKernel (4/5))
        (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) 1 j
          (stackingNormalizedHeightEmbedding n m v p)-
         stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) 2 k
          (stackingNormalizedHeightEmbedding n m v p))
    have he : S = tau*q*stackingWeightedCrossForce n m v p 0 r j := by
      simpa only [r,Fin.val_zero,Fin.val_mk,zero_add,pow_one] using
        stackingPhysicalInteraction_eq n m v q tau p 0 r j
    simp only [Fin.val_zero,zero_add,pow_zero,mul_one,one_mul] at hF
    simp [hm] at hF
    change stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (stackingPhysicalWaist n m v q tau p) alpha 1 j =
        (tau*stackingWeightedCrossForce n m v p 0 0 j-S/2)/
          (tau*stackingForceWaistFactor n m 0 j p) at hF
    rw [he] at hF
    rw [hF]
    simp [stackingWeightedForceAmbient,stackingWeightedNextForce,hm,r]
    field_simp [ht,hb] <;> ring
  · simp [hm] at hF
    rw [hF]
    simp [stackingWeightedForceAmbient,stackingWeightedNextForce,hm]
    field_simp [ht,hb] <;> ring

/-- Every LATER coordinate force numerator is EXACTLY q times the actual
native force times the observation exponential waist factor. Adjacent
q powers and the final absent-neighbour case are proved, not assumed. -/
theorem stackingPhysicalForce_later_normalization (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (hq : q ≠ 0) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (alpha : ℕ → ℝ)
    (r : Fin m) (j : Fin (n r.succ.val+1))
    (hself : ∀ k, k ≠ j → stackingPhysicalAngle n m v p (r.succ.val+1) j ≠
      stackingPhysicalAngle n m v p (r.succ.val+1) k)
    (hprev : 0 < (r.succ.val+1)-1 ∧ (r.succ.val+1)-1 < m+2 → ∀ k,
      stackingPhysicalAngle n m v p (r.succ.val+1) j ≠ stackingPhysicalAngle n m v p ((r.succ.val+1)-1) k)
    (hnext : 0 < (r.succ.val+1)+1 ∧ (r.succ.val+1)+1 < m+2 → ∀ k,
      stackingPhysicalAngle n m v p (r.succ.val+1) j ≠ stackingPhysicalAngle n m v p ((r.succ.val+1)+1) k) :
    stackingWeightedForceAmbient n m v q p r.succ j =
      q*stackingForceWaistFactor n m r.succ j p *
        stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
          (stackingPhysicalWaist n m v q tau p) alpha (r.succ.val+1) j := by
  classical
  have hrs : r.succ.val = r.val+1 := rfl
  have hF := stackingPhysicalForce_eq_lifted_profile n m v q tau p alpha r.succ j hself hprev hnext
  dsimp only at hF
  have hb : stackingForceWaistFactor n m r.succ j p ≠ 0 := Real.exp_ne_zero _
  have hqp : q^r.val ≠ 0 := pow_ne_zero _ hq
  let P : ℝ := ∑ k : Fin (n r.val+1), stackingPhysicalWaist n m v q tau p (r.val+1) k *
    deriv (boundaryArticleKernel (4/5))
      (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (r.val+2) j
        (stackingNormalizedHeightEmbedding n m v p)-
       stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (r.val+1) k
        (stackingNormalizedHeightEmbedding n m v p))
  have heP := stackingPhysicalInteraction_eq n m v q tau p r.succ r.castSucc j
  change P = tau*q^r.val*stackingWeightedCrossForce n m v p r.succ r.castSucc j at heP
  have hpact : 0 < (r.succ.val+1)-1 ∧ (r.succ.val+1)-1 < m+2 := by have := r.isLt; omega
  by_cases hm : r.val+1 < m
  · let rn : Fin (m+1) := ⟨r.val+2,by omega⟩
    let N : ℝ := ∑ k : Fin (n (r.val+2)+1), stackingPhysicalWaist n m v q tau p (r.val+3) k *
      deriv (boundaryArticleKernel (4/5))
        (stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (r.val+2) j
          (stackingNormalizedHeightEmbedding n m v p)-
         stackingHeightChartAngle (stackingHeightSourceCount n) (m+2) (r.val+3) k
          (stackingNormalizedHeightEmbedding n m v p))
    have heN := stackingPhysicalInteraction_eq n m v q tau p r.succ rn j
    change N = tau*q^(r.val+2)*stackingWeightedCrossForce n m v p r.succ rn j at heN
    have hnact : 0 < (r.succ.val+1)+1 ∧ (r.succ.val+1)+1 < m+2 := by omega
    simp only [hpact,hnact,and_true,true_and,ite_true] at hF
    change stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (stackingPhysicalWaist n m v q tau p) alpha (r.succ.val+1) j =
        (tau*q^(r.val+1)*stackingWeightedCrossForce n m v p r.succ r.succ j-(P+N)/2)/
          (tau*(q^(r.val+1)*stackingForceWaistFactor n m r.succ j p)) at hF
    rw [heP,heN] at hF
    rw [hF]
    simp [stackingWeightedForceAmbient,stackingWeightedNextForce,hm,rn,pow_succ]
    field_simp [ht,hq,hqp,hb] <;> ring <;> rfl
  · have hnact : ¬(0 < (r.succ.val+1)+1 ∧ (r.succ.val+1)+1 < m+2) := by omega
    simp only [hpact,hnact,and_true,true_and,and_false,false_and,ite_true,ite_false,add_zero] at hF
    change stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
      (stackingPhysicalWaist n m v q tau p) alpha (r.succ.val+1) j =
        (tau*q^(r.val+1)*stackingWeightedCrossForce n m v p r.succ r.succ j-P/2)/
          (tau*(q^(r.val+1)*stackingForceWaistFactor n m r.succ j p)) at hF
    rw [heP] at hF
    rw [hF]
    simp [stackingWeightedForceAmbient,stackingWeightedNextForce,hm,pow_succ]
    field_simp [ht,hq,hqp,hb] <;> ring <;> rfl

/-- Uniform exact adapter at EVERY active source interface. The source
normalization is one on the first interface and q on all later ones. -/
theorem stackingPhysicalForce_normalization (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (hq : q ≠ 0) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (alpha : ℕ → ℝ)
    (i : Fin (m+1)) (j : Fin (n i.val+1))
    (hself : ∀ k, k ≠ j → stackingPhysicalAngle n m v p (i.val+1) j ≠
      stackingPhysicalAngle n m v p (i.val+1) k)
    (hprev : 0 < (i.val+1)-1 ∧ (i.val+1)-1 < m+2 → ∀ k,
      stackingPhysicalAngle n m v p (i.val+1) j ≠ stackingPhysicalAngle n m v p ((i.val+1)-1) k)
    (hnext : 0 < (i.val+1)+1 ∧ (i.val+1)+1 < m+2 → ∀ k,
      stackingPhysicalAngle n m v p (i.val+1) j ≠ stackingPhysicalAngle n m v p ((i.val+1)+1) k) :
    stackingWeightedForceAmbient n m v q p i j =
      (if i=0 then (1:ℝ) else q)*stackingForceWaistFactor n m i j p *
        stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
          (stackingPhysicalWaist n m v q tau p) alpha (i.val+1) j := by
  cases i using Fin.cases with
  | zero =>
    have hz : (0 : Fin (m+1)).val=0 := rfl
    simp only [ite_true,one_mul]
    exact stackingPhysicalForce_first_normalization n m v q tau ht p alpha j hself
      (fun hm => hnext (by rw [hz]; omega))
  | succ r =>
    simpa only [Fin.succ_ne_zero,ite_false] using
      stackingPhysicalForce_later_normalization n m v q tau hq ht p alpha r j hself hprev hnext

/-- The coordinate force equations are EQUIVALENT to the ORIGINAL native
stackingForce equations at the actual physical exponential waists, for
EVERY non-omitted bridge. Native geometric separation is explicit; target
force equations or desired derivative/inverse data are NOT hypotheses. -/
theorem stackingWeightedForceRows_eq_iff_native (n : ℕ → ℕ) (m : ℕ)
    (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q tau : ℝ) (hq : q ≠ 0) (ht : tau ≠ 0)
    (p : StackingNormalizedHeightInput n m) (alpha : ℕ → ℝ) (f : StackingFinitePhases n m)
    (hself : ∀ (i : Fin (m+1)) (j k : Fin (n i.val+1)), k ≠ j →
      stackingPhysicalAngle n m v p (i.val+1) j ≠ stackingPhysicalAngle n m v p (i.val+1) k)
    (hprev : ∀ (i : Fin (m+1)), 0 < (i.val+1)-1 ∧ (i.val+1)-1 < m+2 → ∀ j k,
      stackingPhysicalAngle n m v p (i.val+1) j ≠ stackingPhysicalAngle n m v p ((i.val+1)-1) k)
    (hnext : ∀ (i : Fin (m+1)), 0 < (i.val+1)+1 ∧ (i.val+1)+1 < m+2 → ∀ j k,
      stackingPhysicalAngle n m v p (i.val+1) j ≠ stackingPhysicalAngle n m v p ((i.val+1)+1) k) :
    stackingWeightedForceRows n m v q p = stackingWeightedPrescribedForcing n m q f p ↔
      ∀ (i : Fin (m+1)) (j : Fin (n i.val+1)), ¬(i=0 ∧ j=0) →
        stackingForce (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p)
          (stackingPhysicalWaist n m v q tau p) alpha (i.val+1) j = f.val i j := by
  classical
  have he (i : Fin (m+1)) (j : Fin (n i.val+1)) :=
    stackingPhysicalForce_normalization n m v q tau hq ht p alpha i j (hself i j)
      (fun h k => hprev i h j k) (fun h k => hnext i h j k)
  constructor
  · intro h i j hij
    have hh := congrArg (fun z : StackingFinitePhases n m => z.val i j) h
    change (if i=0 ∧ j=0 then 0 else stackingWeightedForceAmbient n m v q p i j) =
      (if i=0 ∧ j=0 then 0 else (if i=0 then (1:ℝ) else q)*
        stackingForceWaistFactor n m i j p*f.val i j) at hh
    simp only [ite_eq_right hij] at hh
    rw [he i j] at hh
    have hc : (if i=0 then (1:ℝ) else q) ≠ 0 := by split_ifs <;> simp_all
    exact mul_left_cancel₀ (mul_ne_zero hc (Real.exp_ne_zero _)) hh
  · intro h
    apply Subtype.ext
    funext i j
    change (if i=0 ∧ j=0 then 0 else stackingWeightedForceAmbient n m v q p i j) =
      (if i=0 ∧ j=0 then 0 else (if i=0 then (1:ℝ) else q)*
        stackingForceWaistFactor n m i j p*f.val i j)
    by_cases hij : i=0 ∧ j=0
    · simp only [ite_eq_left hij]
    · simp only [ite_eq_right hij]
      rw [he i j,h i j hij]

end SteklovLean.Realization.Finite



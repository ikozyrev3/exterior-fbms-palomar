module

public import SteklovLean.Realization.Finite.NativeCenteredQuadratic

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000


/-- A uniform Hessian bound on a closed half-disk gives an explicit
quadratic Taylor bound with the genuine one-sided derivative at the centre. -/
theorem closedHalfDisk_centered_jets_from_hessian {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (P : ℝ × ℝ → ℝ)
    (hP : ContDiffOn ℝ 2 P (Metric.closedBall 0 δ ∩ {x | 0 ≤ x.1}))
    (hess : ∀ x ∈ Metric.closedBall 0 δ ∩ {x : ℝ × ℝ | 0 ≤ x.1},
      ‖iteratedFDerivWithin ℝ 2 P (Metric.closedBall 0 δ ∩ {x | 0 ≤ x.1}) x‖ ≤ C) :
    let T : Set (ℝ × ℝ) := Metric.closedBall 0 δ ∩ {x | 0 ≤ x.1}
    let L := fderivWithin ℝ P T 0
    ∀ x ∈ T, ‖P x-(P 0+L x)‖ ≤ C*‖x‖^2 ∧
      ‖fderivWithin ℝ P T x-L‖ ≤ C*‖x‖ := by
  dsimp only
  let S : Set (ℝ × ℝ) := {x | 0 ≤ x.1}
  let T : Set (ℝ × ℝ) := Metric.closedBall 0 δ ∩ S
  let L := fderivWithin ℝ P T 0
  let Q : ℝ × ℝ → ℝ := fun x => P x-(P 0+L x)
  have hSconv : Convex ℝ S := (convex_Ici (0:ℝ)).linear_preimage (ContinuousLinearMap.fst ℝ ℝ ℝ).toLinearMap
  have hTconv : Convex ℝ T := (convex_closedBall 0 δ).inter hSconv
  have hTU : UniqueDiffOn ℝ T := nativeClosedHalfDisk_uniqueDiffOn hδ
  have h0T : (0:ℝ × ℝ) ∈ T := by simp [T,S,hδ.le]
  have hgrad : ∀ x ∈ T, ‖fderivWithin ℝ P T x-L‖ ≤ C*‖x‖ := by
    intro x hx
    have hdiff : DifferentiableOn ℝ (fderivWithin ℝ P T) T :=
      (hP.fderivWithin hTU (m := 1) (by norm_num)).differentiableOn (by norm_num)
    have hbound (y : ℝ × ℝ) (hy : y ∈ T) :
        ‖fderivWithin ℝ (fderivWithin ℝ P T) T y‖ ≤ C := by
      rw [← norm_iteratedFDerivWithin_one (fderivWithin ℝ P T) (hTU y hy),
        norm_iteratedFDerivWithin_fderivWithin hTU hy]
      exact hess y hy
    have hh := hTconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hbound h0T hx
    simpa [L] using hh
  have hQ : ContDiffOn ℝ 2 Q T := hP.sub (contDiffOn_const.add L.contDiff.contDiffOn)
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hQder (x : ℝ × ℝ) (hx : x ∈ T) :
      fderivWithin ℝ Q T x = fderivWithin ℝ P T x-L := by
    have hh := ((hP x hx).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.sub
      ((hasFDerivWithinAt_const (𝕜 := ℝ) (P 0) x T).add L.hasFDerivAt.hasFDerivWithinAt)
    have he : Q = P - ((fun _ : ℝ × ℝ => P 0) + L) := by funext y; rfl
    rw [he]
    simpa only [zero_add] using hh.fderivWithin (hTU x hx)
  intro x hx
  have hg := hgrad x hx
  refine ⟨?_,hg⟩
  change ‖Q x‖ ≤ C*‖x‖^2
  by_cases hx0 : x = 0
  · simp [hx0,hQ0]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let V : Set (ℝ × ℝ) := Metric.closedBall 0 ‖x‖ ∩ S
  have hVconv : Convex ℝ V := (convex_closedBall 0 ‖x‖).inter hSconv
  have hVU : UniqueDiffOn ℝ V := nativeClosedHalfDisk_uniqueDiffOn hxpos
  have hVsub : V ⊆ T := by
    intro y hy
    refine ⟨?_,hy.2⟩
    have hyx : ‖y‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hy.1
    have hxd : ‖x‖ ≤ δ := by simpa [T,Metric.mem_closedBall,dist_zero_right] using hx.1
    simpa [Metric.mem_closedBall,dist_zero_right] using hyx.trans hxd
  have hV0 : (0:ℝ × ℝ) ∈ V := by simp [V,S,hxpos.le]
  have hVx : x ∈ V := by simp [V,S,hx.2]
  have hQV : ContDiffOn ℝ 2 Q V := hQ.mono hVsub
  have hbound (y : ℝ × ℝ) (hy : y ∈ V) : ‖fderivWithin ℝ Q V y‖ ≤ C*‖x‖ := by
    rw [fderivWithin_subset hVsub (hVU y hy)
      ((hQ y (hVsub hy)).differentiableWithinAt (by norm_num)), hQder y (hVsub hy)]
    have hyx : ‖y‖ ≤ ‖x‖ := by simpa [V,Metric.mem_closedBall,dist_zero_right] using hy.1
    exact (hgrad y (hVsub hy)).trans (mul_le_mul_of_nonneg_left hyx hC)
  have hh := hVconv.norm_image_sub_le_of_norm_fderivWithin_le
    (hQV.differentiableOn (by norm_num)) hbound hV0 hVx
  simpa [hQ0,pow_two,mul_assoc] using hh


/-- Centering a closed-side C⁵ function with bounded jets produces
quadratically weighted genuine within-jets through order five. -/
theorem closedHalfDisk_centered_weighted_jets {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (P : ℝ × ℝ → ℝ)
    (hP : ContDiffOn ℝ 5 P (Metric.closedBall 0 δ ∩ {x | 0 ≤ x.1}))
    (hbound : ∀ x ∈ Metric.closedBall 0 δ ∩ {x : ℝ × ℝ | 0 ≤ x.1}, ∀ j ≤ 5,
      ‖iteratedFDerivWithin ℝ j P (Metric.closedBall 0 δ ∩ {x | 0 ≤ x.1}) x‖ ≤ C) :
    let T : Set (ℝ × ℝ) := Metric.closedBall 0 δ ∩ {x | 0 ≤ x.1}
    let L := fderivWithin ℝ P T 0
    let Q : ℝ × ℝ → ℝ := fun x => P x-(P 0+L x)
    ContDiffOn ℝ 5 Q T ∧ ∀ x ∈ T, ‖x‖ ≤ 1 → ∀ j ≤ 5,
      ‖x‖^j*‖iteratedFDerivWithin ℝ j Q T x‖ ≤ C*‖x‖^2 := by
  dsimp only
  let T : Set (ℝ × ℝ) := Metric.closedBall 0 δ ∩ {x | 0 ≤ x.1}
  let L := fderivWithin ℝ P T 0
  let A : ℝ × ℝ → ℝ := fun x => P 0+L x
  let Q : ℝ × ℝ → ℝ := fun x => P x-(P 0+L x)
  have hTU : UniqueDiffOn ℝ T := nativeClosedHalfDisk_uniqueDiffOn hδ
  have hA : ContDiff ℝ ∞ A := contDiff_const.add L.contDiff
  have hQ : ContDiffOn ℝ 5 Q T := hP.sub (hA.of_le (by simp)).contDiffOn
  have hcenter := closedHalfDisk_centered_jets_from_hessian hδ hC P (hP.of_le (by norm_num))
    (fun x hx => hbound x hx 2 (by norm_num))
  have hQder (x : ℝ × ℝ) (hx : x ∈ T) :
      fderivWithin ℝ Q T x = fderivWithin ℝ P T x-L := by
    have hh := ((hP x hx).differentiableWithinAt (by norm_num)).hasFDerivWithinAt.sub
      ((hasFDerivWithinAt_const (𝕜 := ℝ) (P 0) x T).add L.hasFDerivAt.hasFDerivWithinAt)
    have he : Q = P - ((fun _ : ℝ × ℝ => P 0) + L) := by funext y; rfl
    rw [he]
    simpa only [zero_add] using hh.fderivWithin (hTU x hx)
  have hQhigh (x : ℝ × ℝ) (hx : x ∈ T) (j : ℕ) (hj : 2 ≤ j) (hj5 : j ≤ 5) :
      iteratedFDerivWithin ℝ j Q T x = iteratedFDerivWithin ℝ j P T x := by
    have hzero : iteratedFDerivWithin ℝ j A T x = 0 := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hTU (hA.contDiffAt.of_le (by simp)) hx]
      apply norm_eq_zero.mp
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
      have hjk : j = (k+1)+1 := by omega
      rw [hjk,← norm_iteratedFDeriv_fderiv]
      have hder : fderiv ℝ A = fun _ => L := by
        funext y
        simpa [A] using ((hasFDerivAt_const (𝕜 := ℝ) (P 0) y).add L.hasFDerivAt).fderiv
      rw [hder,iteratedFDeriv_succ_const]
      simp
    have he : Q = P-A := by funext y; rfl
    rw [he,iteratedFDerivWithin_sub_apply ((hP x hx).of_le (by exact_mod_cast hj5))
      (hA.contDiffAt.contDiffWithinAt.of_le (by simp)) hTU hx,hzero,sub_zero]
  refine ⟨hQ,?_⟩
  intro x hx hx1 j hj
  by_cases hj0 : j = 0
  · subst j
    simp only [pow_zero,one_mul,norm_iteratedFDerivWithin_zero]
    exact (hcenter x hx).1
  · by_cases hj1 : j = 1
    · subst j
      rw [pow_one,norm_iteratedFDerivWithin_one _ (hTU x hx),hQder x hx]
      have hh := mul_le_mul_of_nonneg_left (hcenter x hx).2 (norm_nonneg x)
      nlinarith [hh]
    · have hj2 : 2 ≤ j := by omega
      have hpow : ‖x‖^j ≤ ‖x‖^2 := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj2
        rw [hk,pow_add]
        exact mul_le_of_le_one_right (sq_nonneg ‖x‖) (pow_le_one₀ (norm_nonneg x) hx1)
      rw [hQhigh x hx j hj2 hj]
      calc
        _ ≤ ‖x‖^2*C := mul_le_mul hpow (hbound x hx j hj) (norm_nonneg _) (sq_nonneg _)
        _ = C*‖x‖^2 := by ring


end SteklovLean.Realization.Finite

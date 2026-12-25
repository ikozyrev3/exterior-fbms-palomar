module

public import SteklovLean.Realization.Finite.BridgeHeightJets
public import SteklovLean.Realization.Finite.ScaledHolderIsometry

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff ENNReal
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1200000

theorem slice_difference {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × ℂ → ℝ} {p q : P} {x : ℂ} {M : ℝ} (j : ℕ)
    (hf : ∀ z ∈ segment ℝ (q,x) (p,x), ContDiffAt ℝ (j+1) f z)
    (hb : ∀ z ∈ segment ℝ (q,x) (p,x), ‖iteratedFDeriv ℝ (j+1) f z‖ ≤ M) :
    ‖iteratedFDeriv ℝ j (fun y => f (p,y) - f (q,y)) x‖ ≤ M*‖p-q‖ := by
  have hd (z) (hz : z ∈ segment ℝ (q,x) (p,x)) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ j f) z :=
    (hf z hz).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self j)
  have he (z) (hz : z ∈ segment ℝ (q,x) (p,x)) :
      ‖fderiv ℝ (iteratedFDeriv ℝ j f) z‖ ≤ M := by
    rw [norm_fderiv_iteratedFDeriv]
    exact hb z hz
  have hh := (convex_segment (q,x) (p,x)).norm_image_sub_le_of_norm_fderiv_le
    hd he (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hp : ContDiffAt ℝ j f (p,x) := (hf _ (right_mem_segment ℝ _ _)).of_le (by simp)
  have hq : ContDiffAt ℝ j f (q,x) := (hf _ (left_mem_segment ℝ _ _)).of_le (by simp)
  let F := fun z : P × ℂ => f ((p,0)+z)
  let G := fun z : P × ℂ => f ((q,0)+z)
  have hF : ContDiffAt ℝ j F (0,x) := by
    have h : ContDiffAt ℝ j f ((p,(0:ℂ))+(0,x)) := by simpa using hp
    exact h.comp _ (contDiffAt_const.add contDiffAt_id)
  have hG : ContDiffAt ℝ j G (0,x) := by
    have h : ContDiffAt ℝ j f ((q,(0:ℂ))+(0,x)) := by simpa using hq
    exact h.comp _ (contDiffAt_const.add contDiffAt_id)
  have h := finite_slice_norm_le (f := fun z => F z - G z) 0 x j (hF.sub hG)
  erw [iteratedFDeriv_sub_apply hF hG] at h
  unfold F G at h
  rw [iteratedFDeriv_comp_add_left,iteratedFDeriv_comp_add_left] at h
  simp only [Prod.mk_add_mk,zero_add,add_zero] at h
  apply h.trans
  simpa [Prod.norm_def] using hh

theorem annulus_difference_on {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × ℂ → ℝ} {p q : P} {M α : ℝ} (hM : 0 < M)
    (ha : 0 < α) (ha1 : α < 1)
    {S : Set ℂ} (hS : S = complexHalfAnnulus 1 4 ∨ S = closedAnnulus 1 4)
    (hf : ∀ x ∈ S, ∀ z ∈ segment ℝ (q,x) (p,x),
      ContDiffAt ℝ 6 f z ∧ ∀ j : ℕ, j ≤ 5 → ‖iteratedFDeriv ℝ (j+1) f z‖ ≤ M) :
    let u := fun y => f (p,y) - f (q,y)
    MemScaledHolder S 4 α 1 u ∧
      scaledHolderNorm S 4 α 1 u ≤
        (5+(1+Real.pi)*(2*4:ℝ)^(1-α))*M*‖p-q‖ := by
  intro u
  let B := M*‖p-q‖
  have hb : 0 ≤ B := by unfold B; positivity
  let D := B*(1+Real.pi)*(2*4:ℝ)^(1-α)
  have hd : 0 ≤ D := by unfold D; positivity
  have hu (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ 5 u z := by
    have hp : ContDiffAt ℝ 5 f (p,z) :=
      (hf z hz _ (right_mem_segment ℝ _ _)).1.of_le (by norm_num)
    have hq : ContDiffAt ℝ 5 f (q,z) :=
      (hf z hz _ (left_mem_segment ℝ _ _)).1.of_le (by norm_num)
    exact (hp.comp z (contDiffAt_const.prodMk contDiffAt_id)).sub
      (hq.comp z (contDiffAt_const.prodMk contDiffAt_id))
  have hc : ContDiffOn ℝ (↑(5:ℕ)) u S := fun z hz => (hu z hz).contDiffWithinAt
  have huniq : UniqueDiffOn ℝ S := by
    rcases hS with rfl | rfl
    · exact complexHalfAnnulus_uniqueDiffOn (by norm_num) (by norm_num)
    · exact closedAnnulus_uniqueDiffOn (by norm_num) (by norm_num)
  have hj (j : ℕ) (hj : j ≤ 5) :
      eSupNormOn S (iteratedFDerivWithin ℝ j u S) ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro z
    apply ENNReal.ofReal_le_ofReal
    have hle : (j : ℕ∞ω) ≤ 5 := by exact_mod_cast hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hu z z.property).of_le hle) z.property]
    exact slice_difference (f := f) j
      (fun w hw => (hf z z.property w hw).1.of_le (by
        exact_mod_cast (show j+1 ≤ 6 by omega)))
      (fun w hw => (hf z z.property w hw).2 j hj)
  have ht' : eHolderSeminormOn S α (iteratedFDerivWithin ℝ 4 u S) ≤ ENNReal.ofReal D := by
    suffices h : ∀ x ∈ S, ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 4 u S) S x‖ ≤ B by
      have hdif := hc.differentiableOn_iteratedFDerivWithin
        (show (4:ℕ) < (↑(5:ℕ) : ℕ∞ω) by norm_num) huniq
      rcases hS with rfl | rfl
      · exact complexHalfAnnulus_eHolderSeminormOn_le (by norm_num) hdif hb (by norm_num) ha1.le h
      · exact closedAnnulus_eHolderSeminormOn_le (by norm_num) hdif hb (by norm_num) ha1.le h
    intro x hx
    rw [norm_fderivWithin_iteratedFDerivWithin]
    have hh := (ofReal_norm_le_eSupNormOn S (iteratedFDerivWithin ℝ 5 u S) x hx).trans
      (hj 5 le_rfl)
    exact (ENNReal.ofReal_le_ofReal_iff hb).mp hh
  refine ⟨(memScaledHolder_iff_components S u 4 α 1).mpr
    ⟨ha,ha1,one_pos,hc.of_le (by norm_num),fun j h =>
      (hj j (by omega)).trans_lt ENNReal.ofReal_lt_top,ht'.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  have he : eScaledHolderNorm S 4 α 1 u ≤ ENNReal.ofReal (5*B+D) := by
    unfold eScaledHolderNorm
    simp only [one_pow,Real.one_rpow,ENNReal.ofReal_one,one_mul]
    rw [ENNReal.ofReal_add (by positivity) hd]
    apply add_le_add _ ht'
    calc
      _ ≤ ∑ _j ∈ Finset.range (4+1), ENNReal.ofReal B :=
        Finset.sum_le_sum (fun j h => hj j (by have := Finset.mem_range.mp h; omega))
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]; norm_num
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
  rw [ENNReal.toReal_ofReal (by positivity)]
  unfold D B
  ring


end SteklovLean.Realization.Finite.BridgeScale



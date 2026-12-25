module

public import SteklovLean.Realization.Finite.BridgeHeightJets
public import SteklovLean.Realization.Finite.ScaledHolderAnnulusMeanValue

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff ENNReal
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1000000

/-- Uniform control of the genuine order-four norm up to both boundary
circles of the closed matching annulus, for a finite-order family. -/
theorem ring_norm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (f : P × ℂ → ℝ)
    {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hf : ∀ p ∈ K, ∀ z ∈ closedAnnulus 1 4, ContDiffAt ℝ 5 f (p,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K,
      MemScaledHolder (closedAnnulus 1 4) 4 α 1 (fun z => f (p,z)) ∧
      scaledHolderNorm (closedAnnulus 1 4) 4 α 1 (fun z => f (p,z)) ≤ C := by
  let S := closedAnnulus 1 4 (E := ℂ)
  have hS : IsCompact S := by
    apply (isCompact_closedBall (0:ℂ) 4).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa [Metric.mem_closedBall] using hz.2
  let J := fun x => ∑ j ∈ Finset.range 6, ‖iteratedFDeriv ℝ j f x‖
  have hJ : ContinuousOn J (K ×ˢ S) := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    apply ContinuousAt.continuousWithinAt
    unfold J ContinuousAt
    apply tendsto_finsetSum
    intro i hi
    exact ((hf p hp z hz).continuousAt_iteratedFDeriv (by
      exact_mod_cast (show i ≤ 5 from Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).norm
  obtain ⟨M,hM⟩ := (hK.prod hS).exists_bound_of_continuousOn hJ
  let B := |M| + 1
  have hb : 0 < B := by unfold B; positivity
  let D := B*(1+Real.pi)*(2*4:ℝ)^(1-α)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨5*B+D,by positivity,?_⟩
  intro p hp
  let u := fun z => f (p,z)
  have hu (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ 5 u z :=
    (hf p hp z hz).comp z (contDiffAt_const.prodMk contDiffAt_id)
  have hc : ContDiffOn ℝ (↑(5:ℕ)) u S := fun z hz => (hu z hz).contDiffWithinAt
  have huniq : UniqueDiffOn ℝ S := closedAnnulus_uniqueDiffOn (by norm_num) (by norm_num)
  have hj (j : ℕ) (hj : j ≤ 5) :
      eSupNormOn S (iteratedFDerivWithin ℝ j u S) ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro z
    apply ENNReal.ofReal_le_ofReal
    have hle : (j : ℕ∞ω) ≤ 5 := by exact_mod_cast hj
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hu z z.property).of_le hle) z.property]
    apply (finite_slice_norm_le (f := f) p z.val j ((hf p hp z z.property).of_le hle)).trans
    have hsum : ‖iteratedFDeriv ℝ j f (p,z.val)‖ ≤ J (p,z.val) :=
      Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f (p,z.val)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    exact hsum.trans ((le_abs_self _).trans ((hM (p,z) ⟨hp,z.property⟩).trans
      (by unfold B; linarith [le_abs_self M])))
  have ht := closedAnnulus_lower_jet_holder_bound (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)<4) hc (show 4 < 5 by decide) ha1.le
    ((hj 5 le_rfl).trans_lt ENNReal.ofReal_lt_top)
  have ht' : eHolderSeminormOn S α (iteratedFDerivWithin ℝ 4 u S) ≤ ENNReal.ofReal D := by
    apply ht.trans
    apply ENNReal.ofReal_le_ofReal
    unfold D
    gcongr
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj 5 le_rfl)).trans_eq
      (ENNReal.toReal_ofReal hb.le)
  refine ⟨(memScaledHolder_iff_components S u 4 α 1).mpr
    ⟨ha,ha1,one_pos,hc.of_le (by norm_num),fun j h =>
      (hj j (by omega)).trans_lt ENNReal.ofReal_lt_top,ht'.trans_lt ENNReal.ofReal_lt_top⟩,?_⟩
  have he : eScaledHolderNorm S 4 α 1 u ≤ ENNReal.ofReal (5*B+D) := by
    unfold eScaledHolderNorm
    simp only [one_pow,Real.one_rpow,ENNReal.ofReal_one,one_mul]
    rw [ENNReal.ofReal_add (by positivity) hd.le]
    apply add_le_add _ ht'
    calc
      _ ≤ ∑ _j ∈ Finset.range (4+1), ENNReal.ofReal B :=
        Finset.sum_le_sum (fun j h => hj j (by have := Finset.mem_range.mp h; omega))
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)]; norm_num
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal (by positivity))

end SteklovLean.Realization.Finite.BridgeScale



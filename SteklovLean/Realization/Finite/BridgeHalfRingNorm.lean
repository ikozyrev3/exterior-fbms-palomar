module

public import SteklovLean.Realization.Finite.BridgeHeightJets
public import SteklovLean.Realization.Finite.ScaledHolderIsometry

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff ENNReal
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1000000

/-- Uniform control of the genuine order-four norm up to both boundary
circles of the closed matching half-annulus, for a finite-order family. -/
theorem half_ring_norm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set P} (hK : IsCompact K) (f : P × ℂ → ℝ)
    {α : ℝ} (ha : 0 < α) (ha1 : α < 1)
    (hf : ∀ p ∈ K, ∀ z ∈ complexHalfAnnulus 1 4, ContDiffAt ℝ 5 f (p,z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K,
      MemScaledHolder (complexHalfAnnulus 1 4) 4 α 1 (fun z => f (p,z)) ∧
      scaledHolderNorm (complexHalfAnnulus 1 4) 4 α 1 (fun z => f (p,z)) ≤ C := by
  let S := complexHalfAnnulus 1 4
  have hS : IsCompact S := by
    apply (isCompact_closedBall (0:ℂ) 4).of_isClosed_subset
    · apply IsClosed.inter _ (isClosed_le continuous_const Complex.continuous_re)
      exact (isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)
    · intro z hz
      simpa [Metric.mem_closedBall] using hz.1.2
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
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn (by norm_num) (by norm_num)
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
  have ht' : eHolderSeminormOn S α (iteratedFDerivWithin ℝ 4 u S) ≤ ENNReal.ofReal D := by
    apply complexHalfAnnulus_eHolderSeminormOn_le (by norm_num : (0:ℝ)<1)
      (hc.differentiableOn_iteratedFDerivWithin (by norm_num) huniq) hb.le
      (by norm_num) ha1.le
    intro x hx
    rw [norm_fderivWithin_iteratedFDerivWithin]
    have hh := (ofReal_norm_le_eSupNormOn S (iteratedFDerivWithin ℝ 5 u S) x hx).trans
      (hj 5 le_rfl)
    exact (ENNReal.ofReal_le_ofReal_iff hb.le).mp hh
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

theorem half_dilate {R : ℝ} (hR : 0 < R) :
    (fun x : ℂ => R • x) ⁻¹' complexHalfAnnulus R (4*R) = complexHalfAnnulus 1 4 := by
  ext x
  simp only [complexHalfAnnulus,mem_preimage,mem_inter_iff,closedAnnulus,mem_ofPred_eq,
    norm_smul,Real.norm_eq_abs,abs_of_pos hR,Complex.smul_re,smul_eq_mul]
  rw [mul_comm 4 R, mul_le_mul_iff_right₀ hR]
  simp [le_mul_iff_one_le_right hR,mul_nonneg_iff_of_pos_left hR]

theorem angle_smooth {x : ℂ} (hx : x ∈ complexHalfAnnulus 1 4) :
    ContDiffAt ℝ ∞ Complex.arg x := by
  have hn : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hx.1.1)
  have hs : x ∈ Complex.slitPlane := by
    rcases lt_or_eq_of_le (show 0 ≤ x.re from hx.2) with h | h
    · exact Or.inl h
    · exact Or.inr (fun hi => hn (Complex.ext h.symm hi))
  rw [show Complex.arg = Complex.imCLM ∘ Complex.log by funext z; simp [Complex.log_im]]
  exact Complex.imCLM.contDiff.contDiffAt.comp x ((Complex.contDiffAt_log hs).restrict_scalars ℝ)

end SteklovLean.Realization.Finite.BridgeScale



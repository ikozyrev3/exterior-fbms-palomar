module

public import SteklovLean.Realization.Finite.ScaledHolderDerivative

@[expose] public section

/-! Scaled Hölder estimates from one additional genuine derivative. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set
open scoped ENNReal
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bound on the next true jet controls the top Hölder seminorm on
a convex uniquely differentiable patch of physical diameter at most twice the scale. -/
theorem scaled_holder_from_jets_unique
    {s : Set E} (hs : Convex ℝ s) (ho : UniqueDiffOn ℝ s)
    {u : E → F} {k : ℕ} {a r B : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hB : 0 ≤ B) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r)
    (hu : ContDiffOn ℝ (k+1) u s)
    (hj : ∀ j ≤ k+1, ∀ x ∈ s, r^j * ‖iteratedFDerivWithin ℝ j u s x‖ ≤ B) :
    MemScaledHolder s k a r u ∧
      scaledHolderNorm s k a r u ≤
        ((k:ℝ)+1)*B + r^((k:ℝ)+a) * ((B / r^(k+1)) * (2*r)^(1-a)) := by
  have hj' (j : ℕ) (hj0 : j ≤ k+1) :
      eSupNormOn s (iteratedFDerivWithin ℝ j u s) ≤ ENNReal.ofReal (B / r^j) := by
    apply iSup_le
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ (pow_pos hr _)).mpr (by
      simpa only [mul_comm] using hj j hj0 x x.property)
  have hjtop (j : ℕ) (hj0 : j ≤ k+1) :
      eSupNormOn s (iteratedFDerivWithin ℝ j u s) < ⊤ :=
    (hj' j hj0).trans_lt ENNReal.ofReal_lt_top
  have htop := lower_jet_holder_bound s hs ho hu
    (Nat.lt_succ_self k) ha1.le (by linarith : 0 < 2*r) hd
    (hjtop (k+1) le_rfl)
  have htop' : eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s) ≤
      ENNReal.ofReal ((B / r^(k+1)) * (2*r)^(1-a)) := by
    apply htop.trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj' (k+1) le_rfl)).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg hB (pow_nonneg hr.le _)))
  have hm : MemScaledHolder s k a r u :=
    (memScaledHolder_iff_components s u k a r).mpr
      ⟨ha,ha1,hr,hu.of_le (by exact_mod_cast Nat.le_succ k),
        fun j hj0 => hjtop j (hj0.trans (Nat.le_succ _)),
        htop'.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm,?_⟩
  have hsums : (∑ j ∈ Finset.range (k+1), ENNReal.ofReal (r^j) *
      eSupNormOn s (iteratedFDerivWithin ℝ j u s)) ≤
      ENNReal.ofReal (((k:ℝ)+1)*B) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (k+1), ENNReal.ofReal B := by
        apply Finset.sum_le_sum
        intro j hj0
        calc
          _ ≤ ENNReal.ofReal (r^j) * ENNReal.ofReal (B / r^j) :=
            mul_le_mul' le_rfl (hj' j (by have := Finset.mem_range.mp hj0; omega))
          _ = ENNReal.ofReal B := by
            rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_div_cancel₀ B (pow_ne_zero _ hr.ne')]
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        push_cast
        rfl
  have hbound : eScaledHolderNorm s k a r u ≤
      ENNReal.ofReal (((k:ℝ)+1)*B + r^((k:ℝ)+a) * ((B / r^(k+1)) * (2*r)^(1-a))) := by
    unfold eScaledHolderNorm
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    exact add_le_add hsums (mul_le_mul' le_rfl htop')
  unfold scaledHolderNorm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The scale powers in the highest Hölder term cancel exactly. -/
theorem scaled_holder_from_jets_unique_uniform
    {s : Set E} (hs : Convex ℝ s) (ho : UniqueDiffOn ℝ s)
    {u : E → F} {k : ℕ} {a r B : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hB : 0 ≤ B) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r)
    (hu : ContDiffOn ℝ (k+1) u s)
    (hj : ∀ j ≤ k+1, ∀ x ∈ s, r^j * ‖iteratedFDerivWithin ℝ j u s x‖ ≤ B) :
    MemScaledHolder s k a r u ∧
      scaledHolderNorm s k a r u ≤ ((k:ℝ)+1 + (2:ℝ)^(1-a))*B := by
  obtain ⟨hm, hn⟩ := scaled_holder_from_jets_unique hs ho ha ha1 hr hB hd hu hj
  refine ⟨hm, hn.trans_eq ?_⟩
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
  rw [show r^((k:ℝ)+a) * (B / r^(k+1) * (2^(1-a) * r^(1-a))) =
      (2:ℝ)^(1-a)*B by
    have he : (k:ℝ)+a + (1-a) = (↑(k+1) : ℝ) := by push_cast; ring
    have hp : r^((k:ℝ)+a) * r^(1-a) = r^(k+1) := by
      rw [← Real.rpow_add hr, he, Real.rpow_natCast]
    calc
      _ = (r^((k:ℝ)+a) * r^(1-a)) / r^(k+1) * ((2:ℝ)^(1-a)*B) := by ring
      _ = _ := by rw [hp, div_self (pow_ne_zero _ hr.ne'), one_mul]]
  ring


theorem scaled_holder_from_jets_uniform
    {s : Set E} (hs : Convex ℝ s) (ho : IsOpen s)
    {u : E → F} {k : ℕ} {a r B : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hr : 0 < r) (hB : 0 ≤ B) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r)
    (hu : ContDiffOn ℝ (k+1) u s)
    (hj : ∀ j ≤ k+1, ∀ x ∈ s, r^j * ‖iteratedFDerivWithin ℝ j u s x‖ ≤ B) :
    MemScaledHolder s k a r u ∧
      scaledHolderNorm s k a r u ≤ ((k:ℝ)+1 + (2:ℝ)^(1-a))*B :=
  scaled_holder_from_jets_unique_uniform hs ho.uniqueDiffOn ha ha1 hr hB hd hu hj

end SteklovLean.Realization.Finite.ScaledHolder



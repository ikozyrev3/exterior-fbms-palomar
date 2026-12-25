module

public import SteklovLean.Realization.Analytic.NeckLocalCharts

@[expose] public section

/-! **The lengths of the necks of the doubling.** The lengths `fullLength`, `halfLength` of the actual necks are those of the reference data. Hence the identification `neckStretch` satisfies the hypotheses of
`doubling_full_neck_continuous` and `doubling_half_neck_continuous`, with `S₀` the length at the force `0`. -/
noncomputable section
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Filter Metric Holder Neck Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- **The lengths of the actual necks are the lengths of the reference data.** -/
theorem doubling_lengths_eq (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 →
    (∀ j : Fin γ, fullLength γ b d (residue γ j) F = (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len (.inl j)) ∧
    ∀ j : Fin b, halfLength γ b d (residue b j) F = (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).len (.inr j) := by
  obtain ⟨_, _, _, _, _, est⟩ := Classical.choose_spec (estimates γ b)
  obtain ⟨_, _, win⟩ := referenceData_window γ b
  obtain ⟨C, -, lens⟩ := force_lengths_close γ b
  filter_upwards [est, win, lens, reference_weights γ b, waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) (show (0 : ℝ) < 5 / 4 by norm_num)] with d est win lens wei small hd F hF
  obtain ⟨-, -, z, hz, -⟩ := est F hF
  change z.val = input γ b (branchRadius γ b) d F at hz
  have h := wei F hF z hz
  have pτ := referenceWaist_pos (γ := γ) (b := b) d
  have hq : √(referenceWaist γ b d) ≤ 5 / 4 := small _ win.1
  have q0 := Real.sqrt_nonneg (referenceWaist γ b d)
  have L := referenceLift_isLift γ b hz
  have key {w : ℝ} (h1 : 1 / 4 ≤ w) (h2 : w ≤ 2) {S : ℝ} (e : S = stackingCutLength (-Real.log (referenceWaist γ b d)) w) (hS : 4 ≤ S) : cutLength (referenceWaist γ b d) (referenceWaist γ b d * w) = S := by
    refine (cutLength_unique (mul_pos pτ (by linarith)) (by linarith) ?_).symm
    rw [e]
    exact cosh_stackingCutLength pτ (by linarith) (by nlinarith)
  constructor
  · intro j
    have hw := h.1 (residue γ j)
    unfold fullLength
    rw [← congrFun L.fullWeight (residue γ j)]
    refine key ((by norm_num : (1 : ℝ) / 4 ≤ 1 / 2).trans hw.1) hw.2 ?_ (lens hd F hF (.inl j)).2.1
    change stackingCutLength _ (scaleWeight (input γ b (branchRadius γ b) d F) d _ (.inl j)) = _
    rw [← hz]; rfl
  · intro j
    have hw := h.2 (residue b j)
    unfold halfLength
    rw [← congrFun L.boundaryWeight (residue b j)]
    refine key hw.1 hw.2 ?_ (lens hd F hF (.inr j)).2.1
    change stackingCutLength _ (scaleWeight (input γ b (branchRadius γ b) d F) d _ (.inr j)) = _
    rw [← hz]; rfl

/-- **The identification of the lengths of the necks for all forces of the ball.** -/
theorem doubling_stretch_bounds (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    (∀ j : Fin γ, 2 < fullLength γ b d (residue γ j) 0 ∧ ∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ,
      |neckStretch (fullLength γ b d (residue γ j) 0) (fullLength γ b d (residue γ j) F) x - neckStretch (fullLength γ b d (residue γ j) 0) (fullLength γ b d (residue γ j) F) y - (x - y)| ≤ 1 / 2 * |x - y|) ∧
    ∀ j : Fin b, 2 < halfLength γ b d (residue b j) 0 ∧ ∀ F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ x y : ℝ,
      |neckStretch (halfLength γ b d (residue b j) 0) (halfLength γ b d (residue b j) F) x - neckStretch (halfLength γ b d (residue b j) 0) (halfLength γ b d (residue b j) F) y - (x - y)| ≤ 1 / 2 * |x - y| := by
  obtain ⟨C, -, lens⟩ := force_lengths_close γ b
  filter_upwards [lens, doubling_lengths_eq γ b, self_mem_nhdsWithin] with d lens eq hd
  change 0 < d at hd
  have h0 : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  refine ⟨fun j => ⟨?_, fun F hF => ?_⟩, fun j => ⟨?_, fun F hF => ?_⟩⟩
  · rw [(eq hd 0 h0).1 j]; linarith [(lens hd 0 h0 (.inl j)).1]
  · rw [(eq hd 0 h0).1 j, (eq hd F (mem_closedBall_zero_iff.mp hF)).1 j]; exact (lens hd F (mem_closedBall_zero_iff.mp hF) (.inl j)).2.2.2
  · rw [(eq hd 0 h0).2 j]; linarith [(lens hd 0 h0 (.inr j)).1]
  · rw [(eq hd 0 h0).2 j, (eq hd F (mem_closedBall_zero_iff.mp hF)).2 j]; exact (lens hd F (mem_closedBall_zero_iff.mp hF) (.inr j)).2.2.2


end Steklov.Realization.Analytic

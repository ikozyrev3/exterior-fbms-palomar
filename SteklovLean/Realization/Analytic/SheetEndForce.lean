module

public import SteklovLean.Realization.Analytic.DoublingSheetAway

@[expose] public section

/-! **lem:continuity: the end of a sheet.** The outer sheets of the doublings with different forces are compared with the same catenoid, with the error `C (τ/d) e^{-δ' t}` for every `δ' < 1`. For `δ < δ'` the operators
of any two of them differ on unit patches at the height `t ≥ T` by at most `ε e^{-δ t}`. So the continuity in the force has to be shown only on the compact part `t ≤ T` of the sheets. -/
noncomputable section
open scoped Topology ContDiff NNReal
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open Jets Neck
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Two charts compared with the same chart are compared with each other. -/
theorem ChartComparison.of_common {α R e e' : ℝ} {D : Set (ℝ × ℝ)} {Y Y₁ Y₂ : ℝ × ℝ → ExteriorAmbient} (h₁ : ChartComparison α R e D Y Y₁) (h₂ : ChartComparison α R e' D Y Y₂) :
    ChartComparison α R (e + e') D Y₁ Y₂ := by
  obtain ⟨-, -, -, -, a⟩ := h₁
  obtain ⟨b1, b2, b3, b4, b⟩ := h₂
  refine ⟨b1, b2, b3, b4, fun M u hM hu => ?_⟩
  obtain ⟨p1, p2⟩ := a M u hM hu
  obtain ⟨q1, q2⟩ := b M u hM hu
  rw [show (e + e') * M = e' * M + e * M by ring]
  exact ⟨(q1.add p1.neg).congr fun p _ => by ring, fun hj v₀ => HB1.congr_on ((q2 hj v₀).add (p2 hj v₀).neg) fun s _ => by ring⟩

/-- **The end of a sheet of the doubling.** For small `d` and every `ε > 0` there is a height `T` such that for any two forces of the ball the outer sheets differ on the unit patches at the points of height `t ≥ T`
by `ε e^{-δ t}`, at the scale `λ(t)`. -/
theorem doubling_sheet_end_uniform (γ b : ℕ) [NeZero γ] [NeZero b] {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ) (hδ : δ < 1) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, realizationCriticalHeight d ≤ T ∧ ∀ F F' : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ‖F'‖ ≤ d ^ 2 →
      ∀ z z' : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → z'.val = input γ b (branchRadius γ b) d F' →
        ∀ (i : Fin 2) (t θ : ℝ) (D : Set (ℝ × ℝ)), IsOpen D → Convex ℝ D → D ⊆ ball 0 1 → T ≤ t → (∀ v ∈ D, realizationCriticalHeight d + 3 / 2 ≤ t + v.1) →
          ChartComparison α (annulusRadius (realizationCriticalParameter d) t) (ε * Real.exp (-δ * t)) D
            (fun v => doublingOuter d (referenceWaist γ b d) (ForceBallField.referenceData γ b d z) i (t + v.1, θ + v.2))
            fun v => doublingOuter d (referenceWaist γ b d) (ForceBallField.referenceData γ b d z') i (t + v.1, θ + v.2) := by
  obtain ⟨_, C, _, hC, cmp⟩ := matched_sheet_comparison γ b (δ := (1 + δ) / 2) hα hα1 (by linarith) (by linarith)
  filter_upwards [cmp, self_mem_nhdsWithin] with d cmp hd ε hε
  change 0 < d at hd
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  set E := C * (referenceWaist γ b d / d) with hE
  have E0 : 0 < E := by positivity
  refine ⟨max (realizationCriticalHeight d) (2 / (1 - δ) * Real.log (2 * E / ε)), le_max_left _ _, fun F F' hF hF' z z' hz hz' i t θ D h1 h2 h3 h4 h5 => ?_⟩
  have a := (cmp F hF z hz).2 i t θ D h1 h2 h3 ((le_max_left _ _).trans h4) h5
  have a' := (cmp F' hF' z' hz').2 i t θ D h1 h2 h3 ((le_max_left _ _).trans h4) h5
  refine (ChartComparison.of_common a a').mono ?_
  have k : 2 * E / ε ≤ Real.exp ((1 - δ) / 2 * t) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    have := (le_max_right _ _).trans h4
    have p : 0 < (1 - δ) / 2 := by linarith
    calc Real.log (2 * E / ε) = (1 - δ) / 2 * (2 / (1 - δ) * Real.log (2 * E / ε)) := by
          have : 1 - δ ≠ 0 := by linarith
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this p.le
  rw [div_le_iff₀ hε] at k
  calc E * Real.exp (-((1 + δ) / 2 * t)) + E * Real.exp (-((1 + δ) / 2 * t)) = 2 * E * Real.exp (-((1 + δ) / 2 * t)) := by ring
    _ ≤ Real.exp ((1 - δ) / 2 * t) * ε * Real.exp (-((1 + δ) / 2 * t)) := mul_le_mul_of_nonneg_right k (Real.exp_pos _).le
    _ = ε * (Real.exp ((1 - δ) / 2 * t) * Real.exp (-((1 + δ) / 2 * t))) := by ring
    _ = ε * Real.exp (-δ * t) := by rw [← Real.exp_add]; congr 2; ring


end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Analytic.NeckIsomorphism
public import SteklovLean.Realization.Analytic.SheetLinks
public import SteklovLean.Realization.Analytic.StackingLinks

@[expose] public section

/-! # The identifications of the sheets and necks of the stackings with one radius

`stacking_links_family` collects the maps between the surfaces for the forces `0` and `f` with one radius `ρ ≤ 1/4`, together with the
separation of the discs, which the continuity theorems use. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Interface
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_0519fe8f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
variable {n : ℕ → ℕ} {m : ℕ}

/-- **One radius `ρ` for all identifications of the stackings**: the displacements are small, the discs of radius `ρ` at the centres are disjoint, and the sheets and the necks for the forces `0` and `f` are linked. `ρ` does not depend on the exponents and on the constant `k` of the norms. -/
theorem stacking_links_family (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {psi : ℝ × StackingFinitePhases n m → StackingFinitePhases n m × StackingHeightVariables n m}
    (hs : ContDiffAt ℝ ∞ psi 0) {q gap : ℝ} (hq : 0 < q) (hq1 : q < 1) (hgap : 0 < gap) :
    ∃ ρ D : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < D ∧ ∀ (α : ℝ≥0) (δ : ℝ) (k : ℕ), 0 < (α : ℝ) → (α : ℝ) ≤ 1 → 0 ≤ δ → δ ≤ 1 → ∃ (r C : ℝ) (l : ℕ), 0 < r ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f : StackingFinitePhases n m, ‖f‖ ≤ r →
      let x₀ := (psi (1 / |Real.log τ|, 0)).1
      let x := (psi (1 / |Real.log τ|, f)).1
      (stackingPhaseMetricSeparated n m v x₀ gap → ∀ i : Fin (m + 2),
        let t : Fin 0 ⊕ Fin (stackHoles n m i) → ℝ := sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)
        let c : Fin 0 ⊕ Fin (stackHoles n m i) → ℝ := mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v x₀ i)
        MovesApart ρ t c ∧ SmallMove ρ t c (stackSheetShift x₀ x i) 0 ∧ (∀ j, ‖stackShift x₀ x i j‖ ≤ D * ‖f‖) ∧ ∀ κ₀ κ G₀ G,
          let B := stackingSheetBase τ α δ
          let m₀ := stackingSheetMarks v x₀ i κ₀ G₀
          let m₁ := stackingSheetMarks v x i κ G
          let K := l * (1 + |Real.log B.R|) ^ l
          SheetHeightRadii t c (sheetHole B.R m₀.tF) κ₀ (k * (1 + |Real.log B.R|) ^ k) → SheetHeightRadii (sheetTau m₁.tF) (mixAngle m₁.θF m₁.θH) (sheetHole B.R m₁.tF) κ (k * (1 + |Real.log B.R|) ^ k) →
            SheetLink B C K m₀ m₁ (moveMap ρ t c (stackSheetShift x₀ x i) 0) ∧ SheetLink B C K m₁ m₀ (moveInv ρ t c (stackSheetShift x₀ x i) 0)) ∧
      ∀ e : StackBridge n m,
        let S₀ := stackingCutLength |Real.log τ| (bridgeWeight v q τ (1 / |Real.log τ|, psi (1 / |Real.log τ|, 0)) e)
        let S := stackingCutLength |Real.log τ| (bridgeWeight v q τ (1 / |Real.log τ|, psi (1 / |Real.log τ|, f)) e)
        4 ≤ S₀ ∧ 4 ≤ S ∧ (∀ x y : ℝ, |neckStretch S₀ S x - neckStretch S₀ S y - (x - y)| ≤ 1 / 2 * |x - y|) ∧ ∃ h, NeckLink S₀ S (neckStretch S₀ S) h := by
  obtain ⟨ρ, r, D, hρ, hρ1, hr, hD, shifts⟩ := stacking_shifts_small v hs hq hq1 hgap (filledDoublingA (-(7 / 25)))
  refine ⟨ρ, D, hρ, hρ1, hD, fun α δ k hα hα1 hδ hδ1 => ?_⟩
  obtain ⟨C, s₀, hs₀, links⟩ := exists_good_links hα hα1 hρ hρ1
  obtain ⟨κ', hκ', sm⟩ := exists_smallMove
  obtain ⟨κ₂, hκ₂, link⟩ := exists_neck_link
  let l : ℕ := max (max k 1) ⌈2 / ρ⌉₊
  have l1 : k ≤ l := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : 1 ≤ l := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : 2 / ρ ≤ (l : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let N : ℝ := ∑ i, (stackHoles n m i : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let s := min s₀ (κ' * ρ)
  have ps : 0 < s := lt_min hs₀ (mul_pos hκ' hρ)
  let r' := min r (s / (N * D + 1))
  refine ⟨r', C, l, lt_min hr (by positivity), ?_⟩
  have lt : Tendsto (fun τ : ℝ => |Real.log τ|) (𝓝[>] 0) atTop := tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  filter_upwards [shifts, lt.eventually (eventually_operator_small (Nat.cast_nonneg l) l), lt.eventually_ge_atTop (max 1 (D * r / κ₂))] with τ shifts opsmall big
  intro f hf x₀ x
  refine ⟨fun sep i => ?_, fun e => ?_⟩
  swap
  · obtain ⟨h1, h2, h3, h4⟩ := (shifts f (hf.trans (min_le_left _ _))).2 e
    have b1 : 1 ≤ |Real.log τ| := (le_max_left _ _).trans big
    have b2 : D * r / κ₂ ≤ |Real.log τ| := (le_max_right _ _).trans big
    refine ⟨h1, h2, h4, link h1 (by linarith) (h3.trans ?_)⟩
    rw [div_le_iff₀ hκ₂] at b2
    rw [div_le_iff₀ (by linarith)]
    have : D * ‖f‖ ≤ D * r := mul_le_mul_of_nonneg_left (hf.trans (min_le_left _ _)) hD.le
    linarith
  let t : Fin 0 ⊕ Fin (stackHoles n m i) → ℝ := sheetTau (d := -(7 / 25)) (β := stackHoles n m i) (fun j : Fin 0 => j.elim0)
  let c : Fin 0 ⊕ Fin (stackHoles n m i) → ℝ := mixAngle (fun j : Fin 0 => j.elim0) (stackAngles v x₀ i)
  obtain ⟨ap, -, -, bd⟩ := (shifts f (hf.trans (min_le_left _ _))).1 i
  have ap := ap sep
  have hsum : ∑ j, ‖stackSheetShift x₀ x i j‖ ≤ s := by
    have h1 : ∑ j, ‖stackSheetShift x₀ x i j‖ = ∑ j, ‖stackShift x₀ x i j‖ := by
      rw [Fintype.sum_sum_type]
      simp [stackSheetShift]
    have h2 : (stackHoles n m i : ℝ) ≤ N := Finset.single_le_sum (f := fun i => (stackHoles n m i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    have h3 : ‖f‖ ≤ s / (N * D + 1) := hf.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    rw [h1]
    calc ∑ j, ‖stackShift x₀ x i j‖ ≤ stackHoles n m i * (D * ‖f‖) := (Finset.sum_le_card_nsmul _ _ _ fun j _ => bd j).trans_eq (by rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin])
      _ ≤ N * (D * ‖f‖) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ s := by nlinarith [norm_nonneg f]
  have ap' : MovesApart ρ t c := by
    intro j k ne p hj
    match j, k with
    | .inr j, .inr k => exact ap j k (fun h => ne (congrArg _ h)) p hj
    | .inl j, _ => exact j.elim0
    | _, .inl k => exact k.elim0
  have ed' : EdgeMoves (filledDoublingA (-(7 / 25))) ρ t (stackSheetShift x₀ x i) := by
    intro j
    match j with
    | .inr j => exact .inl ⟨rfl, rfl⟩
    | .inl j => exact j.elim0
  have small : SmallMove ρ t c (stackSheetShift x₀ x i) 0 := by
    refine sm hρ (by linarith [Real.pi_gt_three]) t c _ _ ?_
    have h1 := hsum.trans (min_le_right _ _)
    simp only [Pi.zero_apply, abs_zero, add_zero]
    rw [← Finset.sum_div, div_le_iff₀ hρ]
    exact h1
  refine ⟨ap', small, bd, fun κ₀ κ G₀ G => ?_⟩
  intro B m₀ m₁ K r₀ r₁
  have hx : 1 ≤ 1 + |Real.log B.R| := by linarith [abs_nonneg (Real.log B.R)]
  have hx' : 1 ≤ (1 + |Real.log B.R|) ^ l := one_le_pow₀ hx
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast l2
  have hlK : (l : ℝ) ≤ K := le_mul_of_one_le_right (by linarith) hx'
  have hK : 1 ≤ K := hl.trans hlK
  have hkK : k * (1 + |Real.log B.R|) ^ k ≤ K := mul_le_mul (Nat.cast_le.mpr l1) (pow_le_pow_right₀ hx l1) (by positivity) (by positivity)
  have hKρ : 1 / K ≤ ρ / 2 := by
    have h1 := l3.trans hlK
    rw [div_le_iff₀ hρ] at h1
    rw [div_le_iff₀ (by linarith)]
    linarith
  have good₀ : m₀.Good B.R K := ⟨fun j => j.elim0, fun j => j.elim0, ⟨r₀.above, r₀.le_one, r₀.disjoint, fun j => (r₀.inv_le j).trans hkK⟩⟩
  have good : m₁.Good B.R K := ⟨fun j => j.elim0, fun j => j.elim0, ⟨r₁.above, r₁.le_one, r₁.disjoint, fun j => (r₁.inv_le j).trans hkK⟩⟩
  refine links B m₀ m₁ _ _ rfl hδ hδ1 hK hKρ (opsmall _ B.pos rfl) good₀ good ap' ed' small ?_ (fun j => ?_) (fun j => ?_) fun j => ?_
  · simp only [Pi.zero_apply, abs_zero, add_zero]
    exact hsum.trans (min_le_left _ _)
  · match j with
    | .inr j => exact (add_zero _).symm
    | .inl j => exact j.elim0
  · match j with
    | .inr j => exact (stackShift_angle v x₀ x i j).symm
    | .inl j => exact j.elim0
  · match j with
    | .inr j =>
      change _ = (1 + (0 : ℝ)) * _
      rw [add_zero, one_mul]
      rfl
    | .inl j => exact j.elim0


end SteklovLean.Realization.Assembly

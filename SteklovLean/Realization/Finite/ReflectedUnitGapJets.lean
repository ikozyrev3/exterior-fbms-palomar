module

public import SteklovLean.Realization.Finite.ReflectedTwoHeightJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite


/-- The actual mixed reflected modes have a common summable majorant whenever
the two heights have at least one unit of combined exponential separation. -/
theorem greenReflectedMixedTerm_unit_gap_majorant (m r l : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ k : ℕ,
      ∀ t s phi : ℝ, 0 ≤ t → 0 ≤ s → 1 ≤ t + s - 2 * Real.artanh c →
        ‖greenReflectedMixedTerm m r l c (k + 2) t s phi‖ ≤ b k := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedMixedTerm_bound m r
  let N := m + r + l + 4
  let b := fun k : ℕ => C * (((k + 2 : ℕ) : ℝ) ^ N) * Real.exp (-((k : ℝ) + 2))
  have hq : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one N hq).mul_left C).comp_injective
    (show Function.Injective (fun k : ℕ => k + 2) from fun i j h => Nat.add_right_cancel h)
  have hb : Summable b := by
    convert hs using 1 <;> first | rfl |
      (funext k; dsimp [b, Function.comp_def];
        rw [show -((k : ℝ) + 2) = ((k + 2 : ℕ) : ℝ) * (-1) by push_cast; ring,
          Real.exp_nat_mul]; ring)
  refine ⟨b,hb,?_⟩
  intro c hc hc1 k t s phi ht hs hgap
  have ht0 : 0 ≤ t := ht
  have hs0 : 0 ≤ s := hs
  have hn : 0 ≤ ((k + 2 : ℕ) : ℝ) := by positivity
  have he : Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s - 2 * Real.artanh c)) ≤
      Real.exp (-((k : ℝ) + 2)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have hh := mul_nonneg hn (show 0 ≤ t + s - 2 * Real.artanh c - 1 by linarith)
    nlinarith
  rw [Real.norm_eq_abs]
  calc
    _ ≤ C * ((k + 2 : ℕ) : ℝ) ^ (m + r + l + 4) *
        Real.exp (-((k + 2 : ℕ) : ℝ) * (t + s - 2 * Real.artanh c)) :=
      hbound l c hc hc1 (k + 2) (by omega) t s phi ht0 hs0
    _ ≤ C * ((k + 2 : ℕ) : ℝ) ^ (m + r + l + 4) *
        Real.exp (-((k : ℝ) + 2)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = b k := by rfl

/-- Absolute summability of every genuine mixed jet under a one-unit gap. -/
theorem greenReflectedMixedTerm_summable_norm_unit_gap (m r l : ℕ) {c t s : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hgap : 1 ≤ t + s - 2 * Real.artanh c) (phi : ℝ) :
    Summable (fun k : ℕ => ‖greenReflectedMixedTerm m r l c (k + 2) t s phi‖) := by
  obtain ⟨b,hb,hbound⟩ := greenReflectedMixedTerm_unit_gap_majorant m r l
  exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
    (fun k => hbound c hc hc1 k t s phi ht hs hgap) hb


/-- The original reflected series has the required two-height exponential
decay as soon as both actual heights are nonnegative and their combined gap
is at least one. -/
theorem greenReflectedMixedJetSeries_far_bound_unit_gap (m r l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 0 < c → c < 1 → ∀ t s phi : ℝ,
      0 ≤ t → 0 ≤ s → 1 ≤ t + s - 2 * Real.artanh c →
      |greenReflectedMixedJetSeries m r l c t s phi| ≤
        C * Real.exp (-2 * (t + s - 2 * Real.artanh c)) := by
  obtain ⟨C,hC,hbound⟩ := greenReflectedMixedTerm_bound m r
  let N := m + r + l + 4
  let b := fun k : ℕ => C * (((k + 2 : ℕ) : ℝ) ^ N) * Real.exp (-(k : ℝ))
  have hq : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := ((summable_pow_mul_geometric_of_norm_lt_one N hq).mul_left C).comp_injective
    (show Function.Injective (fun k : ℕ => k + 2) from fun i j h => Nat.add_right_cancel h)
  have hb : Summable b := by
    have heq : b = (fun k : ℕ => Real.exp 2 *
        (C * ((((k + 2 : ℕ) : ℝ) ^ N) * Real.exp (-1) ^ (k + 2)))) := by
      funext k
      dsimp [b]
      rw [← Real.exp_nat_mul]
      have he : Real.exp (-(k : ℝ)) = Real.exp 2 * Real.exp (((k + 2 : ℕ) : ℝ) * (-1)) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [he]
      ring
    rw [heq]
    exact hs.mul_left (Real.exp 2)
  have hb0 : 0 ≤ ∑' k : ℕ, b k := tsum_nonneg (fun k => by dsimp [b]; positivity)
  refine ⟨(∑' k : ℕ, b k) + 1, by linarith, ?_⟩
  intro c hc hc1 t s phi ht hs0 hgap
  have hS := greenReflectedMixedTerm_summable_norm_unit_gap m r l hc hc1 ht hs0 hgap phi
  let H := t + s - 2 * Real.artanh c
  have hterm (k : ℕ) :
      ‖greenReflectedMixedTerm m r l c (k + 2) t s phi‖ ≤
        Real.exp (-2 * H) * b k := by
    have hn : 0 ≤ ((k : ℝ)) := Nat.cast_nonneg _
    have he : Real.exp (-((k + 2 : ℕ) : ℝ) * H) ≤
        Real.exp (-2 * H) * Real.exp (-(k : ℝ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      have hh := mul_nonneg hn (show 0 ≤ H - 1 by dsimp [H]; linarith)
      nlinarith
    rw [Real.norm_eq_abs]
    calc
      _ ≤ C * (((k + 2 : ℕ) : ℝ) ^ N) *
          Real.exp (-((k + 2 : ℕ) : ℝ) * H) := by
        have h := hbound l c hc hc1 (k + 2) (by omega) t s phi ht hs0
        simpa [N, H] using h
      _ ≤ C * (((k + 2 : ℕ) : ℝ) ^ N) *
          (Real.exp (-2 * H) * Real.exp (-(k : ℝ))) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = Real.exp (-2 * H) * b k := by dsimp [b]; ring
  unfold greenReflectedMixedJetSeries
  calc
    _ ≤ ∑' k : ℕ, ‖greenReflectedMixedTerm m r l c (k + 2) t s phi‖ := norm_tsum_le_tsum_norm hS
    _ ≤ ∑' k : ℕ, Real.exp (-2 * H) * b k := hS.tsum_le_tsum hterm (hb.mul_left _)
    _ = Real.exp (-2 * H) * (∑' k : ℕ, b k) := tsum_mul_left
    _ ≤ _ := by nlinarith [Real.exp_pos (-2 * H)]

end SteklovLean.Realization.Finite



module

public import SteklovLean.Realization.Analytic.BridgeParameters
public import SteklovLean.Realization.Analytic.InterpolantForce

@[expose] public section

/-! **lem:continuity: the interpolated bridges of the doubling and the force.** -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The matched data exist and the numbers of all bridges are small, uniformly on the force ball. -/
theorem doubling_numbers_small (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := ForceBallField.referenceData γ b d z
      let τ := referenceWaist γ b d
      let u := realizationCriticalParameter d
      (∀ i, ∃ (K : ℝ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d (1 / 2) K i B gap ∧
        let a := τ * A.fullWeight i
        let l := annulusRadius u (A.fullPole i).val.1
        SmallNumbers (Real.sqrt τ) (a, articleBridgeMiddleGraphTraceFreeCoefficient (curry B), a / l * finiteDoublingFullRadialForce d A i, a / l * finiteDoublingFullAngularForce d A i)) ∧
      ∀ j, ∃ (K : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d (1 / 2) K j B v ∧
        let a := τ * A.boundaryWeight j
        SmallNumbers (Real.sqrt τ) (a, articleBridgeMiddleGraphTraceFreeCoefficient B, 0, a * finiteDoublingBoundaryForce d A j / u) := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h21 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C₁, hC₁, full⟩ := matched_fullData γ b h2 h21
  obtain ⟨C₂, hC₂, half⟩ := matched_forcedHalfData γ b h2 h21
  obtain ⟨e₁, r₁, K₁, he₁, hr₁, hK₁, fd⟩ := doubling_full_data (ZMod γ) (ZMod b) h2 h21
  obtain ⟨e₂, r₂, K₂, he₂, hr₂, hK₂, hd2⟩ := doubling_half_data h2 h21
  let N := max 1 (max (max C₁ C₂) (max K₁ K₂))
  have N1 : 1 ≤ N := le_max_left _ _
  have nC₁ : C₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have nC₂ : C₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have nK₁ : K₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have nK₂ : K₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have cp := Real.cosh_pos 1
  let ε := min (min e₁ e₂) (min (min (1 / (N * (56 + 3 * N))) (1 / (2 * N * (Real.cosh 1 + 1)))) (min (1 / (24 * N ^ 2)) 1))
  have hε : 0 < ε := by positivity
  have p1 : ε ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have p2 : ε ≤ e₂ := (min_le_left _ _).trans (min_le_right _ _)
  have p3 : ε ≤ 1 / (N * (56 + 3 * N)) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have p4 : ε ≤ 1 / (2 * N * (Real.cosh 1 + 1)) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have p5 : ε ≤ 1 / (24 * N ^ 2) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have p6 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, _, win⟩ := matched_normal_window γ b (δ := ε) (κ := 1) hε one_pos
  filter_upwards [full, half, fd, win, matched_centres γ b, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h2)] with d full half fd win cen h0 h1 F hF z hz A τ u
  have d0 : (0 : ℝ) < d := h0
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  obtain ⟨-, -, -, -, hp, -, sm, -, -, -, -, hsep, -⟩ := win F hF z hz
  change Real.sqrt τ ≤ ε at sm
  refine ⟨fun i => ?_, fun j => ?_⟩
  · obtain ⟨z', hz', -, data⟩ := full F hF
    obtain rfl : z' = z := Subtype.ext (hz'.trans hz.symm)
    obtain ⟨B, gap, data⟩ := data i
    refine ⟨C₁, B, gap, data, ?_⟩
    obtain ⟨B', k', eB, mid, -⟩ := fd τ ht (sm.trans p1) A hp (cen F hF z' hz) hsep C₁ i B gap data
    have ek := traceFree_eq (B := curry B) (show 0 < 4 * Real.sqrt τ by positivity) eB mid
    obtain ⟨ha, haτ, hbc, -⟩ := data
    refine smallNumbers_of_bounds N1 ht (sm.trans p3) (sm.trans p4) (sm.trans p5) (sm.trans p6) ha (haτ.trans (mul_le_mul_of_nonneg_right nC₁ ht.le)) ?_ (hbc.trans (mul_le_mul_of_nonneg_right nC₁ ha.le))
    rw [ek]
    exact (mid.coeff hr₁).1.trans nK₁
  · obtain ⟨z', hz', -, data⟩ := half F hF
    obtain rfl : z' = z := Subtype.ext (hz'.trans hz.symm)
    obtain ⟨B, v, data⟩ := data j
    refine ⟨C₂, B, v, data, ?_⟩
    obtain ⟨B', k', eB, mid, -⟩ := hd2 d d0 h1.le τ ht (sm.trans p2) A hp C₂ j B v data
    have ek := traceFree_eq (show 0 < 4 * Real.sqrt τ by positivity) eB mid
    obtain ⟨ha, -, haτ, hbc, -⟩ := data
    refine smallNumbers_of_bounds N1 ht (sm.trans p3) (sm.trans p4) (sm.trans p5) (sm.trans p6) ha (haτ.trans (mul_le_mul_of_nonneg_right nC₂ ht.le)) ?_
      (by rw [abs_zero, zero_add]; exact hbc.trans (mul_le_mul_of_nonneg_right nC₂ ha.le))
    rw [ek]
    exact (mid.coeff hr₂).1.trans nK₂

/-- The numbers of a half bridge as numbers `(a, k, b, c)` with `b = 0`. -/
def halfNumbers' (γ b : ℕ) [NeZero γ] [NeZero b] (d r : ℝ) (j : ZMod b) (F : IndependentDoublingForces γ b) : ℝ × ℝ × ℝ × ℝ :=
  let n := halfNumbers γ b d r j F
  (n.1, n.2.1, 0, n.2.2)


end Steklov.Realization.Analytic

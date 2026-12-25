module

public import SteklovLean.Realization.Analytic.MiddleBase
public import SteklovLean.Realization.Analytic.StackingCut

@[expose] public section

/-! **prop:operator, the middle graphs of the stacking.** `stacking_middle_close`: every middle graph of a half bridge of the stacking differs from the graph of the base by at
most `C τ |log τ|` with three derivatives, on a ball of fixed radius. It applies to every graph which represents the middle surface over that ball. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

local notation "Pl" => ℝ × ℝ

theorem stacking_middle_close {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d → stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M + 2) (stackingHeightSourceCount N) a s α
      ∀ i, 0 < i ∧ i < M + 2 → ∀ j, (|stackMiddle a u i j| ≤ C * (τ * |Real.log τ|) ∧ |stackMiddleSlope a u i j| ≤ C * (τ * |Real.log τ|)) ∧
        ∀ (ψ : middlePoles (stackingHeightSourceCount N) i → ℝ) (X : Pl → Pl) (B : Pl → ℝ) (t : ℝ), (∀ l, ψ l ∈ Icc (min d 3) (2 * Real.pi - min d 3)) → t ≤ r →
          (∀ y ∈ ball (0 : Pl) t, ‖X y‖ < r ∧
            middleSurface W (((stackMiddle a u i j, stackMiddleSlope a u i j), ((α i + α (i + 1)) / 2, (middleWeight s i (M + 2), ψ))), X y) = (y, B y)) →
          ContDiffOn ℝ 3 (fun y => B y - markBase W y) (ball 0 t) ∧ ∀ k ≤ 3, ∀ y ∈ ball (0 : Pl) t, ‖iteratedFDeriv ℝ k (fun y => B y - markBase W y) y‖ ≤ C * (τ * |Real.log τ|) := by
  let d' := min d 3
  have hd' : 0 < d' := lt_min hd (by norm_num)
  let n := stackingHeightSourceCount N
  have fam (i : Fin (M + 2)) := middle_base_close (J := middlePoles n i.val) hW hd' (show 2 * Real.pi - d' < 2 * Real.pi by linarith)
  choose r C η hr hC hη H using fam
  let r₀ := Finset.univ.inf' Finset.univ_nonempty r
  let η₀ := Finset.univ.inf' Finset.univ_nonempty η
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hr i
  have hη₀ : 0 < η₀ := (Finset.lt_inf'_iff _).mpr fun i _ => hη i
  obtain ⟨C₁, hC₁, off⟩ := stackFactor_log N M
  obtain ⟨C₂, hC₂, slope⟩ := stack_slope_bound N M hd
  have hN := stackSize_pos N M
  let L := C₁ + C₂ + stackSize N M * Real.exp 1 + 1
  have hP : 0 < stackSize N M * Real.exp 1 := by positivity
  have hL : 0 < L := by positivity
  have hS : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine ⟨r₀, (1 + ∑ i, C i) * L, hr₀, by positivity, ?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim : Tendsto (fun τ : ℝ => τ * |Real.log τ|) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).abs
    simp only [Real.rpow_one, abs_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ ht
    rw [abs_mul, abs_of_pos (show 0 < τ from ht), mul_comm]
  filter_upwards [off, self_mem_nhdsWithin, h.eventually_lt_const zero_lt_one, h.eventually_lt_const (Real.exp_pos (-1)), h.eventually_lt_const (by positivity : 0 < d / 3),
    lim.eventually_lt_const (show 0 < η₀ / L by positivity)] with τ off ht ht1 hτe hτd small
  have ht : 0 < τ := ht
  intro w q z hq hq1 hs sep data α a s u i hi j
  have log1 : 1 ≤ |Real.log τ| := by
    have := (Real.log_lt_log ht hτe).le
    rw [Real.log_exp] at this
    rw [le_abs']; exact Or.inl this
  let ε := L * (τ * |Real.log τ|)
  have t0 : 0 < τ * |Real.log τ| := by positivity
  have tl : τ ≤ τ * |Real.log τ| := le_mul_of_one_le_right ht.le log1
  have hε : 0 < ε := by positivity
  have hεη : ε ≤ η₀ := by rw [lt_div_iff₀ hL] at small; linarith
  have le1 {c x : ℝ} (hc : c ≤ L) (hx : x ≤ c * (τ * |Real.log τ|)) : x ≤ ε := hx.trans (mul_le_mul_of_nonneg_right hc t0.le)
  have l1 : C₁ ≤ L := by simp only [L]; linarith
  have l2 : C₂ ≤ L := by simp only [L]; linarith
  have l3 : stackSize N M * Real.exp 1 ≤ L := by simp only [L]; linarith
  obtain ⟨mass, growth⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  have b1 : |stackMiddle a u i j| ≤ ε := le1 l1 ((stack_middle_bound hq hq1 ht ht1 hs sep (by linarith : 3 * τ ≤ d) data i hi j).1.trans off)
  have b2 : |stackMiddleSlope a u i j| ≤ ε := le1 l2 ((slope τ ht ht1 w q z hq hq1 hs sep data i hi j).trans (mul_le_mul_of_nonneg_left tl hC₂))
  have hpole : 0 ≤ 2 * (stackSize N M * (τ * Real.exp 1)) * stackPoleBound τ := mul_nonneg (by positivity) (stackPoleBound_nonneg τ)
  have b3 : |(α i + α (i + 1)) / 2| ≤ ε := by
    refine le1 l1 (le_trans ?_ off)
    have g1 := growth i (Finset.mem_Icc.mpr ⟨hi.1, hi.2.le⟩)
    have g2 := growth (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    change |α i| ≤ _ at g1
    change |α (i + 1)| ≤ _ at g2
    rw [abs_div, abs_two]
    have hg : 0 ≤ 4 * ((M + 2 : ℕ) : ℝ) * (τ * (2 * |Real.log τ|)) := by positivity
    unfold stackFactor
    linarith [abs_add_le (α i) (α (i + 1))]
  have one (k : ℕ) (hk : 0 < k ∧ k < M + 2) (l) : |s k l / 2| ≤ ε := by
    refine le1 l3 ?_
    have m1 := (Finset.single_le_sum (f := fun l => |s k l|) (fun l _ => abs_nonneg _) (Finset.mem_univ l)).trans (mass k hk)
    have m2 := mul_le_mul_of_nonneg_left tl hP.le
    rw [abs_div, abs_two]
    have := abs_nonneg (s k l)
    linarith
  have b4 : ∀ l, |middleWeight s i (M + 2) l| ≤ ε := by
    rintro (l | l)
    · simp only [middleWeight]; split_ifs with hk
      · exact one _ hk l
      · rw [abs_zero]; exact hε.le
    · simp only [middleWeight]; split_ifs with hk
      · rw [abs_neg]; exact one _ hk l
      · rw [abs_zero]; exact hε.le
  let i' : Fin (M + 2) := ⟨i, hi.2⟩
  have c1 : ε ≤ (1 + ∑ i, C i) * L * (τ * |Real.log τ|) := by
    rw [mul_assoc]; exact le_mul_of_one_le_left hε.le (by linarith)
  refine ⟨⟨b1.trans c1, b2.trans c1⟩, fun ψ X B t hψ ht hX => ?_⟩
  have rr : r₀ ≤ r i' := Finset.inf'_le _ (Finset.mem_univ i')
  obtain ⟨sB, bB⟩ := H i' _ _ _ _ ψ ε hε (hεη.trans (Finset.inf'_le _ (Finset.mem_univ i'))) b1 b2 b3 b4 hψ X B t (ht.trans rr) fun y hy => ⟨(hX y hy).1.trans_le rr, (hX y hy).2⟩
  refine ⟨sB, fun k hk y hy => (bB k hk y hy).trans ?_⟩
  have := Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_univ i')
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hε.le


end Steklov.Realization.Analytic.Collar

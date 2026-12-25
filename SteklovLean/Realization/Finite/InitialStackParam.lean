module

public import SteklovLean.Realization.Finite.ArticleStackingMiddleGraph

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Size of the parameters at a half centre of the stacking

The coefficient and the weights of the midpoint field are at most `K τ|log τ|`; the offset and the slope
of the moved frame are `o(√τ)`, and they are the value and the slope of the midpoint height.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

theorem stack_params {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) (N : ℕ → ℕ) (M : ℕ) {d : ℝ}
    (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ κ : ℝ, 0 < κ → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let s := stackingPhysicalWaist N M w q τ z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a s α
      ∀ i, 0 < i ∧ i < M+2 → ∀ j,
        max |(α i + α (i+1))/2| ‖middleWeight s i (M+2)‖ ≤ K*(τ*|Real.log τ|) ∧
        |stackMiddle a u i j| ≤ κ*Real.sqrt τ ∧ |stackMiddleSlope a u i j| ≤ κ*Real.sqrt τ ∧
        ∀ ψ : middlePoles (stackingHeightSourceCount N) i → ℝ,
          middleLifts a i (M+2) (show AddCircle (2*Real.pi) from a i j) ψ →
          (∀ l, ψ l ∈ Ioo (0:ℝ) (2*Real.pi)) →
          let H := fun y => middleHeight W (((α i + α (i+1))/2,(middleWeight s i (M+2),ψ)),y)
          H 0 = stackMiddle a u i j ∧ fderiv ℝ H 0 (1,0) = 0 ∧
            fderiv ℝ H 0 (0,1) = stackMiddleSlope a u i j := by
  let n := stackingHeightSourceCount N
  have hN := stackSize_pos N M
  let K₀ := 8*((M+2 : ℕ) : ℝ)+stackSize N M*Real.exp 1
  have hK₀ : 0 < K₀ := by unfold K₀; positivity
  refine ⟨K₀,hK₀,fun κ hκ => ?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stackFactor_small N M hκ,stack_middle_slope N M hd hκ,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-1)),
    h.eventually_lt_const (by positivity : 0 < d/3)]
    with τ small slope ht ht1 hτe hτd
  change 0 < τ at ht
  intro w q z hq hq1 hs sep data α a s u i hi j
  obtain ⟨mass,growth⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  obtain ⟨dslope,bslope⟩ := slope w q z hq hq1 hs sep data i hi j
  have boff : |stackMiddle a u i j| ≤ κ*Real.sqrt τ :=
    (stack_middle_bound hq hq1 ht ht1 hs sep (by linarith : 3*τ ≤ d) data i hi j).1.trans small
  have log1 : 1 ≤ |Real.log τ| := by
    have := (Real.log_lt_log ht hτe).le
    rw [Real.log_exp] at this
    rw [le_abs']
    exact Or.inl this
  have t0 : 0 ≤ τ*|Real.log τ| := by positivity
  have βK : |(α i + α (i+1))/2| ≤ K₀*(τ*|Real.log τ|) := by
    have g1 := growth i (Finset.mem_Icc.mpr ⟨hi.1,hi.2.le⟩)
    have g2 := growth (i+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    change |α i| ≤ _ at g1
    change |α (i+1)| ≤ _ at g2
    rw [abs_div,abs_two]
    have k : 8*((M+2 : ℕ) : ℝ) ≤ K₀ := by
      unfold K₀
      linarith [show 0 ≤ stackSize N M*Real.exp 1 by positivity]
    have := mul_le_mul_of_nonneg_right k t0
    linarith [abs_add_le (α i) (α (i+1))]
  have wK (l) : |middleWeight s i (M+2) l| ≤ K₀*(τ*|Real.log τ|) := by
    have k : stackSize N M*Real.exp 1 ≤ K₀ := by
      unfold K₀
      linarith [show 0 ≤ 8*((M+2 : ℕ) : ℝ) by positivity]
    have top : stackSize N M * (τ * Real.exp 1) ≤ K₀*(τ*|Real.log τ|) := by
      calc _ = stackSize N M*Real.exp 1*(τ*1) := by ring
        _ ≤ stackSize N M*Real.exp 1*(τ*|Real.log τ|) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right k t0
    have one {k : ℕ} (hk : 0 < k ∧ k < M+2) (l : Fin (n k)) : |s k l/2| ≤ K₀*(τ*|Real.log τ|) := by
      have h1 := (Finset.single_le_sum (f := fun j => |s k j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans (mass k hk)
      rw [abs_div,abs_two]
      linarith [abs_nonneg (s k l)]
    have z0 : (0:ℝ) ≤ K₀*(τ*|Real.log τ|) := by positivity
    rcases l with l|l
    · by_cases hk : 0 < i-1 ∧ i-1 < M+2
      · rw [middleWeight,ite_eq_left hk]
        exact one hk l
      · rw [middleWeight,ite_eq_right hk,abs_zero]
        exact z0
    · by_cases hk : 0 < i+1 ∧ i+1 < M+2
      · rw [middleWeight,ite_eq_left hk,abs_neg]
        exact one hk l
      · rw [middleWeight,ite_eq_right hk,abs_zero]
        exact z0
  refine ⟨max_le βK ((pi_norm_le_iff_of_nonneg (by positivity)).mpr wK),boff,bslope,
    fun ψ lifts hψ => ?_⟩
  obtain ⟨am,ap⟩ := stack_mark_away sep (by linarith : 3*(d/3) ≤ d) i hi j
  exact (middleHeight_jet hW a s α i j lifts hψ dslope
    (stack_middle_robin s α (by positivity) (a i j) am ap)).2

end SteklovLean.Realization.Finite.InitialError

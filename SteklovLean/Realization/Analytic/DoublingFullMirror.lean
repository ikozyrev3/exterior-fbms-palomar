module

public import SteklovLean.Realization.Analytic.ForceFactors
public import SteklovLean.Realization.Analytic.FullBridgeSymmetry
public import SteklovLean.Realization.Analytic.FullOuterMirror

@[expose] public section

/-! **The full bridges of the doublings are mirror images in space.** For small `d` and all small forces the bridges at the centres `i` and `-i`, built from any matched data, are carried to each other by the reflection of space (`doubling_full_necks_mirror`). The outer heights come from `fullGraphs_mirror`, the middle graphs and gaps from
`doubling_full_bridges_reflected`, and the bridges are thin since `a ≤ K τ`. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.FraserSargentProperEmbedding
namespace Steklov.Realization.Analytic
open Jets
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror

theorem thin_bounds {K k a b c s : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (hs1 : s ≤ 1) (hS : s * ((|K| + 1) ^ 2 * (10 + k)) ≤ 1 / 4) (ha : 0 < a) (haK : a ≤ K * s ^ 2) (hbc : |b| + |c| ≤ K * a) :
    2 * a ≤ s ∧ a * (10 + k) ≤ 1 / 2 ∧ |b| + |c| ≤ 1 / 4 ∧ 27 * a < 5 / 2 * s := by
  obtain ⟨P, hP⟩ : ∃ P, P = |K| + 1 := ⟨_, rfl⟩
  rw [← hP] at hS
  have P1 : 1 ≤ P := by linarith [abs_nonneg K]
  have KP : K ≤ P := by linarith [le_abs_self K]
  have PP : P ≤ P ^ 2 := by nlinarith
  have a1 : a ≤ P * s ^ 2 := haK.trans (mul_le_mul_of_nonneg_right KP (sq_nonneg s))
  have s2 : s ^ 2 ≤ s := by nlinarith
  have a2 : a ≤ P * s := a1.trans (mul_le_mul_of_nonneg_left s2 (by linarith))
  have t1 : s * P ^ 2 * 10 ≤ 1 / 4 := by
    have : 0 ≤ s * P ^ 2 * k := by positivity
    nlinarith
  have t2 : P * s ≤ s * P ^ 2 := by nlinarith
  have t3 : a ≤ 1 / 40 * s := by nlinarith
  refine ⟨by linarith, ?_, ?_, by linarith⟩
  · have := mul_le_mul_of_nonneg_right (a2.trans t2) (show 0 ≤ 10 + k by linarith)
    nlinarith
  · have h1 := hbc.trans (mul_le_mul_of_nonneg_right KP ha.le)
    have h2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ P by linarith)
    nlinarith

theorem cut_large {a s S : ℝ} (ha : 0 < a) (h : 27 * a < 5 / 2 * s) (hS : 0 < S) (hc : a * Real.cosh S = 5 / 2 * s) : 0 ≤ S - 1 ∧ 2 ≤ Real.cosh (S - 1) := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have c27 : 27 < Real.cosh S := by
    rw [← hc, mul_comm] at h
    exact lt_of_mul_lt_mul_left h ha.le
  have x3 : Real.exp 3 ≤ 27 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 3
      _ = 27 := by norm_num
  have S3 : 3 ≤ S := by
    by_contra! H
    rw [Real.cosh_eq] at c27
    linarith [Real.exp_le_exp.mpr H.le, Real.exp_le_exp.mpr (show -S ≤ S by linarith)]
  refine ⟨by linarith, ?_⟩
  have m : Real.exp 2 ≤ Real.exp (S - 1) := Real.exp_le_exp.mpr (by linarith)
  have x2 : 4 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-(S - 1))]

/-- The full bridges at `i` and `-i` are mirror images, for all matched data. -/
def FullNecksMirror (χ ψ : ℝ → ℝ) {γ b : ℕ} [NeZero γ] [NeZero b] (d τ α K : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b)) : Prop :=
  ∀ (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (h : fullGraphs A τ d) (B gap : ZMod γ → Pl → ℝ), (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) →
    ∀ (i : ZMod γ) (S : ℝ), 0 < S → τ * A.fullWeight i * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ v : Pl, τ * A.fullWeight i * Real.cosh v.1 ≤ 3 * Real.sqrt τ →
      fullPlace hc hc1 (A.fullPole (-i)).val (doublingFullNeck hc hc1 h χ ψ S (-i) (B (-i)) (gap (-i)) (flp v)) = Mir (fullPlace hc hc1 (A.fullPole i).val (doublingFullNeck hc hc1 h χ ψ S i (B i) (gap i) v))

/-- **The full bridges of the doublings are mirror images in space.** -/
theorem doubling_full_necks_mirror (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (K : ℝ) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → FullNecksMirror χ ψ d (referenceWaist γ b d) α K (referenceData γ b d z) := by
  obtain ⟨ε, r₀, K', hε, hr₀, hK', full⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  obtain ⟨δ, hδ, outer⟩ := fullGraphs_mirror
  let N := (|K| + 1) ^ 2 * (10 + K' / 4)
  have hN : 0 < N := by positivity
  let η := min (min ε δ) (min 1 (1 / (4 * N)))
  have hη : 0 < η := by positivity
  obtain ⟨_, _, win⟩ := matched_normal_window γ b hη one_pos
  filter_upwards [full, win, matched_centres γ b, doubling_full_bridges_reflected γ b, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d full win cen refl hd hd1 F hF z hz u0 u1 h B gap hB i S hS hcut v hv
  change 0 < d at hd
  have hA := referenceData_reflected z
  have ht : 0 < referenceWaist γ b d := finiteDoublingWaistScale_pos _ _
  obtain ⟨-, -, -, -, hp, -, small, -, -, -, -, hsep, ctrl, diff⟩ := win F hF z hz
  have s0 : 0 < Real.sqrt (referenceWaist γ b d) := Real.sqrt_pos.mpr ht
  obtain ⟨B', k', eB, mid, -⟩ := full _ ht (small.trans ((min_le_left _ _).trans (min_le_left _ _))) _ hp (cen F hF z hz) hsep K i (B i) (gap i) (hB i)
  have ek := traceFree_eq (B := Function.curry (B i)) (by positivity) eB mid
  have kK := (mid.coeff hr₀).1
  obtain ⟨a0, a1, a2, -⟩ := hB i
  have sN : Real.sqrt (referenceWaist γ b d) * N ≤ 1 / 4 := by
    have := small.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨t1, t2, t3, t4⟩ := thin_bounds (by positivity) s0 (small.trans ((min_le_right _ _).trans (min_le_left _ _))) sN a0 (by rw [Real.sq_sqrt ht.le]; exact a1) a2
  obtain ⟨S1, S2⟩ := cut_large a0 t4 hS hcut
  have R := refl _ hA α K B gap hB i
  refine doublingFullNeck_mirror u0 u1 hA h hψ S1 S2 i ?_ ?_ ?_ ?_ hv
  · refine smallFull_of_le hc he hs hn hm a0 t1 ?_ t3
    rw [ek]
    exact (mul_le_mul_of_nonneg_left (by linarith) a0.le).trans t2
  · intro x hx
    refine (R x).1 ?_
    have eR : articleInitialErrorMatchingRadius (referenceWaist γ b d) = 5 / 2 * Real.sqrt (referenceWaist γ b d) := rfl
    rw [eR]
    have q0 : 0 ≤ 4 * Real.sqrt (referenceWaist γ b d) := by positivity
    have h1 : |x.1| ≤ 4 * Real.sqrt (referenceWaist γ b d) := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) q0
    have h2 : |x.2| ≤ 4 * Real.sqrt (referenceWaist γ b d) := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) q0
    refine (max_le h1 h2 : ‖x‖ ≤ _).trans (by linarith)
  · intro x hx
    obtain ⟨l, u⟩ : articlePregluingRadiusSq x ∈ Icc (Real.sqrt (referenceWaist γ b d) ^ 2) ((4 * Real.sqrt (referenceWaist γ b d)) ^ 2) := hx
    have e : physicalRadiusFlatDisplacement x = Real.sqrt (articlePregluingRadiusSq x) := rfl
    refine (R x).2 ?_ ?_
    · rw [e]; exact Real.le_sqrt_of_sq_le l
    · rw [e]; exact Real.sqrt_le_iff.mpr ⟨by positivity, u⟩
  · intro s x hx
    exact outer u0 u1 (critical_neck_lower hd hd1) hA ht (small.trans ((min_le_left _ _).trans (min_le_right _ _))) ctrl diff h i s x hx


end Steklov.Realization.Analytic

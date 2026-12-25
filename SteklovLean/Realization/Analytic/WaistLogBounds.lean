module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.DoublingSheetWindow

@[expose] public section

/-! **Powers of `|log τ|`**, `τ = referenceWaist γ b d` the scale of the bridges at the force `0`. Functions of `d` bounded by `C |log τ|^m` are closed under sums, products and powers, contain `d⁻¹` and the logarithm of the cut radius, and `f τ → 0` for each of them. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Set Filter
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter (waist_log_lower waist_power)
open SteklovLean.Realization.Finite.BridgeScale (waist_eventually)
set_option autoImplicit false

/-- For small `d` the function `f` is between `0` and `C |log τ|^m`. -/
def LogBounded (γ b : ℕ) [NeZero γ] [NeZero b] (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ f d ∧ f d ≤ C * |Real.log (referenceWaist γ b d)| ^ m

section
variable {γ b : ℕ} [NeZero γ] [NeZero b] {f g : ℝ → ℝ}

/-- The scale is at most `exp (-Γ / (2 d))`. -/
theorem referenceWaist_varsigma (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, doublingVarsigma (input γ b (branchRadius γ b) d 0) ≤ -(doublingSourceGamma γ b / 2) := by
  have hg := doublingSourceGamma_pos γ b
  obtain ⟨_, _, _, e, he, E⟩ := Classical.choose_spec (estimates γ b)
  filter_upwards [E, he.eventually_lt_const (half_pos hg)] with d est small
  have h1 := (est 0 (by rw [norm_zero]; positivity)).2.1
  have h2 := (doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d 0) (regularPolygonDoublingCoordinates γ b)).1.trans (h1.trans small.le)
  change |doublingVarsigma (input γ b (branchRadius γ b) d 0) - (-doublingSourceGamma γ b)| ≤ _ at h2
  linarith [(abs_le.mp h2).2]

theorem waist_log_large (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ |Real.log (referenceWaist γ b d)| ∧ referenceWaist γ b d ≤ 1 := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have large : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ |Real.log t| := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop 1
  filter_upwards [referenceWaist_varsigma γ b, waist_eventually gp (large.and (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)))] with d hv h using h _ hv

theorem LogBounded.const {c : ℝ} (hc : 0 ≤ c) : LogBounded γ b fun _ => c := ⟨c, 0, hc, .of_forall fun d => by simp [hc]⟩
theorem LogBounded.log (γ b : ℕ) [NeZero γ] [NeZero b] : LogBounded γ b fun d => |Real.log (referenceWaist γ b d)| := ⟨1, 1, zero_le_one, .of_forall fun d => by simp⟩

theorem LogBounded.mono (h : LogBounded γ b f) (hg : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 ≤ g d ∧ g d ≤ f d) : LogBounded γ b g := by
  obtain ⟨C, m, hC, h⟩ := h
  refine ⟨C, m, hC, ?_⟩
  filter_upwards [h, hg] with d h hg using ⟨hg.1, hg.2.trans h.2⟩

theorem LogBounded.mul (h : LogBounded γ b f) (h' : LogBounded γ b g) : LogBounded γ b fun d => f d * g d := by
  obtain ⟨C, m, hC, h⟩ := h
  obtain ⟨C', m', hC', h'⟩ := h'
  refine ⟨C * C', m + m', mul_nonneg hC hC', ?_⟩
  filter_upwards [h, h'] with d h h'
  refine ⟨mul_nonneg h.1 h'.1, (mul_le_mul h.2 h'.2 h'.1 (by positivity)).trans_eq ?_⟩
  rw [pow_add]; ring

theorem LogBounded.add (h : LogBounded γ b f) (h' : LogBounded γ b g) : LogBounded γ b fun d => f d + g d := by
  obtain ⟨C, m, hC, h⟩ := h
  obtain ⟨C', m', hC', h'⟩ := h'
  refine ⟨C + C', m + m', add_nonneg hC hC', ?_⟩
  filter_upwards [h, h', waist_log_large γ b] with d h h' l
  refine ⟨add_nonneg h.1 h'.1, ?_⟩
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l.1 (Nat.le_add_right m m')) hC
  have a' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l.1 (Nat.le_add_left m' m)) hC'
  linarith [h.2, h'.2]

theorem LogBounded.pow (h : LogBounded γ b f) (n : ℕ) : LogBounded γ b fun d => f d ^ n := by
  induction n with
  | zero => simpa using LogBounded.const (γ := γ) (b := b) zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem LogBounded.inv (γ b : ℕ) [NeZero γ] [NeZero b] : LogBounded γ b fun d => d⁻¹ := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨(doublingSourceGamma γ b / 2)⁻¹, 1, by positivity, ?_⟩
  filter_upwards [referenceWaist_varsigma γ b, self_mem_nhdsWithin] with d hv (hd : 0 < d)
  refine ⟨(inv_pos.mpr hd).le, ?_⟩
  rw [pow_one]
  exact (waist_log_lower gp hd hv).2.trans_eq (div_eq_inv_mul _ _)

/-- The logarithm of the cut radius `(5/2) √τ`. -/
theorem LogBounded.radius (γ b : ℕ) [NeZero γ] [NeZero b] : LogBounded γ b fun d => 1 + |Real.log (5 / 2 * Real.sqrt (referenceWaist γ b d))| := by
  refine ((LogBounded.const (γ := γ) (b := b) (c := 1 + |Real.log (5 / 2)|) (by positivity)).add (LogBounded.log γ b)).mono (.of_forall fun d => ⟨by positivity, ?_⟩)
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr ht).ne', Real.log_sqrt ht.le]
  have a := abs_add_le (Real.log (5 / 2)) (Real.log (referenceWaist γ b d) / 2)
  rw [abs_div, abs_two] at a
  have b' := abs_nonneg (Real.log (referenceWaist γ b d))
  change 1 + _ ≤ 1 + _ + _
  linarith

/-- `f τ` is small. -/
theorem LogBounded.small (h : LogBounded γ b f) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, f d * referenceWaist γ b d ≤ ε := by
  obtain ⟨C, m, hC, h⟩ := h
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have hε' : 0 < ε / (C + 1) := by positivity
  filter_upwards [h, referenceWaist_varsigma γ b, waist_power gp hε' m 0, waist_log_large γ b, self_mem_nhdsWithin] with d h hv p l (hd : 0 < d)
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  have q := p _ hv
  simp only [pow_zero, mul_one] at q
  change Real.sqrt (referenceWaist γ b d) * (d⁻¹ + |Real.log (referenceWaist γ b d)|) ^ m ≤ _ at q
  have di := (inv_pos.mpr hd).le
  have q' : Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| ^ m ≤ ε / (C + 1) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _) (Real.sqrt_nonneg _)).trans q
  have s1 : Real.sqrt (referenceWaist γ b d) ≤ 1 := Real.sqrt_le_one.mpr l.2
  have st : referenceWaist γ b d ≤ Real.sqrt (referenceWaist γ b d) := by
    have := Real.mul_self_sqrt ht.le
    nlinarith [Real.sqrt_nonneg (referenceWaist γ b d)]
  calc f d * referenceWaist γ b d ≤ C * |Real.log (referenceWaist γ b d)| ^ m * Real.sqrt (referenceWaist γ b d) := mul_le_mul h.2 st ht.le (by positivity)
    _ = C * (Real.sqrt (referenceWaist γ b d) * |Real.log (referenceWaist γ b d)| ^ m) := by ring
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left q' hC
    _ ≤ (C + 1) * (ε / (C + 1)) := by gcongr; linarith
    _ = ε := by field_simp
end


end Steklov.Realization.Analytic

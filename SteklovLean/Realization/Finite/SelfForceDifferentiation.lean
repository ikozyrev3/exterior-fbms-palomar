module

public import SteklovLean.Realization.Finite.SelfForceDiagonal

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Explicit derivative of the ORIGINAL reflected summand. -/
def selfForceReflectionDerivative (c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  greenModeReflection c n * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c)) *
    (2 * ((n : ℝ) + radialW t) * (1 - radialW t ^ 2) -
      2 * (n : ℝ) * ((n : ℝ) + radialW t) ^ 2) /
    ((n : ℝ) * ((n : ℝ) ^ 2 - 1))

theorem selfForceReflectionTerm_hasDerivAt (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (selfForceReflectionTerm c n) (selfForceReflectionDerivative c n t) t := by
  have he := (((hasDerivAt_id t).sub_const (Real.artanh c)).const_mul (-2 * (n : ℝ))).exp
  have ha := (radialW_derivative t).const_add (n : ℝ)
  have hh := (((he.const_mul (greenModeReflection c n)).mul (ha.pow 2)).div_const
    ((n : ℝ) * ((n : ℝ) ^ 2 - 1)))
  change HasDerivAt (fun s => greenModeReflection c n *
    Real.exp (-2 * (n : ℝ) * (s - Real.artanh c)) * ((n : ℝ) + radialW s) ^ 2 /
      ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) _ t
  convert hh using 1 <;> first | rfl |
    (simp only [id_eq, Pi.pow_apply, Nat.reduceSub, pow_one];
      unfold selfForceReflectionDerivative; ring)

theorem selfForceReflectionTerm_contDiff (c : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (selfForceReflectionTerm c n) := by
  unfold selfForceReflectionTerm
  fun_prop

/-- The actual derivative factors by the ORIGINAL summand. The positive
frequency gap makes the denominator nonzero; it is not an extra premise. -/
theorem selfForceReflectionDerivative_factor (c : ℝ) {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    selfForceReflectionDerivative c n t =
      (-2 * (n : ℝ) + 2 * (1 - radialW t ^ 2) / ((n : ℝ) + radialW t)) *
        selfForceReflectionTerm c n t := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw := (abs_le.mp (radialW_abs_le_one t)).1
  have ha : (n : ℝ) + radialW t ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn2 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  unfold selfForceReflectionDerivative selfForceReflectionTerm
  field_simp
  ring

/-- A genuine bound on the ACTUAL derivatives, uniform in height and
frequency. It yields a locally summable majorant strictly above t0. -/
theorem selfForceReflectionDerivative_bound {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {n : ℕ} (hn : 2 ≤ n) (t : ℝ) :
    |selfForceReflectionDerivative c n t| ≤
      60 * (n : ℝ) * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c)) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hw := abs_le.mp (radialW_abs_le_one t)
  have ha : 1 ≤ (n : ℝ) + radialW t := by linarith
  have hap : 0 < (n : ℝ) + radialW t := by linarith
  have hw2 : 0 ≤ 1 - radialW t ^ 2 := by nlinarith [sq_nonneg (radialW t)]
  have hfrac0 : 0 ≤ (1 - radialW t ^ 2) / ((n : ℝ) + radialW t) := div_nonneg hw2 hap.le
  have hfrac1 : (1 - radialW t ^ 2) / ((n : ℝ) + radialW t) ≤ 1 := by
    apply (div_le_iff₀ hap).mpr
    nlinarith [sq_nonneg (radialW t)]
  have hcoef : |(-2 * (n : ℝ) + 2 * (1 - radialW t ^ 2) / ((n : ℝ) + radialW t))| ≤ 3 * (n : ℝ) := by
    rw [mul_div_assoc]
    apply abs_le.mpr
    constructor <;> linarith
  rw [selfForceReflectionDerivative_factor c hn t, abs_mul]
  calc
    _ ≤ (3 * (n : ℝ)) * (20 * Real.exp (-2 * (n : ℝ) * (t - Real.artanh c))) :=
      mul_le_mul hcoef (selfForceReflectionTerm_bound hc hc1 hn t) (abs_nonneg _)
        (by positivity)
    _ = _ := by ring

/-- A single summable majorant for actual values AND actual derivatives on
each entire closed interior tail [R,infinity), not just at one height. -/
theorem selfForceReflection_uniform_majorant {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {R : ℝ} (hR : Real.artanh c < R) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ k : ℕ, ∀ t : ℝ, R ≤ t →
      ‖selfForceReflectionTerm c (k + 2) t‖ ≤ b k ∧
      ‖deriv (selfForceReflectionTerm c (k + 2)) t‖ ≤ b k := by
  let b : ℕ → ℝ := fun k => 60 * ((k + 2 : ℕ) : ℝ) *
    Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * (R - Real.artanh c))
  have hr : ‖Real.exp (-2 * (R - Real.artanh c))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hh : Summable (fun n : ℕ => 60 * ((n : ℝ) * Real.exp (-2 * (R - Real.artanh c)) ^ n)) := by
    have hg : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-2 * (R - Real.artanh c)) ^ n) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one (1 : ℕ) hr
    exact hg.mul_left 60
  have heq : b = (fun n : ℕ => 60 * ((n : ℝ) * Real.exp (-2 * (R - Real.artanh c)) ^ n)) ∘
      (fun k : ℕ => k + 2) := by
    funext k
    dsimp only [b, Function.comp_def]
    rw [show -2 * ((k + 2 : ℕ) : ℝ) * (R - Real.artanh c) =
      ((k + 2 : ℕ) : ℝ) * (-2 * (R - Real.artanh c)) by ring, Real.exp_nat_mul]
    ring
  have hb : Summable b := by
    rw [heq]
    exact hh.comp_injective (fun a b h => Nat.add_right_cancel h)
  refine ⟨b, hb, ?_⟩
  intro k t ht
  have hn : 2 ≤ k + 2 := by omega
  have hnreal : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hn
  have hE : Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * (t - Real.artanh c)) ≤
      Real.exp (-2 * ((k + 2 : ℕ) : ℝ) * (R - Real.artanh c)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  constructor
  · rw [Real.norm_eq_abs]
    apply (selfForceReflectionTerm_bound hc hc1 hn t).trans
    change 20 * Real.exp _ ≤ 60 * ((k + 2 : ℕ) : ℝ) * Real.exp _
    exact mul_le_mul (by linarith) hE (Real.exp_pos _).le (by positivity)
  · rw [(selfForceReflectionTerm_hasDerivAt c (k + 2) t).deriv, Real.norm_eq_abs]
    exact (selfForceReflectionDerivative_bound hc hc1 hn t).trans
      (mul_le_mul_of_nonneg_left hE (by positivity))


def selfForceReflectionSeries (c t : ℝ) : ℝ :=
  ∑' k : ℕ, selfForceReflectionTerm c (k + 2) t

def selfForceReflectionDerivativeSeries (c t : ℝ) : ℝ :=
  ∑' k : ℕ, selfForceReflectionDerivative c (k + 2) t

/-- Actual absolute convergence of the derivative series at EVERY interior
height, derived from the common majorant. -/
theorem selfForceReflectionDerivative_summable_norm {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t : ℝ} (ht : Real.artanh c < t) :
    Summable (fun k : ℕ => ‖selfForceReflectionDerivative c (k + 2) t‖) := by
  obtain ⟨b, hb, hbound⟩ := selfForceReflection_uniform_majorant hc hc1 ht
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hb
  intro k
  rw [← (selfForceReflectionTerm_hasDerivAt c (k + 2) t).deriv]
  exact (hbound k t le_rfl).2


/-- Actual differentiation of the ORIGINAL reflection series at EVERY
interior height. Local uniform derivative bounds and actual summability
prove the exchange; no exchange or derivative formula is assumed. -/
theorem selfForceReflectionSeries_hasDerivAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t : ℝ} (ht : Real.artanh c < t) :
    HasDerivAt (selfForceReflectionSeries c) (selfForceReflectionDerivativeSeries c t) t := by
  let R := (Real.artanh c + t) / 2
  have hR : Real.artanh c < R := by dsimp [R]; linarith
  have hRt : R < t := by dsimp [R]; linarith
  obtain ⟨b, hb, hbound⟩ := selfForceReflection_uniform_majorant hc hc1 hR
  apply hasDerivAt_tsum_of_isPreconnected hb isOpen_Ioi (convex_Ioi R).isPreconnected
    (fun k y _ => selfForceReflectionTerm_hasDerivAt c (k + 2) y) _ hRt
    (selfForceReflectionTerm_summable hc hc1 ht) hRt
  intro k y hy
  rw [← (selfForceReflectionTerm_hasDerivAt c (k + 2) y).deriv]
  exact (hbound k y hy.le).2


/-- Explicit derivative of the literal source R1; the diagonal derivative
is the ACTUAL derivative of the original exceptional Green product. -/
def selfForceR1Derivative (c t : ℝ) : ℝ :=
  2 * deriv (fun s => greenFirstKernel c s s) t + radialSech t ^ 2 * radialW t / 2 -
    selfForceReflectionDerivativeSeries c t

theorem selfForceR1_hasDerivAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t : ℝ} (ht : Real.artanh c < t) :
    HasDerivAt (selfForceR1 c) (selfForceR1Derivative c t) t := by
  have hG := (((greenFirstKernel_diagonal_contDiff c).differentiable (by simp)) t).hasDerivAt
  have hS := ((radialSech_derivative t).pow 2).div_const (4 : ℝ)
  have hh := (((hG.const_mul 2).add_const 1).sub hS).sub
    (selfForceReflectionSeries_hasDerivAt hc hc1 ht)
  change HasDerivAt (fun s => 2 * greenFirstKernel c s s + 1 - radialSech s ^ 2 / 4 -
    selfForceReflectionSeries c s) _ t
  convert hh using 1 <;> first | rfl |
    (simp only [Nat.reduceSub, pow_one];
      unfold selfForceR1Derivative; ring)

theorem selfForceR1_derivative {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {t : ℝ} (ht : Real.artanh c < t) : deriv (selfForceR1 c) t = selfForceR1Derivative c t :=
  (selfForceR1_hasDerivAt hc hc1 ht).deriv


end SteklovLean.Realization.Finite



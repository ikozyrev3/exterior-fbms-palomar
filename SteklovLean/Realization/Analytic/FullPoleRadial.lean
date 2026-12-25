module

public import SteklovLean.Realization.Analytic.LogPoleSmoothedSeed
public import SteklovLean.Realization.Analytic.SheetSource

@[expose] public section

/-! For lem:sheet and (eq:monopole) at the full centres. In the unconjugated equation `w_tt + w_θθ + V(t) w = 0`,
`V = 2 sech²`, the seed `log ρ (1 - V(t₀) ρ²/4)` at a full centre has a residual which is Hölder continuous across the
centre: its leading part is `(V(t) - V(t₀)) log ρ`. So the correction does not depend on a cut radius. Here the residual
of the seed with cutoff is written as a function of `t` and `ρ`, and is shown to be a source on the filled sheet. -/

noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_75fd8875_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Bounded by `K`, and Hölder with constant `K` at distances up to one. -/
def IsBddHolder {X : Type*} [MetricSpace X] (α : ℝ≥0) (K : ℝ) (f : X → ℝ) : Prop :=
  (∀ x, |f x| ≤ K) ∧ ∀ x y, dist x y ≤ 1 → |f x - f y| ≤ K * dist x y ^ (α : ℝ)

section
variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {f g : X → ℝ} {K L : ℝ}

theorem IsBddHolder.add (hf : IsBddHolder α K f) (hg : IsBddHolder α L g) : IsBddHolder α (K + L) (fun x => f x + g x) :=
  ⟨fun x => (abs_add_le _ _).trans (add_le_add (hf.1 x) (hg.1 x)), fun x y h => by
    have e : f x + g x - (f y + g y) = (f x - f y) + (g x - g y) := by ring
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf.2 x y h) (hg.2 x y h))⟩

theorem IsBddHolder.mul (hK : 0 ≤ K) (hf : IsBddHolder α K f) (hg : IsBddHolder α L g) :
    IsBddHolder α (2 * K * L) (fun x => f x * g x) := by
  have h0 (x : X) : 0 ≤ L := (abs_nonneg _).trans (hg.1 x)
  refine ⟨fun x => ?_, fun x y h => ?_⟩
  · rw [abs_mul]
    have := mul_le_mul (hf.1 x) (hg.1 x) (abs_nonneg _) hK
    have := mul_nonneg hK (h0 x)
    linarith
  · have e : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
    have hr : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    have h1 := mul_le_mul (hf.1 x) (hg.2 x y h) (abs_nonneg _) hK
    have h2 := mul_le_mul (hf.2 x y h) (hg.1 y) (abs_nonneg _) (mul_nonneg hK hr)
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith

theorem isBddHolder_of_lipschitz (hα1 : (α : ℝ) ≤ 1) (hK : 0 ≤ K) (h0 : ∀ x, |f x| ≤ K)
    (h1 : ∀ x y, |f x - f y| ≤ K * dist x y) : IsBddHolder α K f :=
  ⟨h0, fun x y h => (h1 x y).trans (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one dist_nonneg h hα1) hK)⟩

theorem IsBddHolder.mono (h : IsBddHolder α K f) (hKL : K ≤ L) : IsBddHolder α L f :=
  ⟨fun x => (h.1 x).trans hKL, fun x y hd => (h.2 x y hd).trans
    (mul_le_mul_of_nonneg_right hKL (Real.rpow_nonneg dist_nonneg _))⟩

/-- Such functions are sources. -/
theorem IsBddHolder.exists_source (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (hK : 0 ≤ K) (h : IsBddHolder α K f) :
    ∃ F : Source X α, (∀ x, values F x = f x) ∧ ‖F‖ ≤ 9 * K := by
  obtain ⟨F, h1, h2, h3⟩ := exists_source_of_local hα hα1 one_pos h.1 hK
    (fun x y hd => by rw [div_one]; exact h.2 x y (by linarith))
  rw [max_eq_left hK] at h2 h3
  rw [Real.one_rpow, div_one] at h3
  exact ⟨F, h1, by rw [norm_source_eq]; exact max_le (by linarith) (by linarith)⟩

/-- A Lipschitz function vanishing to first order at `ρ = 0`, times a function with the growth of `ρ^(α-1)`. -/
theorem isBddHolder_vanishing_mul (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {ρ m : X → ℝ} {l : ℝ → ℝ} {A : ℝ} (hK : 0 ≤ K)
    (hA : 0 ≤ A) (hρ0 : ∀ x, 0 ≤ ρ x) (hρ : ∀ x y, |ρ x - ρ y| ≤ 2 * dist x y) (hm0 : ∀ x, |m x| ≤ K * ρ x)
    (hm : ∀ x y, |m x - m y| ≤ K * dist x y) (hl1 : ∀ s, 0 < s → |l s| ≤ A * s ^ ((α : ℝ) - 1)) (hl0 : ∀ s, 1 ≤ s → l s = 0)
    (hl2 : ∀ s s', 0 < s → |s - s'| ≤ s / 2 → |l s - l s'| ≤ A * s ^ ((α : ℝ) - 2) * |s - s'|) :
    IsBddHolder α (10 * (K * A)) (fun x => m x * l (ρ x)) := by
  have hKA : 0 ≤ K * A := mul_nonneg hK hA
  have hsize (x : X) : |m x * l (ρ x)| ≤ K * A * ρ x ^ (α : ℝ) := by
    rcases (hρ0 x).eq_or_lt with h | h
    · have h1 : m x = 0 := by
        have := hm0 x
        rw [← h, mul_zero] at this
        exact abs_nonpos_iff.mp this
      rw [h1, zero_mul, abs_zero]
      exact mul_nonneg hKA (Real.rpow_nonneg (hρ0 x) _)
    · rw [abs_mul]
      have h1 := mul_le_mul (hm0 x) (hl1 _ h) (abs_nonneg _) (mul_nonneg hK h.le)
      refine h1.trans_eq ?_
      rw [Real.rpow_sub_one h.ne']
      field_simp
  refine ⟨fun x => ?_, fun x y _ => ?_⟩
  · rcases le_or_gt 1 (ρ x) with h | h
    · simp only [hl0 _ h, mul_zero, abs_zero]
      positivity
    · have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one (hρ0 x) h.le hα.le) hKA
      linarith [hsize x]
  · set D := dist x y with hD
    have hD0 : 0 ≤ D := dist_nonneg
    have hDα : 0 ≤ D ^ (α : ℝ) := Real.rpow_nonneg hD0 _
    have hxy := abs_le.mp (hρ x y)
    rcases le_or_gt (ρ x) (4 * D) with h | h
    · have h4 : ρ x ^ (α : ℝ) ≤ 4 * D ^ (α : ℝ) := by
        refine (Real.rpow_le_rpow (hρ0 x) h hα.le).trans ?_
        rw [Real.mul_rpow (by norm_num) hD0]
        refine mul_le_mul_of_nonneg_right ?_ hDα
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα1
      have h6 : ρ y ^ (α : ℝ) ≤ 6 * D ^ (α : ℝ) := by
        refine (Real.rpow_le_rpow (hρ0 y) (by linarith : ρ y ≤ 6 * D) hα.le).trans ?_
        rw [Real.mul_rpow (by norm_num) hD0]
        refine mul_le_mul_of_nonneg_right ?_ hDα
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6) hα1
      have h1 := (hsize x).trans (mul_le_mul_of_nonneg_left h4 hKA)
      have h2 := (hsize y).trans (mul_le_mul_of_nonneg_left h6 hKA)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · have hx : 0 < ρ x := by linarith
      have hy : ρ x / 2 ≤ ρ y := by linarith
      have hy0 : 0 < ρ y := by linarith
      have e : m x * l (ρ x) - m y * l (ρ y) = m x * (l (ρ x) - l (ρ y)) + (m x - m y) * l (ρ y) := by ring
      have hp : ρ x ^ ((α : ℝ) - 1) * D ≤ D ^ (α : ℝ) := by
        rcases hD0.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero]; exact Real.rpow_nonneg le_rfl _
        · have h1 := Real.rpow_le_rpow_of_nonpos h0 (by linarith : D ≤ ρ x) (by linarith : (α : ℝ) - 1 ≤ 0)
          calc _ ≤ D ^ ((α : ℝ) - 1) * D := mul_le_mul_of_nonneg_right h1 hD0
            _ = D ^ (α : ℝ) := by rw [Real.rpow_sub_one h0.ne']; field_simp
      have h1 : |m x * (l (ρ x) - l (ρ y))| ≤ K * A * (2 * (ρ x ^ ((α : ℝ) - 1) * D)) := by
        rw [abs_mul]
        have h2 := (hl2 (ρ x) (ρ y) hx ((hρ x y).trans (by linarith))).trans
          (mul_le_mul_of_nonneg_left (show |ρ x - ρ y| ≤ 2 * D from hρ x y) (mul_nonneg hA (Real.rpow_nonneg hx.le _)))
        refine (mul_le_mul (hm0 x) h2 (abs_nonneg _) (mul_nonneg hK hx.le)).trans_eq ?_
        rw [show (α : ℝ) - 2 = (α : ℝ) - 1 - 1 by ring, Real.rpow_sub_one hx.ne' ((α : ℝ) - 1)]
        field_simp
      have h3 : ρ y ^ ((α : ℝ) - 1) ≤ 2 * ρ x ^ ((α : ℝ) - 1) := by
        have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) hy (by linarith : (α : ℝ) - 1 ≤ 0)
        refine h2.trans ?_
        rw [Real.div_rpow hx.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _)
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : -((α : ℝ) - 1) ≤ 1)
      have h4 : |(m x - m y) * l (ρ y)| ≤ K * A * (2 * (ρ x ^ ((α : ℝ) - 1) * D)) := by
        rw [abs_mul]
        refine (mul_le_mul (hm x y) ((hl1 _ hy0).trans (mul_le_mul_of_nonneg_left h3 hA)) (abs_nonneg _)
          (mul_nonneg hK hD0)).trans_eq (by ring)
      rw [e]
      have h5 := mul_le_mul_of_nonneg_left hp hKA
      have h6 := mul_nonneg hKA hDα
      calc _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h4)
        _ ≤ _ := by linarith

end

/-- The cutoff in the seed, as a function of `q = ρ²`: one for `ρ ≤ r₀`, zero for `ρ ≥ 2 r₀`. The index is the order of the
derivative. -/
def poleCut (r0 : ℝ) (n : ℕ) (q : ℝ) : ℝ := filledRadialCutoffDerivative n (q / r0 ^ 2) / (r0 ^ 2) ^ n

section
variable {r0 : ℝ} (hr0 : 0 < r0)
include hr0

omit hr0 in
theorem poleCut_hasDerivAt (n : ℕ) (q : ℝ) : HasDerivAt (poleCut r0 n) (poleCut r0 (n + 1) q) q := by
  have h := ((filledRadialCutoffDerivative_hasDerivAt n (q / r0 ^ 2)).comp q ((hasDerivAt_id q).div_const (r0 ^ 2))).div_const
    ((r0 ^ 2) ^ n)
  refine h.congr_deriv ?_
  unfold poleCut
  rw [pow_succ (r0 ^ 2) n]
  ring

omit hr0 in
theorem poleCut_contDiff (n : ℕ) : ContDiff ℝ ∞ (poleCut r0 n) := by
  have h : ContDiff ℝ ∞ (filledRadialCutoffDerivative n) := by
    have h0 : ContDiff ℝ ∞ filledRadialCutoffProfile := filledRadialCutoffProfile.contDiff
    have h1 := h0.iterate_deriv n
    rwa [← iteratedDeriv_eq_iterate] at h1
  exact (h.comp (contDiff_id.div_const _)).div_const _

theorem poleCut_one {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ r0 ^ 2) : poleCut r0 0 q = 1 := by
  unfold poleCut
  rw [pow_zero, div_one]
  have : |q / r0 ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one (by positivity)).mpr hq
  simpa only [filledRadialCutoffDerivative, iteratedDeriv_zero] using filledRadialCutoffProfile_inner this

theorem poleCut_inner (n : ℕ) {q : ℝ} (hq0 : -r0 ^ 2 < q) (hq : q < r0 ^ 2) : poleCut r0 (n + 1) q = 0 := by
  have hr : 0 < r0 ^ 2 := by positivity
  have h : poleCut r0 0 =ᶠ[𝓝 q] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds hq0 hq] with x hx
    unfold poleCut
    rw [pow_zero, div_one]
    have : |x / r0 ^ 2| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact (abs_lt.mpr hx).le
    simpa only [filledRadialCutoffDerivative, iteratedDeriv_zero] using filledRadialCutoffProfile_inner this
  have key : ∀ n, poleCut r0 (n + 1) =ᶠ[𝓝 q] fun _ => 0 := by
    intro n
    induction n with
    | zero =>
      filter_upwards [h.eventuallyEq_nhds] with x hx
      exact (poleCut_hasDerivAt 0 x).unique ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hx)
    | succ n ih =>
      filter_upwards [ih.eventuallyEq_nhds] with x hx
      exact (poleCut_hasDerivAt (n + 1) x).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hx)
  exact (key n).self_of_nhds

theorem poleCut_outer (n : ℕ) {q : ℝ} (hq : 2 * r0 ^ 2 < q) : poleCut r0 n q = 0 := by
  have hr : 0 < r0 ^ 2 := by positivity
  have key : ∀ n, poleCut r0 n =ᶠ[𝓝 q] fun _ => 0 := by
    intro n
    induction n with
    | zero =>
      filter_upwards [lt_mem_nhds hq] with x hx
      unfold poleCut
      rw [pow_zero, div_one]
      simpa only [filledRadialCutoffDerivative, iteratedDeriv_zero] using
        filledRadialCutoffProfile_outer ((le_div_iff₀ hr).mpr (le_of_lt hx))
    | succ n ih =>
      filter_upwards [ih.eventuallyEq_nhds] with x hx
      exact (poleCut_hasDerivAt n x).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hx)
  exact (key n).self_of_nhds

end

theorem poleCut_bounded (r0 : ℝ) (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ q, |poleCut r0 n q| ≤ M := by
  refine ⟨filledRadialCutoffBound n / |(r0 ^ 2) ^ n|, div_nonneg (filledRadialCutoffBound_nonneg n) (abs_nonneg _), fun q => ?_⟩
  unfold poleCut
  rw [abs_div]
  exact div_le_div_of_nonneg_right (abs_filledRadialCutoffDerivative_le n _) (abs_nonneg _)

/-- The logarithm with cutoff. -/
def poleLog (r0 s : ℝ) : ℝ := poleCut r0 0 (s ^ 2) * Real.log s

/-- The part of the residual on the annulus where the cutoff varies. -/
def poleAnnular0 (r0 s : ℝ) : ℝ :=
  4 * poleCut r0 1 (s ^ 2) + 2 * (s ^ 2 * poleCut r0 2 (s ^ 2) + poleCut r0 1 (s ^ 2)) * Real.log (s ^ 2)

def poleAnnular1 (r0 s : ℝ) : ℝ :=
  4 * s ^ 2 * poleCut r0 1 (s ^ 2) + (6 * s ^ 2 * poleCut r0 1 (s ^ 2) + 2 * (s ^ 2) ^ 2 * poleCut r0 2 (s ^ 2)) *
    Real.log (s ^ 2)

/-- A `C¹` function on the line with bounded support is bounded and Lipschitz. -/
theorem exists_bound_lipschitz {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {S : ℝ} (h0 : ∀ s, S < |s| → f s = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ s, |f s| ≤ K) ∧ ∀ s s', |f s - f s'| ≤ K * |s - s'| := by
  have hc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) S) fun s hs => h0 s (by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hs; exact hs)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by norm_num)
  refine ⟨max |M| C, (abs_nonneg _).trans (le_max_left _ _), fun s => (hM s).trans ((le_abs_self M).trans (le_max_left _ _)),
    fun s s' => ?_⟩
  exact (hC.dist_le_mul s s').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

section
variable {r0 : ℝ} (hr0 : 0 < r0)
include hr0

theorem two_mul_sq_lt {s : ℝ} (hs : 2 * r0 < |s|) : 2 * r0 ^ 2 < s ^ 2 := by
  rw [← sq_abs s]
  nlinarith

theorem poleAnnular_contDiff : ContDiff ℝ 1 (poleAnnular0 r0) ∧ ContDiff ℝ 1 (poleAnnular1 r0) := by
  have hc (n : ℕ) (s : ℝ) : ContDiffAt ℝ 1 (fun s => poleCut r0 n (s ^ 2)) s :=
    (((poleCut_contDiff n).of_le (by simp)).comp (contDiff_id.pow 2)).contDiffAt
  have hz (n : ℕ) : ∀ᶠ s : ℝ in 𝓝 0, poleCut r0 (n + 1) (s ^ 2) = 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr0) hr0] with s hs
    have := sq_lt_sq' hs.1 hs.2
    exact poleCut_inner hr0 n (by nlinarith [sq_nonneg s, sq_pos_of_pos hr0]) this
  constructor <;> refine contDiff_iff_contDiffAt.mpr fun s => ?_ <;> rcases eq_or_ne s 0 with rfl | hs
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hz 0, hz 1] with s h1 h2
    unfold poleAnnular0
    rw [h1, h2]
    ring
  · have hl : ContDiffAt ℝ 1 (fun s : ℝ => Real.log (s ^ 2)) s := (contDiffAt_id.pow 2).log (pow_ne_zero 2 hs)
    have h1 := hc 1 s
    have h2 := hc 2 s
    unfold poleAnnular0
    fun_prop
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hz 0, hz 1] with s h1 h2
    unfold poleAnnular1
    rw [h1, h2]
    ring
  · have hl : ContDiffAt ℝ 1 (fun s : ℝ => Real.log (s ^ 2)) s := (contDiffAt_id.pow 2).log (pow_ne_zero 2 hs)
    have h1 := hc 1 s
    have h2 := hc 2 s
    unfold poleAnnular1
    fun_prop

theorem poleAnnular_outer {s : ℝ} (hs : 2 * r0 < |s|) : poleAnnular0 r0 s = 0 ∧ poleAnnular1 r0 s = 0 := by
  have h := two_mul_sq_lt hr0 hs
  unfold poleAnnular0 poleAnnular1
  rw [poleCut_outer hr0 1 h, poleCut_outer hr0 2 h]
  constructor <;> ring

theorem poleLog_outer {s : ℝ} (hs : 2 * r0 < s) : poleLog r0 s = 0 := by
  unfold poleLog
  rw [poleCut_outer hr0 0 (two_mul_sq_lt hr0 (hs.trans_le (le_abs_self s))), zero_mul]

theorem poleLog_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (poleLog r0) (2 * s * poleCut r0 1 (s ^ 2) * Real.log s + poleCut r0 0 (s ^ 2) / s) s := by
  have h1 := (poleCut_hasDerivAt (r0 := r0) 0 (s ^ 2)).comp s (hasDerivAt_pow 2 s)
  refine (h1.mul (Real.hasDerivAt_log hs.ne')).congr_deriv ?_
  simp only [Function.comp_apply]
  norm_num
  ring

/-- Growth of the logarithm with cutoff. -/
theorem poleLog_growth (hr1 : r0 < 1 / 2) {α : ℝ≥0} (hα1 : (α : ℝ) < 1) : ∃ A : ℝ, 0 ≤ A ∧
    (∀ s, 0 < s → |poleLog r0 s| ≤ A * s ^ ((α : ℝ) - 1)) ∧
    ∀ s s', 0 < s → |s - s'| ≤ s / 2 → |poleLog r0 s - poleLog r0 s'| ≤ A * s ^ ((α : ℝ) - 2) * |s - s'| := by
  obtain ⟨P0, hP0, h0⟩ := poleCut_bounded r0 0
  obtain ⟨P1, hP1, h1⟩ := poleCut_bounded r0 1
  have hb : 0 < 1 - (α : ℝ) := by linarith
  set A0 := 2 * P1 + P0 with hA0
  refine ⟨P0 / (1 - α) + 4 * A0, by positivity, fun s hs => ?_, fun s s' hs hss => ?_⟩
  · have hp := Real.rpow_pos_of_pos hs ((α : ℝ) - 1)
    rcases lt_or_ge 1 s with h | h
    · rw [poleLog_outer hr0 (by linarith), abs_zero]
      positivity
    · have h2 := (Real.abs_log_mul_self_rpow_lt s (1 - α) hs h hb).le
      have h3 : |Real.log s| ≤ 1 / (1 - α) * s ^ ((α : ℝ) - 1) := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs _)] at h2
        have e : s ^ ((α : ℝ) - 1) = (s ^ (1 - (α : ℝ)))⁻¹ := by rw [← Real.rpow_neg hs.le]; congr 1; ring
        rw [e, ← div_eq_mul_inv]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hs _)).mpr h2
      unfold poleLog
      rw [abs_mul]
      refine (mul_le_mul (h0 _) h3 (abs_nonneg _) hP0).trans ?_
      have : 0 ≤ 4 * A0 * s ^ ((α : ℝ) - 1) := by positivity
      have e : P0 * (1 / (1 - (α : ℝ)) * s ^ ((α : ℝ) - 1)) = P0 / (1 - α) * s ^ ((α : ℝ) - 1) := by ring
      rw [e, add_mul]
      linarith
  · have hder (x : ℝ) (hx : 0 < x) : |2 * x * poleCut r0 1 (x ^ 2) * Real.log x + poleCut r0 0 (x ^ 2) / x| ≤
        A0 * x ^ ((α : ℝ) - 2) := by
      have hp := Real.rpow_pos_of_pos hx ((α : ℝ) - 2)
      rcases lt_or_ge 1 x with h | h
      · have h2 := two_mul_sq_lt hr0 (s := x) (by rw [abs_of_pos hx]; linarith)
        rw [poleCut_outer hr0 0 h2, poleCut_outer hr0 1 h2]
        simp only [mul_zero, zero_mul, zero_div, add_zero, abs_zero]
        positivity
      · have h2 := (Real.abs_log_mul_self_lt x hx h).le
        have h3 : 1 / x ≤ x ^ ((α : ℝ) - 2) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_ge hx h (by linarith)
        have h4 : 1 ≤ 1 / x := (one_le_div hx).mpr h
        have h5 : |2 * x * poleCut r0 1 (x ^ 2) * Real.log x| ≤ 2 * P1 * x ^ ((α : ℝ) - 2) := by
          rw [show 2 * x * poleCut r0 1 (x ^ 2) * Real.log x = 2 * poleCut r0 1 (x ^ 2) * (Real.log x * x) by ring, abs_mul,
            abs_mul, abs_two]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (h1 _) zero_le_two) (by linarith) (abs_nonneg _) (by positivity)
        have h6 : |poleCut r0 0 (x ^ 2) / x| ≤ P0 * x ^ ((α : ℝ) - 2) := by
          rw [div_eq_mul_one_div, abs_mul, abs_of_pos (by positivity : 0 < 1 / x)]
          exact mul_le_mul (h0 _) h3 (by positivity) hP0
        refine (abs_add_le _ _).trans ((add_le_add h5 h6).trans_eq ?_)
        rw [hA0]; ring
    have hs' : s / 2 ≤ s' := by have := (abs_le.mp hss).2; linarith
    have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := poleLog r0) (s := Ici (s / 2))
      (C := 4 * A0 * s ^ ((α : ℝ) - 2))
      (fun x hx => (poleLog_hasDerivAt hr0 (lt_of_lt_of_le (by positivity) hx)).hasDerivWithinAt) (fun x hx => ?_)
      (convex_Ici _) (mem_Ici.mpr hs') (mem_Ici.mpr (by linarith : s / 2 ≤ s))
    · refine (show |poleLog r0 s - poleLog r0 s'| ≤ _ from h2).trans ?_
      rw [Real.norm_eq_abs]
      have : 0 ≤ P0 / (1 - (α : ℝ)) * s ^ ((α : ℝ) - 2) := by positivity
      exact mul_le_mul_of_nonneg_right (by rw [add_mul]; linarith) (abs_nonneg _)
    · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
      refine (hder x hx0).trans ?_
      have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) (mem_Ici.mp hx) (by linarith : (α : ℝ) - 2 ≤ 0)
      have h4 : (s / 2) ^ ((α : ℝ) - 2) ≤ 4 * s ^ ((α : ℝ) - 2) := by
        rw [Real.div_rpow hs.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num), mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs.le _)
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by push_cast; linarith [α.coe_nonneg] : -((α : ℝ) - 2) ≤ (2 : ℕ))
        rw [Real.rpow_natCast] at this
        linarith
      have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (by positivity : 0 ≤ A0)
      linarith

end

/-- The potential `V = 2 sech²` of the unconjugated equation. -/
def polePotential (t : ℝ) : ℝ := 2 * neckPotential t

theorem polePotential_mem (t : ℝ) : 0 ≤ polePotential t ∧ polePotential t ≤ 2 := by
  have h1 := neckPotential_nonneg t
  have h2 := (abs_le.mp (abs_neckPotential_le t)).2
  unfold polePotential
  constructor <;> linarith

theorem polePotential_lipschitz (s t : ℝ) : |polePotential s - polePotential t| ≤ 4 * |s - t| := by
  have hz (x : ℝ) : |zeroField x| ≤ 1 := by
    have := neckPotential_nonneg x
    unfold neckPotential at this
    exact abs_le_one_iff_mul_self_le_one.mpr (by linarith)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := polePotential) (s := univ) (C := 4)
    (fun x _ => ((hasDerivAt_neckPotential x).const_mul 2).hasDerivWithinAt) (fun x _ => ?_) convex_univ (mem_univ t)
    (mem_univ s)
  · simpa only [Real.norm_eq_abs] using h
  · rw [Real.norm_eq_abs, show 2 * (-2 * zeroField x * neckPotential x) = -4 * (zeroField x * neckPotential x) by ring, abs_mul,
      abs_mul]
    have := mul_le_one₀ (hz x) (abs_nonneg _) (abs_neckPotential_le x)
    norm_num
    exact this

/-- The residual of the seed `ψ log ρ (1 - V(t₀) ρ²/4)`, as a function of `t` and `ρ`. -/
def poleResidual (r0 t0 t s : ℝ) : ℝ :=
  (polePotential t - polePotential t0) * poleLog r0 s - polePotential t0 / 4 * (polePotential t * (s ^ 2 * poleLog r0 s)) -
    polePotential t0 * poleCut r0 0 (s ^ 2) + poleAnnular0 r0 s - polePotential t0 / 4 * poleAnnular1 r0 s

theorem poleResidual_outer {r0 : ℝ} (hr0 : 0 < r0) (t0 t : ℝ) {s : ℝ} (hs : 2 * r0 < s) : poleResidual r0 t0 t s = 0 := by
  have h := hs.trans_le (le_abs_self s)
  unfold poleResidual
  rw [poleLog_outer hr0 hs, (poleAnnular_outer hr0 h).1, (poleAnnular_outer hr0 h).2, poleCut_outer hr0 0 (two_mul_sq_lt hr0 h)]
  ring

/-- The distance to the centre `(t₀, c)` in the coordinates `(t, θ)`. -/
def centreDist {a : ℝ} (t0 c : ℝ) (p : FilledCylinder a) : ℝ :=
  √((p.1.val - t0) ^ 2 + ‖p.2 - (c : AddCircle (2 * Real.pi))‖ ^ 2)

theorem centreDist_nonneg {a : ℝ} (t0 c : ℝ) (p : FilledCylinder a) : 0 ≤ centreDist t0 c p := Real.sqrt_nonneg _

theorem centreDist_lipschitz {a : ℝ} (t0 c : ℝ) (p q : FilledCylinder a) :
    |centreDist t0 c p - centreDist t0 c q| ≤ 2 * dist p q := by
  refine (abs_sqrt_sub_sqrt_le _ _ _ _).trans ?_
  have h1 : |p.1.val - t0 - (q.1.val - t0)| ≤ dist p q := by
    rw [sub_sub_sub_cancel_right]
    exact le_max_left (dist p.1 q.1) _
  have h2 : |‖p.2 - (c : AddCircle (2 * Real.pi))‖ - ‖q.2 - (c : AddCircle (2 * Real.pi))‖| ≤ dist p q := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact le_max_right _ _
  linarith

theorem abs_height_le_centreDist {a : ℝ} (t0 c : ℝ) (p : FilledCylinder a) : |p.1.val - t0| ≤ centreDist t0 c p :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem height_lipschitz {a : ℝ} (p q : FilledCylinder a) : |p.1.val - q.1.val| ≤ dist p q := le_max_left (dist p.1 q.1) _

/-- **The residual with the weight `e^{δt}` is a source on the filled sheet**, of norm at most `B e^{δ t₀}`, with `B` depending
only on `α` and the cutoff radius. -/
theorem exists_fullPoleSource {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {r0 : ℝ} (hr0 : 0 < r0) (hr1 : r0 < 1 / 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {a δ : ℝ} (t0 c : ℝ), 0 ≤ δ → δ ≤ 1 → ∃ G : FilledCylinderSource a α,
      (∀ p, values G p = Real.exp (δ * p.1.val) * poleResidual r0 t0 p.1.val (centreDist t0 c p)) ∧
        ‖G‖ ≤ B * Real.exp (δ * t0) := by
  obtain ⟨A, hA, hA1, hA2⟩ := poleLog_growth hr0 hr1 hα1
  obtain ⟨K0, hK0, h01, h02⟩ := exists_bound_lipschitz (poleAnnular_contDiff hr0).1 (S := 2 * r0)
    fun s hs => (poleAnnular_outer hr0 hs).1
  obtain ⟨K1, hK1, h11, h12⟩ := exists_bound_lipschitz (poleAnnular_contDiff hr0).2 (S := 2 * r0)
    fun s hs => (poleAnnular_outer hr0 hs).2
  obtain ⟨K2, hK2, h21, h22⟩ := exists_bound_lipschitz (f := fun s => poleCut r0 0 (s ^ 2)) (S := 2 * r0)
    (((poleCut_contDiff 0).of_le (by simp)).comp (contDiff_id.pow 2))
    fun s hs => poleCut_outer hr0 0 (two_mul_sq_lt hr0 hs)
  set K := 10 * (4 * A) + 10 * (12 * A) + 2 * 2 * (2 * K2) + 2 * K0 + 2 * 2 * (2 * K1) with hK
  have hKn : 0 ≤ K := by positivity
  refine ⟨9 * (2 * 3 * K), by positivity, ?_⟩
  intro a δ t0 c hδ hδ1
  have hV0 := polePotential_mem t0
  have hl0 : ∀ s, 1 ≤ s → poleLog r0 s = 0 := fun s hs => poleLog_outer hr0 (by linarith)
  let X := FilledCylinder a
  let ρ : X → ℝ := centreDist t0 c
  have hρ0 : ∀ x : X, 0 ≤ ρ x := centreDist_nonneg t0 c
  have hρ : ∀ x y : X, |ρ x - ρ y| ≤ 2 * dist x y := centreDist_lipschitz t0 c
  have hradial {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (h1 : ∀ s, |f s| ≤ L) (h2 : ∀ s s', |f s - f s'| ≤ L * |s - s'|) :
      IsBddHolder α (2 * L) (fun x : X => f (ρ x)) :=
    isBddHolder_of_lipschitz hα1.le (by positivity) (fun x => (h1 _).trans (by linarith)) fun x y =>
      (h2 _ _).trans ((mul_le_mul_of_nonneg_left (hρ x y) hL).trans_eq (by ring))
  have hconst {v : ℝ} (hv : |v| ≤ 2) : IsBddHolder α 2 (fun _ : X => v) :=
    isBddHolder_of_lipschitz hα1.le zero_le_two (fun _ => hv) fun x y => by
      rw [sub_self, abs_zero]; exact mul_nonneg zero_le_two dist_nonneg
  have p1 : IsBddHolder α (10 * (4 * A)) (fun x : X => (polePotential x.1.val - polePotential t0) * poleLog r0 (ρ x)) :=
    isBddHolder_vanishing_mul hα hα1.le (by norm_num) hA hρ0 hρ
      (fun x => (polePotential_lipschitz _ _).trans (mul_le_mul_of_nonneg_left (abs_height_le_centreDist t0 c x) (by norm_num)))
      (fun x y => by
        rw [sub_sub_sub_cancel_right]
        exact (polePotential_lipschitz _ _).trans (mul_le_mul_of_nonneg_left (height_lipschitz x y) (by norm_num))) hA1 hl0 hA2
  let m : X → ℝ := fun x => -(polePotential t0 / 4) * (polePotential x.1.val * (min (ρ x) 1) ^ 2)
  have hm0 (x : X) : 0 ≤ min (ρ x) 1 ∧ min (ρ x) 1 ≤ 1 := ⟨le_min (hρ0 x) zero_le_one, min_le_right _ _⟩
  have hκ : |-(polePotential t0 / 4)| ≤ 1 / 2 := by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  have p2 : IsBddHolder α (10 * (12 * A)) (fun x : X => m x * poleLog r0 (ρ x)) := by
    refine isBddHolder_vanishing_mul hα hα1.le (by norm_num) hA hρ0 hρ (fun x => ?_) (fun x y => ?_) hA1 hl0 hA2
    · have h1 := polePotential_mem x.1.val
      have h2 := hm0 x
      have h3 : (min (ρ x) 1) ^ 2 ≤ ρ x := by nlinarith [min_le_left (ρ x) 1]
      have h4 := mul_le_mul h1.2 h3 (sq_nonneg _) zero_le_two
      have h5 : 0 ≤ polePotential x.1.val * (min (ρ x) 1) ^ 2 := mul_nonneg h1.1 (sq_nonneg _)
      rw [abs_mul, abs_of_nonneg h5]
      have := mul_le_mul hκ h4 h5 (by norm_num)
      have := hρ0 x
      linarith
    · have h1 := polePotential_mem x.1.val
      have hx := hm0 x
      have hy := hm0 y
      have h2 : |min (ρ x) 1 - min (ρ y) 1| ≤ 2 * dist x y := by
        have h3 := abs_min_sub_min_le_max (ρ x) 1 (ρ y) 1
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h3
        exact h3.trans (hρ x y)
      have h3 : |(min (ρ x) 1) ^ 2 - (min (ρ y) 1) ^ 2| ≤ 4 * dist x y := by
        rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith)]
        have := mul_le_mul (by linarith : min (ρ x) 1 + min (ρ y) 1 ≤ 2) h2 (abs_nonneg _) zero_le_two
        linarith
      have h4 := (polePotential_lipschitz x.1.val y.1.val).trans
        (mul_le_mul_of_nonneg_left (height_lipschitz x y) (by norm_num))
      have e : m x - m y = -(polePotential t0 / 4) * (polePotential x.1.val * ((min (ρ x) 1) ^ 2 - (min (ρ y) 1) ^ 2) +
          (polePotential x.1.val - polePotential y.1.val) * (min (ρ y) 1) ^ 2) := by simp only [m]; ring
      have h5 : |polePotential x.1.val * ((min (ρ x) 1) ^ 2 - (min (ρ y) 1) ^ 2)| ≤ 2 * (4 * dist x y) := by
        rw [abs_mul, abs_of_nonneg h1.1]
        exact mul_le_mul h1.2 h3 (abs_nonneg _) zero_le_two
      have h6 : |(polePotential x.1.val - polePotential y.1.val) * (min (ρ y) 1) ^ 2| ≤ 4 * dist x y * 1 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (min (ρ y) 1))]
        exact mul_le_mul h4 (pow_le_one₀ hy.1 hy.2) (sq_nonneg _) (mul_nonneg (by norm_num) dist_nonneg)
      rw [e, abs_mul]
      have h7 := mul_le_mul hκ ((abs_add_le _ _).trans (add_le_add h5 h6)) (abs_nonneg _) (by norm_num)
      have := dist_nonneg (x := x) (y := y)
      linarith
  have p3 := (hconst (v := -polePotential t0) (by rw [abs_neg, abs_of_nonneg hV0.1]; exact hV0.2)).mul zero_le_two
    (hradial hK2 h21 h22)
  have p4 := hradial hK0 h01 h02
  have p5 := (hconst (hκ.trans (by norm_num))).mul zero_le_two (hradial hK1 h11 h12)
  have pg := (((p1.add p2).add p3).add p4).add p5
  set E := Real.exp (δ * (t0 + 1)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  let w : X → ℝ := fun x => Real.exp (δ * min x.1.val (t0 + 1))
  have pw : IsBddHolder α E w := by
    refine isBddHolder_of_lipschitz hα1.le hE0.le (fun x => ?_) fun x y => ?_
    · rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ)
    · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => Real.exp (δ * s)) (s := Iic (t0 + 1)) (C := E)
        (fun s _ => (((hasDerivAt_id s).const_mul δ).exp).hasDerivWithinAt) (fun s hs => ?_) (convex_Iic _)
        (mem_Iic.mpr (min_le_right y.1.val _)) (mem_Iic.mpr (min_le_right x.1.val _))
      · refine (show |w x - w y| ≤ _ from h).trans (mul_le_mul_of_nonneg_left ?_ hE0.le)
        have h3 := abs_min_sub_min_le_max x.1.val (t0 + 1) y.1.val (t0 + 1)
        rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h3
        exact h3.trans (height_lipschitz x y)
      · have h1 : Real.exp (δ * s) ≤ E := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hδ)
        simp only [id_eq, mul_one, norm_mul, Real.norm_eq_abs, Real.abs_exp, abs_of_nonneg hδ]
        have := mul_le_mul h1 hδ1 hδ hE0.le
        linarith
  have pf := pw.mul hE0.le pg
  obtain ⟨G, hG, hGn⟩ := (pf.mono (L := 2 * 3 * K * Real.exp (δ * t0)) (by
    have h1 : E ≤ 3 * Real.exp (δ * t0) := by
      rw [hE, mul_add, mul_one, Real.exp_add, mul_comm]
      have h2 : Real.exp δ ≤ 3 := (Real.exp_le_exp.mpr hδ1).trans (by linarith [Real.exp_one_lt_d9])
      exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_right h1 hKn
    calc _ = 2 * (E * K) := by rw [hK]; ring
      _ ≤ 2 * (3 * Real.exp (δ * t0) * K) := by linarith
      _ = _ := by ring)).exists_source hα hα1.le (by positivity)
  refine ⟨G, fun p => (hG p).trans ?_, hGn.trans_eq (by ring)⟩
  rcases le_or_gt (ρ p) 1 with h | h
  · have h1 : p.1.val ≤ t0 + 1 := by linarith [(abs_le.mp ((abs_height_le_centreDist t0 c p).trans h)).2]
    simp only [w, m]
    rw [min_eq_left h1, min_eq_left h]
    unfold poleResidual
    ring
  · have h1 : (2 * r0) < ρ p := by linarith
    have h2 := h1.trans_le (le_abs_self _)
    simp only [w, m]
    rw [poleResidual_outer hr0 t0 _ h1, poleLog_outer hr0 h1, (poleAnnular_outer hr0 h2).1, (poleAnnular_outer hr0 h2).2,
      poleCut_outer hr0 0 (two_mul_sq_lt hr0 h2)]
    ring


end Steklov.Realization.Analytic

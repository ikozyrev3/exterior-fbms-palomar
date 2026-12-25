module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import SteklovLean.Realization.Analytic.CoefficientComparison

@[expose] public section

/-! **prop:operator, the necks.** The normalized Jacobi operator of the catenoid is `L_cat = ∂_σ² + ∂_φ² + 2 sech² σ`, and the normalized conjugated
Jacobi operator of a chart that is `ε`-close to the catenoid at the local scale `a cosh σ₀`, with conjugating factor `ε`-close to `1`, differs from
`L_cat` by `C ε` on the window `|σ - σ₀| ≤ 1`, with `C` independent of `σ₀`. -/
noncomputable section
open Set
namespace Steklov.Realization.Analytic.Jets

/-- The jet of the catenoid `(cosh σ cos φ, cosh σ sin φ, σ)` divided by `m`. -/
def catJet (m : ℝ) : Fin 3 → Fin 6 → ℝ × ℝ → ℝ :=
  ![![fun p => Real.cosh p.1 / m * Real.cos p.2, fun p => Real.sinh p.1 / m * Real.cos p.2, fun p => Real.cosh p.1 / m * -Real.sin p.2,
      fun p => Real.cosh p.1 / m * Real.cos p.2, fun p => Real.sinh p.1 / m * -Real.sin p.2, fun p => Real.cosh p.1 / m * -Real.cos p.2],
    ![fun p => Real.cosh p.1 / m * Real.sin p.2, fun p => Real.sinh p.1 / m * Real.sin p.2, fun p => Real.cosh p.1 / m * Real.cos p.2,
      fun p => Real.cosh p.1 / m * Real.sin p.2, fun p => Real.sinh p.1 / m * Real.cos p.2, fun p => Real.cosh p.1 / m * -Real.sin p.2],
    ![fun p => p.1 / m, fun _ => 1 / m, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0]]

/-- The jet of the constant `1`. -/
def oneJet : Fin 6 → ℝ × ℝ → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0]

theorem isJet_catJet (m : ℝ) (D : Set (ℝ × ℝ)) (k : Fin 3) : IsJet D (catJet m k) := by
  have c (p : ℝ × ℝ) (s : Set ℝ) := ((Real.hasDerivAt_cosh p.1).div_const m).hasDerivWithinAt (s := s)
  have h (p : ℝ × ℝ) (s : Set ℝ) := ((Real.hasDerivAt_sinh p.1).div_const m).hasDerivWithinAt (s := s)
  have co (p : ℝ × ℝ) (s : Set ℝ) := (Real.hasDerivAt_cos p.2).hasDerivWithinAt (s := s)
  have si (p : ℝ × ℝ) (s : Set ℝ) := (Real.hasDerivAt_sin p.2).hasDerivWithinAt (s := s)
  fin_cases k
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro p _
    · change HasDerivWithinAt (fun t => Real.cosh t / m * Real.cos p.2) (Real.sinh p.1 / m * Real.cos p.2) _ _
      exact (c p _).mul_const _
    · change HasDerivWithinAt (fun t => Real.cosh p.1 / m * Real.cos t) (Real.cosh p.1 / m * -Real.sin p.2) _ _
      exact (co p _).const_mul _
    · change HasDerivWithinAt (fun t => Real.sinh t / m * Real.cos p.2) (Real.cosh p.1 / m * Real.cos p.2) _ _
      exact (h p _).mul_const _
    · change HasDerivWithinAt (fun t => Real.sinh p.1 / m * Real.cos t) (Real.sinh p.1 / m * -Real.sin p.2) _ _
      exact (co p _).const_mul _
    · change HasDerivWithinAt (fun t => Real.cosh t / m * -Real.sin p.2) (Real.sinh p.1 / m * -Real.sin p.2) _ _
      exact (c p _).mul_const _
    · change HasDerivWithinAt (fun t => Real.cosh p.1 / m * -Real.sin t) (Real.cosh p.1 / m * -Real.cos p.2) _ _
      exact (si p _).neg.const_mul _
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro p _
    · change HasDerivWithinAt (fun t => Real.cosh t / m * Real.sin p.2) (Real.sinh p.1 / m * Real.sin p.2) _ _
      exact (c p _).mul_const _
    · change HasDerivWithinAt (fun t => Real.cosh p.1 / m * Real.sin t) (Real.cosh p.1 / m * Real.cos p.2) _ _
      exact (si p _).const_mul _
    · change HasDerivWithinAt (fun t => Real.sinh t / m * Real.sin p.2) (Real.cosh p.1 / m * Real.sin p.2) _ _
      exact (h p _).mul_const _
    · change HasDerivWithinAt (fun t => Real.sinh p.1 / m * Real.sin t) (Real.sinh p.1 / m * Real.cos p.2) _ _
      exact (si p _).const_mul _
    · change HasDerivWithinAt (fun t => Real.cosh t / m * Real.cos p.2) (Real.sinh p.1 / m * Real.cos p.2) _ _
      exact (c p _).mul_const _
    · change HasDerivWithinAt (fun t => Real.cosh p.1 / m * Real.cos t) (Real.cosh p.1 / m * -Real.sin p.2) _ _
      exact (co p _).const_mul _
  · have z (c t : ℝ) (s : Set ℝ) : HasDerivWithinAt (fun _ : ℝ => c) 0 s t := hasDerivWithinAt_const _ _ _
    exact ⟨fun p _ => ((hasDerivAt_id p.1).div_const m).hasDerivWithinAt, fun p _ => z (p.1 / m) _ _, fun p _ => z (1 / m) _ _,
      fun p _ => z (1 / m) _ _, fun p _ => z 0 _ _, fun p _ => z 0 _ _⟩

/-- `L_cat u = u_σσ + u_φφ + 2 sech² σ u`. -/
def catOperator (σ : ℝ) (u : Fin 6 → ℝ) : ℝ := u 3 + u 5 + 2 / Real.cosh σ ^ 2 * u 0

theorem cat_dot (m : ℝ) (p : ℝ × ℝ) :
    let a := entries (catJet m) oneJet p
    let c := Real.cosh p.1 / m
    let s := Real.sinh p.1 / m
    dot a 0 0 = c ^ 2 ∧ dot a 0 1 = 0 ∧ dot a 1 1 = c ^ 2 ∧ dot a 2 0 = c * s ∧ dot a 2 1 = 0 ∧ dot a 3 0 = 0 ∧ dot a 3 1 = c * s ∧
      dot a 4 0 = -(c * s) ∧ dot a 4 1 = 0 ∧ trip a 2 = -(c ^ 2 * (1 / m)) ∧ trip a 3 = 0 ∧ trip a 4 = c ^ 2 * (1 / m) := by
  have h1 := Real.sin_sq_add_cos_sq p.2
  have h2 : (Real.cosh p.1 / m) ^ 2 = (Real.sinh p.1 / m) ^ 2 + (1 / m) ^ 2 := by
    rw [div_pow, div_pow, Real.cosh_sq p.1]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [dot, trip, entries, catJet, Sum.elim_inl, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, Fin.isValue, Fin.reduceSucc]
  · linear_combination (Real.sinh p.1 / m) ^ 2 * h1 - h2
  · ring
  · linear_combination (Real.cosh p.1 / m) ^ 2 * h1
  · linear_combination (Real.cosh p.1 / m * (Real.sinh p.1 / m)) * h1
  · ring
  · ring
  · linear_combination (Real.cosh p.1 / m * (Real.sinh p.1 / m)) * h1
  · linear_combination (-(Real.cosh p.1 / m * (Real.sinh p.1 / m))) * h1
  · ring
  · linear_combination (-((Real.cosh p.1 / m) ^ 2 * (1 / m))) * h1
  · ring
  · linear_combination ((Real.cosh p.1 / m) ^ 2 * (1 / m)) * h1

/-- **The catenoid**: `(cosh σ/m)²` times the Jacobi operator of the chart divided by `m` is `L_cat`. -/
theorem catenoid_operator {m : ℝ} (hm : 0 < m) (p : ℝ × ℝ) (u : Fin 6 → ℝ) :
    (Real.cosh p.1 / m) ^ 2 * conjJacobi (entries (catJet m) oneJet p) u = catOperator p.1 u := by
  obtain ⟨e00, e01, e11, e20, e21, e30, e31, e40, e41, t2, t3, t4⟩ := cat_dot m p
  have hc : 0 < Real.cosh p.1 / m := div_pos (Real.cosh_pos _) hm
  have hm0 := hm.ne'
  have hC := (Real.cosh_pos p.1).ne'
  set a := entries (catJet m) oneJet p with ha
  have g : gdet a = ((Real.cosh p.1 / m) ^ 2) ^ 2 := by rw [gdet, e00, e01, e11]; ring
  have q : Real.sqrt (gdet a) = (Real.cosh p.1 / m) ^ 2 := by rw [g, Real.sqrt_sq (sq_nonneg _)]
  have r : recip a = ![1, 0, 0, 0, 0, 0] := by
    ext j
    fin_cases j <;> simp [recip, ha, entries, oneJet]
  have w : a (.inr 0) = 1 := rfl
  have sf (i) : sff a i = trip a i * ((Real.cosh p.1 / m) ^ 2)⁻¹ := by rw [sff, q]
  simp only [conjJacobi, jacobi, r, w, normA, chr1, chr2, sf, t2, t3, t4, i11, i12, i22, e00, e01, e11, e20, e21, e30, e31, e40, e41, g, prodJet,
    Matrix.cons_val, catOperator]
  field_simp
  ring

section Window
variable {α σ₀ : ℝ} {T : Set ℝ}

theorem HB.subset {D D' : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ × ℝ → ℝ} {B : ℝ} {f : ℝ × ℝ → ℝ} (hf : HB D h B f) (hD : D' ⊆ D) : HB D' h B f :=
  ⟨fun p hp => hf.bound p (hD hp), fun p hp q hq => hf.incr p (hD hp) q (hD hq)⟩

/-- `|f| ≤ B` and Lipschitz with constant `B` give the bound `2B` in `C^{0,α}`, on every set. -/
theorem HB_of_lipschitz {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hB : 0 ≤ B) (h0 : ∀ p ∈ D, |f p| ≤ B)
    (h1 : ∀ p ∈ D, ∀ q ∈ D, |f p - f q| ≤ B * dist p q) : HB D (hd α) (2 * B) f := by
  refine ⟨fun p hp => (h0 p hp).trans (by linarith), fun p hp q hq => ?_⟩
  unfold hd
  rcases le_total (dist p q) 1 with h | h
  · refine (h1 p hp q hq).trans ?_
    rcases (dist_nonneg (x := p) (y := q)).eq_or_lt with h2 | h2
    · rw [← h2, mul_zero]
      exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)
    · have := Real.rpow_le_rpow_of_exponent_ge h2 h hα1
      rw [Real.rpow_one] at this
      nlinarith [Real.rpow_nonneg h2.le α]
  · have h2 := Real.one_le_rpow h hα
    have h3 : |f p - f q| ≤ 2 * B := (abs_sub _ _).trans (by linarith [h0 p hp, h0 q hq])
    nlinarith

theorem cosh_le_three {x y : ℝ} (h : |x - y| ≤ 1) : Real.cosh x ≤ 3 * Real.cosh y := by
  have h1 : Real.cosh x = Real.cosh y * Real.cosh (x - y) + Real.sinh y * Real.sinh (x - y) := by
    rw [← Real.cosh_add]; congr 1; ring
  have h2 : Real.sinh y * Real.sinh (x - y) ≤ Real.cosh y * |Real.sinh (x - y)| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [Real.abs_sinh]
    exact ((Real.sinh_lt_cosh _).le).trans (Real.cosh_abs y).le
  have h3 : Real.cosh (x - y) + |Real.sinh (x - y)| ≤ 3 := by
    rw [Real.abs_sinh, ← Real.cosh_abs (x - y), Real.cosh_add_sinh]
    exact (Real.exp_le_exp.mpr h).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  nlinarith [Real.cosh_pos y]

/-- The window of the neck. -/
abbrev window (σ₀ : ℝ) (T : Set ℝ) : Set (ℝ × ℝ) := Icc (σ₀ - 1) (σ₀ + 1) ×ˢ T

theorem window_abs {p : ℝ × ℝ} (hp : p ∈ window σ₀ T) : |p.1 - σ₀| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩

theorem abs_sinh_le_cosh (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [Real.abs_sinh]
  exact ((Real.sinh_lt_cosh _).le).trans (Real.cosh_abs x).le

/-- A function of `σ` on the window with value and derivative bounded by `3`. -/
theorem HB_window_first (hα : 0 ≤ α) (hα1 : α ≤ 1) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ Icc (σ₀ - 1) (σ₀ + 1), |f x| ≤ 3)
    (h1 : ∀ x ∈ Icc (σ₀ - 1) (σ₀ + 1), |f' x| ≤ 3) : HB (window σ₀ T) (hd α) 6 fun p => f p.1 := by
  have := HB_of_lipschitz (D := window σ₀ T) (f := fun p => f p.1) hα hα1 (by norm_num : (0 : ℝ) ≤ 3) (fun p hp => h0 _ hp.1) fun p hp q hq => by
    have h2 : |f p.1 - f q.1| ≤ 3 * |p.1 - q.1| :=
      (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hf x).hasDerivWithinAt) h1 hq.1 hp.1
    exact h2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  norm_num at this
  exact this

theorem HB_window_second (hα : 0 ≤ α) (hα1 : α ≤ 1) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : ∀ x, |f x| ≤ 1) (h1 : ∀ x, |f' x| ≤ 1) :
    HB (window σ₀ T) (hd α) 2 fun p => f p.2 := by
  have := HB_of_lipschitz (D := window σ₀ T) (f := fun p => f p.2) hα hα1 (by norm_num : (0 : ℝ) ≤ 1) (fun p _ => h0 _) fun p _ q _ => by
    have h2 : |f p.2 - f q.2| ≤ 1 * |p.2 - q.2| :=
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hf x).hasDerivWithinAt) (fun x _ => h1 x) (mem_univ _) (mem_univ _)
    exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
  norm_num at this
  exact this

theorem cosh_ratio_le {x : ℝ} (hx : x ∈ Icc (σ₀ - 1) (σ₀ + 1)) : |Real.cosh x / Real.cosh σ₀| ≤ 3 := by
  rw [abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _)), div_le_iff₀ (Real.cosh_pos _)]
  exact cosh_le_three (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)

theorem sinh_ratio_le {x : ℝ} (hx : x ∈ Icc (σ₀ - 1) (σ₀ + 1)) : |Real.sinh x / Real.cosh σ₀| ≤ 3 := by
  refine le_trans ?_ (cosh_ratio_le hx)
  rw [abs_div, abs_div, abs_of_pos (Real.cosh_pos x)]
  exact div_le_div_of_nonneg_right (abs_sinh_le_cosh x) (abs_nonneg _)

theorem HB_cosh (hα : 0 ≤ α) (hα1 : α ≤ 1) : HB (window σ₀ T) (hd α) 6 fun p => Real.cosh p.1 / Real.cosh σ₀ :=
  HB_window_first hα hα1 (fun x => (Real.hasDerivAt_cosh x).div_const _) (fun _ => cosh_ratio_le) fun _ => sinh_ratio_le
theorem HB_sinh (hα : 0 ≤ α) (hα1 : α ≤ 1) : HB (window σ₀ T) (hd α) 6 fun p => Real.sinh p.1 / Real.cosh σ₀ :=
  HB_window_first hα hα1 (fun x => (Real.hasDerivAt_sinh x).div_const _) (fun _ => sinh_ratio_le) fun _ => cosh_ratio_le

/-- The jets of the catenoid at the local scale are bounded by `24` on every window. -/
theorem HB_catJet (hα : 0 ≤ α) (hα1 : α ≤ 1) (k : Fin 3) (j : Fin 5) : HB (window σ₀ T) (hd α) 24 (catJet (Real.cosh σ₀) k j.succ) := by
  have hh := hd_nonneg (Y := ℝ × ℝ) α
  have c := HB_cosh (T := T) (σ₀ := σ₀) hα hα1
  have s := HB_sinh (T := T) (σ₀ := σ₀) hα hα1
  have ns (x : ℝ) : |-Real.sin x| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one x
  have nc (x : ℝ) : |-Real.cos x| ≤ 1 := by rw [abs_neg]; exact Real.abs_cos_le_one x
  have co := HB_window_second (T := T) (σ₀ := σ₀) hα hα1 Real.hasDerivAt_cos Real.abs_cos_le_one ns
  have si := HB_window_second (T := T) (σ₀ := σ₀) hα hα1 Real.hasDerivAt_sin Real.abs_sin_le_one Real.abs_cos_le_one
  have m {f g : ℝ × ℝ → ℝ} (hf : HB (window σ₀ T) (hd α) 6 f) (hg : HB (window σ₀ T) (hd α) 2 g) : HB (window σ₀ T) (hd α) 24 fun p => f p * g p := by
    have := hf.mul hh (by norm_num) (by norm_num) hg
    norm_num at this
    exact this
  have z : HB (window σ₀ T) (hd α) 24 fun _ => 0 := (HB.const hh 0).mono hh (by norm_num)
  have o : HB (window σ₀ T) (hd α) 24 fun _ => 1 / Real.cosh σ₀ := (HB.const hh _).mono hh (by
    rw [abs_of_pos (one_div_pos.mpr (Real.cosh_pos _))]
    exact ((div_le_one (Real.cosh_pos _)).mpr (Real.one_le_cosh _)).trans (by norm_num))
  fin_cases k <;> fin_cases j
  exacts [m s co, m c si.neg, m c co, m s si.neg, m c co.neg, m s si, m c co, m c si, m s co, m c si.neg, o, z, z, z, z]
end Window

/-- **Comparison with the catenoid on a neck.** Universal `ε₀ > 0`, `C`: if on a patch `D` in the window `|σ - σ₀| ≤ 1` the derivatives of order one and two of a chart
`Y`, divided by the local scale, differ from those of the catenoid by at most `ε ≤ ε₀`, and the conjugating factor differs from `1` by `ε` through
order two, then `𝔯²` times the conjugated Jacobi operator of `Y` differs from `L_cat` by `C ε`, as a map from `C^{2,α}` to `C^{0,α}`; here
`𝔯 = cosh σ`, in units of the waist. -/
theorem neck_operator_comparison :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 1 ≤ C ∧ ∀ (α σ₀ ε M : ℝ) (D : Set (ℝ × ℝ)) (Y : Fin 3 → Fin 6 → ℝ × ℝ → ℝ) (w u : Fin 6 → ℝ × ℝ → ℝ), D ⊆ window σ₀ univ → 0 ≤ α → α ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
      0 ≤ M → (∀ k (j : Fin 5), HB (D) (hd α) ε fun p => catJet (Real.cosh σ₀) k j.succ p - Y k j.succ p) →
      (∀ j, HB (D) (hd α) ε fun p => oneJet j p - w j p) → (∀ m, HB (D) (hd α) M (u m)) →
      (∀ p ∈ D, 0 < gdet (entries Y w p)) ∧ HB D (hd α) (C * ε * M) fun p =>
        catOperator p.1 (fun m => u m p) - (Real.cosh p.1 / Real.cosh σ₀) ^ 2 * conjJacobi (entries Y w p) fun m => u m p := by
  obtain ⟨C, N, hC, h⟩ := coefficient_comparison_operator
  -- the determinant is a polynomial, so its comparison needs no lower bound
  have tdot (i j : Fin 5) : Tame (fun _ _ => True) fun a => dot a i j :=
    (((Tame.entry _).mul (.entry _)).add ((Tame.entry _).mul (.entry _))).add ((Tame.entry _).mul (.entry _))
  obtain ⟨C', N', hC', h'⟩ : Tame (fun _ _ => True) gdet := ((tdot 0 0).mul (tdot 1 1)).sub ((tdot 0 1).mul (tdot 0 1))
  have hB : 1 ≤ C' * 25 ^ N' := one_le_mul_of_one_le_of_one_le hC' (one_le_pow₀ (by norm_num))
  refine ⟨1 / (162 * (C' * 25 ^ N')), 144 * (C * 162 ^ N), by positivity, by
    have := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := N) (by norm_num : (1 : ℝ) ≤ 162)); linarith, ?_⟩
  intro α σ₀ ε M D Y w u hD hα hα1 hε hε0 hM hY hw hu
  have hh := hd_nonneg (Y := ℝ × ℝ) α
  have hε1 : C' * 25 ^ N' * ε ≤ 1 / 162 := by
    rw [le_div_iff₀ (by positivity)] at hε0
    linarith
  have hε2 : ε ≤ 1 / 162 := by nlinarith
  have hcat := fun k j => (HB_catJet (α := α) (σ₀ := σ₀) (T := univ) hα hα1 k j).subset hD
  have hone (j : Fin 6) : HB (D) (hd α) 1 (oneJet j) := by
    have o : HB (D) (hd α) 1 fun _ => (1 : ℝ) := by simpa using HB.const (D := D) hh 1
    have z : HB (D) (hd α) 1 fun _ => (0 : ℝ) := (HB.const hh 0).mono hh (by norm_num)
    fin_cases j
    exacts [o, z, z, z, z, z]
  have hY' (k) (j : Fin 5) : HB (D) (hd α) 25 (Y k j.succ) :=
    (((hcat k j).sub (hY k j)).congr fun p _ => by ring).mono hh (by linarith)
  have hw' (j) : HB (D) (hd α) 25 (w j) := (((hone j).sub (hw j)).congr fun p _ => by ring).mono hh (by linarith)
  have cl : Close (fun _ _ => True) (D) (hd α) 25 ε (entries (catJet (Real.cosh σ₀)) oneJet) (entries Y w) :=
    ⟨hh, by norm_num, hε, Sum.rec (fun kj => (hcat kj.1 kj.2).mono hh (by norm_num)) fun j => (hone j).mono hh (by norm_num),
      Sum.rec (fun kj => hY' kj.1 kj.2) hw', Sum.rec (fun kj => hY kj.1 kj.2) hw, fun _ _ => trivial, fun _ _ => trivial⟩
  have hdet := (h' _ _ _ _ _ _ _ cl).diff.bound
  have det1 (p) (hp : p ∈ D) : 1 / 81 ≤ gdet (entries (catJet (Real.cosh σ₀)) oneJet p) := by
    obtain ⟨e00, e01, e11, -⟩ := cat_dot (Real.cosh σ₀) p
    have h1 : 1 / 3 ≤ Real.cosh p.1 / Real.cosh σ₀ := by
      rw [div_le_div_iff₀ (by norm_num) (Real.cosh_pos _)]
      have := cosh_le_three (x := σ₀) (y := p.1) (by rw [abs_sub_comm]; exact window_abs (hD hp))
      linarith
    rw [gdet, e00, e01, e11]
    have h2 := pow_le_pow_left₀ (by norm_num) h1 4
    norm_num at h2
    nlinarith
  have det2 (p) (hp : p ∈ D) : 1 / 162 ≤ gdet (entries Y w p) := by
    have h1 := (abs_le.mp (hdet p hp)).2
    linarith [det1 p hp]
  have H : Comparable α (D) 162 ε (catJet (Real.cosh σ₀)) Y oneJet w := by
    refine ⟨by norm_num, hε, fun k j => (hcat k j).mono hh (by norm_num), fun k j => (hY' k j).mono hh (by norm_num), hY,
      fun j => (hone j).mono hh (by norm_num), fun j => (hw' j).mono hh (by norm_num), hw, fun p hp => ?_, fun p hp => ?_, fun p _ => ?_, fun p hp => ?_⟩
    · linarith [det1 p hp]
    · linarith [det2 p hp]
    · change (1 : ℝ) ≤ 162 * 1
      norm_num
    · have h1 := (abs_le.mp ((hw 0).bound p hp)).2
      change (1 : ℝ) - w 0 p ≤ ε at h1
      linarith
  have key := (h _ α 162 ε M _ _ _ _ u H hM hu).2
  have cc := (HB_cosh (α := α) (σ₀ := σ₀) (T := univ) hα hα1).subset hD
  have c2 := cc.mul hh (by norm_num) (by norm_num) cc
  have hb : 0 ≤ C * 162 ^ N * ε * M := by positivity
  refine ⟨fun p hp => lt_of_lt_of_le (by norm_num) (det2 p hp), ((c2.mul hh (by norm_num) hb key).congr fun p _ => ?_).mono hh (le_of_eq (by ring))⟩
  rw [← catenoid_operator (Real.cosh_pos σ₀) p]
  ring


end Steklov.Realization.Analytic.Jets

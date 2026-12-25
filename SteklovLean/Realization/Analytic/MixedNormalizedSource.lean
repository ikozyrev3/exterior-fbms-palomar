module

public import SteklovLean.Realization.Analytic.MixedParticular
public import SteklovLean.Realization.Analytic.MixedSheetExistence
public import SteklovLean.Realization.Analytic.SheetNormalizedSource

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:sheet, particular solutions for the doubling**: normalized sources on the sheet with all full and half holes. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_f230917f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `IsSheetScale` for centres at different heights: `𝔯 = λ(t) ρ` is the scale function of the paper. -/
structure IsMixScale {ι : Type*} {a : ℝ} (τ c Sh : ι → ℝ) (κ Λ : ℝ) (ρ : FilledCylinder a → ℝ) : Prop where
  lower : ∀ (s : ℝ) (p : FilledCylinder a), 0 < s → s ≤ 1 → (∀ j, s ≤ centreDist (τ j) (c j) p) →
    (∀ j, Sh j ≤ centreDist (τ j) (c j) p) → s ≤ κ * ρ p
  lipschitz : ∀ p q : FilledCylinder a, (∀ j, Sh j ≤ centreDist (τ j) (c j) p) → (∀ j, Sh j ≤ centreDist (τ j) (c j) q) →
    |ρ p - ρ q| ≤ Λ * dist p q

/-- `IsNormalizedSource` for centres at different heights: the scaled `C^{0,α}` norm of `q` on patches of scale `ρ`, with the
weight `e^{δt}`, is at most `M`. -/
structure IsMixNormalizedSource {ι : Type*} {a : ℝ} (α : ℝ≥0) (δ : ℝ) (τ c Sh : ι → ℝ) (c0 M : ℝ)
    (ρ q : FilledCylinder a → ℝ) : Prop where
  size : ∀ p : FilledCylinder a, (∀ j, Sh j ≤ centreDist (τ j) (c j) p) → |q p| ≤ M * Real.exp (-δ * p.1.val)
  holder : ∀ p p' : FilledCylinder a, (∀ j, Sh j ≤ centreDist (τ j) (c j) p) → (∀ j, Sh j ≤ centreDist (τ j) (c j) p') →
    dist p p' ≤ c0 * ρ p → |q p - q p'| ≤ M * Real.exp (-δ * p.1.val) * (dist p p' / ρ p) ^ (α : ℝ)

/-- **From the normalized source to the source of the flat equation.** -/
theorem IsMixNormalizedSource.isMixSource {ι : Type*} {a δ κ Λ c0 M : ℝ} {α : ℝ≥0} {τ c Sh : ι → ℝ} {ρ q : FilledCylinder a → ℝ}
    (h : IsMixNormalizedSource α δ τ c Sh c0 M ρ q) (hρ : IsMixScale τ c Sh κ Λ ρ) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ : 1 ≤ κ) (hΛ : 0 ≤ Λ) (hc0 : 0 < c0) (hM : 0 ≤ M) :
    IsMixSource α δ τ c Sh (normalizedSourceConstant κ Λ c0 * M) (fun p => q p / ρ p ^ 2) := by
  have hκ0 : 0 < κ := by linarith
  have hlow {s : ℝ} {p : FilledCylinder a} (hs : 0 < s) (hs1 : s ≤ 1) (hp : ∀ j, s ≤ centreDist (τ j) (c j) p)
      (hp' : ∀ j, Sh j ≤ centreDist (τ j) (c j) p) : s / κ ≤ ρ p := (div_le_iff₀' hκ0).mpr (hρ.lower s p hs hs1 hp hp')
  refine ⟨fun s p hs hs1 hp hp' => ?_, fun s p p' hs hs1 hp hSp hSp' hd => ?_⟩
  · have h1 := hlow hs hs1 hp hp'
    have hu : 0 < s / κ := by positivity
    have h2 := h.size p hp'
    rw [abs_div, abs_of_pos (pow_pos (hu.trans_le h1) 2)]
    calc _ ≤ M * Real.exp (-δ * p.1.val) / (s / κ) ^ 2 := by gcongr
      _ = κ ^ 2 * M * Real.exp (-δ * p.1.val) / s ^ 2 := by field_simp
      _ ≤ _ := by
        gcongr
        unfold normalizedSourceConstant
        have : 0 ≤ 6 * Λ * κ ^ 3 + 4 * κ ^ 2 * (κ + 3 * κ / c0) := by positivity
        linarith
  · have hdn := dist_nonneg (x := p) (y := p')
    have hp2 (j : ι) : s / 2 ≤ centreDist (τ j) (c j) p' := by
      have := (abs_le.mp (centreDist_lipschitz (τ j) (c j) p p')).2
      linarith [hp j]
    have h1 := hlow hs hs1 hp hSp
    have h2 := hlow (half_pos hs) (by linarith) hp2 hSp'
    have hu : 0 < s / κ := by positivity
    have h2' : s / κ / 2 ≤ ρ p' := by rwa [div_right_comm] at h2
    have hρ0 : 0 < ρ p := hu.trans_le h1
    have hρ0' : 0 < ρ p' := (half_pos hu).trans_le h2'
    have h3 := inv_sq_sub_le hu (mul_nonneg hΛ hdn) h1 h2' (hρ.lipschitz p p' hSp hSp')
    set A := M * Real.exp (-δ * p.1.val) with hA
    have hA0 : 0 ≤ A := by positivity
    set D := (dist p p' / s) ^ (α : ℝ) with hD
    have hds : dist p p' / s ≤ 1 := (div_le_one hs).mpr (by linarith)
    have hD1 : dist p p' / s ≤ D := Real.self_le_rpow_of_le_one (by positivity) hds hα1
    have hD0 : 0 ≤ D := by positivity
    have hq := h.size p hSp
    have hq' : |q p'| ≤ 2 * A := by
      refine (h.size p' hSp').trans ?_
      have ht : p.1.val - p'.1.val ≤ 1 / 4 := by
        have h5 : |p.1.val - p'.1.val| ≤ dist p p' := le_max_left (dist p.1 p'.1) _
        linarith [le_abs_self (p.1.val - p'.1.val)]
      have h6 : Real.exp (-δ * p'.1.val) ≤ 2 * Real.exp (-δ * p.1.val) := by
        have h7 : Real.exp (δ * (p.1.val - p'.1.val)) ≤ 2 := by
          have h8 : δ * (p.1.val - p'.1.val) ≤ 1 / 4 := by nlinarith
          have h9 := Real.add_one_le_exp (-(δ * (p.1.val - p'.1.val)))
          rw [Real.exp_neg] at h9
          have h10 := Real.exp_pos (δ * (p.1.val - p'.1.val))
          have h11 : (1 / 2 : ℝ) ≤ (Real.exp (δ * (p.1.val - p'.1.val)))⁻¹ := by linarith
          have h12 := mul_le_mul_of_nonneg_right h11 h10.le
          rw [inv_mul_cancel₀ h10.ne'] at h12
          linarith
        have e : Real.exp (-δ * p'.1.val) = Real.exp (δ * (p.1.val - p'.1.val)) * Real.exp (-δ * p.1.val) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
      calc _ ≤ M * (2 * Real.exp (-δ * p.1.val)) := by gcongr
        _ = _ := by rw [hA]; ring
    -- the difference of the normalized sources
    have hdq : |q p - q p'| ≤ A * (κ + 3 * κ / c0) * D := by
      rcases le_or_gt (dist p p') (c0 * ρ p) with hc | hc
      · refine (h.holder p p' hSp hSp' hc).trans ?_
        have h5 : dist p p' / ρ p ≤ κ * (dist p p' / s) := by
          calc _ ≤ dist p p' / (s / κ) := by gcongr
            _ = _ := by field_simp
        have h6 : (dist p p' / ρ p) ^ (α : ℝ) ≤ κ * D := by
          refine (Real.rpow_le_rpow (by positivity) h5 hα.le).trans ?_
          rw [Real.mul_rpow hκ0.le (by positivity)]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hκ hα1) hD0
        have h7 : 0 ≤ A * (3 * κ / c0) * D := by positivity
        have h8 := mul_le_mul_of_nonneg_left h6 hA0
        linarith
      · have h5 : 1 ≤ κ / c0 * D := by
          have h6 : c0 * (s / κ) ≤ dist p p' := (mul_le_mul_of_nonneg_left h1 hc0.le).trans hc.le
          have h7 : 1 ≤ κ / c0 * (dist p p' / s) := by
            rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
            have := mul_le_mul_of_nonneg_left h6 hκ0.le
            rwa [show κ * (c0 * (s / κ)) = c0 * s by field_simp] at this
          exact h7.trans (mul_le_mul_of_nonneg_left hD1 (by positivity))
        have h6 : |q p - q p'| ≤ 3 * A := by linarith [abs_sub (q p) (q p')]
        have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 3 * A)
        have h8 : 0 ≤ A * κ * D := by positivity
        calc _ ≤ 3 * A * (κ / c0 * D) := by linarith
          _ ≤ 3 * A * (κ / c0 * D) + A * κ * D := by linarith
          _ = _ := by ring
    have e : q p / ρ p ^ 2 - q p' / ρ p' ^ 2 = q p * (1 / ρ p ^ 2 - 1 / ρ p' ^ 2) + (q p - q p') * (1 / ρ p' ^ 2) := by ring
    have h5 : |q p * (1 / ρ p ^ 2 - 1 / ρ p' ^ 2)| ≤ 6 * Λ * κ ^ 3 * A / s ^ 2 * D := by
      rw [abs_mul]
      calc _ ≤ A * (6 * (Λ * dist p p') / (s / κ) ^ 3) := mul_le_mul hq h3 (abs_nonneg _) hA0
        _ = 6 * Λ * κ ^ 3 * A / s ^ 2 * (dist p p' / s) := by field_simp
        _ ≤ _ := by gcongr
    have h6 : |(q p - q p') * (1 / ρ p' ^ 2)| ≤ 4 * κ ^ 2 * (κ + 3 * κ / c0) * A / s ^ 2 * D := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ρ p' ^ 2)]
      calc _ ≤ A * (κ + 3 * κ / c0) * D * (1 / (s / κ / 2) ^ 2) := by gcongr
        _ = _ := by field_simp; ring
    have h7 : 0 ≤ κ ^ 2 * A / s ^ 2 * D := by positivity
    rw [e]
    calc _ ≤ 6 * Λ * κ ^ 3 * A / s ^ 2 * D + 4 * κ ^ 2 * (κ + 3 * κ / c0) * A / s ^ 2 * D :=
          (abs_add_le _ _).trans (add_le_add h5 h6)
      _ ≤ κ ^ 2 * A / s ^ 2 * D + (6 * Λ * κ ^ 3 * A / s ^ 2 * D + 4 * κ ^ 2 * (κ + 3 * κ / c0) * A / s ^ 2 * D) := by linarith
      _ = _ := by rw [hA]; unfold normalizedSourceConstant; ring


/-- A scale function is positive outside the holes. -/
theorem mixScale_pos {ι : Type*} [Finite ι] {a κ Λ : ℝ} {τ c Sh : ι → ℝ} {ρ : FilledCylinder a → ℝ} (h : IsMixScale τ c Sh κ Λ ρ)
    (hκ : 0 ≤ κ) (hSh : ∀ j, 0 < Sh j) {p : FilledCylinder a} (hp : ∀ j, Sh j ≤ centreDist (τ j) (c j) p) : 0 < ρ p := by
  obtain ⟨s, h2, h3⟩ := ((eventually_all.mpr fun j => by
    filter_upwards [Ioo_mem_nhdsGT (hSh j)] with s hs using hs.2.le : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j, s ≤ Sh j).and
      (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  exact pos_of_mul_pos_right (h3.1.trans_le (h.lower s p h3.1 h3.2.le (fun j => (h2 j).trans (hp j)) hp)) hκ

/-- Powers of `log R` are absorbed by `R`. -/
theorem exists_radius_log_pow_absorb (A : ℝ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, 0 < R → R < ρ → A * (1 + |Real.log R|) ^ n * R ≤ ε := by
  have hr : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := (tendsto_log_mul_rpow_nhdsGT_zero hr).abs
  have h2 : Tendsto (fun x : ℝ => x ^ (1 / ((n + 1 : ℕ) : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / ((n + 1 : ℕ) : ℝ)) (Or.inr hr.le)).tendsto
    rw [Real.zero_rpow hr.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h3 := ((h2.add h1).pow (n + 1)).const_mul |A|
  rw [abs_zero, add_zero, zero_pow (Nat.succ_ne_zero n), mul_zero] at h3
  have h4 := (h3.eventually (Iio_mem_nhds hε)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨ρ, hρ, h5⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h4
  refine ⟨ρ, hρ, fun R hR hRρ => ?_⟩
  obtain ⟨h6, -⟩ := h5 ⟨hR, hRρ⟩
  refine le_trans ?_ (le_of_lt h6)
  have hY : 1 ≤ 1 + |Real.log R| := le_add_of_nonneg_right (abs_nonneg _)
  have h7 : 0 ≤ R ^ (1 / ((n + 1 : ℕ) : ℝ)) := by positivity
  have h8 : (R ^ (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1) = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  have h9 : R ^ (1 / ((n + 1 : ℕ) : ℝ)) + |Real.log R * R ^ (1 / ((n + 1 : ℕ) : ℝ))| =
      (1 + |Real.log R|) * R ^ (1 / ((n + 1 : ℕ) : ℝ)) := by
    rw [abs_mul, abs_of_nonneg h7]
    ring
  change _ ≤ |A| * (R ^ (1 / ((n + 1 : ℕ) : ℝ)) + |Real.log R * R ^ (1 / ((n + 1 : ℕ) : ℝ))|) ^ (n + 1)
  rw [h9, mul_pow, h8, mul_assoc]
  have h10 : (1 + |Real.log R|) ^ n ≤ (1 + |Real.log R|) ^ (n + 1) := pow_le_pow_right₀ hY (Nat.le_succ n)
  have h11 : (1 + |Real.log R|) ^ n * R ≤ (1 + |Real.log R|) ^ (n + 1) * R := mul_le_mul_of_nonneg_right h10 hR.le
  exact mul_le_mul (le_abs_self A) h11 (by positivity) (abs_nonneg A)

theorem exists_radius_log_absorb {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, 0 < R → R < ρ → A * (1 + |Real.log R|) ^ 10 * R ≤ ε := by
  refine ⟨min 1 ((ε / (A * 21 ^ 10)) ^ 2), lt_min one_pos (by positivity), fun R hR h => ?_⟩
  have hR1 : R ≤ 1 := (h.trans_le (min_le_left _ _)).le
  have h2 : √R ≤ ε / (A * 21 ^ 10) := Real.sqrt_le_iff.mpr ⟨by positivity, (h.trans_le (min_le_right _ _)).le⟩
  set x := R ^ (1 / 20 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := Real.rpow_le_one hR.le hR1 (by norm_num)
  have h3 : (1 + |Real.log R|) * x ≤ 21 := by
    have h4 := Real.abs_log_mul_self_rpow_lt R (1 / 20) hR hR1 (by norm_num)
    rw [abs_mul, abs_of_nonneg hx0] at h4
    norm_num at h4
    linarith
  have h5 : x ^ 10 = √R := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, Real.sqrt_eq_rpow]
    norm_num
  have h6 : (1 + |Real.log R|) ^ 10 * √R ≤ 21 ^ 10 := by
    rw [← h5, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h3 10
  calc A * (1 + |Real.log R|) ^ 10 * R = A * ((1 + |Real.log R|) ^ 10 * √R) * √R := by
        rw [mul_assoc, mul_assoc, mul_assoc, Real.mul_self_sqrt hR.le]
    _ ≤ A * 21 ^ 10 * (ε / (A * 21 ^ 10)) := by gcongr
    _ = ε := by field_simp

/-- **lem:sheet, particular solutions, for the doubling.** The theorem assumes the doubling data of the modules `Interface.ExactDoubling*`; they are constructed for the balanced data in `Analytic.DoublingInstance` and, for genus zero, in `Analytic.GenusZeroInstance`. There is a
constant `B` such that for all small `d`, with `R = (5/2)√τ(d)`: for every scale function `ρ` and every normalized source `q` of
norm at most `M` on the sheet with all full and half holes there is a field `u` with `𝔯² 𝓛 u = q` outside the holes, `𝔯 = λ(t) ρ`,
satisfying the Neumann condition on `t = a`, bounded and with `u_t → 0` at the end, `C¹` up to all cuts, with value and conormal
traces at most `B K (1 + |log R|)^74 M` on all cuts, and with height norm on the sheet with holes at most
`B K (1 + |log R|)^n M`, for the common radii `stripRadius d (τ j) k`, `k` arbitrary with `B₁ Y^{n₁} ≤ e^{5k} ≤ E Y^e`,
`Y = 1 + |log R|`; these radii are admissible (`SheetHeightRadii`). Here `K` is the explicit polynomial `normalizedSourceConstant κ Λ c₀` in
the constants of the scale function. -/
theorem doubling_sheet_particular {γ β : ℕ} (offsets : ExactDoublingCentreOffsets (Fin γ))
    (fullAngle : ℝ → Fin γ → AddCircle (2 * Real.pi)) (halfAngles : ExactDoublingHalfCentreAngles β)
    (hA : 0 < γ → ∃ A : ExactDoublingFullCentreAngles γ, A.angle = fullAngle) {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (B1 : ℝ) (n1 : ℕ), 1 ≤ B1 ∧ ∀ {E : ℝ}, 1 ≤ E → ∀ e : ℕ, ∃ (B : ℝ) (n : ℕ), 0 ≤ B ∧ ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), ∃ (hd0 : 0 < d) (hd : d ≤ 1 / 2),
      0 < articleDoublingCutRadius offsets d ∧ articleDoublingCutRadius offsets d < 1 ∧
      ∀ (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ),
        (∀ j, (tF j).val = filledDoublingT d + offsets.shift d j) →
        (∀ j, (θF j : AddCircle (2 * Real.pi)) = fullAngle d j) →
        (∀ j, (θH j : AddCircle (2 * Real.pi)) = halfAngles.angle d j) →
        ∀ {κ Λ c0 M : ℝ}, 1 ≤ κ → 0 ≤ Λ → 0 < c0 → 0 ≤ M → ∀ ρ q : FilledCylinder (filledDoublingA d) → ℝ,
        IsMixScale (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
          (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) κ Λ ρ →
        IsMixNormalizedSource α δ (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
          (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) c0 M ρ q →
        ∀ k : ℕ, B1 * cutLog offsets d ^ n1 ≤ Real.exp (5 * k) → Real.exp (5 * k) ≤ E * cutLog offsets d ^ e →
        ∃ u : ℝ × ℝ → ℝ,
          IsPuncturedField (FilledPole.of_pos hd0).le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
            (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u
            (fun y => q (sheetJetPoint (filledDoublingA d) y) / ρ (sheetJetPoint (filledDoublingA d) y) ^ 2) ∧
          (∀ p : ℝ × ℝ, filledDoublingA d < p.1 →
            (∀ j, articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j) <
              holeDist (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) p) →
            (filledDoublingScale d p.1 * ρ (sheetJetPoint (filledDoublingA d) p)) ^ 2 *
              filledDoublingNativeGlobalConjugatedJacobi (FilledPole.of_pos hd0).le hd u p =
                q (sheetJetPoint (filledDoublingA d) p)) ∧
          (∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA d) (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) σ
            (articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j)) u) ∧
          (∀ j x, RayDifferentiable d (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) (articleDoublingCutRadius offsets d)
            (mixArg j x) u) ∧
          (∀ j, MixTraces α d (articleDoublingCutRadius offsets d) (fun j => (tF j).val) θF θH j u (fun _ => 0) (fun _ => 0)
            (B * normalizedSourceConstant κ Λ c0 * cutLog offsets d ^ 74 * M)) ∧
            SheetHeightRadii (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
              (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
              (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k)
              (B * cutLog offsets d ^ n) ∧
            SheetHeightBound α δ (filledDoublingA d) (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
              (fun j => articleDoublingCutRadius offsets d / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
              (fun j => stripRadius d (mixHeight d (fun j => (tF j).val) j) k)
              (filledDoublingT d + 12) u (B * normalizedSourceConstant κ Λ c0 * cutLog offsets d ^ n * M) := by
  refine (exists_centreGap offsets fullAngle halfAngles hA).elim fun g hg => ?_
  have hC0 : 0 ≤ 2 / offsets.coupling := (div_pos two_pos offsets.coupling_pos).le
  set C := max 1 (2 * (2 / offsets.coupling) * (1 + |Real.log (5 / 2)|)) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  obtain ⟨Bs, ns, hBs, h⟩ := mixed_sheet_particular hα hα1 hδ hδ1 hg.1 hg.2.1 hC1
  have h4g : 0 ≤ 4 / g := div_nonneg (by norm_num) hg.1.le
  refine ⟨Bs + 4 / g, ns, by linarith, fun {E} hE e => ?_⟩
  obtain ⟨B, n, hB, h⟩ := h hE e
  obtain ⟨r1, hr1, habs⟩ := exists_radius_log_absorb (A := 3 * Real.exp 1 * C ^ 10) (ε := g / 64) (by positivity)
    (by linarith [hg.1])
  obtain ⟨r2, hr2, habs2⟩ := exists_radius_log_pow_absorb (2 * (3 * Real.exp 1 * C ^ 10 * E)) (10 + e)
    (ε := 1 / 2) (by norm_num)
  have hCE : 0 ≤ 3 * Real.exp 1 * C ^ 10 * E := by positivity
  refine ⟨B * (1 + (γ + β : ℕ)) ^ 2 + 3 * Real.exp 1 * C ^ 10 * E, max (n + 74) (10 + e), by positivity, ?_⟩
  filter_upwards [hg.2.2, exact_doubling_centres_eventually_unit_bounded offsets, offsets.waistScale_pos,
    exact_doubling_cut_radius_eventually_lt offsets hr1, exact_doubling_cut_radius_eventually_lt offsets hr2, exact_doubling_cut_radius_eventually_lt offsets one_pos,
    exact_doubling_inverse_parameter_le_log_waist offsets,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with d hgap hx hτ hsmall hsmall2 hsmall1 hpole hd3
  have hR : 0 < articleDoublingCutRadius offsets d := realizationArticleCutRadius_pos hτ
  have hd : d ≤ 1 / 2 := by linarith [hd3.2]
  have hdY : 1 / |d| ≤ C * (1 + |Real.log (articleDoublingCutRadius offsets d)|) := by
    rw [abs_of_pos hd3.1]
    rw [one_div] at hpole ⊢
    exact (article_pole_le_cut_log hτ hC0 hpole).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  refine ⟨hd3.1, hd, hR, by linarith, fun tF θF θH htF hθF hθH κ Λ c0 M hκ hΛ hc0 hM ρ q hρ hq k hk1 hk2 => ?_⟩
  have hG := sheetGeometry_of_centreGap hgap hd3.1 hd3.2.le hx htF hθF hθH
  have hK : 0 ≤ normalizedSourceConstant κ Λ c0 := by
    unfold normalizedSourceConstant
    have : 0 < κ := by linarith
    positivity
  have hp := FilledPole.of_pos hd3.1
  have hY1 : 1 ≤ cutLog offsets d := le_add_of_nonneg_right (abs_nonneg _)
  have hYs : 1 ≤ cutLog offsets d ^ ns := one_le_pow₀ hY1
  have hks : Bs * cutLog offsets d ^ ns ≤ Real.exp (5 * k) :=
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans hk1
  have hkg : 4 / g ≤ Real.exp (5 * k) :=
    (le_trans (by linarith) (le_mul_of_one_le_right (by linarith) hYs)).trans hk1
  have hrad := hG.stripRadii hp hd hg.1 hg.2.1 hC1 hR hdY hkg hk2 (habs2 _ hR (by linarith))
  have hup (m : ℕ) (hm : m ≤ max (n + 74) (10 + e)) : cutLog offsets d ^ m ≤ cutLog offsets d ^ max (n + 74) (10 + e) :=
    pow_le_pow_right₀ hY1 hm
  have hrate {m : ℕ} (hm : m ≤ max (n + 74) (10 + e)) : B * (1 + (γ + β : ℕ)) ^ 2 * cutLog offsets d ^ m *
      (normalizedSourceConstant κ Λ c0 * M) ≤ (B * (1 + (γ + β : ℕ)) ^ 2 + 3 * Real.exp 1 * C ^ 10 * E) *
        normalizedSourceConstant κ Λ c0 * cutLog offsets d ^ max (n + 74) (10 + e) * M := by
    have h0 : 0 ≤ B * (1 + (γ + β : ℕ)) ^ 2 := by positivity
    calc _ ≤ (B * (1 + (γ + β : ℕ)) ^ 2 + 3 * Real.exp 1 * C ^ 10 * E) * cutLog offsets d ^ max (n + 74) (10 + e) *
          (normalizedSourceConstant κ Λ c0 * M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (hup m hm) (by positivity) (by linarith)) (mul_nonneg hK hM)
      _ = _ := by ring
  refine (h hp hd tF θF θH hG hR (habs _ hR (by linarith)) hdY (mul_nonneg hK hM) _
    (hq.isMixSource hρ hα hα1.le hδ.le hδ1.le hκ hΛ hc0 hM) k hks hk2).imp fun u hu =>
    ⟨hu.1, fun p hp' hout => ?_, hu.2.1, hu.2.2.1, fun j => (hu.2.2.2.1 j).mono ?_,
      ⟨hrad.above, hrad.le_one, hrad.disjoint, fun j => (hrad.inv_le j).trans ?_⟩, hu.2.2.2.2.mono (hrate (by omega))⟩
  · have h1 := hu.1.equation p hp' hout
    have h2 := mixScale_pos hρ (by linarith) (fun j => mix_radius_pos (tF := tF) hp hd hR j) (p := sheetJetPoint (filledDoublingA d) p)
      fun j => by rw [centreDist_sheetJetPoint _ _ hp'.le]; exact (hout j).le
    rw [mul_pow, mul_right_comm, h1]
    exact div_mul_cancel₀ _ (pow_pos h2 2).ne'
  · have h0 : 0 ≤ B * (1 + (γ + β : ℕ)) ^ 2 := by positivity
    exact mul_le_mul (le_add_of_nonneg_left h0) (hup _ (le_max_right _ _)) (pow_nonneg (zero_le_one.trans hY1) _) (add_nonneg h0 hCE)
  · refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCE :
      B * (1 + (γ + β : ℕ)) ^ 2 ≤ B * (1 + (γ + β : ℕ)) ^ 2 + 3 * Real.exp 1 * C ^ 10 * E)
      (pow_nonneg (zero_le_one.trans hY1) 74)) (mul_nonneg hK hM)) (by rw [mul_right_comm _ (normalizedSourceConstant κ Λ c0), ← mul_assoc]; rfl)


end Steklov.Realization.Analytic

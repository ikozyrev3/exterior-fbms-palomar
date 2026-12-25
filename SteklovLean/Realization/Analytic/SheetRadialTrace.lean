module

public import SteklovLean.Realization.Analytic.MixedLiftTraces
public import SteklovLean.Realization.Analytic.RadialCutTrace

@[expose] public section

/-! At a half cut the derivative trace `-R ∂_r u` of a field on the sheet with holes lies in the Neumann trace space `T¹_H`. Used are
the Neumann condition on `t = a` outside the holes and the `C^{2,α}` bound of the height norm up to the cut. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_a33815de_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem holeDist_boundary {a c ε ρ : ℝ} (hε : ε = 1 ∨ ε = -1) (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : holeDist a c (a, c + ε * ρ) = ρ := by
  have hπ := Real.pi_gt_three
  have hw : wrap (ε * ρ) = ε * ρ := wrap_of_abs_lt (abs_lt.mpr (by
    rcases hε with h | h <;> rw [h] <;> constructor <;> linarith))
  unfold holeDist
  dsimp only
  rw [sub_self, add_sub_cancel_left, hw, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  rcases hε with h | h <;> rw [h]
  · rw [one_mul, abs_of_nonneg hρ]
  · rw [neg_one_mul, abs_neg, abs_of_nonneg hρ]

/-- **The derivative trace at a half cut.** `Sh j` and `κ j` are radii in the coordinates `(t, θ)`. -/
theorem half_radial_trace_mem_neumann {ι : Type*} {α : ℝ≥0} {d R M : ℝ} {τ c Sh κ : ι → ℝ} {u : ℝ × ℝ → ℝ}
    (hk : 0 < filledDoublingScale d (filledDoublingA d)) (hR : 0 < R)
    (hreg : ∀ p : ℝ × ℝ, filledDoublingA d ≤ p.1 → (∀ j, Sh j < holeDist (τ j) (c j) p) → RegularAt (filledDoublingA d) u p)
    (hneu : ∀ θ, (∀ j, Sh j < holeDist (τ j) (c j) (filledDoublingA d, θ)) →
      radialD (filledDoublingA d) u (filledDoublingA d, θ) = 0)
    (hab : ∀ j, Sh j < κ j) (hκ1 : ∀ j, κ j ≤ 1)
    (hdis : ∀ i j, i ≠ j → ∀ p, holeDist (τ i) (c i) p ≤ κ i → κ j < holeDist (τ j) (c j) p) (j : ι)
    (hτ : τ j = filledDoublingA d) (hSh : Sh j = R / filledDoublingScale d (filledDoublingA d))
    (hb : PatchC2Bound α {z | filledDoublingA d ≤ (centrePolar (τ j) (c j) z).1 ∧ Sh j ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ j}
      (fun z => u (centrePolar (τ j) (c j) z)) M) (W : HalfIntervalC1Jet α)
    (hW : ∀ x : NeckHalfAngle, rayRadial d (filledDoublingA d) (c j) R (x.val : AddCircle (2 * Real.pi)) u = W.val.1 x) :
    W ∈ halfNeumannC1Submodule α := by
  set a := filledDoublingA d with ha
  set k := filledDoublingScale d a with hkdef
  obtain ⟨G, hG, -, -⟩ := hb
  rw [hτ] at hG
  have hS0 : 0 < Sh j := hSh ▸ div_pos hR hk
  have hκ0 : 0 < κ j := hS0.trans (hab j)
  have hy : -Real.log (κ j) < -Real.log (Sh j) := neg_lt_neg (Real.log_lt_log hS0 (hab j))
  have hexp {x : ℝ} (hx : x ∈ Ioc (-Real.log (κ j)) (-Real.log (Sh j))) : Sh j ≤ Real.exp (-x) ∧ Real.exp (-x) < κ j := by
    constructor
    · rw [← Real.log_le_iff_le_exp hS0]; linarith [hx.2]
    · rw [← Real.lt_log_iff_exp_lt hκ0]; linarith [hx.1]
  have hexp' {x : ℝ} (hx : x ∈ Ioo (-Real.log (κ j)) (-Real.log (Sh j))) : Sh j < Real.exp (-x) := by
    rw [← Real.log_lt_iff_lt_exp hS0]; linarith [hx.2]
  have hsub : ∀ x ∈ Ioc (-Real.log (κ j)) (-Real.log (Sh j)), ∀ y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      ((x, y) : ℝ × ℝ) ∈ {z : ℝ × ℝ | a ≤ (centrePolar a (c j) z).1 ∧ Sh j ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ κ j} :=
    fun x hx y hy => ⟨le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc hy)),
      (hexp hx).1, (hexp hx).2.le⟩
  refine halfCut_normal_mem_neumann (c := 0) hG hy hsub ?_ ?_ W ?_
  · intro ε hε x hx
    have hcont : ContinuousAt (fun η : ℝ => Real.exp (-(cornerPath x ε η).1)) 0 := by
      have h := (hasDerivAt_cornerPath x ε).continuousAt
      exact Real.continuous_exp.continuousAt.comp (continuous_fst.continuousAt.comp h).neg
    have h0 : Real.exp (-(cornerPath x ε 0).1) = Real.exp (-x) := by simp [cornerPath]
    have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), Real.exp (-(cornerPath x ε η).1) ∈ Ioo (Sh j) (κ j) :=
      hcont.eventually_mem (by rw [h0]; exact Ioo_mem_nhds (hexp' hx) (hexp ⟨hx.1, hx.2.le⟩).2)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 2))] with η h2 h3 h4
    refine ⟨?_, h3.1.le, h3.2.le⟩
    rw [centrePolar_cornerPath a (c j) x hε (Real.cos_pos_of_mem_Ioo ⟨by linarith [mem_Ici.mp h2, Real.pi_pos], h4⟩)]
    exact le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h2 (mem_Iio.mp h4).le))
  · intro ε hε x hx
    have hr := (hexp ⟨hx.1, hx.2.le⟩).2
    have hd := holeDist_boundary (a := a) (c := c j) hε (Real.exp_pos (-x)).le (hr.le.trans (hκ1 j))
    have hout : ∀ i, Sh i < holeDist (τ i) (c i) (a, c j + ε * Real.exp (-x)) := by
      intro i
      by_cases hi : j = i
      · subst hi
        rw [hτ, hd]
        exact hexp' hx
      · exact (hab i).trans (hdis j i hi _ (by rw [hτ, hd]; exact hr.le))
    have h1 := ((hreg (a, c j + ε * Real.exp (-x)) le_rfl hout).lines.self_of_nhdsWithin (show a ≤ a from le_rfl)).1.hasDerivWithinAt
    exact h1.congr_deriv (hneu _ hout)
  · intro x
    have hKR : R < k * κ j := by
      have h := hab j
      rw [hSh, div_lt_iff₀ hk] at h
      linarith
    have h := rayRadial_eq_patch (d := d) (t1 := a) (θ1 := c j) (R := R) (r1 := k * κ j) (x := x.val) hk hR hKR hG (fun r hr hr1 => by
      have hr0 := hR.trans_le hr
      have he := exp_neg_neg_log_div hk hr0
      refine ⟨le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc x.property)), ?_, ?_⟩
      · change Sh j ≤ Real.exp (-(-Real.log (r / k)))
        rw [he, hSh]
        exact div_le_div_of_nonneg_right hr hk.le
      · change Real.exp (-(-Real.log (r / k))) ≤ κ j
        rw [he, div_le_iff₀ hk]
        linarith)
    rw [← hW x, h, hSh, add_zero]


end Steklov.Realization.Analytic

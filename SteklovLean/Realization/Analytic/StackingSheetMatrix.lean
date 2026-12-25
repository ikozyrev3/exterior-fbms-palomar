module

public import SteklovLean.Realization.Analytic.PoleMatrixHalf

@[expose] public section

/-! The matrix `𝒢 = (log R) Id + 𝒦` of a sheet with half holes only, at a fixed parameter `d ≠ 0` (the stacking has `d = -7/25`).
The regular constants `𝒦` are bounded in terms of the gap between the centres, so `𝒢` is invertible for all small `R`,
with inverse at most `2 / |log R|`. No interface `ExactDoubling*` is used. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_3f53970c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {d δ : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The value of the boundary pole at the point `z = e^{iθ}` of the edge. -/
def edgePoleValue (d : ℝ) (z : ℂ) : ℝ :=
  filledDoublingC d / (2 * d) + Real.log ‖1 - z‖ +
    ((lerchCorrection (filledDoublingC d - Real.sqrt (1 - filledDoublingC d ^ 2)) z).re +
      (lerchCorrection (filledDoublingC d + Real.sqrt (1 - filledDoublingC d ^ 2)) z).re) / 2

theorem logPoleCrossConstant_eq {c θ1 : ℝ} (h : (θ1 : AddCircle (2 * Real.pi)) ≠ (c : AddCircle (2 * Real.pi))) :
    logPoleCrossConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c θ1 =
      edgePoleValue d (Complex.exp (((θ1 - c : ℝ) : ℂ) * Complex.I)) := by
  have hpos : 0 < holeDist (filledDoublingA d) c (filledDoublingA d, θ1) := holeDist_pos_of_ne h
  have h := halfMonopoleLimit_eq hd0 hd hα hα1 hδ hδ1 c (filledDoublingA d, θ1) le_rfl hpos
  rw [filledDoublingArticleOmega_boundary hd0.le hd, one_mul, extension_edge hd0 hd (cos_ne_one_of_holeDist hpos)] at h
  have e1 : halfLineRetraction (filledDoublingA d) (filledDoublingA d) =
      (⟨filledDoublingA d, le_refl (filledDoublingA d)⟩ : Ici (filledDoublingA d)) := Subtype.ext (halfLineRetraction_eq le_rfl)
  unfold halfMonopoleLimit at h
  rw [e1] at h
  exact h

/-- The constants between different centres are bounded in terms of the gap. -/
theorem exists_logPoleCrossConstant_bound {gap : ℝ} (hgap : 0 < gap) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ c θ1 : ℝ, gap ≤ dist (θ1 : AddCircle (2 * Real.pi)) (c : AddCircle (2 * Real.pi)) →
      |logPoleCrossConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) c θ1| ≤ κ := by
  obtain ⟨hl, hh⟩ := edge_exponents hd0 hd
  let Φ : AddCircle (2 * Real.pi) → ℂ := fun x => (AddCircle.toCircle x : ℂ)
  have hΦ : Continuous Φ := continuous_subtype_val.comp AddCircle.continuous_toCircle
  have hn (x) : ‖Φ x‖ ≤ 1 := (Circle.norm_coe _).le
  let s : Set (AddCircle (2 * Real.pi)) := {x | gap ≤ dist x 0}
  have hs : IsCompact s := (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hlog : ContinuousOn (fun x => Real.log ‖1 - Φ x‖) s := by
    refine ContinuousOn.log (continuous_const.sub hΦ).norm.continuousOn fun x hx h0 => ?_
    have h1 : AddCircle.toCircle x = 1 := by
      apply Circle.ext
      rw [Circle.coe_one]
      exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    have h2 : x = 0 := AddCircle.injective_toCircle (by positivity : (2 * Real.pi) ≠ 0) (h1.trans AddCircle.toCircle_zero.symm)
    have h3 : gap ≤ dist x 0 := hx
    rw [h2, dist_self] at h3
    linarith
  have hle {b : ℝ} (hb : -1 < b) : Continuous fun x => (lerchCorrection b (Φ x)).re :=
    Complex.continuous_re.comp ((lerchCorrection_continuousOn hb).comp_continuous hΦ hn)
  have hF : ContinuousOn (fun x => edgePoleValue d (Φ x)) s :=
    (continuousOn_const.add hlog).add (((hle hl).add (hle hh)).div_const 2).continuousOn
  obtain ⟨κ, hκ⟩ := hs.exists_bound_of_continuousOn hF
  refine ⟨|κ|, abs_nonneg _, fun c θ1 h => ?_⟩
  have hne : (θ1 : AddCircle (2 * Real.pi)) ≠ (c : AddCircle (2 * Real.pi)) := fun h0 => by
    rw [h0, dist_self] at h
    linarith
  have hx : ((θ1 - c : ℝ) : AddCircle (2 * Real.pi)) ∈ s := by
    change gap ≤ dist _ _
    rw [AddCircle.coe_sub, dist_zero_right, ← dist_eq_norm]
    exact h
  have e : Φ ((θ1 - c : ℝ) : AddCircle (2 * Real.pi)) = Complex.exp (((θ1 - c : ℝ) : ℂ) * Complex.I) := by
    change ((AddCircle.toCircle ((θ1 - c : ℝ) : AddCircle (2 * Real.pi))) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, div_self (by positivity : (2 * Real.pi) ≠ 0), one_mul, Circle.coe_exp]
  have h1 := hκ _ hx
  beta_reduce at h1
  rw [e, Real.norm_eq_abs] at h1
  rw [logPoleCrossConstant_eq hd0 hd hα hα1 hδ hδ1 hne]
  exact h1.trans (le_abs_self _)

/-- **All regular constants of a sheet with half holes are bounded in terms of the gap.** -/
theorem exists_halfSheetGreenEntry_bound {gap : ℝ} (hgap : 0 < gap) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ {β : ℕ} (θ : Fin β → ℝ),
      (∀ i j, i ≠ j → gap ≤ dist (θ i : AddCircle (2 * Real.pi)) (θ j : AddCircle (2 * Real.pi))) → ∀ (R : ℝ) (j i : Fin β),
      |halfSheetGreenEntry hd0 hd hα hα1 hδ hδ1 θ R j i - if j = i then Real.log R else 0| ≤ κ := by
  obtain ⟨κ, hκ, h⟩ := exists_logPoleCrossConstant_bound hd0 hd hα hα1 hδ hδ1 hgap
  refine ⟨κ + |logPoleOwnConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) 0|, by positivity, fun θ hθ R j i => ?_⟩
  by_cases hij : i = j
  · subst hij
    have e : logPoleOwnConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) (θ i) =
        logPoleOwnConstant hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) 0 := by
      rw [logPoleOwnConstant_eq, logPoleOwnConstant_eq]
    unfold halfSheetGreenEntry
    rw [if_pos rfl, if_pos rfl, add_sub_cancel_left, e]
    linarith
  · unfold halfSheetGreenEntry
    rw [if_neg hij, if_neg (Ne.symm hij), sub_zero]
    exact (h _ _ (hθ j i (Ne.symm hij))).trans (le_add_of_nonneg_right (abs_nonneg _))
end

/-- A matrix `L Id + 𝒦` with `𝒦` small against `L` is invertible, with explicit bounds. -/
theorem exists_equiv_of_dominant {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ι → ℝ) {L κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ j i, |g j i - if j = i then L else 0| ≤ κ) (hL : 2 * (Fintype.card ι * κ) ≤ |L|) (hL1 : 1 ≤ |L|) :
    ∃ G : (ι → ℝ) ≃L[ℝ] (ι → ℝ), (∀ b j, G b j = ∑ i, g j i * b i) ∧ (∀ m, ‖G.symm m‖ ≤ 2 / |L| * ‖m‖) ∧
      ∀ b, ‖G b‖ ≤ 2 * |L| * ‖b‖ := by
  let T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.mulVecLin (Matrix.of g)
  have hT (b : ι → ℝ) (j : ι) : T b j = ∑ i, g j i * b i := rfl
  have hdiff (b : ι → ℝ) (j : ι) : |T b j - L * b j| ≤ Fintype.card ι * κ * ‖b‖ := by
    have e : T b j - L * b j = ∑ i, (g j i - if j = i then L else 0) * b i := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hT]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] : ∑ _i : ι, κ * ‖b‖ = _))
    rw [abs_mul]
    exact mul_le_mul (h j i) (norm_le_pi_norm b i) (abs_nonneg _) hκ
  have hsm (b : ι → ℝ) : Fintype.card ι * κ * ‖b‖ ≤ |L| / 2 * ‖b‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg b)
  have hlow (b : ι → ℝ) : |L| / 2 * ‖b‖ ≤ ‖T b‖ := by
    have h1 : ‖L • b‖ ≤ ‖T b‖ + |L| / 2 * ‖b‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      have h2 := abs_sub_abs_le_abs_sub (L * b j) (T b j)
      rw [abs_sub_comm] at h2
      have h3 : |T b j| ≤ ‖T b‖ := norm_le_pi_norm (T b) j
      change |L * b j| ≤ _
      linarith [hdiff b j, hsm b]
    rw [norm_smul, Real.norm_eq_abs] at h1
    linarith
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).mpr fun b hb => by
    have h1 := hlow b
    rw [hb, norm_zero] at h1
    have h2 := norm_nonneg b
    exact norm_eq_zero.mp (by nlinarith)
  let G := (LinearEquiv.ofInjectiveEndo T hinj).toContinuousLinearEquiv
  have hG (b : ι → ℝ) : G b = T b := rfl
  refine ⟨G, fun b j => rfl, fun m => ?_, fun b => ?_⟩
  · have h1 := hlow (G.symm m)
    rw [← hG, G.apply_symm_apply] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    linarith
  · rw [hG]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have h2 := abs_sub_abs_le_abs_sub (T b j) (L * b j)
    have h3 : |L * b j| ≤ |L| * ‖b‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm b j) (abs_nonneg L)
    change |T b j| ≤ _
    have h4 : 0 ≤ |L| * ‖b‖ := by positivity
    linarith [hdiff b j, hsm b]


end Steklov.Realization.Analytic

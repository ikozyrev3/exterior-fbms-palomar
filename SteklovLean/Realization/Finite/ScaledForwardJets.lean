module

public import SteklovLean.Realization.Finite.ScaledCoerciveInverse

@[expose] public section

/-! Forward jets of the normalized physical map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set
open scoped ENNReal ContDiff
namespace SteklovLean.Realization.Finite

/-- The original finite norm controls every normalized true jet. -/
theorem normalized_jet_le_scaled_norm
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set E} (hs : IsOpen s) {f : E → F} {n j : ℕ} {a r : ℝ}
    (hf : ScaledHolder.MemScaledHolder s n a r f) (hj : j ≤ n)
    {x : E} (hx : x ∈ s) :
    ‖iteratedFDeriv ℝ j (normalizeMap r f) (r⁻¹ • x)‖ ≤
      r⁻¹ * ScaledHolder.scaledHolderNorm s n a r f := by
  have hr := hf.2.2.1
  have he : r • (r⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hc : ContDiffAt ℝ j f (r • (r⁻¹ • x)) := by
    rw [he]
    exact ((hf.2.2.2.1.of_le (by exact_mod_cast hj)).contDiffAt (hs.mem_nhds hx))
  have hh := ScaledHolder.norm_jet_normalized_dilation s hs f hr j
    (x := r⁻¹ • x) (by rwa [he]) hc
  change ‖iteratedFDeriv ℝ j (normalizeMap r f) (r⁻¹ • x)‖ = _ at hh
  rw [he] at hh
  rw [hh]
  have hsup := (ScaledHolder.ofReal_norm_le_eSupNormOn s
    (iteratedFDerivWithin ℝ j f s) x hx)
  have hw := ScaledHolder.weighted_jet_sup_le_eScaledHolderNorm s n j a r f hj
  have ht := (mul_le_mul' (le_refl (ENNReal.ofReal (r^j))) hsup).trans hw
  have ht' := ENNReal.toReal_mono hf.2.2.2.2.ne ht
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    ENNReal.toReal_ofReal (norm_nonneg _), iteratedFDerivWithin_of_isOpen j hs hx] at ht'
  change r⁻¹ * r^j * ‖iteratedFDeriv ℝ j f x‖ ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht' (inv_nonneg.mpr hr.le)

/-- All higher derivatives of the identity vanish. -/
theorem norm_jet_id_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : ℕ) (hj : 0 < j) (x : E) : ‖iteratedFDeriv ℝ j (id : E → E) x‖ ≤ 1 := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      change ‖iteratedFDeriv ℝ 1 (id : E → E) x‖ ≤ 1
      rw [norm_iteratedFDeriv_one, fderiv_id]
      exact ContinuousLinearMap.norm_id_le
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv]
      have he : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E :=
        funext fun _ => fderiv_id
      rw [he, iteratedFDeriv_const_of_ne (by omega)]
      simp

/-- The normalized forward map of a small displacement has bounded jets
and a uniform coercive derivative. -/
theorem normalized_displacement_jets
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (ho : IsOpen S) {d : E → E} {k : ℕ} {a r M q : ℝ}
    (hm : ScaledHolder.MemScaledHolder S (k+1) a r d)
    (hn : r⁻¹ * ScaledHolder.scaledHolderNorm S (k+1) a r d ≤ M)
    (hq : q < 1) (hsmall : ∀ x ∈ S, ‖fderiv ℝ d x‖ ≤ q) :
    (∀ x ∈ S, ContDiffAt ℝ (k+1) (fun y => y+d y) x) ∧
    (∀ i ≤ k+1, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ i (normalizeMap r (fun y => y+d y)) (r⁻¹ • x)‖ ≤
        ‖r⁻¹ • x‖ + 1 + M) ∧
    (∀ x ∈ S, ∀ v, ‖v‖ ≤ (1-q)⁻¹ *
      ‖fderiv ℝ (normalizeMap r (fun y => y+d y)) (r⁻¹ • x) v‖) := by
  have hr := hm.2.2.1
  have hdc (x) (hx : x ∈ S) : ContDiffAt ℝ (k+1) d x :=
    hm.2.2.2.1.contDiffAt (ho.mem_nhds hx)
  refine ⟨fun x hx => contDiffAt_id.add (hdc x hx), ?_, ?_⟩
  · intro i hi x hx
    have he : r • (r⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hd' : ContDiffAt ℝ i (normalizeMap r d) (r⁻¹ • x) := by
      apply ContDiffAt.const_smul
      have hdc' : ContDiffAt ℝ i d (r • (r⁻¹ • x)) := by
        rw [he]
        exact (hdc x hx).of_le (by exact_mod_cast hi)
      have hh := hdc'.comp (r⁻¹ • x)
        ((contDiff_const.smul contDiff_id).contDiffAt : ContDiffAt ℝ i (fun y : E => r • y) (r⁻¹ • x))
      simpa only [Function.comp_def, he] using hh
    have hid : normalizeMap r (fun y : E => y+d y) =
        (id : E → E) + normalizeMap r d := by
      funext y
      simp only [normalizeMap, smul_add, Pi.add_apply, id_eq, smul_smul,
        inv_mul_cancel₀ hr.ne', one_smul]
    rw [hid, iteratedFDeriv_add_apply contDiffAt_id hd']
    apply (norm_add_le _ _).trans
    have hnd := (normalized_jet_le_scaled_norm ho hm hi hx).trans hn
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at *
      change ‖r⁻¹ • x‖ + ‖normalizeMap r d (r⁻¹ • x)‖ ≤ _
      linarith
    | succ i =>
      have hi' := norm_jet_id_le (i+1) (by omega) (r⁻¹ • x)
      linarith [norm_nonneg (r⁻¹ • x)]
  · intro x hx v
    have he : r • (r⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hdif : DifferentiableAt ℝ (fun y : E => y+d y) (r • (r⁻¹ • x)) := by
      rw [he]
      exact ((contDiffAt_id.add (hdc x hx)).differentiableAt (by norm_num))
    rw [fderiv_normalizeMap hr _ _ hdif]
    · rw [he]
      have hh : fderiv ℝ (fun y => y+d y) x = ContinuousLinearMap.id ℝ E + fderiv ℝ d x := by
        exact ((hasFDerivAt_id x).add ((hdc x hx).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      rw [hh, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply]
      have h := norm_sub_norm_le v (-(fderiv ℝ d x v))
      have h' := (fderiv ℝ d x).le_opNorm v
      rw [norm_neg, sub_neg_eq_add] at h
      have hq' := hsmall x hx
      apply (le_inv_mul_iff₀ (sub_pos.mpr hq)).mpr
      nlinarith [mul_le_mul_of_nonneg_right hq' (norm_nonneg v)]

end SteklovLean.Realization.Finite



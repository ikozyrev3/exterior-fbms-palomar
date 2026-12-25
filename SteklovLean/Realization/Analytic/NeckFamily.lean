module

public import SteklovLean.Realization.Analytic.NeckConverted

@[expose] public section

/-! The necks of a finite family of full and half bridges, as the first half of the transmission equations. The incidences are
`(e, false)` (lower sheet) and `(e, true)` (upper sheet); the radial unknowns are `ξ (e, false) = c_e` and `ξ (e, true) = s c♯_e`. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_8c20657f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section radial
variable {EF EH : Type}

def incHeight (SF : EF → ℝ) (SH : EH → ℝ) : (EF × Bool) ⊕ (EH × Bool) → ℝ
  | .inl p => SF p.1
  | .inr p => SH p.1
def incEnd : (EF × Bool) ⊕ (EH × Bool) → Bool
  | .inl p => p.2
  | .inr p => p.2
/-- The incidence of the same bridge at the end `r`. -/
def incAt (r : Bool) : (EF × Bool) ⊕ (EH × Bool) → (EF × Bool) ⊕ (EH × Bool)
  | .inl p => .inl (p.1, r)
  | .inr p => .inr (p.1, r)

/-- `[𝖴 diag(k), 𝖵 diag(k♯)] diag(1, s⁻¹)`, with `k = tanh S` and `k♯ = S tanh S - 1`. -/
def radialValue (SF : EF → ℝ) (SH : EH → ℝ) (s : ℝ) :
    ((EF × Bool) ⊕ (EH × Bool) → ℝ) →L[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ) :=
  ContinuousLinearMap.pi fun j => Real.tanh (incHeight SF SH j) • ContinuousLinearMap.proj (incAt false j) +
    (endSign (incEnd j) * ((incHeight SF SH j * Real.tanh (incHeight SF SH j) - 1) * s⁻¹)) • ContinuousLinearMap.proj (incAt true j)

/-- `[𝖴 diag(k'), 𝖵 diag(k♯')] diag(1, s⁻¹)`, with `k' = 1 - tanh² S` and `k♯' = k + S k'`. -/
def radialNormal (SF : EF → ℝ) (SH : EH → ℝ) (s : ℝ) :
    ((EF × Bool) ⊕ (EH × Bool) → ℝ) →L[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ) :=
  ContinuousLinearMap.pi fun j => (1 - Real.tanh (incHeight SF SH j) ^ 2) • ContinuousLinearMap.proj (incAt false j) +
    (endSign (incEnd j) * ((Real.tanh (incHeight SF SH j) + incHeight SF SH j * (1 - Real.tanh (incHeight SF SH j) ^ 2)) * s⁻¹)) •
      ContinuousLinearMap.proj (incAt true j)

theorem radialValue_eq (SF : EF → ℝ) (SH : EH → ℝ) (s : ℝ) (ξ) (j : (EF × Bool) ⊕ (EH × Bool)) :
    radialValue SF SH s ξ j = endSign (incEnd j) * radialMode (ξ (incAt false j)) (s⁻¹ * ξ (incAt true j))
      (endSign (incEnd j) * incHeight SF SH j) := by
  rw [converted_radialMode]
  change Real.tanh _ * ξ (incAt false j) + _ * ξ (incAt true j) = _
  ring
theorem radialNormal_eq (SF : EF → ℝ) (SH : EH → ℝ) (s : ℝ) (ξ) (j : (EF × Bool) ⊕ (EH × Bool)) :
    radialNormal SF SH s ξ j = radialModeDeriv (ξ (incAt false j)) (s⁻¹ * ξ (incAt true j)) (endSign (incEnd j) * incHeight SF SH j) := by
  rw [converted_radialModeDeriv]
  change (1 - Real.tanh _ ^ 2) * ξ (incAt false j) + _ * ξ (incAt true j) = _
  ring

theorem radial_scaled_bound {S s L c x n : ℝ} (hs : 0 < s) (hS : 1 + S ≤ L * s) (hS0 : 0 ≤ S) (hc : |c| ≤ n) (hx : |x| ≤ n) :
    |c| + (1 + S) * |s⁻¹ * x| ≤ (1 + L) * n := by
  have h : (1 + S) * |s⁻¹ * x| ≤ L * n := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hs), ← mul_assoc]
    have h1 : (1 + S) * s⁻¹ ≤ L := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ hs).mpr hS
    exact mul_le_mul h1 hx (abs_nonneg x) ((mul_nonneg (by linarith) (inv_pos.mpr hs).le).trans h1)
  linarith

variable [Fintype EF] [Fintype EH]

/-- Both operators have norm at most `1 + L` if `1 + S ≤ L s` on all bridges. -/
theorem radial_norm_le {SF : EF → ℝ} {SH : EH → ℝ} {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L) (h0 : ∀ j, 0 ≤ incHeight SF SH j)
    (hS : ∀ j, 1 + incHeight SF SH j ≤ L * s) (ξ) :
    ‖radialValue SF SH s ξ‖ ≤ (1 + L) * ‖ξ‖ ∧ ‖radialNormal SF SH s ξ‖ ≤ (1 + L) * ‖ξ‖ := by
  have key (j) := radial_scaled_bound hs (hS j) (h0 j) (norm_le_pi_norm ξ (incAt false j)) (norm_le_pi_norm ξ (incAt true j))
  have hb (j) := radialMode_bounds (S := incHeight SF SH j) (ξ (incAt false j)) (s⁻¹ * ξ (incAt true j))
    (σ := endSign (incEnd j) * incHeight SF SH j) (by rw [abs_mul, abs_endSign, one_mul, abs_of_nonneg (h0 j)])
  constructor
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [radialValue_eq, Real.norm_eq_abs, abs_mul, abs_endSign, one_mul]
    exact (hb j).1.trans (key j)
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [radialNormal_eq, Real.norm_eq_abs]
    exact (hb j).2.trans (key j)

omit [Fintype EF] [Fintype EH] in
/-- Every vector of means is attained. -/
theorem radialValue_surjective {SF : EF → ℝ} {SH : EH → ℝ} {s : ℝ} (hs : s ≠ 0) (h : ∀ j, neckDNThreshold ≤ incHeight SF SH j) :
    Function.Surjective (radialValue SF SH s) := by
  intro m
  have hex (j) := (existsUnique_radial_ends (h j) (-m (incAt false j)) (m (incAt true j))).exists
  choose p hp1 hp2 using hex
  let q : EF ⊕ EH → ℝ × ℝ := Sum.elim (fun e => p (.inl (e, false))) fun e => p (.inr (e, false))
  let ξ : (EF × Bool) ⊕ (EH × Bool) → ℝ
    | .inl (e, r) => if r then s * (q (.inl e)).2 else (q (.inl e)).1
    | .inr (e, r) => if r then s * (q (.inr e)).2 else (q (.inr e)).1
  refine ⟨ξ, funext fun j => ?_⟩
  rw [radialValue_eq]
  match j with
  | .inl (e, r) =>
    change endSign r * radialMode (p (.inl (e, false))).1 (s⁻¹ * (s * (p (.inl (e, false))).2)) (endSign r * SF e) = _
    rw [inv_mul_cancel_left₀ hs]
    cases r
    · exact (congrArg (endSign false * ·) (hp1 (.inl (e, false)))).trans (by simp [endSign, incAt])
    · exact (congrArg (endSign true * ·) (hp2 (.inl (e, false)))).trans (by simp [endSign, incAt])
  | .inr (e, r) =>
    change endSign r * radialMode (p (.inr (e, false))).1 (s⁻¹ * (s * (p (.inr (e, false))).2)) (endSign r * SH e) = _
    rw [inv_mul_cancel_left₀ hs]
    cases r
    · exact (congrArg (endSign false * ·) (hp1 (.inr (e, false)))).trans (by simp [endSign, incAt])
    · exact (congrArg (endSign true * ·) (hp2 (.inr (e, false)))).trans (by simp [endSign, incAt])
end radial

section family
variable {EF EH : Type} {α : ℝ≥0}

theorem mixRec_value (hα1 : (α : ℝ) ≤ 1) {κF κH : Type} (w : (κF ⊕ κH → ℝ) × (∀ j, MixX κF κH α j)) (j : κF ⊕ κH) (x : MixA κF κH j) :
    mixV α j (mixRec hα1 w j) x = w.1 j + mixX α j (w.2 j) x := by
  rw [mixRec_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, mixVone_value, mixXV_value, smul_eq_mul, mul_one]

/-- The necks `UF`, `UH` with coefficients `zF`, `zH` are homogeneous, with zero gauges, and have the converted value traces `v` and the
converted outgoing derivative traces `t`. -/
structure IsNeckFamilySolution (χ : ForceProfileCutoff) {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e)
    (hH : ∀ e, neckDNThreshold ≤ SH e) (UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α) (zF : EF → ℝ × ℝ)
    (UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α) (zH : EH → ℝ)
    (v : ∀ j, MixV (EF × Bool) (EH × Bool) α j) (t : ∀ j, MixT (EF × Bool) (EH × Bool) α j) : Prop where
  full : ∀ e, IsFullNeckHomogeneous χ (neckDN_pos (hF e)) (UF e) (zF e)
  half : ∀ e, IsHalfNeckHomogeneous χ (neckDN_pos (hH e)) (UH e) (zH e)
  fullValue : ∀ e r θ, endSign r * values (UF e).val.1 (cylinderEndpoint (neckDN_pos (hF e)) r, θ) = mixV α (.inl (e, r)) (v (.inl (e, r))) θ
  halfValue : ∀ e r (x : NeckHalfAngle), endSign r * values (UH e).val.val.1 (cylinderEndpoint (neckDN_pos (hH e)) r,
    (x.val : AddCircle (2 * Real.pi))) = mixV α (.inr (e, r)) (v (.inr (e, r))) x
  fullNormal : ∀ e r, endSign r • neckC2NormalTraceCLM (neckDN_pos (hF e)) α r (UF e) = (t (.inl (e, r)) : CircleC1Jet α)
  halfNormal : ∀ e r, endSign r • neckHalfC1NormalTraceCLM (neckDN_pos (hH e)) α r (UH e) = (t (.inr (e, r)) : HalfNeumannC1Jet α)

theorem endSign_cancel (r : Bool) {a b : ℝ} (h : endSign r * a = endSign r * b) : a = b := by
  have h' := congrArg (endSign r * ·) h
  simpa only [← mul_assoc, endSign_sq, one_mul] using h'

/-- The value traces determine the necks, the coefficients and the derivative traces. -/
theorem IsNeckFamilySolution.unique {χ : ForceProfileCutoff} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e}
    {hH : ∀ e, neckDNThreshold ≤ SH e} {UF UF' : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α} {zF zF' : EF → ℝ × ℝ}
    {UH UH' : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α} {zH zH' : EH → ℝ}
    {v : ∀ j, MixV (EF × Bool) (EH × Bool) α j} {t t' : ∀ j, MixT (EF × Bool) (EH × Bool) α j}
    (h : IsNeckFamilySolution χ hF hH UF zF UH zH v t) (h' : IsNeckFamilySolution χ hF hH UF' zF' UH' zH' v t') :
    UF = UF' ∧ zF = zF' ∧ UH = UH' ∧ zH = zH' ∧ t = t' := by
  have h1 (e) := (h.full e).unique (hF e) (h'.full e) fun r θ => endSign_cancel r ((h.fullValue e r θ).trans (h'.fullValue e r θ).symm)
  have h2 (e) := (h.half e).unique (hH e) (h'.half e) fun r x => endSign_cancel r ((h.halfValue e r x).trans (h'.halfValue e r x).symm)
  have e1 : UF = UF' := funext fun e => (h1 e).1
  have e2 : UH = UH' := funext fun e => (h2 e).1
  refine ⟨e1, funext fun e => (h1 e).2, e2, funext fun e => (h2 e).2, funext fun j => ?_⟩
  subst e1 e2
  match j with
  | .inl (e, r) => exact (h.fullNormal e r).symm.trans (h'.fullNormal e r)
  | .inr (e, r) => exact (h.halfNormal e r).symm.trans (h'.halfNormal e r)

def fullProj (α : ℝ≥0) (p : EF × Bool) : (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] CircleMeanZeroC2Jet α :=
  (ContinuousLinearMap.proj (Sum.inl p) : (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] MixX (EF × Bool) (EH × Bool) α (.inl p))
def halfProj (α : ℝ≥0) (p : EH × Bool) : (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] HalfMeanZeroC2Jet α :=
  (ContinuousLinearMap.proj (Sum.inr p) : (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] MixX (EF × Bool) (EH × Bool) α (.inr p))
def endPartCLM (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Bool → (Y × Y) →L[ℝ] Y
  | false => ContinuousLinearMap.fst ℝ Y Y
  | true => ContinuousLinearMap.snd ℝ Y Y
theorem endPartCLM_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (r : Bool) (p : Y × Y) : endPartCLM Y r p = endPart r p := by
  cases r <;> rfl
def fullPair (α : ℝ≥0) (e : EF) : (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α :=
  (fullProj α (e, false)).prod (fullProj α (e, true))
def halfPair (α : ℝ≥0) (e : EH) : (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α :=
  (halfProj α (e, false)).prod (halfProj α (e, true))

/-- The coupling of all necks. -/
def familyCoupling (TF : EF → (CircleMeanZeroC2Jet α × CircleMeanZeroC2Jet α) →L[ℝ] (CircleMeanZeroC1Jet α × CircleMeanZeroC1Jet α))
    (TH : EH → (HalfMeanZeroC2Jet α × HalfMeanZeroC2Jet α) →L[ℝ] (HalfMeanZeroC1Jet α × HalfMeanZeroC1Jet α)) :
    (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] (∀ j, MixY (EF × Bool) (EH × Bool) α j) :=
  ContinuousLinearMap.pi fun
    | .inl p => ((endPartCLM (CircleMeanZeroC1Jet α) p.2).comp ((TF p.1).comp (fullPair α p.1)) :
        (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] CircleMeanZeroC1Jet α)
    | .inr p => ((endPartCLM (HalfMeanZeroC1Jet α) p.2).comp ((TH p.1).comp (halfPair α p.1)) :
        (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] HalfMeanZeroC1Jet α)

theorem full_value_part (e : EF) (r : Bool) (f : ∀ j, MixX (EF × Bool) (EH × Bool) α j) (θ : AddCircle (2 * Real.pi)) :
    (endPart r (fullPair α e f)).val.val.1 θ = mixX α (.inl (e, r)) (f (.inl (e, r))) θ := by cases r <;> rfl
theorem half_value_part (e : EH) (r : Bool) (f : ∀ j, MixX (EF × Bool) (EH × Bool) α j) (x : NeckHalfAngle) :
    (endPart r (halfPair α e f)).val.val.val.1 x = mixX α (.inr (e, r)) (f (.inr (e, r))) x := by cases r <;> rfl
theorem full_normal_part (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (TF) (TH) (e : EF) (r : Bool) (f : ∀ j, MixX (EF × Bool) (EH × Bool) α j) :
    (meanZeroPoissonNormalEquiv hα hα1 (endPart r (fullPair α e f)) + endPart r (TF e (fullPair α e f))).val =
      mixYT α (.inl (e, r)) (mixD hα hα1 (.inl (e, r)) (f (.inl (e, r))) + familyCoupling TF TH f (.inl (e, r))) := by
  cases r <;> rfl
theorem half_normal_part (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (TF) (TH) (e : EH) (r : Bool) (f : ∀ j, MixX (EF × Bool) (EH × Bool) α j) :
    (halfMeanZeroAbsDerivativeEquiv hα hα1 (endPart r (halfPair α e f)) + endPart r (TH e (halfPair α e f))).val =
      mixYT α (.inr (e, r)) (mixD hα hα1 (.inr (e, r)) (f (.inr (e, r))) + familyCoupling TF TH f (.inr (e, r))) := by
  cases r <;> rfl

variable [Fintype EF] [Fintype EH]

theorem norm_fullPair_le (e : EF) (f : ∀ j, MixX (EF × Bool) (EH × Bool) α j) : ‖fullPair α e f‖ ≤ ‖f‖ :=
  max_le (norm_le_pi_norm f (.inl (e, false))) (norm_le_pi_norm f (.inl (e, true)))
theorem norm_halfPair_le (e : EH) (f : ∀ j, MixX (EF × Bool) (EH × Bool) α j) : ‖halfPair α e f‖ ≤ ‖f‖ :=
  max_le (norm_le_pi_norm f (.inr (e, false))) (norm_le_pi_norm f (.inr (e, true)))

/-- A bound for all necks of the family, linear in `L`. -/
def neckFamilyConstant (χ : ForceProfileCutoff) (α : ℝ≥0) (L : ℝ) : ℝ :=
  12 * (1 + L) + |nonconstantCompatibleBound χ α| * halfNeumannC2ExtensionConstant

theorem neck_family_bound (χ : ForceProfileCutoff) (α : ℝ≥0) {L u p q f n : ℝ} (h1 : u ≤ 12 * p + nonconstantCompatibleBound χ α * q)
    (hp : p ≤ (1 + L) * n) (hq0 : 0 ≤ q) (hq : q ≤ halfNeumannC2ExtensionConstant * f) (hf : f ≤ n) : u ≤ neckFamilyConstant χ α L * n := by
  have hc : 0 ≤ halfNeumannC2ExtensionConstant := zero_le_one.trans one_le_halfExtensionConstant
  have h2 : nonconstantCompatibleBound χ α * q ≤ |nonconstantCompatibleBound χ α| * (halfNeumannC2ExtensionConstant * n) :=
    mul_le_mul (le_abs_self _) (hq.trans (mul_le_mul_of_nonneg_left hf hc)) hq0 (abs_nonneg _)
  unfold neckFamilyConstant
  linarith

set_option maxHeartbeats 1600000 in
/-- **All necks.** The solutions with value trace `A ξ + f` have derivative trace `B ξ + |∂_φ| f + E f`, where `E` is bounded by
`C (1 + S) e^{-2S}`, and the heights are bounded by `C (1 + L) ‖(ξ, f)‖` if `1 + S ≤ L s`. -/
theorem exists_neck_family (χ : ForceProfileCutoff) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {SF : EF → ℝ} {SH : EH → ℝ}
    (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) {s L ε : ℝ} (hs : 0 < s)
    (hL : ∀ j, 1 + incHeight SF SH j ≤ L * s)
    (hε : ∀ j, halfNeumannC2ExtensionConstant * (nonconstantDirichletErrorConstant * (1 + incHeight SF SH j) *
      Real.exp (-2 * incHeight SF SH j)) ≤ ε) :
    ∃ E : (∀ j, MixX (EF × Bool) (EH × Bool) α j) →L[ℝ] (∀ j, MixY (EF × Bool) (EH × Bool) α j), (∀ f, ‖E f‖ ≤ ε * ‖f‖) ∧
      ∀ w : ((EF × Bool) ⊕ (EH × Bool) → ℝ) × (∀ j, MixX (EF × Bool) (EH × Bool) α j), ∃ UF zF UH zH,
        IsNeckFamilySolution χ hF hH UF zF UH zH (mixRec hα1.le (radialValue SF SH s w.1, w.2))
          (fun j => radialNormal SF SH s w.1 j • mixTone α j + mixYT α j (mixD hα hα1 j (w.2 j) + E w.2 j)) ∧
        (∀ e, ‖UF e‖ ≤ neckFamilyConstant χ α L * ‖w‖) ∧ (∀ e, ‖UH e‖ ≤ neckFamilyConstant χ α L * ‖w‖) ∧
        (∀ e, ‖zF e‖ ≤ 32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant * ‖w‖) ∧
        ∀ e, |zH e| ≤ 32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant * ‖w‖ := by
  have hc1 := one_le_halfExtensionConstant
  have hc : 0 ≤ halfNeumannC2ExtensionConstant := zero_le_one.trans hc1
  choose TF tF1 tF2 using fun e => neck_converted_full χ hα hα1 (hF e)
  choose TH tH1 tH2 using fun e => neck_converted_half χ hα hα1 (hH e)
  have hpos (j) : 0 < incHeight SF SH j := match j with
    | .inl p => neckDN_pos (hF p.1)
    | .inr p => neckDN_pos (hH p.1)
  have hn (j) : 0 ≤ nonconstantDirichletErrorConstant * (1 + incHeight SF SH j) * Real.exp (-2 * incHeight SF SH j) :=
    mul_nonneg (mul_nonneg nonconstantDirichletErrorConstant_pos.le (by linarith [hpos j])) (Real.exp_pos _).le
  refine ⟨familyCoupling TF TH, fun f => ?_, fun w => ?_⟩
  · by_cases hne : Nonempty ((EF × Bool) ⊕ (EH × Bool))
    · obtain ⟨j0⟩ := hne
      have hε0 : 0 ≤ ε := (mul_nonneg hc (hn j0)).trans (hε j0)
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hε0 (norm_nonneg f))).mpr fun j => ?_
      match j with
      | .inl p =>
        have h1 : ‖endPartCLM (CircleMeanZeroC1Jet α) p.2 (TF p.1 (fullPair α p.1 f))‖ ≤ ε * ‖f‖ := by
          rw [endPartCLM_apply]
          refine (norm_endPart_le _ _).trans ((tF1 p.1 _).trans (mul_le_mul ?_ (norm_fullPair_le p.1 f) (norm_nonneg _) hε0))
          exact (le_mul_of_one_le_left (hn (.inl p)) hc1).trans (hε (.inl p))
        exact h1
      | .inr p =>
        have h1 : ‖endPartCLM (HalfMeanZeroC1Jet α) p.2 (TH p.1 (halfPair α p.1 f))‖ ≤ ε * ‖f‖ := by
          rw [endPartCLM_apply]
          exact (norm_endPart_le _ _).trans ((tH1 p.1 _).trans (mul_le_mul (hε (.inr p)) (norm_halfPair_le p.1 f) (norm_nonneg _) hε0))
        exact h1
    · have : IsEmpty ((EF × Bool) ⊕ (EH × Bool)) := not_nonempty_iff.mp hne
      have h1 : f = 0 := Subsingleton.elim _ _
      rw [h1, map_zero, norm_zero, norm_zero, mul_zero]
  · choose UF zF uF1 uF2 uF3 uF4 uF5 using fun e => tF2 e (w.1 (.inl (e, false))) (s⁻¹ * w.1 (.inl (e, true))) (fullPair α e w.2)
    choose UH zH uH1 uH2 uH3 uH4 uH5 using fun e => tH2 e (w.1 (.inr (e, false))) (s⁻¹ * w.1 (.inr (e, true))) (halfPair α e w.2)
    have hrad (j) := radial_scaled_bound hs (hL j) (hpos j).le ((norm_le_pi_norm w.1 (incAt false j)).trans (norm_fst_le w))
      ((norm_le_pi_norm w.1 (incAt true j)).trans (norm_fst_le w))
    have hexp {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) {q n : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ n) : y * Real.exp (-x) * q ≤ y * n :=
      mul_le_mul (mul_le_of_le_one_right hy (Real.exp_le_one_iff.mpr (by linarith))) hq hq0 hy
    have hw (e) := (norm_fullPair_le e w.2).trans (norm_snd_le w)
    have hw' (e) := (norm_halfPair_le e w.2).trans (norm_snd_le w)
    refine ⟨UF, zF, UH, zH, ⟨uF1, uH1, fun e r θ => ?_, fun e r x => ?_, fun e r => ?_, fun e r => ?_⟩, fun e => ?_, fun e => ?_,
      fun e => ?_, fun e => ?_⟩
    · refine (uF2 e r θ).trans (Eq.trans ?_ (mixRec_value hα1.le _ (.inl (e, r)) θ).symm)
      exact congrArg₂ (· + ·) (radialValue_eq SF SH s w.1 (.inl (e, r))).symm (full_value_part e r w.2 θ)
    · refine (uH2 e r x).trans (Eq.trans ?_ (mixRec_value hα1.le _ (.inr (e, r)) x).symm)
      exact congrArg₂ (· + ·) (radialValue_eq SF SH s w.1 (.inr (e, r))).symm (half_value_part e r w.2 x)
    · exact (uF3 e r).trans (congrArg₂ (fun (a : ℝ) (b : CircleC1Jet α) => a • circleConstantC1Jet α 1 + b)
        (radialNormal_eq SF SH s w.1 (.inl (e, r))).symm (full_normal_part hα hα1 TF TH e r w.2))
    · exact (uH3 e r).trans (congrArg₂ (fun (a : ℝ) (b : HalfNeumannC1Jet α) => a • halfNeumannOne α + b)
        (radialNormal_eq SF SH s w.1 (.inr (e, r))).symm (half_normal_part hα hα1 TF TH e r w.2))
    · exact neck_family_bound χ α (uF4 e) (hrad (.inl (e, false))) (norm_nonneg _) (le_mul_of_one_le_left (norm_nonneg _) hc1) (hw e)
    · exact neck_family_bound χ α (uH4 e) (hrad (.inr (e, false))) (mul_nonneg hc (norm_nonneg _)) le_rfl (hw' e)
    · refine (uF5 e).trans ((hexp (hpos (.inl (e, false))) (by positivity) (norm_nonneg _) (hw e)).trans ?_)
      have := mul_le_mul_of_nonneg_left hc1 (show 0 ≤ 32 * Real.pi ^ 2 * ‖w‖ by positivity)
      linarith
    · refine (uH5 e).trans ((hexp (hpos (.inr (e, false))) (by positivity) (norm_nonneg _) (hw' e)).trans ?_)
      have : 0 ≤ Real.pi ^ 2 * halfNeumannC2ExtensionConstant * ‖w‖ := by positivity
      linarith

omit [Fintype EF] [Fintype EH] in
/-- Every value trace is `A ξ + f`; with `IsNeckFamilySolution.unique`, `exists_neck_family` describes all solutions of the family. -/
theorem exists_radial_split {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
    (hα1 : (α : ℝ) ≤ 1) {s : ℝ} (hs : s ≠ 0) (v : ∀ j, MixV (EF × Bool) (EH × Bool) α j) :
    ∃ w : ((EF × Bool) ⊕ (EH × Bool) → ℝ) × (∀ j, MixX (EF × Bool) (EH × Bool) α j),
      v = mixRec hα1 (radialValue SF SH s w.1, w.2) := by
  obtain ⟨ξ, hξ⟩ := radialValue_surjective (SF := SF) (SH := SH) hs (fun j => match j with
    | .inl p => hF p.1
    | .inr p => hH p.1) fun j => mixMean α j (v j)
  refine ⟨(ξ, fun j => mixPr hα1 j (v j)), ?_⟩
  dsimp only
  rw [hξ]
  exact (mixRec_split hα1 v).symm


end family
end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Analytic.BrokenReflectionAction
public import SteklovLean.Realization.Analytic.MixedReflection

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The reflections act on the broken spaces and commute with `𝒜₀`**, with full and half bridges. The action on the data is explicit and does not increase the norm; the reflection of a height `x` is `𝒜₀⁻¹ σ 𝒜₀ x`, and by uniqueness it is the geometric
reflection (`exists_mixedReflectedHeight`). This extends `BrokenReflectionAction`, where the sheets have no full centres. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_c49f7df4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem ReferenceSheet.IsMixedReflection.closed_reflect {T : ReferenceSheet} {R c : ℝ} {ςF : Fin T.γ → Fin T.γ} {ςH : Fin T.β → Fin T.β} (h : T.IsMixedReflection c ςF ςH)
    (p : FilledCylinder (filledDoublingA T.d)) (hp : p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF)) :
    cylReflect c p ∈ sheetClosedDomain (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) := fun j => by
  obtain ⟨e1, e2, e3⟩ := h.centre (R := R) j
  have k := hp (ReferenceSheet.mixPerm ςF ςH j)
  rw [e1, e2] at k
  exact k.trans_eq (centreDist_reflect e3 p).symm

section jumps
variable {κF κH : Type}
def mixReflectVCLM (α : ℝ≥0) (sF : κF → κF) (sH : κH → κH) : (∀ j, MixV κF κH α j) →L[ℝ] ∀ j, MixV κF κH α j :=
  ContinuousLinearMap.pi fun
    | .inl k => (circleC2NegCLM α).comp (ContinuousLinearMap.proj (φ := fun j => MixV κF κH α j) (.inl (sF k)))
    | .inr k => (halfC2NegCLM α).comp (ContinuousLinearMap.proj (φ := fun j => MixV κF κH α j) (.inr (sH k)))
theorem mixReflectVCLM_apply (α : ℝ≥0) (sF : κF → κF) (sH : κH → κH) (Y : ∀ j, MixV κF κH α j) : mixReflectVCLM α sF sH Y = mixReflectV α sF sH Y := by
  funext j
  match j with
  | .inl k => rfl
  | .inr k => rfl
def mixReflectTCLM (α : ℝ≥0) (sF : κF → κF) (sH : κH → κH) : (∀ j, MixT κF κH α j) →L[ℝ] ∀ j, MixT κF κH α j :=
  ContinuousLinearMap.pi fun
    | .inl k => (circleC1NegCLM α).comp (ContinuousLinearMap.proj (φ := fun j => MixT κF κH α j) (.inl (sF k)))
    | .inr k => (halfC1NegCLM α).comp (ContinuousLinearMap.proj (φ := fun j => MixT κF κH α j) (.inr (sH k)))
theorem mixReflectTCLM_apply (α : ℝ≥0) (sF : κF → κF) (sH : κH → κH) (Y : ∀ j, MixT κF κH α j) : mixReflectTCLM α sF sH Y = mixReflectT α sF sH Y := by
  funext j
  match j with
  | .inl k => rfl
  | .inr k => rfl
end jumps

/-! ### The norms -/
theorem norm_circleSourceNeg_le (α : ℝ≥0) (q : Source (AddCircle (2 * Real.pi)) α) : ‖circleSourceNegCLM α q‖ ≤ ‖q‖ := norm_nonexpandingSourcePullback_le circleNegMap circleNegMap_lipschitz q
theorem norm_circleNeg_le (f : C(AddCircle (2 * Real.pi), ℝ)) : ‖circleNegCLM f‖ ≤ ‖f‖ := (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm (-x)
theorem norm_circleC2Neg_le (α : ℝ≥0) (F : CircleC2Jet α) : ‖circleC2NegCLM α F‖ ≤ ‖F‖ := by
  have a1 : ‖circleNegCLM F.val.1‖ ≤ ‖F.val‖ := (norm_circleNeg_le _).trans (norm_fst_le _)
  have a2 : ‖-circleNegCLM F.val.2.1‖ ≤ ‖F.val‖ := (norm_neg _).trans_le ((norm_circleNeg_le _).trans ((norm_fst_le _).trans (norm_snd_le _)))
  have a3 : ‖circleSourceNegCLM α F.val.2.2‖ ≤ ‖F.val‖ := (norm_circleSourceNeg_le α _).trans ((norm_snd_le _).trans (norm_snd_le _))
  exact max_le a1 (max_le a2 a3)
theorem norm_circleC1Neg_le (α : ℝ≥0) (F : CircleC1Jet α) : ‖circleC1NegCLM α F‖ ≤ ‖F‖ := by
  have a1 : ‖circleSourceNegCLM α F.val.1‖ ≤ ‖F.val‖ := (norm_circleSourceNeg_le α _).trans (norm_fst_le _)
  have a2 : ‖-circleSourceNegCLM α F.val.2‖ ≤ ‖F.val‖ := (norm_neg _).trans_le ((norm_circleSourceNeg_le α _).trans (norm_snd_le _))
  exact max_le a1 a2
theorem norm_halfC2Neg_apply_le (α : ℝ≥0) (F : HalfNeumannC2Jet α) : ‖halfC2NegCLM α F‖ ≤ ‖F‖ := by
  have n (f : BoundedContinuousFunction NeckHalfAngle ℝ) : ‖halfNegCLM f‖ ≤ ‖f‖ := (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun x => f.norm_coe_le_norm (halfAngleNeg x)
  have a1 : ‖halfNegCLM F.val.val.1‖ ≤ ‖F.val.val‖ := (n _).trans (norm_fst_le _)
  have a2 : ‖-halfNegCLM F.val.val.2.1‖ ≤ ‖F.val.val‖ := (norm_neg _).trans_le ((n _).trans ((norm_fst_le _).trans (norm_snd_le _)))
  have a3 : ‖halfSourceNegCLM α F.val.val.2.2‖ ≤ ‖F.val.val‖ := (norm_nonexpandingSourcePullback_le halfAngleNegMap halfAngleNeg_isometry.lipschitzWith _).trans ((norm_snd_le _).trans (norm_snd_le _))
  exact max_le a1 (max_le a2 a3)
theorem norm_halfC1Neg_apply_le (α : ℝ≥0) (F : HalfNeumannC1Jet α) : ‖halfC1NegCLM α F‖ ≤ ‖F‖ := by
  have a1 : ‖halfNegCLM F.val.val.1‖ ≤ ‖F.val.val‖ := ((BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => F.val.val.1.norm_coe_le_norm (halfAngleNeg x)).trans (norm_fst_le _)
  have a2 : ‖-halfSourceNegCLM α F.val.val.2‖ ≤ ‖F.val.val‖ := (norm_neg _).trans_le ((norm_nonexpandingSourcePullback_le halfAngleNegMap halfAngleNeg_isometry.lipschitzWith _).trans (norm_snd_le _))
  exact max_le a1 a2
theorem norm_fullSourceTo_apply_le {S S' : ℝ} (h : S' = S) (α : ℝ≥0) (q : AngularSource S' α) : ‖fullSourceTo h α q‖ ≤ ‖q‖ := by
  subst h
  exact (norm_neckAxisReflectionCLM_apply _ α q).le
theorem norm_halfSourceTo_apply_le {S S' : ℝ} (h : S' = S) (α : ℝ≥0) (q : HalfAngularSource S' α) : ‖halfSourceTo h α q‖ ≤ ‖q‖ := by
  subst h
  exact norm_nonexpandingSourcePullback_le (halfNeckNegMap _) (halfNeckNegMap_isometry _).lipschitzWith q
theorem norm_sourceReflect_apply_le {ι : Type*} {a : ℝ} (D : SheetSourceData ι a) (c : ℝ) (hD : ∀ p : FilledCylinder a, p ∈ sheetClosedDomain D.τ D.c D.Sh → cylReflect c p ∈ sheetClosedDomain D.τ D.c D.Sh)
    (hρ : ∀ p : FilledCylinder a, D.ρ (cylReflect c p) = D.ρ p) (q : D.Space) : ‖sourceReflect D c hD hρ q‖ ≤ ‖q‖ := by
  have h : ‖sourceReflect D c hD hρ‖ ≤ 1 := by
    unfold sourceReflect
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (ContinuousLinearMap.le_of_opNorm_le _ h q).trans_eq (one_mul _)

/-- `coefficientReflect` as a linear map. -/
def coefficientReflectCLM : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prodMap (-ContinuousLinearMap.id ℝ ℝ)
theorem norm_coefficientReflect (g : ℝ × ℝ) : ‖coefficientReflect g‖ = ‖g‖ := by
  change max ‖g.1‖ ‖-g.2‖ = max ‖g.1‖ ‖g.2‖
  rw [norm_neg]

/-- **The reference problem of thm:reference has at most one solution**, for data of finite size. -/
def ReferenceUnique {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} (χ : ForceProfileCutoff) (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e)
    (T : I → ReferenceSheet) (R : ℝ) (α : ℝ≥0) (δ C Λ0 c0 : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (Kmax : ℝ) : Prop :=
  ∀ (qF : ∀ e, AngularSource (SF e) α) (gF : EF → ℝ × ℝ) (qH : ∀ e, HalfAngularSource (SH e) α) (gH : EH → ℝ)
      (𝔯 q : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ) (j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j)
      (j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j) {J : ℝ}, 0 ≤ J → (∀ e, ‖qF e‖ ≤ J) → (∀ e, ‖gF e‖ ≤ J) → (∀ e, ‖qH e‖ ≤ J) →
      (∀ e, |gH e| ≤ J) → (∀ i, (T i).IsSource R α δ C Λ0 c0 Kmax J (𝔯 i) (q i)) → ‖j0‖ ≤ J → ‖j1‖ ≤ J →
      ∀ UF zF UH zH u v t UF' zF' UH' zH' u' v' t', IsReferenceSolution χ hF hH T R eF eH qF gF qH gH (fun i => (T i).sourceQuotient (𝔯 i) (q i)) j0 j1 UF zF UH zH u v t →
        IsReferenceSolution χ hF hH T R eF eH qF gF qH gH (fun i => (T i).sourceQuotient (𝔯 i) (q i)) j0 j1 UF' zF' UH' zH' u' v' t' →
        UF = UF' ∧ zF = zF' ∧ UH = UH' ∧ zH = zH' ∧ ∀ i p, (T i).outside R p → u i p = u' i p

section broken
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {πF : EF → EF} {πH : EH → EH} {c : I → ℝ} {ςF : ∀ i, Fin (T i).γ → Fin (T i).γ} {ςH : ∀ i, Fin (T i).β → Fin (T i).β}

/-- The action on the sources and gauges of the necks. -/
def neckDataMixReflect (α : ℝ≥0) (h1 : ∀ e, SF (πF e) = SF e) (h2 : ∀ e, SH (πH e) = SH e) : NeckData SF SH α →L[ℝ] NeckData SF SH α :=
  (ContinuousLinearMap.pi fun e => (fullSourceTo (h1 e) α).comp (ContinuousLinearMap.proj (φ := fun e => AngularSource (SF e) α) (πF e))).prodMap
    ((ContinuousLinearMap.pi fun e => coefficientReflectCLM.comp (ContinuousLinearMap.proj (φ := fun _ : EF => ℝ × ℝ) (πF e))).prodMap
      ((ContinuousLinearMap.pi fun e => (halfSourceTo (h2 e) α).comp (ContinuousLinearMap.proj (φ := fun e => HalfAngularSource (SH e) α) (πH e))).prodMap
        (ContinuousLinearMap.pi fun e => -ContinuousLinearMap.proj (φ := fun _ : EH => ℝ) (πH e))))

/-- **The action of a reflection on the data** of `𝒜₀`, for a scale function that is invariant under the reflection. -/
def dataMixReflect (hr : IsMixedBrokenReflection SF SH T eF eH πF πH c ςF ςH) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p) :
    BrokenData T hR α δ c0 𝔯 h𝔯 SF SH →L[ℝ] BrokenData T hR α δ c0 𝔯 h𝔯 SF SH :=
  (neckDataMixReflect α hr.lengthF hr.lengthH).prodMap ((ContinuousLinearMap.pi fun i => (sourceReflect (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src (c i)
      ((hr.sheet i).closed_reflect) (fun p => congrArg (· / filledDoublingScale (T i).d p.1.val) (hρ i p))).comp (ContinuousLinearMap.proj (φ := fun i => (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.Space) i)).prodMap
    ((mixReflectVCLM α (endPerm πF) (endPerm πH)).prodMap (mixReflectTCLM α (endPerm πF) (endPerm πH))))

/-- **The reflection does not increase the norm of the data.** -/
theorem norm_dataMixReflect_le (hr : IsMixedBrokenReflection SF SH T eF eH πF πH c ςF ςH) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p) (y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH) :
    ‖dataMixReflect hr hρ y‖ ≤ ‖y‖ := by
  have n0 := norm_nonneg y
  have a1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have a2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
  have b1 : ‖y.1.2‖ ≤ ‖y‖ := (norm_snd_le _).trans a1
  have b2 : ‖y.1.2.2‖ ≤ ‖y‖ := (norm_snd_le _).trans b1
  have b3 : ‖y.2.2‖ ≤ ‖y‖ := (norm_snd_le _).trans a2
  have c1 : ‖y.1.1‖ ≤ ‖y‖ := (norm_fst_le _).trans a1
  have c2 : ‖y.1.2.1‖ ≤ ‖y‖ := (norm_fst_le _).trans b1
  refine max_le (max_le ?_ (max_le ?_ (max_le ?_ ?_))) (max_le ?_ (max_le ?_ ?_))
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun e => ?_
    exact (norm_fullSourceTo_apply_le (hr.lengthF e) α (y.1.1 (πF e))).trans ((norm_le_pi_norm y.1.1 (πF e)).trans c1)
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun e => ?_
    exact (norm_coefficientReflect (y.1.2.1 (πF e))).trans_le ((norm_le_pi_norm y.1.2.1 (πF e)).trans c2)
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun e => ?_
    exact (norm_halfSourceTo_apply_le (hr.lengthH e) α (y.1.2.2.1 (πH e))).trans ((norm_le_pi_norm y.1.2.2.1 (πH e)).trans ((norm_fst_le _).trans b2))
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun e => ?_
    exact (norm_neg (y.1.2.2.2 (πH e))).trans_le ((norm_le_pi_norm y.1.2.2.2 (πH e)).trans ((norm_snd_le _).trans b2))
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun i => ?_
    refine (norm_sourceReflect_apply_le (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src (c i) ((hr.sheet i).closed_reflect) (fun p => congrArg (· / filledDoublingScale (T i).d p.1.val) (hρ i p)) (y.2.1 i)).trans ?_
    exact (norm_le_pi_norm y.2.1 i).trans ((norm_fst_le _).trans a2)
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun j => ?_
    match j with
    | .inl k => exact (norm_circleC2Neg_le α (y.2.2.1 (.inl (endPerm πF k)))).trans ((norm_le_pi_norm y.2.2.1 (.inl (endPerm πF k))).trans ((norm_fst_le _).trans b3))
    | .inr k => exact (norm_halfC2Neg_apply_le α (y.2.2.1 (.inr (endPerm πH k)))).trans ((norm_le_pi_norm y.2.2.1 (.inr (endPerm πH k))).trans ((norm_fst_le _).trans b3))
  · refine (pi_norm_le_iff_of_nonneg n0).mpr fun j => ?_
    match j with
    | .inl k => exact (norm_circleC1Neg_le α (y.2.2.2 (.inl (endPerm πF k)))).trans ((norm_le_pi_norm y.2.2.2 (.inl (endPerm πF k))).trans ((norm_snd_le _).trans b3))
    | .inr k => exact (norm_halfC1Neg_apply_le α (y.2.2.2 (.inr (endPerm πH k)))).trans ((norm_le_pi_norm y.2.2.2 (.inr (endPerm πH k))).trans ((norm_snd_le _).trans b3))

/-- **`x'` is the geometric reflection of `x`**: `φ ↦ -φ` on the bridges, `θ ↦ c - θ` on the sheets; the coefficients are `(z₁, -z₂)` at the full and `-z` at the half bridges. -/
structure IsMixedReflectedHeight (hr : IsMixedBrokenReflection SF SH T eF eH πF πH c ςF ςH) (x x' : BrokenHeights hF hH T hR α δ) : Prop where
  full : ∀ e, x'.1.1 e = fullHeightTo (hr.lengthF e) (neckDN_pos (hF (πF e))).le (neckDN_pos (hF e)).le α (x.1.1 (πF e))
  coefficientF : ∀ e, x'.1.2.1 e = coefficientReflect (x.1.2.1 (πF e))
  half : ∀ e, x'.1.2.2.1 e = halfHeightTo (hr.lengthH e) (neckDN_pos (hH (πH e))).le (neckDN_pos (hH e)).le α (x.1.2.2.1 (πH e))
  coefficientH : ∀ e, x'.1.2.2.2 e = -x.1.2.2.2 (πH e)
  sheet : ∀ i p, (T i).outside R p → (SheetHeightData.mk (T i) R hR α δ).toFun (x'.2 i) p = (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i) (sheetReflect (c i) p)

variable {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {C Λ0 : ℝ} {K r1 Kκ : I → ℝ}

theorem isMixedReflectedHeight_of_data (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {Kmax : ℝ}
    (hKmax : ∀ i, K i ≤ Kmax) (hinv : ReferenceUnique χ hF hH T R α δ C Λ0 c0 eF eH Kmax)
    (hr : IsMixedBrokenReflection SF SH T eF eH πF πH c ςF ςH) {x x' : BrokenHeights hF hH T hR α δ}
    {y y' : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y)
    (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' y') (e1 : y'.1.1 = fun e => fullSourceTo (hr.lengthF e) α (y.1.1 (πF e))) (e2 : y'.1.2.1 = fun e => coefficientReflect (y.1.2.1 (πF e)))
    (e3 : y'.1.2.2.1 = fun e => halfSourceTo (hr.lengthH e) α (y.1.2.2.1 (πH e))) (e4 : y'.1.2.2.2 = fun e => -y.1.2.2.2 (πH e))
    (eS : (fun i => (T i).sourceQuotient (𝔯 i) ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y'.2.1 i))) =
      fun i p => (T i).sourceQuotient (𝔯 i) ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y.2.1 i)) (sheetReflect (c i) p))
    (eV : y'.2.2.1 = mixReflectV α (endPerm πF) (endPerm πH) y.2.2.1) (eT : y'.2.2.2 = mixReflectT α (endPerm πF) (endPerm πH) y.2.2.2) : IsMixedReflectedHeight hr x x' := by
  have s1 := IsBrokenImage.isReferenceSolution h hx'
  have s2 := (IsBrokenImage.isReferenceSolution h hx).reflectMixed hr hα1
  replace s2 := referenceSolution_congr s2 e1.symm e2.symm e3.symm e4.symm eS.symm eV.symm eT.symm
  have k := hinv y'.1.1 y'.1.2.1 y'.1.2.2.1 y'.1.2.2.2 𝔯 (fun i => (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.toFun (y'.2.1 i)) y'.2.2.1 y'.2.2.2
    (norm_nonneg y') (fun e => (norm_le_pi_norm y'.1.1 e).trans ((norm_fst_le y'.1).trans (norm_fst_le y')))
    (fun e => (norm_le_pi_norm y'.1.2.1 e).trans ((norm_fst_le y'.1.2).trans ((norm_snd_le y'.1).trans (norm_fst_le y'))))
    (fun e => (norm_le_pi_norm y'.1.2.2.1 e).trans ((norm_fst_le y'.1.2.2).trans ((norm_snd_le y'.1.2).trans ((norm_snd_le y'.1).trans (norm_fst_le y')))))
    (fun e => (norm_le_pi_norm y'.1.2.2.2 e).trans ((norm_snd_le y'.1.2.2).trans ((norm_snd_le y'.1.2).trans ((norm_snd_le y'.1).trans (norm_fst_le y')))))
    (fun i => ⟨r1 i, K i, (h i).r1_le, (h i).one_le_K, hKmax i, (h i).scale, IsMixNormalizedSource.mono
      ((sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.bound_norm (y'.2.1 i)) (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).src.ρ_nonneg
      ((norm_le_pi_norm y'.2.1 i).trans ((norm_fst_le y'.2).trans (norm_snd_le y')))⟩)
    ((norm_fst_le y'.2.2).trans ((norm_snd_le y'.2).trans (norm_snd_le y'))) ((norm_snd_le y'.2.2).trans ((norm_snd_le y'.2).trans (norm_snd_le y')))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ s1 s2
  exact ⟨fun e => congrFun k.1 e, fun e => congrFun k.2.1 e, fun e => congrFun k.2.2.1 e, fun e => congrFun k.2.2.2.1 e, fun i p hp => k.2.2.2.2 i p hp⟩

/-- **The preimage of the reflected data is the reflected height.** -/
theorem IsBrokenImage.isMixedReflectedHeight (h : ∀ i, (sheetOperatorData T hR α δ c0 𝔯 h𝔯 i).Admissible C Λ0 (K i) (r1 i) (Kκ i)) {Kmax : ℝ}
    (hKmax : ∀ i, K i ≤ Kmax) (hinv : ReferenceUnique χ hF hH T R α δ C Λ0 c0 eF eH Kmax)
    (hr : IsMixedBrokenReflection SF SH T eF eH πF πH c ςF ςH) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p) {x x' : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (hx : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y)
    (hx' : IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' (dataMixReflect hr hρ y)) : IsMixedReflectedHeight hr x x' :=
  isMixedReflectedHeight_of_data h hKmax hinv hr hx hx' rfl rfl rfl rfl (by
    funext i p
    unfold ReferenceSheet.sourceQuotient
    rw [sheetJetPoint_reflect, hρ i]
    rfl) (mixReflectVCLM_apply α _ _ _) (mixReflectTCLM_apply α _ _ _)

end broken


end Steklov.Realization.Analytic

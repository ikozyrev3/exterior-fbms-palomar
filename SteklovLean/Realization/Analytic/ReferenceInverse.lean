module

public import SteklovLean.Realization.Analytic.NeckInhomogeneous
public import SteklovLean.Realization.Analytic.SheetInhomogeneous

@[expose] public section

/-! The reference problem with sources on necks and sheets, gauges, and value and derivative jumps on all cuts: existence with explicit
bounds, and uniqueness. The particular solutions of lem:neckpart and lem:sheet are subtracted, and the rest is `reference_homogeneous`. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_0c0fe3d1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section glue
variable {I κF κH : Type} {γ β : I → ℕ} {α : ℝ≥0} (eF : κF ≃ Σ i, Fin (γ i)) (eH : κH ≃ Σ i, Fin (β i))

/-- Traces given on each sheet, in the order of the incidences. -/
def glueV (Y : ∀ i, ∀ j, MixV (Fin (γ i)) (Fin (β i)) α j) : ∀ j, MixV κF κH α j
  | .inl p => (Y (eF p).1 (.inl (eF p).2) : CircleC2Jet α)
  | .inr p => (Y (eH p).1 (.inr (eH p).2) : HalfNeumannC2Jet α)
def glueT (W : ∀ i, ∀ j, MixT (Fin (γ i)) (Fin (β i)) α j) : ∀ j, MixT κF κH α j
  | .inl p => (W (eF p).1 (.inl (eF p).2) : CircleC1Jet α)
  | .inr p => (W (eH p).1 (.inr (eH p).2) : HalfNeumannC1Jet α)

theorem sheetV_glueV (Y : ∀ i, ∀ j, MixV (Fin (γ i)) (Fin (β i)) α j) (i : I) : sheetV eF eH i (glueV eF eH Y) = Y i := by
  funext j
  match j with
  | .inl k =>
    have key : ∀ q : Σ i, Fin (γ i), q = ⟨i, k⟩ → (Y q.1 (.inl q.2) : CircleC2Jet α) = Y i (.inl k) := by rintro _ rfl; rfl
    exact key _ (eF.apply_symm_apply ⟨i, k⟩)
  | .inr k =>
    have key : ∀ q : Σ i, Fin (β i), q = ⟨i, k⟩ → (Y q.1 (.inr q.2) : HalfNeumannC2Jet α) = Y i (.inr k) := by rintro _ rfl; rfl
    exact key _ (eH.apply_symm_apply ⟨i, k⟩)
theorem sheetT_glueT (W : ∀ i, ∀ j, MixT (Fin (γ i)) (Fin (β i)) α j) (i : I) : sheetT eF eH i (glueT eF eH W) = W i := by
  funext j
  match j with
  | .inl k =>
    have key : ∀ q : Σ i, Fin (γ i), q = ⟨i, k⟩ → (W q.1 (.inl q.2) : CircleC1Jet α) = W i (.inl k) := by rintro _ rfl; rfl
    exact key _ (eF.apply_symm_apply ⟨i, k⟩)
  | .inr k =>
    have key : ∀ q : Σ i, Fin (β i), q = ⟨i, k⟩ → (W q.1 (.inr q.2) : HalfNeumannC1Jet α) = W i (.inr k) := by rintro _ rfl; rfl
    exact key _ (eH.apply_symm_apply ⟨i, k⟩)
theorem sheetT_combination (i : I) (c : ℝ) (t t' : ∀ j, MixT κF κH α j) :
    sheetT eF eH i (c • t + t') = c • sheetT eF eH i t + sheetT eF eH i t' := funext fun
  | .inl _ => rfl
  | .inr _ => rfl

variable [Fintype κF] [Fintype κH]

theorem norm_glueV_le {Y : ∀ i, ∀ j, MixV (Fin (γ i)) (Fin (β i)) α j} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖Y i‖ ≤ B) : ‖glueV eF eH Y‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).mpr fun
    | .inl p => (norm_le_pi_norm (Y (eF p).1) (.inl (eF p).2)).trans (h _)
    | .inr p => (norm_le_pi_norm (Y (eH p).1) (.inr (eH p).2)).trans (h _)
theorem norm_glueT_le {W : ∀ i, ∀ j, MixT (Fin (γ i)) (Fin (β i)) α j} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖W i‖ ≤ B) : ‖glueT eF eH W‖ ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).mpr fun
    | .inl p => (norm_le_pi_norm (W (eF p).1) (.inl (eF p).2)).trans (h _)
    | .inr p => (norm_le_pi_norm (W (eH p).1) (.inr (eH p).2)).trans (h _)
end glue

section reference
variable {EF EH I : Type} {α : ℝ≥0}

/-- **The reference problem `𝒜₀`**: sources `qF`, `qH` and gauges `gF`, `gH` on the necks, sources `f` on the sheets, value jumps `j₀` and
derivative jumps `j₁` on the cuts. -/
structure IsReferenceSolution (χ : ForceProfileCutoff) {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e)
    (hH : ∀ e, neckDNThreshold ≤ SH e) (T : I → ReferenceSheet) (R : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)
    (qF : ∀ e, AngularSource (SF e) α) (gF : EF → ℝ × ℝ) (qH : ∀ e, HalfAngularSource (SH e) α) (gH : EH → ℝ) (f : I → ℝ × ℝ → ℝ)
    (j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j) (j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j)
    (UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α) (zF : EF → ℝ × ℝ)
    (UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α) (zH : EH → ℝ) (u : I → ℝ × ℝ → ℝ)
    (v : ∀ j, MixV (EF × Bool) (EH × Bool) α j) (t : ∀ j, MixT (EF × Bool) (EH × Bool) α j) : Prop where
  necks : IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH UF zF UH zH v t
  fields : ∀ i, (T i).IsSourceField R (f i) (u i)
  traces : ∀ i, (T i).HasTraces R (u i) (sheetV eF eH i (v - j0)) (sheetT eF eH i (j1 - t))

variable {χ : ForceProfileCutoff} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e}
    {hH : ∀ e, neckDNThreshold ≤ SH e} {T : I → ReferenceSheet} {R : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}
    {qF : ∀ e, AngularSource (SF e) α} {gF : EF → ℝ × ℝ} {qH : ∀ e, HalfAngularSource (SH e) α} {gH : EH → ℝ} {f : I → ℝ × ℝ → ℝ}
    {j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j} {j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j}
    {UF UF' : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α} {zF zF' : EF → ℝ × ℝ}
    {UH UH' : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α} {zH zH' : EH → ℝ} {u u' : I → ℝ × ℝ → ℝ}
    {v v' : ∀ j, MixV (EF × Bool) (EH × Bool) α j} {t t' : ∀ j, MixT (EF × Bool) (EH × Bool) α j}
    {Y : ∀ i, ∀ j, MixV (Fin (T i).γ) (Fin (T i).β) α j} {W : ∀ i, ∀ j, MixT (Fin (T i).γ) (Fin (T i).β) α j}
    {δ K' ε H : ℝ} {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1}

/-- Particular solutions plus the solution of the homogeneous problem with the remaining jumps. -/
theorem IsReferenceHomogeneous.add_particular (hT : ∀ i, (T i).HasResponse R hα hα1 δ K' ε H)
    (hp : IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH UF zF UH zH v t) (hu : ∀ i, (T i).IsSourceField R (f i) (u i))
    (hY : ∀ i, (T i).HasTraces R (u i) (Y i) (W i))
    (h : IsReferenceHomogeneous χ hF hH T R eF eH (j0 - v + glueV eF eH Y) (j1 - t - glueT eF eH W) UF' zF' UH' zH' u' v' t') :
    IsReferenceSolution χ hF hH T R eF eH qF gF qH gH f j0 j1 (UF + UF') (zF + zF') (UH + UH') (zH + zH')
      (fun i p => 1 * u' i p + u i p) (v + v') (t + t') := by
  refine ⟨hp.add h.necks, fun i => (hu i).add (h.sheets i).field, fun i => ?_⟩
  have h1 := (h.sheets i).hasTraces.combination (hT i).far (hT i).radii 1 (hY i)
    (fun p hp => (h.sheets i).field.regular p hp.1 hp.2) (hu i).regular
  have e1 : v + v' - j0 = (1 : ℝ) • (v' - (j0 - v + glueV eF eH Y)) + glueV eF eH Y := by rw [one_smul]; abel
  have e2 : j1 - (t + t') = (1 : ℝ) • (j1 - t - glueT eF eH W - t') + glueT eF eH W := by rw [one_smul]; abel
  rw [e1, e2, sheetV_combination, sheetT_combination, sheetV_glueV, sheetT_glueT]
  exact h1

/-- A solution minus the particular solutions solves the homogeneous problem with the remaining jumps. -/
theorem IsReferenceSolution.sub_particular (hT : ∀ i, (T i).HasResponse R hα hα1 δ K' ε H)
    (hp : IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH UF zF UH zH v t) (hu : ∀ i, (T i).IsSourceField R (f i) (u i))
    (hY : ∀ i, (T i).HasTraces R (u i) (Y i) (W i))
    (h : IsReferenceSolution χ hF hH T R eF eH qF gF qH gH f j0 j1 UF' zF' UH' zH' u' v' t') :
    IsReferenceHomogeneous χ hF hH T R eF eH (j0 - v + glueV eF eH Y) (j1 - t - glueT eF eH W) (UF' - UF) (zF' - zF) (UH' - UH) (zH' - zH)
      (fun i p => -1 * u i p + u' i p) (v' - v) (t' - t) := by
  refine ⟨h.necks.sub hp, fun i => ?_⟩
  have h1 := (hY i).combination (hT i).far (hT i).radii (-1) (h.traces i) (hu i).regular (h.fields i).regular
  have e1 : v' - v - (j0 - v + glueV eF eH Y) = (-1 : ℝ) • glueV eF eH Y + (v' - j0) := by rw [neg_one_smul]; abel
  have e2 : j1 - t - glueT eF eH W - (t' - t) = (-1 : ℝ) • glueT eF eH W + (j1 - t') := by rw [neg_one_smul]; abel
  have e3 : sheetV eF eH i (v' - v - (j0 - v + glueV eF eH Y)) = (-1 : ℝ) • Y i + sheetV eF eH i (v' - j0) := by
    rw [e1, sheetV_combination, sheetV_glueV]
  have e4 : sheetT eF eH i (j1 - t - glueT eF eH W - (t' - t)) = (-1 : ℝ) • W i + sheetT eF eH i (j1 - t') := by
    rw [e2, sheetT_combination, sheetT_glueT]
  rw [e3, e4]
  exact ⟨(h.fields i).sub (hu i), h1.traces, h1.values, h1.differentiable, h1.normal⟩

/-- The bound for the jumps that remain after the particular solutions, for data of norm `J`. -/
def referenceJumps (χ : ForceProfileCutoff) (α : ℝ≥0) (Λ H J : ℝ) : ℝ := J + neckParticularConstant χ α * Λ ^ 2 * (2 * J) + H * J
/-- The bound for the radial coefficients and the zero-mean neck values, for jumps of norm `J`. -/
def referenceTraces (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (K J : ℝ) : ℝ := 6 * K ^ 2 * ((2 + mixTConstant hα hα1) * J)

variable [Fintype EF] [Fintype EH]

set_option maxHeartbeats 1600000 in
/-- **The reference problem has exactly one solution** for all sources, gauges and jumps, with explicit bounds, if `𝒢`, `M = A - 𝒢 B` and `M⁻¹`
are bounded by `K` and the couplings `ε` satisfy `2 K³ (1 + 2 C_α) ε ≤ 1`. The sheet sources are `q/𝔯²` with `q` as in lem:sheet. -/
theorem reference_inverse (χ : ForceProfileCutoff) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (hF : ∀ e, neckDNThreshold ≤ SF e)
    (hH : ∀ e, neckDNThreshold ≤ SH e) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)
    {s L ε δ K K' H C Λ0 c0 Kmax : ℝ} (hR : 0 < R) (hs : 0 < s) (hL0 : 0 ≤ L) (hL : ∀ j, 1 + incHeight SF SH j ≤ L * s)
    (hεN : ∀ j, halfNeumannC2ExtensionConstant * (nonconstantDirichletErrorConstant * (1 + incHeight SF SH j) *
      Real.exp (-2 * incHeight SF SH j)) ≤ ε) (hε : 0 ≤ ε) (hH0 : 0 ≤ H) (hC : 0 < C) (hT : ∀ i, (T i).HasResponse R hα hα1 δ K' ε H)
    (hP : ∀ i, SheetRadialParticularPart (α := α) δ (T i).pole (T i).le_half R (T i).tF (T i).θF (T i).θH (T i).κ C Λ0 c0 Kmax H)
    {M : ((EF × Bool) ⊕ (EH × Bool) → ℝ) ≃L[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ)}
    (hM : ∀ ξ, M ξ = radialValue SF SH s ξ - sheetSumEquiv eF eH (fun i => (T i).G) (radialNormal SF SH s ξ))
    (hK : mixTConstant hα hα1 ≤ K) (hLK : 1 + L ≤ K) (hG : ∀ i v, ‖(T i).G v‖ ≤ K * ‖v‖) (hMi : ∀ v, ‖M.symm v‖ ≤ K * ‖v‖)
    (hsmall : 2 * K ^ 3 * ((1 + 2 * mixTConstant hα hα1) * ε) ≤ 1)
    (qF : ∀ e, AngularSource (SF e) α) (gF : EF → ℝ × ℝ) (qH : ∀ e, HalfAngularSource (SH e) α) (gH : EH → ℝ)
    (𝔯 q : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ)
    (j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j) (j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j) {J : ℝ} (hJ : 0 ≤ J)
    (hqF : ∀ e, ‖qF e‖ ≤ J) (hgF : ∀ e, ‖gF e‖ ≤ J) (hqH : ∀ e, ‖qH e‖ ≤ J) (hgH : ∀ e, |gH e| ≤ J)
    (hq : ∀ i, (T i).IsSource R α δ C Λ0 c0 Kmax J (𝔯 i) (q i)) (hj0 : ‖j0‖ ≤ J) (hj1 : ‖j1‖ ≤ J) :
    ∃ UF zF UH zH u v t,
      IsReferenceSolution χ hF hH T R eF eH qF gF qH gH (fun i => (T i).sourceQuotient (𝔯 i) (q i)) j0 j1 UF zF UH zH u v t ∧
      (∀ e, ‖UF e‖ ≤ neckParticularConstant χ α * (L * s) ^ 2 * (2 * J) +
        neckFamilyConstant χ α L * referenceTraces hα hα1 K (referenceJumps χ α (L * s) H J)) ∧
      (∀ e, ‖UH e‖ ≤ neckParticularConstant χ α * (L * s) ^ 2 * (2 * J) +
        neckFamilyConstant χ α L * referenceTraces hα hα1 K (referenceJumps χ α (L * s) H J)) ∧
      (∀ e, ‖zF e‖ ≤ neckParticularConstant χ α * (L * s) ^ 2 * (2 * J) +
        32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant * referenceTraces hα hα1 K (referenceJumps χ α (L * s) H J)) ∧
      (∀ e, |zH e| ≤ neckParticularConstant χ α * (L * s) ^ 2 * (2 * J) +
        32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant * referenceTraces hα hα1 K (referenceJumps χ α (L * s) H J)) ∧
      (∀ i, SheetHeightBound α δ (filledDoublingA (T i).d) (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) (T i).κ
        (filledDoublingT (T i).d + 12) (u i) (H * (2 * (K * referenceTraces hα hα1 K (referenceJumps χ α (L * s) H J)) +
          referenceJumps χ α (L * s) H J) + H * J)) ∧
      ∀ UF' zF' UH' zH' u' v' t',
        IsReferenceSolution χ hF hH T R eF eH qF gF qH gH (fun i => (T i).sourceQuotient (𝔯 i) (q i)) j0 j1 UF' zF' UH' zH' u' v' t' →
        UF' = UF ∧ zF' = zF ∧ UH' = UH ∧ zH' = zH ∧ ∀ i p, (T i).outside R p → u' i p = u i p := by
  have hSh (i) (j : Fin (T i).γ ⊕ Fin (T i).β) : 0 < sheetHole R (T i).tF j :=
    div_pos hR (filledDoublingScale_pos_all (T i).pole.le (T i).le_half _)
  choose up Yp Wp s1 s2 s3 s4 s5 using fun i => ReferenceSheet.exists_particular hC (hSh i) hJ hH0 (hP i) (hq i)
  refine (exists_neck_particular hα hα1 χ hF hH qF gF qH gH hL hJ hqF hgF hqH hgH).elim fun UFp h => h.elim fun zFp h => h.elim fun UHp h =>
    h.elim fun zHp h => h.elim fun vp h => h.elim fun tp h => ?_
  have hHJ : 0 ≤ H * J := mul_nonneg hH0 hJ
  have hb0 : ‖j0 - vp + glueV eF eH Yp‖ ≤ referenceJumps χ α (L * s) H J :=
    (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hj0 h.2.2.2.2.2.1)) (norm_glueV_le eF eH hHJ s3))
  have hb1 : ‖j1 - tp - glueT eF eH Wp‖ ≤ referenceJumps χ α (L * s) H J :=
    (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hj1 h.2.2.2.2.2.2)) (norm_glueT_le eF eH hHJ s4))
  refine (reference_homogeneous χ hα hα1 hF hH eF eH hR hs hL0 hL hεN hε hT hM hK hLK hG hMi hsmall _ _ hb0 hb1).elim fun UFh k => k.elim
    fun zFh k => k.elim fun UHh k => k.elim fun zHh k => k.elim fun uh k => k.elim fun vh k => k.elim fun th k => ?_
  refine ⟨UFp + UFh, zFp + zFh, UHp + UHh, zHp + zHh, _, vp + vh, tp + th, k.1.add_particular hT h.1 s1 s2,
    fun e => (norm_add_le _ _).trans (add_le_add (h.2.1 e) (k.2.1 e)), fun e => (norm_add_le _ _).trans (add_le_add (h.2.2.2.1 e) (k.2.2.1 e)),
    fun e => (norm_add_le _ _).trans (add_le_add (h.2.2.1 e) (k.2.2.2.1 e)),
    fun e => (abs_add_le _ _).trans (add_le_add (h.2.2.2.2.1 e) (k.2.2.2.2.1 e)), fun i => ?_, ?_⟩
  · refine (k.2.2.2.2.2.1 i).elim fun m hm => ?_
    refine ((hm.1.smul 1).add (s5 i)).mono (add_le_add ?_ le_rfl)
    rw [abs_one, one_mul]
    exact mul_le_mul_of_nonneg_left hm.2.2 hH0
  · intro UF' zF' UH' zH' u' v' t' h'
    have hw := k.2.2.2.2.2.2 _ _ _ _ _ _ _ (h'.sub_particular hT h.1 s1 s2)
    refine ⟨sub_eq_iff_eq_add'.mp hw.1, sub_eq_iff_eq_add'.mp hw.2.1, sub_eq_iff_eq_add'.mp hw.2.2.1, sub_eq_iff_eq_add'.mp hw.2.2.2.1,
      fun i p hp => ?_⟩
    have h1 := hw.2.2.2.2 i p hp
    linarith


end reference
end Steklov.Realization.Analytic

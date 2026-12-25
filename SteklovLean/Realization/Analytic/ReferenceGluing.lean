module

public import SteklovLean.Realization.Analytic.NeckFamily
public import SteklovLean.Realization.Analytic.SheetFamily
public import SteklovLean.Realization.Analytic.SheetResponse

@[expose] public section

/-! The homogeneous reference problem with value jumps `j₀` and derivative jumps `j₁`: homogeneous necks with zero gauges and homogeneous
sheets, with `u = v - j₀` for the converted neck values `v` and `t - R ∂_r u = j₁` for the converted outgoing neck derivatives `t`. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_588ef778_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The geometry of one sheet: the parameter `d`, the centres of the full and half holes, the radii of the annuli, and the matrix. -/
structure ReferenceSheet where
  γ : ℕ
  β : ℕ
  d : ℝ
  pole : FilledPole d
  le_half : d ≤ 1 / 2
  tF : Fin γ → Ici (filledDoublingA d)
  θF : Fin γ → ℝ
  θH : Fin β → ℝ
  κ : Fin γ ⊕ Fin β → ℝ
  G : (Fin γ ⊕ Fin β → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin β → ℝ)

namespace ReferenceSheet
variable (T : ReferenceSheet) (R : ℝ) {α : ℝ≥0}

/-- The point `x` of the cut `j`. -/
def cut (j : Fin T.γ ⊕ Fin T.β) (x : MixA (Fin T.γ) (Fin T.β) j) : ℝ × ℝ :=
  filledPhysicalRadialCurve (filledDoublingScale T.d (sheetTau T.tF j)) (sheetTau T.tF j, mixAngle T.θF T.θH j) (mixArg j x) R

/-- The points of the sheet outside all holes. -/
def outside (p : ℝ × ℝ) : Prop :=
  filledDoublingA T.d ≤ p.1 ∧ ∀ j, sheetHole R T.tF j < holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) p

/-- `u` is a bounded homogeneous field on the sheet with value traces `Y` and derivative traces `-R ∂_r u = W` in `T¹`. -/
structure IsHomogeneous (u : ℝ × ℝ → ℝ) (Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j) (W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j) : Prop where
  field : IsBoundedPuncturedField T.pole.le T.le_half (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) u
  traces : ∀ j, ∀ σ ∈ mixSides j, SideTraceable (filledDoublingA T.d) (sheetTau T.tF j) (mixAngle T.θF T.θH j) σ (sheetHole R T.tF j) u
  values : ∀ j x, u (T.cut R j x) = mixV α j (Y j) x
  differentiable : ∀ j x, RayDifferentiable T.d (sheetTau T.tF j) (mixAngle T.θF T.θH j) R (mixArg j x) u
  normal : ∀ j x, rayRadial T.d (sheetTau T.tF j) (mixAngle T.θF T.θH j) R (mixArg j x) u = mixW α j (mixTW α j (W j)) x

/-- The hypotheses on a sheet: the full centres are away from the flat side, the annuli are disjoint, and lem:sheet holds. -/
structure HasResponse (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (δ K ε H : ℝ) : Prop where
  far : ∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val
  radii : SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ K
  part : SheetRadialHomogeneousPart hα hα1 δ T.pole T.le_half R T.tF T.θF T.θH T.κ T.G.symm ε H

variable {T R}

/-- Two fields that agree outside the holes and on the cut have the same `-R ∂_r` on the cut. -/
theorem rayRadial_congr {κ : Fin T.γ ⊕ Fin T.β → ℝ} {K : ℝ} (hR : 0 < R) (hfar : ∀ j, filledDoublingA T.d + 1 ≤ (T.tF j).val)
    (hr : SheetHeightRadii (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) κ K) {u w : ℝ × ℝ → ℝ}
    (j : Fin T.γ ⊕ Fin T.β) (x) (h0 : w (T.cut R j x) = u (T.cut R j x)) (h : ∀ p, T.outside R p → w p = u p)
    (hd : RayDifferentiable T.d (sheetTau T.tF j) (mixAngle T.θF T.θH j) R (mixArg j x) u) :
    rayRadial T.d (sheetTau T.tF j) (mixAngle T.θF T.θH j) R (mixArg j x) w =
      rayRadial T.d (sheetTau T.tF j) (mixAngle T.θF T.θH j) R (mixArg j x) u := by
  have hk : 0 < filledDoublingScale T.d (sheetTau T.tF j) := filledDoublingScale_pos_all T.pole.le T.le_half _
  have hlt : R < κ j * filledDoublingScale T.d (sheetTau T.tF j) := (div_lt_iff₀ hk).mp (hr.above j)
  have hev : ∀ᶠ r in 𝓝[Ici R] R, w (filledPhysicalRadialCurve (filledDoublingScale T.d (sheetTau T.tF j))
      (sheetTau T.tF j, mixAngle T.θF T.θH j) (mixArg j x) r) = 0 * u (filledPhysicalRadialCurve (filledDoublingScale T.d
        (sheetTau T.tF j)) (sheetTau T.tF j, mixAngle T.θF T.θH j) (mixArg j x) r) +
        u (filledPhysicalRadialCurve (filledDoublingScale T.d (sheetTau T.tF j)) (sheetTau T.tF j, mixAngle T.θF T.θH j) (mixArg j x) r) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with r h1 h2
    rw [zero_mul, zero_add]
    rcases (mem_Ici.mp h1).eq_or_lt with h3 | h3
    · subst h3
      exact h0
    · exact h _ (ray_outside T.pole T.le_half hR hfar hr j x h3 h2)
  rw [rayRadial_eq_factor T.pole.le T.le_half, rayRadial_eq_factor T.pole.le T.le_half, rayConormal_combination u u w hd hd hev,
    zero_mul, zero_add]

/-- The derivative trace of lem:sheet as an element of `T¹`. -/
def principal (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (T : ReferenceSheet) (Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j)
    (n : ∀ j, MixT (Fin T.γ) (Fin T.β) α j) (j) : MixT (Fin T.γ) (Fin T.β) α j :=
  -(T.G.symm (fun i => mixMean α i (Y i)) j) • mixTone α j + mixYT α j (mixD hα hα1 j (mixPr hα1.le j (Y j))) + n j

/-- **One sheet.** The homogeneous fields with value traces `Y` are the ones of lem:sheet. -/
theorem HasResponse.exists_operator {hα : 0 < (α : ℝ)} {hα1 : (α : ℝ) < 1} {δ K ε H : ℝ} (hR : 0 < R) (h : T.HasResponse R hα hα1 δ K ε H) :
    ∃ (N : (∀ j, MixV (Fin T.γ) (Fin T.β) α j) →L[ℝ] (∀ j, MixW (Fin T.γ) (Fin T.β) α j))
      (U : (∀ j, MixV (Fin T.γ) (Fin T.β) α j) → ℝ × ℝ → ℝ), (∀ Y, ‖N Y‖ ≤ ε * ‖Y‖) ∧ (∀ Y j, MixNeumann j (N Y j)) ∧
      ∀ Y n, (∀ j, mixTW α j (n j) = N Y j) → T.IsHomogeneous R (U Y) Y (T.principal hα hα1 Y n) ∧
        SheetHeightBound α δ (filledDoublingA T.d) (sheetTau T.tF) (mixAngle T.θF T.θH) (sheetHole R T.tF) T.κ (filledDoublingT T.d + 12)
          (U Y) (H * ‖Y‖) ∧
        ∀ w W, T.IsHomogeneous R w Y W → (∀ p, T.outside R p → w p = U Y p) ∧ W = T.principal hα hα1 Y n := by
  obtain ⟨N, U, h1, h2, -⟩ := h.part.exists_response hR h.far h.radii
  have hn (Y) (n) (hn : ∀ j, mixTW α j (n j) = N Y j) (j) (x) :
      rayRadial T.d (sheetTau T.tF j) (mixAngle T.θF T.θH j) R (mixArg j x) (U Y) = mixW α j (mixTW α j (T.principal hα hα1 Y n j)) x := by
    have e : mixTW α j (T.principal hα hα1 Y n j) =
        -(T.G.symm (fun i => mixMean α i (Y i)) j) • mixOne j + mixP hα hα1 j (mixPr hα1.le j (Y j)) + N Y j := by
      unfold principal
      rw [map_add, map_add, map_smul, mixTW_one, mixTW_mixD, hn]
    rw [(h2 Y).normal, e, map_add, map_add, map_smul, Pi.add_apply, Pi.add_apply, Pi.smul_apply, mixOne_value, smul_eq_mul, mul_one]
  refine ⟨N, U, h1, fun Y => (h2 Y).neumann, fun Y n e => ⟨⟨(h2 Y).field.toBounded, (h2 Y).traces, (h2 Y).values, (h2 Y).differentiable,
    hn Y n e⟩, (h2 Y).height, fun w W hw => ?_⟩⟩
  have ho : ∀ p, T.outside R p → w p = U Y p := fun p hp => (h2 Y).unique w hw.field hw.traces hw.values p hp.1 hp.2
  refine ⟨ho, funext fun j => (mixTW α j).injective (mixW_injective j (funext fun x => ?_))⟩
  rw [← hw.normal, ← hn Y n e]
  exact rayRadial_congr hR h.far h.radii j x ((hw.values j x).trans ((h2 Y).values j x).symm) ho ((h2 Y).differentiable j x)
end ReferenceSheet

section glue
variable {EF EH I : Type} {α : ℝ≥0} {T : I → ReferenceSheet} {R : ℝ}

/-- **The homogeneous reference problem** with jumps `j₀`, `j₁`. -/
structure IsReferenceHomogeneous (χ : ForceProfileCutoff) {SF : EF → ℝ} {SH : EH → ℝ} (hF : ∀ e, neckDNThreshold ≤ SF e)
    (hH : ∀ e, neckDNThreshold ≤ SH e) (T : I → ReferenceSheet) (R : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)
    (j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j) (j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j)
    (UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α) (zF : EF → ℝ × ℝ)
    (UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α) (zH : EH → ℝ) (u : I → ℝ × ℝ → ℝ)
    (v : ∀ j, MixV (EF × Bool) (EH × Bool) α j) (t : ∀ j, MixT (EF × Bool) (EH × Bool) α j) : Prop where
  necks : IsNeckFamilySolution χ hF hH UF zF UH zH v t
  sheets : ∀ i, (T i).IsHomogeneous R (u i) (sheetV eF eH i (v - j0)) (sheetT eF eH i (j1 - t))

theorem sheetT_ext {κF κH : Type} {γ β : I → ℕ} (eF : κF ≃ Σ i, Fin (γ i)) (eH : κH ≃ Σ i, Fin (β i)) {t t' : ∀ j, MixT κF κH α j}
    (h : ∀ i, sheetT eF eH i t = sheetT eF eH i t') : t = t' := by
  funext j
  match j with
  | .inl p =>
    have h1 := congrFun (h (eF p).1) (.inl (eF p).2)
    change t (.inl (eF.symm (eF p))) = t' (.inl (eF.symm (eF p))) at h1
    rwa [eF.symm_apply_apply] at h1
  | .inr p =>
    have h1 := congrFun (h (eH p).1) (.inr (eH p).2)
    change t (.inr (eH.symm (eH p))) = t' (.inr (eH.symm (eH p))) at h1
    rwa [eH.symm_apply_apply] at h1

variable [Fintype EF] [Fintype EH]

theorem sheetT_principal (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β)
    (Y : ∀ j, MixV (EF × Bool) (EH × Bool) α j) (n : ∀ j, MixT (EF × Bool) (EH × Bool) α j) (i : I) :
    sheetT eF eH i (fun j => -((sheetSumEquiv eF eH fun i => (T i).G).symm (fun k => mixMean α k (Y k)) j) • mixTone α j +
      mixYT α j (mixD hα hα1 j (mixPr hα1.le j (Y j))) + n j) = (T i).principal hα hα1 (sheetV eF eH i Y) (sheetT eF eH i n) := by
  have hm : (fun k => mixMean α _ (Y (sheetInc eF eH i k))) = fun k => mixMean α k (sheetV eF eH i Y k) :=
    funext fun k => (sheetV_mean eF eH i Y k).symm
  funext j
  have hG := sheetSumEquiv_symm_apply eF eH (fun i => (T i).G) (fun k => mixMean α k (Y k)) i j
  rw [hm] at hG
  unfold ReferenceSheet.principal
  rw [← hG]
  match j with
  | .inl _ => rfl
  | .inr _ => rfl

omit [Fintype EF] [Fintype EH] in
/-- If the family solution with value trace `A ξ + f` has the derivative trace `D (ξ, f)`, for all `(ξ, f)`, then each solution has a value
trace `A ξ + f` and the derivative trace `D (ξ, f)`. -/
theorem IsNeckFamilySolution.form {χ : ForceProfileCutoff} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e}
    {hH : ∀ e, neckDNThreshold ≤ SH e} (hα1 : (α : ℝ) ≤ 1) {s : ℝ} (hs : s ≠ 0)
    {D : ((EF × Bool) ⊕ (EH × Bool) → ℝ) × (∀ j, MixX (EF × Bool) (EH × Bool) α j) → ∀ j, MixT (EF × Bool) (EH × Bool) α j}
    (hD : ∀ w, ∃ UF zF UH zH, IsNeckFamilySolution χ hF hH UF zF UH zH (mixRec hα1 (radialValue SF SH s w.1, w.2)) (D w))
    {UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α} {zF : EF → ℝ × ℝ}
    {UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α} {zH : EH → ℝ}
    {v : ∀ j, MixV (EF × Bool) (EH × Bool) α j} {t : ∀ j, MixT (EF × Bool) (EH × Bool) α j}
    (h : IsNeckFamilySolution χ hF hH UF zF UH zH v t) : ∃ w, v = mixRec hα1 (radialValue SF SH s w.1, w.2) ∧ t = D w := by
  obtain ⟨w, hw⟩ := exists_radial_split hF hH hα1 hs v
  refine ⟨w, hw, ?_⟩
  refine (hD w).elim fun _ h1 => h1.elim fun _ h1 => h1.elim fun _ h1 => h1.elim fun _ h1 => ?_
  rw [← hw] at h1
  exact (h.unique h1).2.2.2.2

set_option maxHeartbeats 1600000 in
/-- **The homogeneous reference problem has exactly one solution**, for all jumps, with explicit bounds. `M = A - 𝒢 B` is the scaled radial
matrix; the couplings `ε` of necks and sheets satisfy `2 K³ (1 + 2 C_α) ε ≤ 1`. -/
theorem reference_homogeneous (χ : ForceProfileCutoff) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {SF : EF → ℝ} {SH : EH → ℝ}
    (hF : ∀ e, neckDNThreshold ≤ SF e) (hH : ∀ e, neckDNThreshold ≤ SH e) (eF : EF × Bool ≃ Σ i, Fin (T i).γ)
    (eH : EH × Bool ≃ Σ i, Fin (T i).β) {s L ε δ K K' H : ℝ} (hR : 0 < R) (hs : 0 < s) (hL0 : 0 ≤ L)
    (hL : ∀ j, 1 + incHeight SF SH j ≤ L * s)
    (hεN : ∀ j, halfNeumannC2ExtensionConstant * (nonconstantDirichletErrorConstant * (1 + incHeight SF SH j) *
      Real.exp (-2 * incHeight SF SH j)) ≤ ε) (hε : 0 ≤ ε) (hT : ∀ i, (T i).HasResponse R hα hα1 δ K' ε H)
    {M : ((EF × Bool) ⊕ (EH × Bool) → ℝ) ≃L[ℝ] ((EF × Bool) ⊕ (EH × Bool) → ℝ)}
    (hM : ∀ ξ, M ξ = radialValue SF SH s ξ - sheetSumEquiv eF eH (fun i => (T i).G) (radialNormal SF SH s ξ))
    (hK : mixTConstant hα hα1 ≤ K) (hLK : 1 + L ≤ K) (hG : ∀ i v, ‖(T i).G v‖ ≤ K * ‖v‖) (hMi : ∀ v, ‖M.symm v‖ ≤ K * ‖v‖)
    (hsmall : 2 * K ^ 3 * ((1 + 2 * mixTConstant hα hα1) * ε) ≤ 1) (j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j)
    (j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j) {J : ℝ} (hj0 : ‖j0‖ ≤ J) (hj1 : ‖j1‖ ≤ J) :
    ∃ UF zF UH zH u v t, IsReferenceHomogeneous χ hF hH T R eF eH j0 j1 UF zF UH zH u v t ∧
      (∀ e, ‖UF e‖ ≤ neckFamilyConstant χ α L * (6 * K ^ 2 * ((2 + mixTConstant hα hα1) * J))) ∧
      (∀ e, ‖UH e‖ ≤ neckFamilyConstant χ α L * (6 * K ^ 2 * ((2 + mixTConstant hα hα1) * J))) ∧
      (∀ e, ‖zF e‖ ≤ 32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant * (6 * K ^ 2 * ((2 + mixTConstant hα hα1) * J))) ∧
      (∀ e, |zH e| ≤ 32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant * (6 * K ^ 2 * ((2 + mixTConstant hα hα1) * J))) ∧
      (∀ i, ∃ m, SheetHeightBound α δ (filledDoublingA (T i).d) (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) (T i).κ
        (filledDoublingT (T i).d + 12) (u i) (H * m) ∧ 0 ≤ m ∧ m ≤ 2 * (K * (6 * K ^ 2 * ((2 + mixTConstant hα hα1) * J))) + J) ∧
      ∀ UF' zF' UH' zH' u' v' t', IsReferenceHomogeneous χ hF hH T R eF eH j0 j1 UF' zF' UH' zH' u' v' t' →
        UF' = UF ∧ zF' = zF ∧ UH' = UH ∧ zH' = zH ∧ ∀ i p, (T i).outside R p → u' i p = u i p := by
  have hC1 := (mixTConstant_bounds (κF := EF × Bool) (κH := EH × Bool) hα hα1).1
  have hK1 : 1 ≤ K := hC1.trans hK
  have hpos (j) : 0 ≤ incHeight SF SH j := match j with
    | .inl p => (neckDN_pos (hF p.1)).le
    | .inr p => (neckDN_pos (hH p.1)).le
  have hAB := radial_norm_le (SF := SF) (SH := SH) hs hL0 hpos hL
  obtain ⟨E, hE, hneck⟩ := exists_neck_family (α := α) χ hα hα1 hF hH hs hL hεN
  have hform {UF zF UH zH v t} (h : IsNeckFamilySolution χ hF hH UF zF UH zH v t) := h.form hα1.le hs.ne'
    (D := fun w j => radialNormal SF SH s w.1 j • mixTone α j + mixYT α j (mixD hα hα1 j (w.2 j) + E w.2 j)) fun w =>
      (hneck w).elim fun a h => h.elim fun b h => h.elim fun c h => h.elim fun d h => ⟨a, b, c, d, h.1⟩
  choose N U hN hNe hU using fun i => (hT i).exists_operator hR
  obtain ⟨P, hP, hPN⟩ := exists_family_response eF eH hε N hN hNe
  obtain ⟨x, hx, hxn, hxu⟩ := existsUnique_mix_transmission (N := P) hα hα1 hM hK hε
    (fun ξ => (hAB ξ).1.trans (mul_le_mul_of_nonneg_right hLK (norm_nonneg ξ))) (norm_sheetSumEquiv_le eF eH (zero_le_one.trans hK1) hG)
    hMi hE hP hsmall j0 j1 hj0 hj1
  have hsol (i) (Y : ∀ j, MixV (EF × Bool) (EH × Bool) α j) := hU i (sheetV eF eH i Y) (sheetT eF eH i (P Y)) (hPN Y i)
  obtain ⟨UF, zF, UH, zH, hn, b1, b2, b3, b4⟩ := hneck x
  have hc : 0 ≤ neckFamilyConstant χ α L := by
    have := zero_le_one.trans one_le_halfExtensionConstant
    unfold neckFamilyConstant
    positivity
  have hc' : 0 ≤ 32 * Real.pi ^ 2 * halfNeumannC2ExtensionConstant := by
    have := zero_le_one.trans one_le_halfExtensionConstant
    positivity
  -- the transmission equations are the derivative conditions on the cuts
  have hiff (y : ((EF × Bool) ⊕ (EH × Bool) → ℝ) × (∀ j, MixX (EF × Bool) (EH × Bool) α j)) :
      IsMixTransmission hα hα1 (radialValue SF SH s) (radialNormal SF SH s) (sheetSumEquiv eF eH fun i => (T i).G) E P j0 j1 y ↔
        ∀ i, sheetT eF eH i (j1 - fun j => radialNormal SF SH s y.1 j • mixTone α j + mixYT α j (mixD hα hα1 j (y.2 j) + E y.2 j)) =
          (T i).principal hα hα1 (sheetV eF eH i (mixRec hα1.le (radialValue SF SH s y.1, y.2) - j0))
            (sheetT eF eH i (P (mixRec hα1.le (radialValue SF SH s y.1, y.2) - j0))) := by
    constructor
    · rintro ⟨Y, rfl, h⟩ i
      rw [← sheetT_principal]
      exact congrArg _ (funext fun j => sub_eq_iff_eq_add'.mpr (h j).symm)
    · intro h
      refine ⟨_, rfl, fun j => ?_⟩
      have h1 := sheetT_ext eF eH fun i => (h i).trans (sheetT_principal hα hα1 eF eH _ _ i).symm
      exact (sub_eq_iff_eq_add'.mp (congrFun h1 j)).symm
  refine ⟨UF, zF, UH, zH, fun i => U i (sheetV eF eH i (mixRec hα1.le (radialValue SF SH s x.1, x.2) - j0)), _, _, ⟨hn, fun i => ?_⟩,
    fun e => (b1 e).trans (mul_le_mul_of_nonneg_left hxn hc), fun e => (b2 e).trans (mul_le_mul_of_nonneg_left hxn hc),
    fun e => (b3 e).trans (mul_le_mul_of_nonneg_left hxn hc'), fun e => (b4 e).trans (mul_le_mul_of_nonneg_left hxn hc'), fun i => ?_, ?_⟩
  · rw [(hiff x).mp hx i]
    exact (hsol i _).1
  · refine ⟨_, (hsol i _).2.1, norm_nonneg _, (norm_sheetV_le eF eH i _).trans ((norm_sub_le _ _).trans (add_le_add ?_ hj0))⟩
    refine (norm_mixRec_le hα1.le _).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hx0 := norm_nonneg x
    refine (max_le ?_ ?_ : ‖(radialValue SF SH s x.1, x.2)‖ ≤ K * ‖x‖).trans (mul_le_mul_of_nonneg_left hxn (zero_le_one.trans hK1))
    · exact (hAB x.1).1.trans (mul_le_mul hLK (norm_fst_le x) (norm_nonneg _) (zero_le_one.trans hK1))
    · exact (norm_snd_le x).trans (le_mul_of_one_le_left hx0 hK1)
  · intro UF' zF' UH' zH' u' v' t' h'
    refine (hform h'.necks).elim fun y hvt => ?_
    have hv := hvt.1
    have ht := hvt.2
    have hs' (i) := h'.sheets i
    have hy : y = x := hxu y ((hiff y).mpr fun i => by
      rw [← ht, ← hv]
      exact ((hsol i _).2.2 _ _ (hs' i)).2)
    rw [hy] at hv
    have hn' := h'.necks
    rw [hv] at hn' hs'
    have h1 := hn'.unique hn
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, fun i p hp => ((hsol i _).2.2 _ _ (hs' i)).1 p hp⟩


end glue
end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Analytic.BrokenContinuity
public import SteklovLean.Realization.Analytic.GluedNeckOperators
public import SteklovLean.Realization.Analytic.NeckInvariance
public import SteklovLean.Realization.Analytic.SourceIsomorphism

@[expose] public section

/-! **lem:continuity, the assembly.** The glued operators `𝒜 F` of a family of surfaces, transported by `eX F`, `eY F` to the broken spaces of one configuration, are continuous in the parameter if the transported pieces are. The profiles
and the gauges of the necks and the value jumps do not depend on the parameter; the derivative jumps are the transported conormals plus a term that does not depend on it. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_4f3a1425_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section algebra
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
theorem neg_one_smul_neg' (x : E) : (-1 : ℝ) • -x = x := by rw [neg_one_smul, neg_neg]
theorem transport_sub_add (e : E ≃L[ℝ] E') {a p n : E} {a' p' : E'} (ha : a' = e (a + n)) (hp : e p = p') : e (a - p + n) = a' - p' := by
  rw [ha, ← hp, ← map_sub]
  exact congrArg e (by abel)
theorem sub_sub_eq_of {a b s r : E} (h : b + s = r) : a - b - s = a - r := by rw [sub_sub, h]
theorem jump_sum {a h s r : E} (hs : s = r) : a - h + s = r + a - h := by
  rw [hs]
  abel
theorem sub_eq_sub_of_profile {a a' s s' q : E} (h : a = s - q) (h' : a' = s' - q) : a - s = a' - s' := by
  rw [h, h']
  abel
end algebra

section conj
variable {S₀ S : ℝ} {h k : ℝ → ℝ} (L : NeckLink S₀ S h k) {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (hS₀ : 0 < S₀) (hS : 0 < S)

theorem neckConj_apply (T : NeckC2HolderJet hS.le α →L[ℝ] AngularSource S α) (U : NeckC2HolderJet hS.le α) : neckConj L hα1 hS₀ hS T (L.jetEquiv hα1 hS₀ hS U) = L.sourceEquiv hα1 (T U) :=
  congrArg (fun V => L.sourceEquiv hα1 (T V)) ((L.jetEquiv hα1 hS₀ hS).symm_apply_apply U)

theorem halfConj_apply (T : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] HalfAngularSource S α) (U : ArticleBrokenHalfNeckHeight hS.le α) :
    halfConj L hα1 hS₀ hS T (L.halfJetEquiv hα1 hS₀ hS U) = L.sourceEquiv hα1 (T U) :=
  congrArg (fun V => L.sourceEquiv hα1 (T V)) ((L.halfJetEquiv hα1 hS₀ hS).symm_apply_apply U)

theorem fullEndConj_apply (T : NeckC2HolderJet hS.le α →L[ℝ] CircleC1Jet α) (U : NeckC2HolderJet hS.le α) : fullEndConj L hα1 hS₀ hS T (L.jetEquiv hα1 hS₀ hS U) = T U :=
  congrArg T ((L.jetEquiv hα1 hS₀ hS).symm_apply_apply U)

theorem halfEndConj_apply (T : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] HalfNeumannC1Jet α) (U : ArticleBrokenHalfNeckHeight hS.le α) : halfEndConj L hα1 hS₀ hS T (L.halfJetEquiv hα1 hS₀ hS U) = T U :=
  congrArg T ((L.halfJetEquiv hα1 hS₀ hS).symm_apply_apply U)
end conj

theorem endSign_smul_fullNormal {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (r : Bool) (U : NeckC2HolderJet hS.le α) :
    (endSign r • neckC2NormalTraceCLM hS α r U : CircleC1Jet α) = neckC2RadialTraceCLM hS.le α (cylinderEndpoint hS r) U := by
  cases r
  · exact neg_one_smul_neg' _
  · exact one_smul ℝ _

theorem endSign_smul_halfNormal {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (r : Bool) (U : neckAngularInvariantJetSubmodule hS.le α) :
    (endSign r • neckHalfC1NormalTraceCLM hS α r U : HalfNeumannC1Jet α) = neckHalfC1RadialTraceCLM hS.le α (cylinderEndpoint hS r) U := by
  cases r
  · exact neg_one_smul_neg' _
  · exact one_smul ℝ _

section one
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {m : ∀ i, SheetMarks (γ i) (β i) d} {c0 : ℝ} {SF₀ SF : EF → ℝ} {SH₀ SH : EH → ℝ}
  (hF₀ : ∀ e, neckDNThreshold ≤ SF₀ e) (hH₀ : ∀ e, neckDNThreshold ≤ SH₀ e) {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e} {𝔯 : ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m i).tF) (mixAngle (m i).θF (m i).θH) (sheetHole B.R (m i).tF), 0 ≤ 𝔯 i p}
  {kF : EF → ℝ → ℝ} {kH : EH → ℝ → ℝ} (LF : ∀ e, NeckLink (SF₀ e) (SF e) (neckStretch (SF₀ e) (SF e)) (kF e)) (LH : ∀ e, NeckLink (SH₀ e) (SH e) (neckStretch (SH₀ e) (SH e)) (kH e))
  (h2F : ∀ e, 2 < SF₀ e) (h2H : ∀ e, 2 < SH₀ e) (hα1 : (B.α : ℝ) ≤ 1) (χ : ForceProfileCutoff) {eF : EF × Bool ≃ Σ i, Fin (γ i)} {eH : EH × Bool ≃ Σ i, Fin (β i)}
  {D : PieceDifferences hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯}
  {x : BrokenHeights hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ} {y : BrokenData (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯 SF SH}

theorem PieceDifferences.IsGluedImage.neck_eq (h : D.IsGluedImage eF eH χ hα1 x y) : y.1 = neckOperator hF hH χ hα1 x.1 + (D.fn eF eH x).1 := by
  rw [IsBrokenImage.neck h]
  exact (sub_add_cancel y.1 _).symm

theorem PieceDifferences.IsGluedImage.neck_source_full (h : D.IsGluedImage eF eH χ hα1 x y) (e : EF) :
    y.1.1 e = neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1 (x.1.1 e) - articleBrokenFullCoreProfileCLM χ B.α hα1 (x.1.2.1 e) + D.neckF e (x.1.1 e) := congrFun (congrArg (fun q : NeckData SF SH B.α => q.1) h.neck_eq) e

theorem PieceDifferences.IsGluedImage.neck_source_half (h : D.IsGluedImage eF eH χ hα1 x y) (e : EH) :
    y.1.2.2.1 e = articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) B.α hα1 (x.1.2.2.1 e) - articleBrokenHalfCoreProfileCLM χ B.α hα1 (x.1.2.2.2 e) + D.neckH e (x.1.2.2.1 e) :=
  congrFun (congrArg (fun q : NeckData SF SH B.α => q.2.2.1) h.neck_eq) e

theorem PieceDifferences.IsGluedImage.neck_gauge_full (h : D.IsGluedImage eF eH χ hα1 x y) (e : EF) : y.1.2.1 e = fullGaugeCLM (neckDN_pos (hF e)) (x.1.1 e) :=
  (congrFun (congrArg (fun q : NeckData SF SH B.α => q.2.1) h.neck_eq) e).trans (add_zero (fullGaugeCLM (neckDN_pos (hF e)) (x.1.1 e)))

theorem PieceDifferences.IsGluedImage.neck_gauge_half (h : D.IsGluedImage eF eH χ hα1 x y) (e : EH) : y.1.2.2.2 e = halfGaugeCLM (neckDN_pos (hH e)) (x.1.2.2.1 e) :=
  (congrFun (congrArg (fun q : NeckData SF SH B.α => q.2.2.2) h.neck_eq) e).trans (add_zero (halfGaugeCLM (neckDN_pos (hH e)) (x.1.2.2.1 e)))

include h2F in
/-- The sources of the full necks after the transport. -/
theorem PieceDifferences.IsGluedImage.full_transport (h : D.IsGluedImage eF eH χ hα1 x y) (e : EF) :
    (neckDataEquiv LF LH hα1 y.1).1 e = neckConj (LF e) hα1 (neckDN_pos (hF₀ e)) (neckDN_pos (hF e)) (neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1 + D.neckF e) ((neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1).1 e) - articleBrokenFullCoreProfileCLM χ B.α hα1 ((neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1).2.1 e) :=
  (congrArg ((LF e).sourceEquiv hα1) (h.neck_source_full hα1 χ e)).trans
    (transport_sub_add ((LF e).sourceEquiv hα1) (neckConj_apply (LF e) hα1 (neckDN_pos (hF₀ e)) (neckDN_pos (hF e)) (neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1 + D.neckF e) (x.1.1 e)) ((LF e).fullProfile (h2F e) hα1 χ (x.1.2.1 e)))

include h2F in
/-- The gauges of the full necks after the transport. -/
theorem PieceDifferences.IsGluedImage.full_gauge_transport (h : D.IsGluedImage eF eH χ hα1 x y) (e : EF) : (neckDataEquiv LF LH hα1 y.1).2.1 e = fullGaugeCLM (neckDN_pos (hF₀ e)) ((neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1).1 e) :=
  (h.neck_gauge_full hα1 χ e).trans ((LF e).fullGauge (h2F e) hα1 (neckDN_pos (hF₀ e)) (neckDN_pos (hF e)) (x.1.1 e)).symm

include h2H in
/-- The sources of the half necks after the transport. -/
theorem PieceDifferences.IsGluedImage.half_transport (h : D.IsGluedImage eF eH χ hα1 x y) (e : EH) :
    (neckDataEquiv LF LH hα1 y.1).2.2.1 e = halfConj (LH e) hα1 (neckDN_pos (hH₀ e)) (neckDN_pos (hH e)) (articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) B.α hα1 + D.neckH e) ((neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1).2.2.1 e) -
      articleBrokenHalfCoreProfileCLM χ B.α hα1 ((neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1).2.2.2 e) :=
  (congrArg ((LH e).sourceEquiv hα1) (h.neck_source_half hα1 χ e)).trans
    (transport_sub_add ((LH e).sourceEquiv hα1) (halfConj_apply (LH e) hα1 (neckDN_pos (hH₀ e)) (neckDN_pos (hH e)) (articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) B.α hα1 + D.neckH e) (x.1.2.2.1 e)) ((LH e).halfProfile (h2H e) hα1 χ (x.1.2.2.2 e)))

include h2H in
/-- The gauges of the half necks after the transport. -/
theorem PieceDifferences.IsGluedImage.half_gauge_transport (h : D.IsGluedImage eF eH χ hα1 x y) (e : EH) : (neckDataEquiv LF LH hα1 y.1).2.2.2 e = halfGaugeCLM (neckDN_pos (hH₀ e)) ((neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1).2.2.1 e) :=
  (h.neck_gauge_half hα1 χ e).trans ((LH e).halfGauge (h2H e) hα1 (neckDN_pos (hH₀ e)) (neckDN_pos (hH e)) (x.1.2.2.1 e)).symm

include h2F h2H in
/-- The values of the necks at the ends after the transport. -/
theorem neckValueAt_transport (X : NeckHeights hF hH B.α) : ∀ j, neckValueAt hF₀ hH₀ j (neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH X) = neckValueAt hF hH j X
  | .inl p => congrArg (fun V : CircleC2Jet B.α => endSign p.2 • V) ((LF p.1).fullTrace (h2F p.1) hα1 _ _ p.2 (X.1 p.1))
  | .inr p => congrArg (fun V : HalfNeumannC2Jet B.α => endSign p.2 • V) ((LH p.1).halfTrace (h2H p.1) hα1 _ _ p.2 (X.2.2.1 p.1))

/-- The conormal terms in the derivative jump: the ends of the necks minus the cuts of the sheets. -/
def PieceDifferences.conormalJump (D : PieceDifferences hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯) (eF : EF × Bool ≃ Σ i, Fin (γ i)) (eH : EH × Bool ≃ Σ i, Fin (β i))
    (x : BrokenHeights hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ) : ∀ j, MixT (EF × Bool) (EH × Bool) B.α j
  | .inl p => ((neckC2RadialTraceCLM (neckDN_pos (hF p.1)).le B.α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) + D.endF p.1 p.2) (x.1.1 p.1) - D.holeF (eF p).1 (eF p).2 (x.2 (eF p).1) : CircleC1Jet B.α)
  | .inr p => ((neckHalfC1RadialTraceCLM (neckDN_pos (hH p.1)).le B.α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) + D.endH p.1 p.2) (x.1.2.2.1 p.1) - D.holeH (eH p).1 (eH p).2 (x.2 (eH p).1) : HalfNeumannC1Jet B.α)

theorem PieceDifferences.jump_add_normal : ∀ j, D.jump eF eH x j + neckNormalAt hF hH j x.1 = D.conormalJump eF eH x j
  | .inl p => jump_sum (E := CircleC1Jet B.α) (endSign_smul_fullNormal (neckDN_pos (hF p.1)) B.α p.2 (x.1.1 p.1))
  | .inr p => jump_sum (E := HalfNeumannC1Jet B.α) (endSign_smul_halfNormal (neckDN_pos (hH p.1)) B.α p.2 (x.1.2.2.1 p.1))

include h2F h2H in
/-- The traces of the sheets, in terms of the transported heights. -/
theorem PieceDifferences.IsGluedImage.sheet_traces (h : D.IsGluedImage eF eH χ hα1 x y) (i : I) :
    (B.sheet (m i)).T.HasTraces B.R ((B.sheet (m i)).toFun (x.2 i)) (sheetV eF eH i ((fun j => neckValueAt hF₀ hH₀ j (neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1)) - y.2.2.1))
      (sheetT eF eH i (y.2.2.2 - D.conormalJump eF eH x)) := by
  have t := (IsBrokenImage.sheet h i).traces
  have e1 : (fun j => neckValueAt hF hH j x.1) - (y - D.fn eF eH x).2.2.1 = (fun j => neckValueAt hF₀ hH₀ j (neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1)) - y.2.2.1 :=
    funext fun j => congrArg₂ (fun a b : MixV (EF × Bool) (EH × Bool) B.α j => a - b) (neckValueAt_transport hF₀ hH₀ LF LH h2F h2H hα1 x.1 j).symm (sub_zero (y.2.2.1 j))
  have e2 : (y - D.fn eF eH x).2.2.2 - (fun j => neckNormalAt hF hH j x.1) = y.2.2.2 - D.conormalJump eF eH x :=
    funext fun j => sub_sub_eq_of (E := MixT (EF × Bool) (EH × Bool) B.α j) (D.jump_add_normal j)
  exact (congrArg₂ (fun V T => (B.sheet (m i)).T.HasTraces B.R ((B.sheet (m i)).toFun (x.2 i)) (sheetV eF eH i V) (sheetT eF eH i T)) e1 e2).mp t

variable {X₀ : NeckHeights hF₀ hH₀ B.α} {y₀ : NeckData SF₀ SH₀ B.α}

/-- The conormals of the ends of the necks and of the cuts in terms of the transported heights. -/
def transportedJump (D : PieceDifferences hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯) (eF : EF × Bool ≃ Σ i, Fin (γ i)) (eH : EH × Bool ≃ Σ i, Fin (β i)) {U₀ : I → Type} [∀ i, NormedAddCommGroup (U₀ i)] [∀ i, NormedSpace ℝ (U₀ i)]
    (HF : ∀ i (_ : Fin (γ i)), U₀ i →L[ℝ] CircleC1Jet B.α) (HH : ∀ i (_ : Fin (β i)), U₀ i →L[ℝ] HalfNeumannC1Jet B.α) (X₀ : NeckHeights hF₀ hH₀ B.α) (u : ∀ i, U₀ i) : ∀ j, MixT (EF × Bool) (EH × Bool) B.α j
  | .inl p => (fullEndConj (LF p.1) hα1 (neckDN_pos (hF₀ p.1)) (neckDN_pos (hF p.1)) (neckC2RadialTraceCLM (neckDN_pos (hF p.1)).le B.α (cylinderEndpoint (neckDN_pos (hF p.1)) p.2) + D.endF p.1 p.2) (X₀.1 p.1) -
      HF (eF p).1 (eF p).2 (u (eF p).1) : CircleC1Jet B.α)
  | .inr p => (halfEndConj (LH p.1) hα1 (neckDN_pos (hH₀ p.1)) (neckDN_pos (hH p.1)) (neckHalfC1RadialTraceCLM (neckDN_pos (hH p.1)).le B.α (cylinderEndpoint (neckDN_pos (hH p.1)) p.2) + D.endH p.1 p.2) (X₀.2.2.1 p.1) -
      HH (eH p).1 (eH p).2 (u (eH p).1) : HalfNeumannC1Jet B.α)

theorem conormalJump_eq {U₀ : I → Type} [∀ i, NormedAddCommGroup (U₀ i)] [∀ i, NormedSpace ℝ (U₀ i)] {HF : ∀ i (_ : Fin (γ i)), U₀ i →L[ℝ] CircleC1Jet B.α} {HH : ∀ i (_ : Fin (β i)), U₀ i →L[ℝ] HalfNeumannC1Jet B.α} {u : ∀ i, U₀ i}
    (hX : neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1 = X₀) (h1 : ∀ i j, HF i j (u i) = D.holeF i j (x.2 i)) (h2 : ∀ i j, HH i j (u i) = D.holeH i j (x.2 i)) :
    D.conormalJump eF eH x = transportedJump hF₀ hH₀ LF LH hα1 D eF eH HF HH X₀ u := by
  subst hX
  exact funext fun
    | .inl p => congrArg₂ (fun a b : CircleC1Jet B.α => a - b) (fullEndConj_apply (LF p.1) hα1 (neckDN_pos (hF₀ p.1)) (neckDN_pos (hF p.1)) _ (x.1.1 p.1)).symm (h1 (eF p).1 (eF p).2).symm
    | .inr p => congrArg₂ (fun a b : HalfNeumannC1Jet B.α => a - b) (halfEndConj_apply (LH p.1) hα1 (neckDN_pos (hH₀ p.1)) (neckDN_pos (hH p.1)) _ (x.1.2.2.1 p.1)).symm (h2 (eH p).1 (eH p).2).symm

include h2F h2H in
/-- The neck part of the transported data. -/
theorem PieceDifferences.IsGluedImage.transported_neck (h : D.IsGluedImage eF eH χ hα1 x y) (hX : neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1 = X₀) (hy : y₀ = neckDataEquiv LF LH hα1 y.1) :
    (∀ e, y₀.1 e = neckConj (LF e) hα1 (neckDN_pos (hF₀ e)) (neckDN_pos (hF e)) (neckClosedC2JacobiCLM (neckDN_pos (hF e)).le hα1 + D.neckF e) (X₀.1 e) - articleBrokenFullCoreProfileCLM χ B.α hα1 (X₀.2.1 e)) ∧
    (y₀.2.1 = fun e => fullGaugeCLM (neckDN_pos (hF₀ e)) (X₀.1 e)) ∧
    (∀ e, y₀.2.2.1 e = halfConj (LH e) hα1 (neckDN_pos (hH₀ e)) (neckDN_pos (hH e)) (articleBrokenHalfNeckJacobiCLM (SH e) (neckDN_pos (hH e)) B.α hα1 + D.neckH e) (X₀.2.2.1 e) - articleBrokenHalfCoreProfileCLM χ B.α hα1 (X₀.2.2.2 e)) ∧
    y₀.2.2.2 = fun e => halfGaugeCLM (neckDN_pos (hH₀ e)) (X₀.2.2.1 e) := by
  subst hX hy
  exact ⟨h.full_transport hF₀ hH₀ LF LH h2F hα1 χ, funext (h.full_gauge_transport hF₀ hH₀ LF LH h2F hα1 χ), h.half_transport hF₀ hH₀ LF LH h2H hα1 χ, funext (h.half_gauge_transport hF₀ hH₀ LF LH h2H hα1 χ)⟩

include h2F h2H in
/-- The traces of the sheets in terms of the transported heights. -/
theorem PieceDifferences.IsGluedImage.transported_traces (h : D.IsGluedImage eF eH χ hα1 x y) (hX : neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1 = X₀) {V : ∀ j, MixV (EF × Bool) (EH × Bool) B.α j} {T J : ∀ j, MixT (EF × Bool) (EH × Bool) B.α j} (hV : V = y.2.2.1) (hT : T = y.2.2.2)
    (hJ : D.conormalJump eF eH x = J) (i : I) :
    (B.sheet (m i)).T.HasTraces B.R ((B.sheet (m i)).toFun (x.2 i)) (sheetV eF eH i ((fun j => neckValueAt hF₀ hH₀ j X₀) - V)) (sheetT eF eH i (T - J)) := by
  subst hX hV hT hJ
  exact h.sheet_traces hF₀ hH₀ LF LH h2F h2H hα1 χ i
end one

theorem sheetV_injective {I κF κH : Type} {γ β : I → ℕ} {eF : κF ≃ Σ i, Fin (γ i)} {eH : κH ≃ Σ i, Fin (β i)} {α : ℝ≥0} {Y Y' : ∀ j, MixV κF κH α j} (h : ∀ i, sheetV eF eH i Y = sheetV eF eH i Y') : Y = Y' :=
  funext fun
    | .inl p => by
      have := congrFun (h (eF p).1) (.inl (eF p).2)
      change Y (.inl (eF.symm (eF p))) = Y' (.inl (eF.symm (eF p))) at this
      rwa [eF.symm_apply_apply] at this
    | .inr p => by
      have := congrFun (h (eH p).1) (.inr (eH p).2)
      change Y (.inr (eH.symm (eH p))) = Y' (.inr (eH.symm (eH p))) at this
      rwa [eH.symm_apply_apply] at this

theorem sheetT_injective {I κF κH : Type} {γ β : I → ℕ} {eF : κF ≃ Σ i, Fin (γ i)} {eH : κH ≃ Σ i, Fin (β i)} {α : ℝ≥0} {Y Y' : ∀ j, MixT κF κH α j} (h : ∀ i, sheetT eF eH i Y = sheetT eF eH i Y') : Y = Y' :=
  funext fun
    | .inl p => by
      have := congrFun (h (eF p).1) (.inl (eF p).2)
      change Y (.inl (eF.symm (eF p))) = Y' (.inl (eF.symm (eF p))) at this
      rwa [eF.symm_apply_apply] at this
    | .inr p => by
      have := congrFun (h (eH p).1) (.inr (eH p).2)
      change Y (.inr (eH.symm (eH p))) = Y' (.inr (eH.symm (eH p))) at this
      rwa [eH.symm_apply_apply] at this

section family
variable {P : Type*} [TopologicalSpace P] {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {m₀ : ∀ i, SheetMarks (γ i) (β i) d} {m : P → ∀ i, SheetMarks (γ i) (β i) d} {c0 : ℝ}
  {SF₀ : EF → ℝ} {SF : P → EF → ℝ} {SH₀ : EH → ℝ} {SH : P → EH → ℝ}
  {hF₀ : ∀ e, neckDNThreshold ≤ SF₀ e} {hH₀ : ∀ e, neckDNThreshold ≤ SH₀ e} {hF : ∀ F e, neckDNThreshold ≤ SF F e} {hH : ∀ F e, neckDNThreshold ≤ SH F e}
  {𝔯₀ : ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ} {𝔯 : P → ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ}
  {h𝔯₀ : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), 0 ≤ 𝔯₀ i p}
  {h𝔯 : ∀ F i, ∀ p ∈ sheetClosedDomain (sheetTau (m F i).tF) (mixAngle (m F i).θF (m F i).θH) (sheetHole B.R (m F i).tF), 0 ≤ 𝔯 F i p}
  {kF : P → EF → ℝ → ℝ} {kH : P → EH → ℝ → ℝ} (LF : ∀ F e, NeckLink (SF₀ e) (SF F e) (neckStretch (SF₀ e) (SF F e)) (kF F e)) (LH : ∀ F e, NeckLink (SH₀ e) (SH F e) (neckStretch (SH₀ e) (SH F e)) (kH F e))
  (hα1 : (B.α : ℝ) ≤ 1) {Φ : P → I → ℝ × ℝ → ℝ × ℝ}

/-- **The assembly.** `NS F i` and `HF F i j`, `HH F i j` are the operators and the conormals of the sheets, transported to the sheets `m₀`. If they and the transported operators and conormals of the necks are continuous, then so is
`eY F ∘ 𝒜 F ∘ (eX F)⁻¹`. -/
theorem continuous_glued_operator (h2F : ∀ e, 2 < SF₀ e) (h2H : ∀ e, 2 < SH₀ e) (χ : ForceProfileCutoff) {eF : EF × Bool ≃ Σ i, Fin (γ i)} {eH : EH × Bool ≃ Σ i, Fin (β i)} (o : P)
    {C K : P → I → ℝ} (links : ∀ F i, SheetLink B (C F i) (K F i) (m₀ i) (m F i) (Φ F i)) (far : ∀ i j, filledDoublingA d + 1 ≤ ((m₀ i).tF j).val)
    (D : ∀ F, PieceDifferences (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F))
    (𝒜 : ∀ F, BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ →L[ℝ] BrokenData (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F) (SF F) (SH F))
    (h𝒜 : ∀ F x, (D F).IsGluedImage eF eH χ hα1 x (𝒜 F x))
    (eX : ∀ F, BrokenHeights (hF F) (hH F) (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ ≃L[ℝ] BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ)
    (eY : ∀ F, BrokenData (fun i => (B.sheet (m F i)).T) B.pos B.α B.δ c0 (𝔯 F) (h𝔯 F) (SF F) (SH F) ≃L[ℝ] BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀)
    (x1 : ∀ F x, (eX F x).1 = neckHeightsEquiv (LF F) (LH F) hα1 hF₀ hH₀ (hF F) (hH F) x.1)
    (x2 : ∀ F x i, ∀ p ∈ (B.sheet (m₀ i)).closed, (B.sheet (m₀ i)).toFun ((eX F x).2 i) p = (B.sheet (m F i)).toFun (x.2 i) (Φ F i p))
    (y1 : ∀ F y, (eY F y).1 = neckDataEquiv (LF F) (LH F) hα1 y.1) (y3 : ∀ F y, (eY F y).2.2 = y.2.2)
    (cF : ∀ e, Continuous fun F => neckConj (LF F e) hα1 (neckDN_pos (hF₀ e)) (neckDN_pos (hF F e)) (neckClosedC2JacobiCLM (neckDN_pos (hF F e)).le hα1 + (D F).neckF e))
    (cH : ∀ e, Continuous fun F => halfConj (LH F e) hα1 (neckDN_pos (hH₀ e)) (neckDN_pos (hH F e)) (articleBrokenHalfNeckJacobiCLM (SH F e) (neckDN_pos (hH F e)) B.α hα1 + (D F).neckH e))
    (dF : ∀ e r, Continuous fun F => fullEndConj (LF F e) hα1 (neckDN_pos (hF₀ e)) (neckDN_pos (hF F e)) (neckC2RadialTraceCLM (neckDN_pos (hF F e)).le B.α (cylinderEndpoint (neckDN_pos (hF F e)) r) + (D F).endF e r))
    (dH : ∀ e r, Continuous fun F => halfEndConj (LH F e) hα1 (neckDN_pos (hH₀ e)) (neckDN_pos (hH F e)) (neckHalfC1RadialTraceCLM (neckDN_pos (hH F e)).le B.α (cylinderEndpoint (neckDN_pos (hH F e)) r) + (D F).endH e r))
    (NS : ∀ (_ : P) i, (B.sheet (m₀ i)).Space →L[ℝ] (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).Space) (cS : ∀ i, Continuous fun F => NS F i) (hS : ∀ F x i, (eY F (𝒜 F x)).2.1 i = NS F i ((eX F x).2 i))
    (HF : ∀ (_ : P) i (_ : Fin (γ i)), (B.sheet (m₀ i)).Space →L[ℝ] CircleC1Jet B.α) (cHF : ∀ i j, Continuous fun F => HF F i j) (hHF : ∀ F x i j, HF F i j ((eX F x).2 i) = (D F).holeF i j (x.2 i))
    (HH : ∀ (_ : P) i (_ : Fin (β i)), (B.sheet (m₀ i)).Space →L[ℝ] HalfNeumannC1Jet B.α) (cHH : ∀ i j, Continuous fun F => HH F i j) (hHH : ∀ F x i j, HH F i j ((eX F x).2 i) = (D F).holeH i j (x.2 i)) :
    Continuous fun F => ((eY F : _ →L[ℝ] BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀).comp (𝒜 F)).comp
      ((eX F).symm : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] _) := by
  have back (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) : eX F ((eX F).symm w) = w := (eX F).apply_symm_apply w
  have b1 (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) : neckHeightsEquiv (LF F) (LH F) hα1 hF₀ hH₀ (hF F) (hH F) ((eX F).symm w).1 = w.1 := (x1 F _).symm.trans (congrArg Prod.fst (back F w))
  have re (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) (i) : ∀ p ∈ (B.sheet (m₀ i)).closed, (B.sheet (m₀ i)).toFun (w.2 i) p = (B.sheet (m F i)).toFun (((eX F).symm w).2 i) (Φ F i p) := fun p hp =>
    (congrArg (fun v : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ => (B.sheet (m₀ i)).toFun (v.2 i) p) (back F w)).symm.trans (x2 F ((eX F).symm w) i p hp)
  let K (F : P) : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀ := ((eY F : _ →L[ℝ] BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀).comp (𝒜 F)).comp ((eX F).symm : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] _)
  change Continuous K
  have kn (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) := (h𝒜 F ((eX F).symm w)).transported_neck hF₀ hH₀ (LF F) (LH F) h2F h2H hα1 χ (b1 F w) (y₀ := (K F w).1) (y1 F _)
  let J (F : P) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) := transportedJump hF₀ hH₀ (LF F) (LH F) hα1 (D F) eF eH (HF F) (HH F) w.1 w.2
  have jump (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) : (D F).conormalJump eF eH ((eX F).symm w) = J F w := conormalJump_eq hF₀ hH₀ (LF F) (LH F) hα1 (b1 F w)
    (fun i j => (congrArg (fun v : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ => HF F i j (v.2 i)) (back F w)).symm.trans (hHF F _ i j)) (fun i j => (congrArg (fun v : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ => HH F i j (v.2 i)) (back F w)).symm.trans (hHH F _ i j))
  have tr (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) (i) := (h𝒜 F ((eX F).symm w)).transported_traces hF₀ hH₀ (LF F) (LH F) h2F h2H hα1 χ (b1 F w) (V := (K F w).2.2.1) (T := (K F w).2.2.2) (congrArg Prod.fst (y3 F _)) (congrArg Prod.snd (y3 F _)) (jump F w) i
  have cmp (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) (i) := SheetLink.traces_eq_traces (w := w.2 i) (v := ((eX F).symm w).2 i) (v' := ((eX o).symm w).2 i) (links F i) (links o i) (re F w i) (re o w i) (far i) (tr F w i) (tr o w i)
  have vj (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) : (K F w).2.2.1 = (K o w).2.2.1 := sub_right_injective (sheetV_injective fun i => (cmp F w i).1)
  have wj (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) : (K F w).2.2.2 - J F w = (K o w).2.2.2 - J o w := sheetT_injective fun i => (cmp F w i).2
  have sj (F) (w : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) (i) : (K F w).2.1 i = NS F i (w.2 i) := (hS F _ i).trans (congrArg (fun v : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ => NS F i (v.2 i)) (back F w))
  clear_value K
  clear tr cmp jump re b1 back
  refine continuous_clm_prod (continuous_clm_prod (continuous_clm_pi fun e => ?_) (continuous_clm_prod ?_ (continuous_clm_prod (continuous_clm_pi fun e => ?_) ?_)))
    (continuous_clm_prod (continuous_clm_pi fun i => ?_) (continuous_clm_prod ?_ (continuous_clm_pi fun j => ?_)))
  · let π : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] NeckC2HolderJet (neckDN_pos (hF₀ e)).le B.α := (ContinuousLinearMap.proj e).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
    exact continuous_of_constant_difference ((cF e).clm_comp (continuous_const (y := π))) o fun F w => sub_eq_sub_of_profile ((kn F w).1 e) ((kn o w).1 e)
  · exact continuous_of_constant_difference (S := fun _ => 0) continuous_const o fun F w => congrArg (fun a : EF → ℝ × ℝ => a - 0) ((kn F w).2.1.trans (kn o w).2.1.symm)
  · let π : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] ArticleBrokenHalfNeckHeight (neckDN_pos (hH₀ e)).le B.α :=
      (ContinuousLinearMap.proj e).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))
    exact continuous_of_constant_difference ((cH e).clm_comp (continuous_const (y := π))) o fun F w => sub_eq_sub_of_profile ((kn F w).2.2.1 e) ((kn o w).2.2.1 e)
  · exact continuous_of_constant_difference (S := fun _ => 0) continuous_const o fun F w => congrArg (fun a : EH → ℝ => a - 0) ((kn F w).2.2.2.trans (kn o w).2.2.2.symm)
  · let π : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] (B.sheet (m₀ i)).Space := (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
    exact continuous_of_constant_difference ((cS i).clm_comp (continuous_const (y := π))) o fun F w => (sub_eq_zero_of_eq (sj F w i)).trans (sub_eq_zero_of_eq (sj o w i)).symm
  · exact continuous_of_constant_difference (S := fun _ => 0) continuous_const o fun F w => congrArg (fun a : ∀ j, MixV (EF × Bool) (EH × Bool) B.α j => a - 0) (vj F w)
  · rcases j with p | p
    · let π : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] NeckC2HolderJet (neckDN_pos (hF₀ p.1)).le B.α := (ContinuousLinearMap.proj p.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
      let ρ : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] (B.sheet (m₀ (eF p).1)).Space := (ContinuousLinearMap.proj (eF p).1).comp (ContinuousLinearMap.snd ℝ _ _)
      exact continuous_of_constant_difference (((dF p.1 p.2).clm_comp (continuous_const (y := π))).sub ((cHF (eF p).1 (eF p).2).clm_comp (continuous_const (y := ρ)))) o fun F w => congrFun (wj F w) (.inl p)
    · let π : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] ArticleBrokenHalfNeckHeight (neckDN_pos (hH₀ p.1)).le B.α :=
        (ContinuousLinearMap.proj p.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))
      let ρ : BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ →L[ℝ] (B.sheet (m₀ (eH p).1)).Space := (ContinuousLinearMap.proj (eH p).1).comp (ContinuousLinearMap.snd ℝ _ _)
      exact continuous_of_constant_difference (((dH p.1 p.2).clm_comp (continuous_const (y := π))).sub ((cHH (eH p).1 (eH p).2).clm_comp (continuous_const (y := ρ)))) o fun F w => congrFun (wj F w) (.inr p)
end family


end Steklov.Realization.Analytic

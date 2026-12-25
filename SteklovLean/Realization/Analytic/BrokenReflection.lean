module

public import SteklovLean.Realization.Analytic.ReferenceInverse
public import SteklovLean.Realization.Analytic.SheetAxisReflection

@[expose] public section

/-! **The action of a reflection on the reference problem** (prop:matrixzero, `γ = 0`). A reflection permutes the half bridges by `ς`; on the
bridges it is `φ ↦ -φ` and on the sheets `θ ↦ c - θ`. Source coefficients and gauges of the first mode change sign. The reflected solution
solves the reflected problem. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface
local instance localInstance_830c69ba_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Half necks of equal length -/
section cast
variable {S S' : ℝ} {α : ℝ≥0}
/-- The reflection from a half neck of length `S'` to one of the same length `S`. -/
def halfSourceTo (h : S' = S) (α : ℝ≥0) : HalfAngularSource S' α →L[ℝ] HalfAngularSource S α := by subst h; exact halfNeckSourceNegCLM _ α
def halfHeightTo (h : S' = S) (hS' : 0 ≤ S') (hS : 0 ≤ S) (α : ℝ≥0) :
    neckAngularInvariantJetSubmodule hS' α →L[ℝ] neckAngularInvariantJetSubmodule hS α := by subst h; exact halfNeckHeightNegCLM _ α

theorem isHalfNeckSolution_to (h : S' = S) {χ : ForceProfileCutoff} {hS' : 0 < S'} (hS : 0 < S) (hα1 : (α : ℝ) ≤ 1) {q : HalfAngularSource S' α} {g : ℝ}
    {U : neckAngularInvariantJetSubmodule hS'.le α} {z : ℝ} (hU : IsHalfNeckSolution χ hS' q g U z) :
    IsHalfNeckSolution χ hS (halfSourceTo h α q) (-g) (halfHeightTo h hS'.le hS.le α U) (-z) := by
  subst h
  exact Neck.IsHalfNeckSolution.reflect hα1 hU

theorem halfHeightTo_value (h : S' = S) (hS' : 0 < S') (hS : 0 < S) (U : neckAngularInvariantJetSubmodule hS'.le α) (r : Bool) (x : NeckHalfAngle) :
    values (halfHeightTo h hS'.le hS.le α U).val.val.1 (cylinderEndpoint hS r, (x.val : AddCircle (2 * Real.pi))) =
      values U.val.val.1 (cylinderEndpoint hS' r, ((halfAngleNeg x).val : AddCircle (2 * Real.pi))) := by
  subst h
  exact congrArg (fun θ => values U.val.val.1 (cylinderEndpoint hS r, θ)) (AddCircle.coe_neg _).symm

theorem halfHeightTo_normal (h : S' = S) (hS' : 0 < S') (hS : 0 < S) (U : neckAngularInvariantJetSubmodule hS'.le α) (r : Bool) :
    neckHalfC1NormalTraceCLM hS α r (halfHeightTo h hS'.le hS.le α U) = halfC1NegCLM α (neckHalfC1NormalTraceCLM hS' α r U) := by
  subst h
  exact neckHalfC1NormalTrace_neg hS α r U
end cast

section broken
variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {α : ℝ≥0} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {χ : ForceProfileCutoff}

/-- The permutation of the ends of the half bridges. -/
def endPerm (ς : EH → EH) (p : EH × Bool) : EH × Bool := (ς p.1, p.2)

/-- **A reflection of the reference configuration without full centres**: `ς` permutes the half bridges, preserves their lengths, and
`θ ↦ c i - θ` maps the centres of the sheet `i` accordingly. -/
structure IsBrokenReflection (SH : EH → ℝ) (T : I → ReferenceSheet) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (ς : EH → EH) (c : I → ℝ)
    (ςS : ∀ i, Fin (T i).β → Fin (T i).β) : Prop where
  length : ∀ e, SH (ς e) = SH e
  sheet : ∀ i, (T i).IsReflection (c i) (ςS i)
  compat : ∀ i k, eH.symm ⟨i, ςS i k⟩ = endPerm ς (eH.symm ⟨i, k⟩)

variable {ς : EH → EH} {c : I → ℝ} {ςS : ∀ i, Fin (T i).β → Fin (T i).β}

theorem sheetV_reflect (h : IsBrokenReflection SH T eH ς c ςS) (i : I) (Y : ∀ j, MixV (EF × Bool) (EH × Bool) α j) :
    sheetV eF eH i (reflectV α (endPerm ς) Y) = reflectV α (ςS i) (sheetV eF eH i Y) := by
  funext j
  match j with
  | .inl k => rfl
  | .inr k => exact congrArg (fun p => halfC2NegCLM α (Y (.inr p))) (h.compat i k).symm

theorem sheetT_reflect (h : IsBrokenReflection SH T eH ς c ςS) (i : I) (W : ∀ j, MixT (EF × Bool) (EH × Bool) α j) :
    sheetT eF eH i (reflectT α (endPerm ς) W) = reflectT α (ςS i) (sheetT eF eH i W) := by
  funext j
  match j with
  | .inl k => rfl
  | .inr k => exact congrArg (fun p => halfC1NegCLM α (W (.inr p))) (h.compat i k).symm

theorem reflectV_sub {κF κH : Type} (s : κH → κH) (Y Y' : ∀ j, MixV κF κH α j) : reflectV α s (Y - Y') = reflectV α s Y - reflectV α s Y' := by
  funext j
  match j with
  | .inl k => rfl
  | .inr k => exact map_sub (halfC2NegCLM α) _ _

theorem reflectT_sub {κF κH : Type} (s : κH → κH) (W W' : ∀ j, MixT κF κH α j) : reflectT α s (W - W') = reflectT α s W - reflectT α s W' := by
  funext j
  match j with
  | .inl k => rfl
  | .inr k => exact map_sub (halfC1NegCLM α) _ _

/-- **The reflected necks.** -/
theorem IsNeckFamilyInhomogeneous.reflect (hς : ∀ e, SH (ς e) = SH e) (hα1 : (α : ℝ) ≤ 1) {qF : ∀ e, AngularSource (SF e) α} {gF : EF → ℝ × ℝ}
    {qH : ∀ e, HalfAngularSource (SH e) α} {gH : EH → ℝ} {UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α} {zF : EF → ℝ × ℝ}
    {UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α} {zH : EH → ℝ} {v : ∀ j, MixV (EF × Bool) (EH × Bool) α j}
    {t : ∀ j, MixT (EF × Bool) (EH × Bool) α j} (h : IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH UF zF UH zH v t) :
    IsNeckFamilyInhomogeneous χ hF hH qF gF (fun e => halfSourceTo (hς e) α (qH (ς e))) (fun e => -gH (ς e)) UF zF
      (fun e => halfHeightTo (hς e) (neckDN_pos (hH (ς e))).le (neckDN_pos (hH e)).le α (UH (ς e))) (fun e => -zH (ς e))
      (reflectV α (endPerm ς) v) (reflectT α (endPerm ς) t) where
  full := h.full
  half e := isHalfNeckSolution_to (hς e) (neckDN_pos (hH e)) hα1 (h.half (ς e))
  traces :=
    { fullValue := h.traces.fullValue
      halfValue := fun e r x => (congrArg (endSign r * ·) (halfHeightTo_value (hς e) (neckDN_pos (hH (ς e))) (neckDN_pos (hH e)) (UH (ς e)) r x)).trans
        (h.traces.halfValue (ς e) r (halfAngleNeg x))
      fullNormal := h.traces.fullNormal
      halfNormal := fun e r => (congrArg (endSign r • ·) (halfHeightTo_normal (hς e) (neckDN_pos (hH (ς e))) (neckDN_pos (hH e)) (UH (ς e)) r)).trans
        ((map_smul (halfC1NegCLM α) (endSign r) _).symm.trans (congrArg (halfC1NegCLM α) (h.traces.halfNormal (ς e) r))) }

/-- **The reflected solution solves the reflected reference problem.** -/
theorem IsReferenceSolution.reflect (hr : IsBrokenReflection SH T eH ς c ςS) (hα1 : (α : ℝ) ≤ 1) {qF : ∀ e, AngularSource (SF e) α} {gF : EF → ℝ × ℝ}
    {qH : ∀ e, HalfAngularSource (SH e) α} {gH : EH → ℝ} {f : I → ℝ × ℝ → ℝ} {j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j}
    {j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j} {UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α} {zF : EF → ℝ × ℝ}
    {UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α} {zH : EH → ℝ} {u : I → ℝ × ℝ → ℝ}
    {v : ∀ j, MixV (EF × Bool) (EH × Bool) α j} {t : ∀ j, MixT (EF × Bool) (EH × Bool) α j}
    (h : IsReferenceSolution χ hF hH T R eF eH qF gF qH gH f j0 j1 UF zF UH zH u v t) :
    IsReferenceSolution χ hF hH T R eF eH qF gF (fun e => halfSourceTo (hr.length e) α (qH (ς e))) (fun e => -gH (ς e))
      (fun i p => f i (sheetReflect (c i) p)) (reflectV α (endPerm ς) j0) (reflectT α (endPerm ς) j1) UF zF
      (fun e => halfHeightTo (hr.length e) (neckDN_pos (hH (ς e))).le (neckDN_pos (hH e)).le α (UH (ς e))) (fun e => -zH (ς e))
      (fun i p => u i (sheetReflect (c i) p)) (reflectV α (endPerm ς) v) (reflectT α (endPerm ς) t) where
  necks := h.necks.reflect hr.length hα1
  fields i := (h.fields i).reflect (hr.sheet i)
  traces i := by
    have h1 := (h.traces i).reflect (hr.sheet i) (h.fields i).periodic
    rw [← sheetV_reflect hr, ← sheetT_reflect hr, reflectV_sub, reflectT_sub] at h1
    exact h1
end broken


end Steklov.Realization.Analytic

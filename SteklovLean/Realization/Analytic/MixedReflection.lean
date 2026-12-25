module

public import SteklovLean.Realization.Analytic.BrokenReflection
public import SteklovLean.Realization.Analytic.FullNeckAxisReflection

@[expose] public section

/-! **Reflections of the reference configuration with full and half bridges.** `θ ↦ c - θ` maps the full and the half centres of every sheet to each other; the reflected solution of the reference problem solves the reflected problem (`IsReferenceSolution.reflectMixed`).
This extends `SheetAxisReflection` and `BrokenReflection`, where there are no full centres on the sheets. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Interface
local instance localInstance_584a67b1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Circ" => AddCircle (2 * Real.pi)

/-- The reflection of families of traces: the centre `j` receives the reflected trace at its image. -/
def mixReflectV {κF κH : Type} (α : ℝ≥0) (sF : κF → κF) (sH : κH → κH) (Y : ∀ j, MixV κF κH α j) : ∀ j, MixV κF κH α j
  | .inl k => circleC2NegCLM α (Y (.inl (sF k)))
  | .inr k => halfC2NegCLM α (Y (.inr (sH k)))
def mixReflectT {κF κH : Type} (α : ℝ≥0) (sF : κF → κF) (sH : κH → κH) (W : ∀ j, MixT κF κH α j) : ∀ j, MixT κF κH α j
  | .inl k => circleC1NegCLM α (W (.inl (sF k)))
  | .inr k => halfC1NegCLM α (W (.inr (sH k)))

theorem mixReflectV_sub {κF κH : Type} {α : ℝ≥0} (sF : κF → κF) (sH : κH → κH) (Y Y' : ∀ j, MixV κF κH α j) : mixReflectV α sF sH (Y - Y') = mixReflectV α sF sH Y - mixReflectV α sF sH Y' := by
  funext j
  match j with
  | .inl k => exact map_sub (circleC2NegCLM α) _ _
  | .inr k => exact map_sub (halfC2NegCLM α) _ _

theorem mixReflectT_sub {κF κH : Type} {α : ℝ≥0} (sF : κF → κF) (sH : κH → κH) (W W' : ∀ j, MixT κF κH α j) : mixReflectT α sF sH (W - W') = mixReflectT α sF sH W - mixReflectT α sF sH W' := by
  funext j
  match j with
  | .inl k => exact map_sub (circleC1NegCLM α) _ _
  | .inr k => exact map_sub (halfC1NegCLM α) _ _

namespace ReferenceSheet
/-- **A reflection symmetry of a sheet**: `θ ↦ c - θ` maps the full centre `k` to `ςF k`, at the same height, and the half centre `j` to `ςH j`. -/
structure IsMixedReflection (T : ReferenceSheet) (c : ℝ) (ςF : Fin T.γ → Fin T.γ) (ςH : Fin T.β → Fin T.β) : Prop where
  height : ∀ k, T.tF (ςF k) = T.tF k
  angleF : ∀ k, (T.θF (ςF k) : Circ) = ((c - T.θF k : ℝ) : Circ)
  angleH : ∀ j, (T.θH (ςH j) : Circ) = ((c - T.θH j : ℝ) : Circ)
  involF : ∀ k, ςF (ςF k) = k
  involH : ∀ j, ςH (ςH j) = j

variable {T : ReferenceSheet} {R c : ℝ} {ςF : Fin T.γ → Fin T.γ} {ςH : Fin T.β → Fin T.β} {f u : ℝ × ℝ → ℝ} {α : ℝ≥0}

/-- The image of a centre. -/
def mixPerm (ςF : Fin T.γ → Fin T.γ) (ςH : Fin T.β → Fin T.β) : Fin T.γ ⊕ Fin T.β → Fin T.γ ⊕ Fin T.β := Sum.map ςF ςH

theorem IsMixedReflection.centre (h : T.IsMixedReflection c ςF ςH) (j : Fin T.γ ⊕ Fin T.β) :
    sheetTau T.tF (mixPerm ςF ςH j) = sheetTau T.tF j ∧ sheetHole R T.tF (mixPerm ςF ςH j) = sheetHole R T.tF j ∧ (mixAngle T.θF T.θH (mixPerm ςF ςH j) : Circ) = ((c - mixAngle T.θF T.θH j : ℝ) : Circ) := by
  match j with
  | .inl k =>
    have e : sheetTau (β := T.β) T.tF (.inl (ςF k)) = sheetTau (β := T.β) T.tF (.inl k) := congrArg Subtype.val (h.height k)
    exact ⟨e, congrArg (fun t => R / filledDoublingScale T.d t) e, h.angleF k⟩
  | .inr k => exact ⟨rfl, rfl, h.angleH k⟩

theorem IsMixedReflection.outside_reflect (h : T.IsMixedReflection c ςF ςH) {p : ℝ × ℝ} (hp : T.outside R p) : T.outside R (sheetReflect c p) := by
  refine ⟨hp.1, fun j => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.centre (R := R) j
  have k := hp.2 (mixPerm ςF ςH j)
  rw [e1, e2] at k
  exact k.trans_eq (holeDist_reflect e3 p).symm

/-- **The reflected field.** -/
theorem IsSourceField.reflectMixed (h : T.IsMixedReflection c ςF ςH) (hu : T.IsSourceField R f u) :
    T.IsSourceField R (fun p => f (sheetReflect c p)) fun p => u (sheetReflect c p) where
  regular p hp := (hu.regular _ (h.outside_reflect hp)).reflect
  equation p h1 hp := (jacobi_reflect T.pole.le T.le_half ((hu.regular _ (h.outside_reflect hp)).interior h1)).trans (hu.equation _ h1 (h.outside_reflect hp))
  neumann θ hp := hu.neumann (c - θ) (h.outside_reflect hp)
  periodic t θ := by
    change u (t, c - (θ + 2 * Real.pi)) = u (t, c - θ)
    rw [← hu.periodic t (c - (θ + 2 * Real.pi))]
    exact congrArg (fun x => u (t, x)) (by ring)
  bounded := by
    obtain ⟨S, M, hM⟩ := hu.bounded
    exact ⟨S, M, fun p hp => hM _ hp⟩

/-- **The reflected traces.** -/
theorem HasTraces.reflectMixed (h : T.IsMixedReflection c ςF ςH) (hper : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ))
    {Y : ∀ j, MixV (Fin T.γ) (Fin T.β) α j} {W : ∀ j, MixT (Fin T.γ) (Fin T.β) α j} (hu : T.HasTraces R u Y W) :
    T.HasTraces R (fun p => u (sheetReflect c p)) (mixReflectV α ςF ςH Y) (mixReflectT α ςF ςH W) := by
  -- the rays at the centres
  have hj (j : Fin T.γ ⊕ Fin T.β) (φ : Circ) (r : ℝ) :
      u (sheetReflect c (filledPhysicalRadialCurve (filledDoublingScale T.d (sheetTau T.tF j)) (sheetTau T.tF j, mixAngle T.θF T.θH j) φ r)) =
        u (filledPhysicalRadialCurve (filledDoublingScale T.d (sheetTau T.tF (mixPerm ςF ςH j))) (sheetTau T.tF (mixPerm ςF ςH j), mixAngle T.θF T.θH (mixPerm ςF ςH j)) (-φ) r) := by
    obtain ⟨e1, -, e3⟩ := h.centre (R := R) j
    rw [e1]
    exact radialCurve_reflect hper e3 _ r φ
  have side (j : Fin T.γ ⊕ Fin T.β) (σ : ℝ) (k : SideTraceable (filledDoublingA T.d) (sheetTau T.tF (mixPerm ςF ςH j)) (mixAngle T.θF T.θH (mixPerm ςF ςH j)) σ (sheetHole R T.tF (mixPerm ςF ςH j)) u) :
      SideTraceable (filledDoublingA T.d) (sheetTau T.tF j) (mixAngle T.θF T.θH j) σ (sheetHole R T.tF j) fun p => u (sheetReflect c p) := by
    obtain ⟨e1, e2, e3⟩ := h.centre (R := R) j
    rw [e1, e2] at k
    exact k.reflect hper e3
  have hh (k : Fin T.β) (x : NeckHalfAngle) (r : ℝ) :
      u (sheetReflect c (filledPhysicalRadialCurve (filledDoublingScale T.d (filledDoublingA T.d)) (filledDoublingA T.d, T.θH k) (x.val : Circ) r)) =
        u (filledPhysicalRadialCurve (filledDoublingScale T.d (filledDoublingA T.d)) (filledDoublingA T.d, T.θH (ςH k)) ((halfAngleNeg x).val : Circ) r) :=
    (hj (.inr k) (x.val : Circ) r).trans (congrArg (fun φ => u (filledPhysicalRadialCurve (filledDoublingScale T.d (filledDoublingA T.d)) (filledDoublingA T.d, T.θH (ςH k)) φ r)) (by rw [halfAngleNeg_val, AddCircle.coe_neg]))
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · match j with
    | .inl k => exact fun σ hσ => side (.inl k) σ (hu.traces (.inl (ςF k)) σ hσ)
    | .inr k => exact fun σ hσ => side (.inr k) σ (hu.traces (.inr (ςH k)) σ hσ)
  · match j with
    | .inl k => exact fun x : Circ => (hj (.inl k) x R).trans (hu.values (.inl (ςF k)) (-x : Circ))
    | .inr k => exact fun x : NeckHalfAngle => (hh k x R).trans (hu.values (.inr (ςH k)) (halfAngleNeg x))
  · match j with
    | .inl k => exact fun x : Circ => (hu.differentiable (.inl (ςF k)) (-x : Circ)).congr (fun r _ => hj (.inl k) x r) (hj (.inl k) x R)
    | .inr k => exact fun x : NeckHalfAngle => (hu.differentiable (.inr (ςH k)) (halfAngleNeg x)).congr (fun r _ => hh k x r) (hh k x R)
  · match j with
    | .inl k => exact fun x : Circ => (congrArg (fun g => -R * derivWithin g (Ici R) R) (funext fun r => hj (.inl k) x r)).trans (hu.normal (.inl (ςF k)) (-x : Circ))
    | .inr k => exact fun x : NeckHalfAngle => (congrArg (fun g => -R * derivWithin g (Ici R) R) (funext fun r => hh k x r)).trans (hu.normal (.inr (ςH k)) (halfAngleNeg x))
end ReferenceSheet

section necks
variable {S S' : ℝ} {α : ℝ≥0}
/-- The reflection from a full neck to a full neck of the same length. -/
def fullSourceTo (h : S' = S) (α : ℝ≥0) : AngularSource S' α →L[ℝ] AngularSource S α := by subst h; exact neckAxisReflectionCLM _ α
def fullHeightTo (h : S' = S) (hS' : 0 ≤ S') (hS : 0 ≤ S) (α : ℝ≥0) : NeckC2HolderJet hS' α →L[ℝ] NeckC2HolderJet hS α := by subst h; exact neckC2AxisReflectionCLM _ α

theorem isFullNeckSolution_to (h : S' = S) {χ : ForceProfileCutoff} {hS' : 0 < S'} (hS : 0 < S) (hα1 : (α : ℝ) ≤ 1) {q : AngularSource S' α} {g : ℝ × ℝ} {U : NeckC2HolderJet hS'.le α} {z : ℝ × ℝ}
    (hU : IsFullNeckSolution χ hS' q g U z) : IsFullNeckSolution χ hS (fullSourceTo h α q) (coefficientReflect g) (fullHeightTo h hS'.le hS.le α U) (coefficientReflect z) := by
  subst h
  exact Neck.IsFullNeckSolution.reflect hα1 hU

theorem fullHeightTo_value (h : S' = S) (hS' : 0 < S') (hS : 0 < S) (U : NeckC2HolderJet hS'.le α) (r : Bool) (θ : Circ) :
    values (fullHeightTo h hS'.le hS.le α U).val.1 (cylinderEndpoint hS r, θ) = values U.val.1 (cylinderEndpoint hS' r, -θ) := by
  subst h
  rfl

theorem fullHeightTo_normal (h : S' = S) (hS' : 0 < S') (hS : 0 < S) (U : NeckC2HolderJet hS'.le α) (r : Bool) :
    neckC2NormalTraceCLM hS α r (fullHeightTo h hS'.le hS.le α U) = circleC1NegCLM α (neckC2NormalTraceCLM hS' α r U) := by
  subst h
  exact neckC2NormalTrace_neg hS α r U

end necks

section broken
variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {α : ℝ≥0} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {χ : ForceProfileCutoff}

/-- **A reflection of the reference configuration**: `πF`, `πH` permute the full and the half bridges and preserve their lengths, and `θ ↦ c i - θ` maps the centres of the sheet `i` accordingly. -/
structure IsMixedBrokenReflection (SF : EF → ℝ) (SH : EH → ℝ) (T : I → ReferenceSheet) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (πF : EF → EF) (πH : EH → EH) (c : I → ℝ)
    (ςF : ∀ i, Fin (T i).γ → Fin (T i).γ) (ςH : ∀ i, Fin (T i).β → Fin (T i).β) : Prop where
  lengthF : ∀ e, SF (πF e) = SF e
  lengthH : ∀ e, SH (πH e) = SH e
  sheet : ∀ i, (T i).IsMixedReflection (c i) (ςF i) (ςH i)
  compatF : ∀ i k, eF.symm ⟨i, ςF i k⟩ = endPerm πF (eF.symm ⟨i, k⟩)
  compatH : ∀ i k, eH.symm ⟨i, ςH i k⟩ = endPerm πH (eH.symm ⟨i, k⟩)

variable {πF : EF → EF} {πH : EH → EH} {c : I → ℝ} {ςF : ∀ i, Fin (T i).γ → Fin (T i).γ} {ςH : ∀ i, Fin (T i).β → Fin (T i).β}

theorem sheetV_mixReflect (h : IsMixedBrokenReflection SF SH T eF eH πF πH c ςF ςH) (i : I) (Y : ∀ j, MixV (EF × Bool) (EH × Bool) α j) :
    sheetV eF eH i (mixReflectV α (endPerm πF) (endPerm πH) Y) = mixReflectV α (ςF i) (ςH i) (sheetV eF eH i Y) := by
  funext j
  match j with
  | .inl k => exact congrArg (fun p => circleC2NegCLM α (Y (.inl p))) (h.compatF i k).symm
  | .inr k => exact congrArg (fun p => halfC2NegCLM α (Y (.inr p))) (h.compatH i k).symm

theorem sheetT_mixReflect (h : IsMixedBrokenReflection SF SH T eF eH πF πH c ςF ςH) (i : I) (W : ∀ j, MixT (EF × Bool) (EH × Bool) α j) :
    sheetT eF eH i (mixReflectT α (endPerm πF) (endPerm πH) W) = mixReflectT α (ςF i) (ςH i) (sheetT eF eH i W) := by
  funext j
  match j with
  | .inl k => exact congrArg (fun p => circleC1NegCLM α (W (.inl p))) (h.compatF i k).symm
  | .inr k => exact congrArg (fun p => halfC1NegCLM α (W (.inr p))) (h.compatH i k).symm

/-- **The reflected necks.** -/
theorem IsNeckFamilyInhomogeneous.reflectMixed (h1 : ∀ e, SF (πF e) = SF e) (h2 : ∀ e, SH (πH e) = SH e) (hα1 : (α : ℝ) ≤ 1) {qF : ∀ e, AngularSource (SF e) α} {gF : EF → ℝ × ℝ}
    {qH : ∀ e, HalfAngularSource (SH e) α} {gH : EH → ℝ} {UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α} {zF : EF → ℝ × ℝ}
    {UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α} {zH : EH → ℝ} {v : ∀ j, MixV (EF × Bool) (EH × Bool) α j}
    {t : ∀ j, MixT (EF × Bool) (EH × Bool) α j} (h : IsNeckFamilyInhomogeneous χ hF hH qF gF qH gH UF zF UH zH v t) :
    IsNeckFamilyInhomogeneous χ hF hH (fun e => fullSourceTo (h1 e) α (qF (πF e))) (fun e => coefficientReflect (gF (πF e))) (fun e => halfSourceTo (h2 e) α (qH (πH e))) (fun e => -gH (πH e))
      (fun e => fullHeightTo (h1 e) (neckDN_pos (hF (πF e))).le (neckDN_pos (hF e)).le α (UF (πF e))) (fun e => coefficientReflect (zF (πF e)))
      (fun e => halfHeightTo (h2 e) (neckDN_pos (hH (πH e))).le (neckDN_pos (hH e)).le α (UH (πH e))) (fun e => -zH (πH e))
      (mixReflectV α (endPerm πF) (endPerm πH) v) (mixReflectT α (endPerm πF) (endPerm πH) t) where
  full e := isFullNeckSolution_to (h1 e) (neckDN_pos (hF e)) hα1 (h.full (πF e))
  half e := isHalfNeckSolution_to (h2 e) (neckDN_pos (hH e)) hα1 (h.half (πH e))
  traces :=
    { fullValue := fun e r θ => (congrArg (endSign r * ·) (fullHeightTo_value (h1 e) (neckDN_pos (hF (πF e))) (neckDN_pos (hF e)) (UF (πF e)) r θ)).trans (h.traces.fullValue (πF e) r (-θ))
      halfValue := fun e r x => (congrArg (endSign r * ·) (halfHeightTo_value (h2 e) (neckDN_pos (hH (πH e))) (neckDN_pos (hH e)) (UH (πH e)) r x)).trans
        (h.traces.halfValue (πH e) r (halfAngleNeg x))
      fullNormal := fun e r => (congrArg (endSign r • ·) (fullHeightTo_normal (h1 e) (neckDN_pos (hF (πF e))) (neckDN_pos (hF e)) (UF (πF e)) r)).trans
        ((map_smul (circleC1NegCLM α) (endSign r) _).symm.trans (congrArg (circleC1NegCLM α) (h.traces.fullNormal (πF e) r)))
      halfNormal := fun e r => (congrArg (endSign r • ·) (halfHeightTo_normal (h2 e) (neckDN_pos (hH (πH e))) (neckDN_pos (hH e)) (UH (πH e)) r)).trans
        ((map_smul (halfC1NegCLM α) (endSign r) _).symm.trans (congrArg (halfC1NegCLM α) (h.traces.halfNormal (πH e) r))) }

/-- **The reflected solution solves the reflected reference problem**, with full and half bridges. -/
theorem IsReferenceSolution.reflectMixed (hr : IsMixedBrokenReflection SF SH T eF eH πF πH c ςF ςH) (hα1 : (α : ℝ) ≤ 1) {qF : ∀ e, AngularSource (SF e) α} {gF : EF → ℝ × ℝ}
    {qH : ∀ e, HalfAngularSource (SH e) α} {gH : EH → ℝ} {f : I → ℝ × ℝ → ℝ} {j0 : ∀ j, MixV (EF × Bool) (EH × Bool) α j}
    {j1 : ∀ j, MixT (EF × Bool) (EH × Bool) α j} {UF : ∀ e, NeckC2HolderJet (neckDN_pos (hF e)).le α} {zF : EF → ℝ × ℝ}
    {UH : ∀ e, neckAngularInvariantJetSubmodule (neckDN_pos (hH e)).le α} {zH : EH → ℝ} {u : I → ℝ × ℝ → ℝ}
    {v : ∀ j, MixV (EF × Bool) (EH × Bool) α j} {t : ∀ j, MixT (EF × Bool) (EH × Bool) α j}
    (h : IsReferenceSolution χ hF hH T R eF eH qF gF qH gH f j0 j1 UF zF UH zH u v t) :
    IsReferenceSolution χ hF hH T R eF eH (fun e => fullSourceTo (hr.lengthF e) α (qF (πF e))) (fun e => coefficientReflect (gF (πF e))) (fun e => halfSourceTo (hr.lengthH e) α (qH (πH e))) (fun e => -gH (πH e))
      (fun i p => f i (sheetReflect (c i) p)) (mixReflectV α (endPerm πF) (endPerm πH) j0) (mixReflectT α (endPerm πF) (endPerm πH) j1)
      (fun e => fullHeightTo (hr.lengthF e) (neckDN_pos (hF (πF e))).le (neckDN_pos (hF e)).le α (UF (πF e))) (fun e => coefficientReflect (zF (πF e)))
      (fun e => halfHeightTo (hr.lengthH e) (neckDN_pos (hH (πH e))).le (neckDN_pos (hH e)).le α (UH (πH e))) (fun e => -zH (πH e))
      (fun i p => u i (sheetReflect (c i) p)) (mixReflectV α (endPerm πF) (endPerm πH) v) (mixReflectT α (endPerm πF) (endPerm πH) t) where
  necks := h.necks.reflectMixed hr.lengthF hr.lengthH hα1
  fields i := (h.fields i).reflectMixed (hr.sheet i)
  traces i := by
    have h1 := (h.traces i).reflectMixed (hr.sheet i) (h.fields i).periodic
    rw [← sheetV_mixReflect hr, ← sheetT_mixReflect hr, mixReflectV_sub, mixReflectT_sub] at h1
    exact h1
end broken


end Steklov.Realization.Analytic

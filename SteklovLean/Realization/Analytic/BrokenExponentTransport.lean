module

public import SteklovLean.Realization.Analytic.BrokenDataConvergence
public import SteklovLean.Realization.Analytic.HeightExponent
public import SteklovLean.Realization.Analytic.TransportMaps

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Nonlinear
end Steklov.Realization.Nonlinear

@[expose] public section

/-! **The inclusions for two exponents commute with the changes of variables.** The isomorphisms of the broken spaces of two surfaces are described by the same maps `neckStretch` and `Φ i` for every exponent; hence the inclusion of the
spaces of the larger exponent in those of the smaller one commutes with them, for the heights, for their inverses and for the data. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Interface Jets Nonlinear
local instance localInstance_182b018c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

section values
variable {S : ℝ} {α β : ℝ≥0}

theorem heightJet_eq_of_values (hS : 0 < S) (hαβ : α ≤ β) {U : NeckC2HolderJet hS.le α} {V : NeckC2HolderJet hS.le β} (h : ∀ p, values U.val.1 p = values V.val.1 p) : heightJet hS.le U = heightJet hS.le V := by
  have e : U = lowerJet hS.le hαβ V := neckC2HolderJet_ext_value hS _ _ fun p => h p
  rw [e, heightJet_lowerJet]

theorem values_eq_of_heightJet (hS : 0 < S) {U : NeckC2HolderJet hS.le α} {V : NeckC2HolderJet hS.le β} (h : heightJet hS.le U = heightJet hS.le V) (p : AngularCylinder S) : values U.val.1 p = values V.val.1 p := by
  obtain ⟨t, φ⟩ := p
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective φ
  have a := congrFun (congrFun h 0) (t.1, φ)
  simp only [heightJet, projIcc_val] at a
  exact a
end values

section unique
variable {EF EH I : Type} {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {κ' : ∀ i, Fin (T i).γ ⊕ Fin (T i).β → ℝ} {G' : ∀ i, (Fin (T i).γ ⊕ Fin (T i).β → ℝ) ≃L[ℝ] (Fin (T i).γ ⊕ Fin (T i).β → ℝ)}
  {R : ℝ} {hR : 0 < R} {α β : ℝ≥0} {δ δ' : ℝ}

/-- The element of the smaller exponent is unique. -/
theorem SameHeights.unique {x x' : BrokenHeights hF hH (reradius T κ' G') hR α δ} {u : BrokenHeights hF hH T hR β δ'} (h : SameHeights x u) (h' : SameHeights x' u) : x = x' := by
  refine Prod.ext (Prod.ext (funext fun e => ?_) (Prod.ext (h.zF.trans h'.zF.symm) (Prod.ext (funext fun e => ?_) (h.zH.trans h'.zH.symm)))) (funext fun i => ?_)
  · exact neckC2HolderJet_ext_value (neckDN_pos (hF e)) _ _ (values_eq_of_heightJet (neckDN_pos (hF e)) ((h.neckF e).trans (h'.neckF e).symm))
  · exact Subtype.ext (neckC2HolderJet_ext_value (neckDN_pos (hH e)) _ _ (values_eq_of_heightJet (neckDN_pos (hH e)) ((h.neckH e).trans (h'.neckH e).symm)))
  · exact (SheetHeightData.mk (reradius T κ' G' i) R hR α δ).toFun_injective ((h.sheet i).trans (h'.sheet i).symm)
end unique

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B B' : SheetBase d} {m₀ m m₀' m' : ∀ i, SheetMarks (γ i) (β i) d} {c0 : ℝ}
  {SF₀ SF : EF → ℝ} {SH₀ SH : EH → ℝ} {hF₀ : ∀ e, neckDNThreshold ≤ SF₀ e} {hH₀ : ∀ e, neckDNThreshold ≤ SH₀ e} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {𝔯₀ 𝔯 : ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ} {kF : EF → ℝ → ℝ} {kH : EH → ℝ → ℝ} {Φ : I → ℝ × ℝ → ℝ × ℝ}

/-- The same marks with other radii and matrices. -/
abbrev reMarks (m : ∀ i, SheetMarks (γ i) (β i) d) (κ : ∀ i, Fin (γ i) ⊕ Fin (β i) → ℝ) (G : ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) ≃L[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)) : ∀ i, SheetMarks (γ i) (β i) d := fun i => { m i with κ := κ i, G := G i }
/-- The same sheets with another exponent and another weight. -/
abbrev reBase (B : SheetBase d) (α : ℝ≥0) (δ : ℝ) : SheetBase d := { B with α := α, δ := δ }

variable {α : ℝ≥0} {δ : ℝ} {κ κ₀ : ∀ i, Fin (γ i) ⊕ Fin (β i) → ℝ} {G G₀ : ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) ≃L[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)}

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The heights.** -/
theorem SameHeights.transport (hαβ : α ≤ B.α) (LF : ∀ e, NeckLink (SF₀ e) (SF e) (neckStretch (SF₀ e) (SF e)) (kF e)) (LH : ∀ e, NeckLink (SH₀ e) (SH e) (neckStretch (SH₀ e) (SH e)) (kH e))
    {eX : BrokenHeights hF hH (fun i => ((reBase B α δ).sheet (reMarks m κ G i)).T) (reBase B α δ).pos α δ → BrokenHeights hF₀ hH₀ (fun i => ((reBase B α δ).sheet (reMarks m₀ κ₀ G₀ i)).T) (reBase B α δ).pos α δ}
    {eX' : BrokenHeights hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ → BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ}
    (t : IsHeightTransport (B := reBase B α δ) Φ eX) (t' : IsHeightTransport Φ eX') {x : BrokenHeights hF hH (fun i => ((reBase B α δ).sheet (reMarks m κ G i)).T) (reBase B α δ).pos α δ} {u : BrokenHeights hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ}
    (h : SameHeights (T := fun i => (B.sheet (m i)).T) (κ' := κ) (G' := G) (hR := B.pos) x u) : SameHeights (T := fun i => (B.sheet (m₀ i)).T) (κ' := κ₀) (G' := G₀) (hR := B.pos) (eX x) (eX' u) := by
  refine ⟨fun e => ?_, (t.zF x).trans (h.zF.trans (t'.zF u).symm), fun e => ?_, (t.zH x).trans (h.zH.trans (t'.zH u).symm), fun i => funext fun p => ?_⟩
  · refine heightJet_eq_of_values (neckDN_pos (hF₀ e)) hαβ fun p => ?_
    exact (t.neckF x e p _ (NeckPoint.exists_point (LF e) p)).trans ((values_eq_of_heightJet (neckDN_pos (hF e)) (h.neckF e) _).trans (t'.neckF u e p _ (NeckPoint.exists_point (LF e) p)).symm)
  · refine heightJet_eq_of_values (neckDN_pos (hH₀ e)) hαβ fun p => ?_
    exact (t.neckH x e p _ (NeckPoint.exists_point (LH e) p)).trans ((values_eq_of_heightJet (neckDN_pos (hH e)) (h.neckH e) _).trans (t'.neckH u e p _ (NeckPoint.exists_point (LH e) p)).symm)
  · by_cases hp : p ∈ (B.sheet (m₀ i)).closed
    · exact (t.sheet x i p hp).trans ((congrFun (h.sheet i) _).trans (t'.sheet u i p hp).symm)
    · exact ((((reBase B α δ).sheet (reMarks m₀ κ₀ G₀ i)).isHeight _).off p hp).trans (((B.sheet (m₀ i)).isHeight _).off p hp).symm


variable {h𝔯₀ : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), 0 ≤ 𝔯₀ i p}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m i).tF) (mixAngle (m i).θF (m i).θH) (sheetHole B.R (m i).tF), 0 ≤ 𝔯 i p}

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The data.** `Φ i` maps the closed sheet of the first surface to that of the second one. -/
theorem SameSources.transport (LF : ∀ e, NeckLink (SF₀ e) (SF e) (neckStretch (SF₀ e) (SF e)) (kF e)) (LH : ∀ e, NeckLink (SH₀ e) (SH e) (neckStretch (SH₀ e) (SH e)) (kH e))
    (hΦ : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), cylinderMap (filledDoublingA d) (Φ i) p ∈ sheetClosedDomain (sheetTau (m i).tF) (mixAngle (m i).θF (m i).θH) (sheetHole B.R (m i).tF))
    {eY : BrokenData (fun i => ((reBase B α δ).sheet (reMarks m κ G i)).T) (reBase B α δ).pos α δ c0 𝔯 h𝔯 SF SH → BrokenData (fun i => ((reBase B α δ).sheet (reMarks m₀ κ₀ G₀ i)).T) (reBase B α δ).pos α δ c0 𝔯₀ h𝔯₀ SF₀ SH₀}
    {eY' : BrokenData (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯 SF SH → BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀}
    (t : IsDataTransport (B := reBase B α δ) Φ eY) (t' : IsDataTransport Φ eY') {y : BrokenData (fun i => ((reBase B α δ).sheet (reMarks m κ G i)).T) (reBase B α δ).pos α δ c0 𝔯 h𝔯 SF SH} {v : BrokenData (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯 SF SH}
    (h : SameSources (T := fun i => (B.sheet (m i)).T) (κ' := κ) (G' := G) (hR := B.pos) y v) : SameSources (T := fun i => (B.sheet (m₀ i)).T) (κ' := κ₀) (G' := G₀) (hR := B.pos) (eY y) (eY' v) := by
  refine ⟨fun e p => ?_, fun e p => ?_, fun i p hp => ?_⟩
  · exact (t.neckF y e p _ (NeckPoint.exists_point (LF e) p)).trans ((h.neckF e _).trans (t'.neckF v e p _ (NeckPoint.exists_point (LF e) p)).symm)
  · exact (t.neckH y e p _ (NeckPoint.exists_point (LH e) p)).trans ((h.neckH e _).trans (t'.neckH v e p _ (NeckPoint.exists_point (LH e) p)).symm)
  · exact (t.sheet y i p hp).trans ((h.sheet i _ (hΦ i p hp)).trans (t'.sheet v i p hp).symm)


end Steklov.Realization.Analytic

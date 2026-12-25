module

public import SteklovLean.Realization.Analytic.BrokenRelation
public import SteklovLean.Realization.Analytic.NeckIsomorphism
public import SteklovLean.Realization.Analytic.SourceIsomorphism

@[expose] public section

/-! **The changes of variables between the broken spaces of two surfaces.** `IsHeightTransport` and `IsDataTransport` describe the isomorphisms by the values of the functions: `neckStretch` on the necks, a map `Φ i` on the sheet `i`,
and the identity on the amplitudes, gauges and jumps. The descriptions determine the isomorphisms, so a statement about the transported operator, source or solution refers to these maps and to no other choice. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_0e1b0f45_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {m₀ m : ∀ i, SheetMarks (γ i) (β i) d} {c0 : ℝ}
  {SF₀ SF : EF → ℝ} {SH₀ SH : EH → ℝ} {hF₀ : ∀ e, neckDNThreshold ≤ SF₀ e} {hH₀ : ∀ e, neckDNThreshold ≤ SH₀ e} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {𝔯₀ 𝔯 : ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ}
  {h𝔯₀ : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), 0 ≤ 𝔯₀ i p}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (m i).tF) (mixAngle (m i).θF (m i).θH) (sheetHole B.R (m i).tF), 0 ≤ 𝔯 i p}

/-- The point of the neck of half length `S` that corresponds to a point of the neck of half length `S₀`: `t` is moved by `neckStretch`, the angle is kept. -/
def NeckPoint {Y : Type*} (S₀ S : ℝ) (p : Icc (-S₀) S₀ × Y) (p' : Icc (-S) S × Y) : Prop := p'.1.val = neckStretch S₀ S p.1.val ∧ p'.2 = p.2

/-- **What the isomorphism of the heights is.** On the necks and on the sheets it is the composition with the change of variables: `t ↦ neckStretch S₀ S t` on the necks and `Φ i` on the closed sheet `i`. The amplitudes `z` of the forces are not changed. -/
structure IsHeightTransport (Φ : I → ℝ × ℝ → ℝ × ℝ) (eX : BrokenHeights hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ → BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ) : Prop where
  neckF : ∀ x e p p', NeckPoint (SF₀ e) (SF e) p p' → values ((eX x).1.1 e).val.1 p = values (x.1.1 e).val.1 p'
  zF : ∀ x, (eX x).1.2.1 = x.1.2.1
  neckH : ∀ x e p p', NeckPoint (SH₀ e) (SH e) p p' → values ((eX x).1.2.2.1 e).val.val.1 p = values (x.1.2.2.1 e).val.val.1 p'
  zH : ∀ x, (eX x).1.2.2.2 = x.1.2.2.2
  sheet : ∀ x i, ∀ p ∈ (B.sheet (m₀ i)).closed, (B.sheet (m₀ i)).toFun ((eX x).2 i) p = (B.sheet (m i)).toFun (x.2 i) (Φ i p)

/-- **What the isomorphism of the data is.** The sources of the necks and of the sheets are composed with the same changes of variables. The gauges, the value jumps and the derivative jumps are not changed. -/
structure IsDataTransport (Φ : I → ℝ × ℝ → ℝ × ℝ) (eY : BrokenData (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯 SF SH → BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀) : Prop where
  neckF : ∀ y e p p', NeckPoint (SF₀ e) (SF e) p p' → values ((eY y).1.1 e) p = values (y.1.1 e) p'
  gaugeF : ∀ y, (eY y).1.2.1 = y.1.2.1
  neckH : ∀ y e p p', NeckPoint (SH₀ e) (SH e) p p' → values ((eY y).1.2.2.1 e) p = values (y.1.2.2.1 e) p'
  gaugeH : ∀ y, (eY y).1.2.2.2 = y.1.2.2.2
  sheet : ∀ y i, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF),
    (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).toFun ((eY y).2.1 i) p = (B.source (m i) c0 (𝔯 i) (h𝔯 i)).toFun (y.2.1 i) (cylinderMap (filledDoublingA d) (Φ i) p)
  jump : ∀ y, (eY y).2.2 = y.2.2

variable {kF : EF → ℝ → ℝ} {kH : EH → ℝ → ℝ} {Φ : I → ℝ × ℝ → ℝ × ℝ}

theorem NeckPoint.exists_point {Y : Type*} [MetricSpace Y] {S₀ S : ℝ} {k : ℝ → ℝ} (L : NeckLink S₀ S (neckStretch S₀ S) k) (p : Icc (-S₀) S₀ × Y) : NeckPoint S₀ S p (L.change.point p) := ⟨rfl, rfl⟩

theorem NeckPoint.eq_point {Y : Type*} [MetricSpace Y] {S₀ S : ℝ} {k : ℝ → ℝ} (L : NeckLink S₀ S (neckStretch S₀ S) k) {p : Icc (-S₀) S₀ × Y} {p' : Icc (-S) S × Y} (h : NeckPoint S₀ S p p') : p' = L.change.point p :=
  Prod.ext (Subtype.ext h.1) h.2


/-- The product of the changes of the necks and of the sheets has the description. -/
theorem isHeightTransport_of_product (LF : ∀ e, NeckLink (SF₀ e) (SF e) (neckStretch (SF₀ e) (SF e)) (kF e)) (LH : ∀ e, NeckLink (SH₀ e) (SH e) (neckStretch (SH₀ e) (SH e)) (kH e)) (hα1 : (B.α : ℝ) ≤ 1)
    {eU : ∀ i, (B.sheet (m i)).Space → (B.sheet (m₀ i)).Space} (hU : ∀ i u, ∀ p ∈ (B.sheet (m₀ i)).closed, (B.sheet (m₀ i)).toFun (eU i u) p = (B.sheet (m i)).toFun u (Φ i p))
    {eX : BrokenHeights hF hH (fun i => (B.sheet (m i)).T) B.pos B.α B.δ → BrokenHeights hF₀ hH₀ (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ} (x1 : ∀ x, (eX x).1 = neckHeightsEquiv LF LH hα1 hF₀ hH₀ hF hH x.1) (x2 : ∀ x i, (eX x).2 i = eU i (x.2 i)) :
    IsHeightTransport Φ eX where
  neckF x e p p' hp := by
    obtain rfl := hp.eq_point (LF e)
    exact (congrArg (fun X : NeckHeights hF₀ hH₀ B.α => values (X.1 e).val.1 p) (x1 x)).trans ((LF e).jetEquiv_height hα1 (neckDN_pos (hF₀ e)) (neckDN_pos (hF e)) (x.1.1 e) p)
  zF x := congrArg (fun X : NeckHeights hF₀ hH₀ B.α => X.2.1) (x1 x)
  neckH x e p p' hp := by
    obtain rfl := hp.eq_point (LH e)
    exact (congrArg (fun X : NeckHeights hF₀ hH₀ B.α => values (X.2.2.1 e).val.val.1 p) (x1 x)).trans ((LH e).halfJetEquiv_height hα1 (neckDN_pos (hH₀ e)) (neckDN_pos (hH e)) (x.1.2.2.1 e) p)
  zH x := congrArg (fun X : NeckHeights hF₀ hH₀ B.α => X.2.2.2) (x1 x)
  sheet x i p hp := (congrArg (fun u => (B.sheet (m₀ i)).toFun u p) (x2 x i)).trans (hU i (x.2 i) p hp)

omit [Fintype I] in
theorem isDataTransport_of_product (LF : ∀ e, NeckLink (SF₀ e) (SF e) (neckStretch (SF₀ e) (SF e)) (kF e)) (LH : ∀ e, NeckLink (SH₀ e) (SH e) (neckStretch (SH₀ e) (SH e)) (kH e)) (hα1 : (B.α : ℝ) ≤ 1)
    {eQ : ∀ i, (B.source (m i) c0 (𝔯 i) (h𝔯 i)).Space → (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).Space}
    (hQ : ∀ i q, ∀ p ∈ sheetClosedDomain (sheetTau (m₀ i).tF) (mixAngle (m₀ i).θF (m₀ i).θH) (sheetHole B.R (m₀ i).tF), (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).toFun (eQ i q) p = (B.source (m i) c0 (𝔯 i) (h𝔯 i)).toFun q (cylinderMap (filledDoublingA d) (Φ i) p))
    {eY : BrokenData (fun i => (B.sheet (m i)).T) B.pos B.α B.δ c0 𝔯 h𝔯 SF SH → BrokenData (fun i => (B.sheet (m₀ i)).T) B.pos B.α B.δ c0 𝔯₀ h𝔯₀ SF₀ SH₀} (y1 : ∀ y, (eY y).1 = neckDataEquiv LF LH hα1 y.1) (y2 : ∀ y i, (eY y).2.1 i = eQ i (y.2.1 i)) (y3 : ∀ y, (eY y).2.2 = y.2.2) :
    IsDataTransport Φ eY where
  neckF y e p p' hp := by
    obtain rfl := hp.eq_point (LF e)
    exact (congrArg (fun Y : NeckData SF₀ SH₀ B.α => values (Y.1 e) p) (y1 y)).trans ((LF e).sourceEquiv_values hα1 (y.1.1 e) p)
  gaugeF y := congrArg (fun Y : NeckData SF₀ SH₀ B.α => Y.2.1) (y1 y)
  neckH y e p p' hp := by
    obtain rfl := hp.eq_point (LH e)
    exact (congrArg (fun Y : NeckData SF₀ SH₀ B.α => values (Y.2.2.1 e) p) (y1 y)).trans ((LH e).sourceEquiv_values hα1 (y.1.2.2.1 e) p)
  gaugeH y := congrArg (fun Y : NeckData SF₀ SH₀ B.α => Y.2.2.2) (y1 y)
  sheet y i p hp := (congrArg (fun q => (B.source (m₀ i) c0 (𝔯₀ i) (h𝔯₀ i)).toFun q p) (y2 y i)).trans (hQ i (y.2.1 i) p hp)
  jump := y3


end Steklov.Realization.Analytic

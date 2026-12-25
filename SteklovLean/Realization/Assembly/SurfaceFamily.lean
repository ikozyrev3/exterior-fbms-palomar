module

public import SteklovLean.Realization.Analytic.NormTransport
public import SteklovLean.Realization.Analytic.ResidualPoints
public import SteklovLean.Realization.Analytic.SameSourcesPoints

@[expose] public section

/-! **Surfaces that depend on a parameter.** `SurfaceFamily` is one glued surface with its operator for every point of an arbitrary parameter space; nothing about the choice is assumed to be continuous. The statements of the
continuity of the operators and of the solutions, proved for the doublings in `DoublingMaps` and `DoublingSolutionContinuity`, hold for every such family. The changes of variables are described by `IsHeightTransport`, `IsDataTransport`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Holder Steklov.Realization.Analytic.Neck Steklov.Realization.Analytic.Interface Steklov.Realization.Analytic.Jets Steklov.Realization.Nonlinear
open Set Filter Metric Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_d3debb93_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- **One glued surface for every parameter `x`**, with the maps `Φ x i` of the sheets of the surface `o` to those of the surface `x`. -/
structure SurfaceFamily {X : Type*} (o : X) (EF EH I : Type) [Fintype EF] [Fintype EH] [Fintype I] (γ β : I → ℕ) {d : ℝ} (B : SheetBase d) (hα1 : (B.α : ℝ) ≤ 1) (c0 : ℝ) where
  m : X → ∀ i, SheetMarks (γ i) (β i) d
  SF : X → EF → ℝ
  SH : X → EH → ℝ
  hF : ∀ x e, neckDNThreshold ≤ SF x e
  hH : ∀ x e, neckDNThreshold ≤ SH x e
  𝔯 : X → ∀ _ : I, FilledCylinder (filledDoublingA d) → ℝ
  h𝔯 : ∀ x i, ∀ p ∈ sheetClosedDomain (sheetTau (m x i).tF) (mixAngle (m x i).θF (m x i).θH) (sheetHole B.R (m x i).tF), 0 ≤ 𝔯 x i p
  Φ : X → I → ℝ × ℝ → ℝ × ℝ
  moved : ∀ x i p, 𝔯 x i (cylinderMap (filledDoublingA d) (Φ x i) p) = 𝔯 o i p
  G : ∀ x, SurfaceCharts EF EH I fun i => (B.sheet (m x i)).T
  D : ∀ x, PieceDifferences (hF x) (hH x) (fun i => (B.sheet (m x i)).T) B.pos B.α B.δ c0 (𝔯 x) (h𝔯 x)
  reads : ∀ x, (D x).Reads hα1 (G x)

namespace SurfaceFamily
variable {X : Type*} {o : X} {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {hα1 : (B.α : ℝ) ≤ 1} {c0 : ℝ} (𝓕 : SurfaceFamily o EF EH I γ β B hα1 c0)

/-- The heights on the pieces of the surface `x`. -/
def Heights (x : X) : Type := BrokenHeights (𝓕.hF x) (𝓕.hH x) (fun i => (B.sheet (𝓕.m x i)).T) B.pos B.α B.δ
/-- The data on the pieces of the surface `x`. -/
def Data (x : X) : Type := BrokenData (fun i => (B.sheet (𝓕.m x i)).T) B.pos B.α B.δ c0 (𝓕.𝔯 x) (𝓕.h𝔯 x) (𝓕.SF x) (𝓕.SH x)

instance (x : X) : NormedAddCommGroup (𝓕.Heights x) := (inferInstance : NormedAddCommGroup (BrokenHeights (𝓕.hF x) (𝓕.hH x) (fun i => (B.sheet (𝓕.m x i)).T) B.pos B.α B.δ))
instance (x : X) : NormedSpace ℝ (𝓕.Heights x) := (inferInstance : NormedSpace ℝ (BrokenHeights (𝓕.hF x) (𝓕.hH x) (fun i => (B.sheet (𝓕.m x i)).T) B.pos B.α B.δ))
instance (x : X) : NormedAddCommGroup (𝓕.Data x) := (inferInstance : NormedAddCommGroup (BrokenData (fun i => (B.sheet (𝓕.m x i)).T) B.pos B.α B.δ c0 (𝓕.𝔯 x) (𝓕.h𝔯 x) (𝓕.SF x) (𝓕.SH x)))
instance (x : X) : NormedSpace ℝ (𝓕.Data x) := (inferInstance : NormedSpace ℝ (BrokenData (fun i => (B.sheet (𝓕.m x i)).T) B.pos B.α B.δ c0 (𝓕.𝔯 x) (𝓕.h𝔯 x) (𝓕.SF x) (𝓕.SH x)))

/-- `eX x`, `eY x` are the changes of variables from the surface `x` to the surface `o`. -/
structure IsTransport (eX : ∀ x, 𝓕.Heights x ≃L[ℝ] 𝓕.Heights o) (eY : ∀ x, 𝓕.Data x ≃L[ℝ] 𝓕.Data o) : Prop where
  height : ∀ x, IsHeightTransport (B := B) (m₀ := 𝓕.m o) (m := 𝓕.m x) (hF₀ := 𝓕.hF o) (hH₀ := 𝓕.hH o) (hF := 𝓕.hF x) (hH := 𝓕.hH x) (𝓕.Φ x) (eX x)
  data : ∀ x, IsDataTransport (B := B) (m₀ := 𝓕.m o) (m := 𝓕.m x) (𝔯₀ := 𝓕.𝔯 o) (𝔯 := 𝓕.𝔯 x) (h𝔯₀ := 𝓕.h𝔯 o) (h𝔯 := 𝓕.h𝔯 x) (𝓕.Φ x) (eY x)

/-- The necks of the surface `o` are longer than `4`, and all necks and sheets are linked with those of the surface `o`. -/
structure HasLinks : Prop where
  longF : ∀ e, 2 < 𝓕.SF o e
  longH : ∀ e, 2 < 𝓕.SH o e
  neckF : ∀ x e, ∃ k, NeckLink (𝓕.SF o e) (𝓕.SF x e) (neckStretch (𝓕.SF o e) (𝓕.SF x e)) k
  neckH : ∀ x e, ∃ k, NeckLink (𝓕.SH o e) (𝓕.SH x e) (neckStretch (𝓕.SH o e) (𝓕.SH x e)) k
  sheet : ∀ x i, ∃ C K, SheetLink B C K (𝓕.m o i) (𝓕.m x i) (𝓕.Φ x i)

/-- The conditions on the sheets of all surfaces of the family, the inverse radii at most `b`. -/
def AreAdmissible (C Λ0 b : ℝ) : Prop :=
  ∀ x, ∃ K r1 Kκ : I → ℝ, (∀ i, Kκ i ≤ b) ∧ ∀ i, (sheetOperatorData (fun i => (B.sheet (𝓕.m x i)).T) B.pos B.α B.δ c0 (𝓕.𝔯 x) (𝓕.h𝔯 x) i).Admissible C Λ0 (K i) (r1 i) (Kκ i)

/-- All surfaces of the family lie in the exterior of the ball. -/
def IsExterior : Prop := ∀ x, (𝓕.G x).IsExterior (𝓕.SF x) (𝓕.SH x) B.R

section maps
variable (χ : ForceProfileCutoff) (eF : EF × Bool ≃ Σ i, Fin (γ i)) (eH : EH × Bool ≃ Σ i, Fin (β i)) (flow : Phase × ℝ → Phase)

/-- `u` solves the projected equation on the surface `x`. -/
def IsSolution (x : X) (u : 𝓕.Heights x) : Prop := (𝓕.G x).Projected flow (𝓕.hF x) (𝓕.hH x) B.pos B.δ χ hα1 (𝓕.𝔯 x) u
/-- The graph of `u` has the exact free boundary on the surface `x`. -/
def IsFree (x : X) (u : 𝓕.Heights x) : Prop := (𝓕.G x).HasFreeBoundary (𝓕.hF x) (𝓕.hH x) B.pos B.δ flow u

/-- `y` is the glued operator of the surface `x` at `u`. -/
def IsImage (x : X) (u : 𝓕.Heights x) (y : 𝓕.Data x) : Prop := (𝓕.D x).IsGluedImage eF eH χ hα1 u y
/-- `y` is the remainder of lem:nonlinear at the height `u` on the surface `x`. -/
def IsRemainder (x : X) (u : 𝓕.Heights x) (y : 𝓕.Data x) : Prop :=
  SurfaceCharts.ReadsRemainder (T := fun i => (B.sheet (𝓕.m x i)).T) (SF := 𝓕.SF x) (SH := 𝓕.SH x) (R := B.R) (α := B.α) (𝓕.hF x) (𝓕.hH x) B.pos B.δ c0 (𝓕.𝔯 x) (𝓕.h𝔯 x) (𝓕.G x) flow u y
/-- `y` is the change of the mean curvature minus the prescribed sources at the height `u` on the surface `x`. -/
def IsCurvature (x : X) (u : 𝓕.Heights x) (y : 𝓕.Data x) : Prop :=
  SurfaceCharts.ReadsCurvature (T := fun i => (B.sheet (𝓕.m x i)).T) (SF := 𝓕.SF x) (SH := 𝓕.SH x) (R := B.R) (α := B.α) (𝓕.hF x) (𝓕.hH x) B.pos B.δ c0 (𝓕.𝔯 x) (𝓕.h𝔯 x) χ hα1 (𝓕.G x) flow u y

/-- `𝒜 x` is the glued operator with an inverse of norm at most `s`, `f x` the remainder of lem:nonlinear with the quadratic estimate `K` on the ball of radius `r`. -/
structure CurvatureMaps (s r K : ℝ) where
  𝒜 : ∀ x, 𝓕.Heights x ≃L[ℝ] 𝓕.Data x
  image : ∀ x u y, 𝓕.IsImage χ eF eH x u y ↔ 𝒜 x u = y
  inv : ∀ x y, ‖(𝒜 x).symm y‖ ≤ s * ‖y‖
  f : ∀ x, 𝓕.Heights x → 𝓕.Data x
  zero : ∀ x, f x 0 = 0
  remainder : ∀ x u, ‖u‖ ≤ r → 𝓕.IsRemainder flow x u (f x u)
  quad : ∀ x, QuadraticMap r K (f x)

/-- The operators of all surfaces of the family. -/
def HasOperators (s : ℝ) : Prop :=
  ∀ x, ∃ 𝒜 : 𝓕.Heights x ≃L[ℝ] 𝓕.Data x, (∀ u y, 𝓕.IsImage χ eF eH x u y ↔ 𝒜 u = y) ∧ ∀ y, ‖𝒜.symm y‖ ≤ s * ‖y‖
/-- The remainder maps of lem:nonlinear for all surfaces of the family. -/
def HasRemainders (r K : ℝ) : Prop := ∀ x, (𝓕.G x).HasRemainder (α := B.α) (𝓕.hF x) (𝓕.hH x) B.pos B.δ c0 (𝓕.𝔯 x) (𝓕.h𝔯 x) flow r K

variable {𝓕 χ eF eH flow}
theorem exists_maps {s r K : ℝ} (h : 𝓕.HasOperators χ eF eH s) (h' : 𝓕.HasRemainders flow r K) : Nonempty (𝓕.CurvatureMaps χ eF eH flow s r K) := by
  have h2 : ∀ x, ∃ f : 𝓕.Heights x → 𝓕.Data x, f 0 = 0 ∧ (∀ u, ‖u‖ ≤ r → 𝓕.IsRemainder flow x u (f u)) ∧ QuadraticMap r K f := h'
  choose 𝒜 im inv using h
  choose f f0 rd q using h2
  exact ⟨⟨𝒜, im, inv, f, f0, rd, q⟩⟩

variable {s r K : ℝ}
theorem CurvatureMaps.reads (m : 𝓕.CurvatureMaps χ eF eH flow s r K) (x : X) {u : 𝓕.Heights x} (hu : ‖u‖ ≤ r) :
    𝓕.IsCurvature χ flow x u (m.𝒜 x u + m.f x u) :=
  SurfaceCharts.readsCurvature _ (𝓕.reads x) ((m.image x u _).mpr rfl) (m.remainder x u hu)

theorem CurvatureMaps.linear_part (m : 𝓕.CurvatureMaps χ eF eH flow s r K) (x : X) {u w : 𝓕.Heights x} (hu : ‖u‖ ≤ r) (hw : ‖w‖ ≤ r) :
    ((m.𝒜 x u + m.f x u) - (m.𝒜 x w + m.f x w)).1.2.1 = (m.𝒜 x u - m.𝒜 x w).1.2.1 ∧ ((m.𝒜 x u + m.f x u) - (m.𝒜 x w + m.f x w)).1.2.2.2 = (m.𝒜 x u - m.𝒜 x w).1.2.2.2 ∧
      ((m.𝒜 x u + m.f x u) - (m.𝒜 x w + m.f x w)).2.2 = (m.𝒜 x u - m.𝒜 x w).2.2 := by
  have a := m.remainder x u hu
  have c := m.remainder x w hw
  refine ⟨?_, ?_, ?_⟩
  · change ((m.𝒜 x u).1.2.1 + (m.f x u).1.2.1) - ((m.𝒜 x w).1.2.1 + (m.f x w).1.2.1) = (m.𝒜 x u).1.2.1 - (m.𝒜 x w).1.2.1
    rw [a.gaugeF, c.gaugeF, add_zero, add_zero]
  · change ((m.𝒜 x u).1.2.2.2 + (m.f x u).1.2.2.2) - ((m.𝒜 x w).1.2.2.2 + (m.f x w).1.2.2.2) = (m.𝒜 x u).1.2.2.2 - (m.𝒜 x w).1.2.2.2
    rw [a.gaugeH, c.gaugeH, add_zero, add_zero]
  · change ((m.𝒜 x u).2.2 + (m.f x u).2.2) - ((m.𝒜 x w).2.2 + (m.f x w).2.2) = (m.𝒜 x u).2.2 - (m.𝒜 x w).2.2
    rw [a.jumps, c.jumps, add_zero, add_zero]

theorem CurvatureMaps.linear_zero (m : 𝓕.CurvatureMaps χ eF eH flow s r K) (x : X) {u : 𝓕.Heights x} (hu : ‖u‖ ≤ r) (sol : 𝓕.IsSolution χ flow x u) : (m.𝒜 x u).1.2.1 = 0 ∧ (m.𝒜 x u).1.2.2.2 = 0 := by
  have h := m.reads x hu
  have c := m.remainder x u hu
  have a1 : (m.𝒜 x u).1.2.1 = (m.𝒜 x u).1.2.1 + (m.f x u).1.2.1 := (add_zero _).symm.trans (congrArg ((m.𝒜 x u).1.2.1 + ·) c.gaugeF.symm)
  have a2 : (m.𝒜 x u).1.2.2.2 = (m.𝒜 x u).1.2.2.2 + (m.f x u).1.2.2.2 := (add_zero _).symm.trans (congrArg ((m.𝒜 x u).1.2.2.2 + ·) c.gaugeH.symm)
  exact ⟨a1.trans (h.gaugeF.trans (funext sol.gaugeF)), a2.trans (h.gaugeH.trans (funext sol.gaugeH))⟩

end maps

/-- The transported operator. -/
def conj (𝒜 : ∀ x, 𝓕.Heights x →L[ℝ] 𝓕.Data x) (eX : ∀ x, 𝓕.Heights x ≃L[ℝ] 𝓕.Heights o) (eY : ∀ x, 𝓕.Data x ≃L[ℝ] 𝓕.Data o) (x : X) : 𝓕.Heights o →L[ℝ] 𝓕.Data o :=
  ((eY x).toContinuousLinearMap.comp (𝒜 x)).comp (eX x).symm.toContinuousLinearMap

section topology
variable [TopologicalSpace X]

/-- The changes of variables of all surfaces of the family, with norms at most `M`, for which the transported operators are continuous in the parameter. -/
structure Transports (𝒜 : ∀ x, 𝓕.Heights x ≃L[ℝ] 𝓕.Data x) (M : ℝ) where
  eX : ∀ x, 𝓕.Heights x ≃L[ℝ] 𝓕.Heights o
  eY : ∀ x, 𝓕.Data x ≃L[ℝ] 𝓕.Data o
  is : 𝓕.IsTransport eX eY
  n1 : ∀ x u, ‖eX x u‖ ≤ M * ‖u‖
  n2 : ∀ x u, ‖(eX x).symm u‖ ≤ M * ‖u‖
  n3 : ∀ x y, ‖eY x y‖ ≤ M * ‖y‖
  n4 : ∀ x y, ‖(eY x).symm y‖ ≤ M * ‖y‖
  cont : Continuous (𝓕.conj (fun x => (𝒜 x : 𝓕.Heights x →L[ℝ] 𝓕.Data x)) eX eY)

variable (χ : ForceProfileCutoff) (eF : EF × Bool ≃ Σ i, Fin (γ i)) (eH : EH × Bool ≃ Σ i, Fin (β i)) (flow : Phase × ℝ → Phase)
/-- **The operators of the family are continuous in the parameter.** -/
def Transport (M : ℝ) : Prop :=
  ∀ 𝒜 : ∀ x, BrokenHeights (𝓕.hF x) (𝓕.hH x) (fun i => (B.sheet (𝓕.m x i)).T) B.pos B.α B.δ →L[ℝ] BrokenData (fun i => (B.sheet (𝓕.m x i)).T) B.pos B.α B.δ c0 (𝓕.𝔯 x) (𝓕.h𝔯 x) (𝓕.SF x) (𝓕.SH x), (∀ x u, 𝓕.IsImage χ eF eH x u (𝒜 x u)) →
    HasContinuousTransport (B := B) (m₀ := 𝓕.m o) (m := 𝓕.m) (𝓕.hF o) (𝓕.hH o) (𝓕.h𝔯 o) 𝓕.Φ 𝒜 M

/-- The limits of the curvature on all necks and sheets, for one height moved to all surfaces. -/
structure HasCurvatureLimits (η : ℝ) (x₀ : X) : Prop where
  neckF : ∀ e, NeckLimit flow η (𝓕.SF o e) (fun x => 𝓕.SF x e) (fun x => (𝓕.G x).aF e) (fun x => (𝓕.G x).placedF e) {φ | |φ| ≤ 6} univ x₀
  neckH : ∀ e, NeckLimit flow η (𝓕.SH o e) (fun x => 𝓕.SH x e) (fun x => (𝓕.G x).aH e) (fun x => (𝓕.G x).placedH e) {φ | |φ| < Real.pi / 2} {φ | |φ| < Real.pi / 2} x₀
  sheet : ∀ i, SheetLimit flow η (fun x => (𝓕.G x).X i) (fun x => 𝓕.Φ x i) {p | filledDoublingA d < p.1 ∧ p ∈ (B.sheet (𝓕.m o i)).closed} x₀

/-- The data of the surface `o` tend to zero at all inner points of the necks and of the sheets. -/
structure PointsTendToZero {J : Type*} (l : Filter J) (y : J → 𝓕.Data o) : Prop where
  neckF : ∀ e (p : Icc (-𝓕.SF o e) (𝓕.SF o e)), |p.1| < 𝓕.SF o e → ∀ φ : ℝ, Tendsto (fun j => values ((y j).1.1 e) (p, (φ : AddCircle (2 * Real.pi)))) l (𝓝 0)
  neckH : ∀ e (p : HalfAngularCylinder (𝓕.SH o e)), |p.1.1| < 𝓕.SH o e → |p.2.1| < Real.pi / 2 → Tendsto (fun j => values ((y j).1.2.2.1 e) p) l (𝓝 0)
  sheet : ∀ i p, filledDoublingA d < p.1 → (∀ j, sheetHole B.R (𝓕.m o i).tF j < holeDist (sheetTau (𝓕.m o i).tF j) (mixAngle (𝓕.m o i).θF (𝓕.m o i).θH j) p) →
    Tendsto (fun j => (B.source (𝓕.m o i) c0 (𝓕.𝔯 o i) (𝓕.h𝔯 o i)).toFun ((y j).2.1 i) (sheetJetPoint (filledDoublingA d) p)) l (𝓝 0)

variable {𝓕 χ eF eH flow}
/-- The transport of the operators in the norms of the family. -/
theorem Transport.norm {M : ℝ} (h : 𝓕.Transport χ eF eH M) : NormTransports (A := 𝓕.Heights) (B := 𝓕.Data) (A₀ := 𝓕.Heights o) (B₀ := 𝓕.Data o) (𝓕.IsImage χ eF eH)
    (fun x => IsHeightTransport (B := B) (m₀ := 𝓕.m o) (m := 𝓕.m x) (hF₀ := 𝓕.hF o) (hH₀ := 𝓕.hH o) (hF := 𝓕.hF x) (hH := 𝓕.hH x) (𝓕.Φ x))
    (fun x => IsDataTransport (B := B) (m₀ := 𝓕.m o) (m := 𝓕.m x) (𝔯₀ := 𝓕.𝔯 o) (𝔯 := 𝓕.𝔯 x) (h𝔯₀ := 𝓕.h𝔯 o) (h𝔯 := 𝓕.h𝔯 x) (𝓕.Φ x)) M :=
  normTransports_of_continuous (B := B) (m₀ := 𝓕.m o) (m := 𝓕.m) (hF₀ := 𝓕.hF o) (hH₀ := 𝓕.hH o) (hF := 𝓕.hF) (hH := 𝓕.hH) (𝔯₀ := 𝓕.𝔯 o) (𝔯 := 𝓕.𝔯) (h𝔯₀ := 𝓕.h𝔯 o) (h𝔯 := 𝓕.h𝔯) (Φ := 𝓕.Φ) (𝓕.IsImage χ eF eH) h
theorem Transport.exists_transports {A : ∀ x, 𝓕.Heights x ≃L[ℝ] 𝓕.Data x} (hA : ∀ x u, 𝓕.IsImage χ eF eH x u (A x u)) {M : ℝ} (h : 𝓕.Transport χ eF eH M) : Nonempty (𝓕.Transports A M) := by
  obtain ⟨eX, eY, ⟨h1, h2⟩, ⟨n1, n2, n3, n4⟩, c⟩ := Transport.norm h (fun x => (A x : 𝓕.Heights x →L[ℝ] 𝓕.Data x)) hA
  exact ⟨⟨eX, eY, ⟨h1, h2⟩, n1, n2, n3, n4, c⟩⟩

omit [TopologicalSpace X] in
/-- The values of a height of norm less than `η / 2` are less than `η` on the sheets. -/
theorem sheet_value_lt (hδ : 0 ≤ B.δ) (x : X) (u : 𝓕.Heights x) {η : ℝ} (hu : 2 * ‖u‖ < η) (i : I) {p : ℝ × ℝ} (hp : p ∈ (B.sheet (𝓕.m x i)).closed) : |(B.sheet (𝓕.m x i)).toFun (u.2 i) p| < η := by
  have n : ‖u.2 i‖ ≤ ‖u‖ := (norm_le_pi_norm u.2 i).trans (norm_snd_le u)
  obtain ⟨m, m1, m2⟩ := exists_between (show ‖u.2 i‖ < η / 2 by linarith)
  have h := SheetHeightBound.value_le ((B.sheet (𝓕.m x i)).bound_of_lt m1) ((B.sheet (𝓕.m x i)).isHeight (u.2 i)).periodic (B.sheet (𝓕.m x i)).hole_pos hp
  have a : (0 : ℝ) ≤ p.1 := (filledDoublingA_nonneg B.le_half).trans hp.1
  have e : Real.exp (-B.δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have m0 : 0 ≤ m := (norm_nonneg _).trans m1.le
  refine h.trans_lt ?_
  change (1 + Real.exp (-B.δ * p.1)) * m < η
  nlinarith

variable {s r K : ℝ}
/-- **The moved residual of a solution tends to zero at the inner points.** -/
theorem CurvatureMaps.points (m : 𝓕.CurvatureMaps χ eF eH flow s r K) {M ρ η : ℝ} (hδ : 0 ≤ B.δ) (hM : 0 ≤ M) (t : 𝓕.Transports m.𝒜 M) (lk : 𝓕.HasLinks) {x₀ : X} (lim : 𝓕.HasCurvatureLimits flow η x₀) (ext : 𝓕.IsExterior)
    {u : ∀ x, 𝓕.Heights x} (hu : ∀ x, ‖u x‖ ≤ ρ) (hρ : ρ ≤ r) (hr : M * (M * ρ) ≤ r) (small : 2 * (M * ρ) < η) (sol : ∀ x, 𝓕.IsSolution χ flow x (u x)) (free : 𝓕.IsFree flow x₀ (u x₀)) :
    𝓕.PointsTendToZero (𝓝 x₀) fun x => t.eY x ((m.𝒜 x ((t.eX x).symm (t.eX x₀ (u x₀))) + m.f x ((t.eX x).symm (t.eX x₀ (u x₀)))) - (m.𝒜 x (u x) + m.f x (u x))) := by
  have n0 : ‖t.eX x₀ (u x₀)‖ ≤ M * ρ := (t.n1 x₀ _).trans (mul_le_mul_of_nonneg_left (hu x₀) hM)
  have nu (x) : ‖(t.eX x).symm (t.eX x₀ (u x₀))‖ ≤ r := ((t.n2 x _).trans (mul_le_mul_of_nonneg_left n0 hM)).trans hr
  have e0 : (t.eX x₀).symm (t.eX x₀ (u x₀)) = u x₀ := (t.eX x₀).symm_apply_apply _
  have hx (x : X) : MovedHeight (B := B) (m₀ := 𝓕.m o) (m := 𝓕.m x) (hF₀ := 𝓕.hF o) (hH₀ := 𝓕.hH o) (hF := 𝓕.hF x) (hH := 𝓕.hH x) (𝓕.Φ x) (t.eX x₀ (u x₀)) ((t.eX x).symm (t.eX x₀ (u x₀))) := by
    have h := (t.is.height x).moved ((t.eX x).symm (t.eX x₀ (u x₀)))
    rwa [(t.eX x).apply_symm_apply] at h
  have hd (x : X) := (t.is.data x).moved ((m.𝒜 x ((t.eX x).symm (t.eX x₀ (u x₀))) + m.f x ((t.eX x).symm (t.eX x₀ (u x₀)))) - (m.𝒜 x (u x) + m.f x (u x)))
  have hy (x : X) := SurfaceCharts.ReadsCurvature.sub_projected (m.reads x (nu x)) (m.reads x ((hu x).trans hρ)) (sol x)
  have p0 : (𝓕.G x₀).Projected flow (𝓕.hF x₀) (𝓕.hH x₀) B.pos B.δ χ hα1 (𝓕.𝔯 x₀) ((t.eX x₀).symm (t.eX x₀ (u x₀))) := by rw [e0]; exact sol x₀
  have f0 : (𝓕.G x₀).HasFreeBoundary (𝓕.hF x₀) (𝓕.hH x₀) B.pos B.δ flow ((t.eX x₀).symm (t.eX x₀ (u x₀))) := by rw [e0]; exact free
  have nn : ‖t.eX x₀ (u x₀)‖ < η := by linarith [norm_nonneg (t.eX x₀ (u x₀))]
  choose kF LF using lk.neckF
  choose kH LH using lk.neckH
  choose Cs Ks Ls using lk.sheet
  refine ⟨fun e p hp φ => ?_, fun e p hp hφ => ?_, fun i p h1 h2 => ?_⟩
  · exact residual_neckF (B := B) hx hd hy ext p0 f0 nn e (lk.longF e) (fun x => LF x e) (lim.neckF e) p hp φ
  · exact residual_neckH (B := B) hx hd hy ext p0 f0 nn e (lk.longH e) (fun x => LH x e) (lim.neckH e) p hp hφ
  · exact residual_sheet (B := B) hx hd hy ext p0 f0 i (fun p hp => sheet_value_lt hδ o _ (by linarith) i hp) (fun x => Ls x i) (fun x p => 𝓕.moved x i p) (lim.sheet i) p h1 h2

/-- **The gauges and the jumps of the moved residual tend to zero.** -/
theorem CurvatureMaps.linear_tendsto (m : 𝓕.CurvatureMaps χ eF eH flow s r K) {M : ℝ} (t : 𝓕.Transports m.𝒜 M) {u : ∀ x, 𝓕.Heights x} (hu : ∀ x, ‖u x‖ ≤ r) (sol : ∀ x, 𝓕.IsSolution χ flow x (u x))
    (jump : ∀ x, (m.𝒜 x (u x)).2.2 = 0) (x₀ : X) (hw : ∀ x, ‖(t.eX x).symm (t.eX x₀ (u x₀))‖ ≤ r) {y : ∀ x, 𝓕.Data x}
    (hy : ∀ x, y x = (m.𝒜 x ((t.eX x).symm (t.eX x₀ (u x₀))) + m.f x ((t.eX x).symm (t.eX x₀ (u x₀)))) - (m.𝒜 x (u x) + m.f x (u x))) :
    Tendsto (fun x => (t.eY x (y x)).1.2.1) (𝓝 x₀) (𝓝 0) ∧ Tendsto (fun x => (t.eY x (y x)).1.2.2.2) (𝓝 x₀) (𝓝 0) ∧ Tendsto (fun x => (t.eY x (y x)).2.2) (𝓝 x₀) (𝓝 0) := by
  have lim : Tendsto (fun x => t.eY x (m.𝒜 x ((t.eX x).symm (t.eX x₀ (u x₀))))) (𝓝 x₀) (𝓝 (t.eY x₀ (m.𝒜 x₀ (u x₀)))) := by
    have h := ((ContinuousLinearMap.apply ℝ (𝓕.Data o) (t.eX x₀ (u x₀))).continuous.tendsto _).comp (t.cont.tendsto x₀)
    have e : 𝓕.conj (fun x => (m.𝒜 x : 𝓕.Heights x →L[ℝ] 𝓕.Data x)) t.eX t.eY x₀ (t.eX x₀ (u x₀)) = t.eY x₀ (m.𝒜 x₀ (u x₀)) :=
      congrArg (fun z => t.eY x₀ (m.𝒜 x₀ z)) ((t.eX x₀).symm_apply_apply (u x₀))
    exact h.trans_eq (congrArg 𝓝 e)
  have z (x) := m.linear_zero x (hu x) (sol x)
  have p (x) := m.linear_part x (hw x) (hu x)
  refine ⟨?_, ?_, ?_⟩
  · have h := ((continuous_fst.comp (continuous_snd.comp continuous_fst)).tendsto _).comp lim
    refine (h.congr fun x => ?_).trans_eq (congrArg 𝓝 (((t.is.data x₀).gaugeF _).trans (z x₀).1))
    refine ((t.is.data x).gaugeF _).trans (Eq.trans ?_ ((t.is.data x).gaugeF _).symm)
    rw [hy x]
    exact ((p x).1.trans ((congrArg (_ - ·) (z x).1).trans (sub_zero _))).symm
  · have h := ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).tendsto _).comp lim
    refine (h.congr fun x => ?_).trans_eq (congrArg 𝓝 (((t.is.data x₀).gaugeH _).trans (z x₀).2))
    refine ((t.is.data x).gaugeH _).trans (Eq.trans ?_ ((t.is.data x).gaugeH _).symm)
    rw [hy x]
    exact ((p x).2.1.trans ((congrArg (_ - ·) (z x).2).trans (sub_zero _))).symm
  · have h := ((continuous_snd.comp continuous_snd).tendsto _).comp lim
    refine (h.congr fun x => ?_).trans_eq (congrArg 𝓝 (((t.is.data x₀).jump _).trans (jump x₀)))
    refine ((t.is.data x).jump _).trans (Eq.trans ?_ ((t.is.data x).jump _).symm)
    rw [hy x]
    exact ((p x).2.2.trans ((congrArg (_ - ·) (jump x)).trans (sub_zero _))).symm
end topology
end SurfaceFamily


end SteklovLean.Realization.Assembly

module

public import SteklovLean.Realization.Analytic.BrokenExponentTransport
public import SteklovLean.Realization.Analytic.DoublingMaps
public import SteklovLean.Realization.Analytic.SolutionStability
public import SteklovLean.Realization.Assembly.SurfaceFamily

@[expose] public section

/-! **The solution of the projected equation is continuous in the parameter**, for an arbitrary family of surfaces. The family is considered in the spaces of two exponents `α < β`. If the solutions are small in the spaces of the exponent `β`, then, moved to a
fixed surface, they are continuous in the parameter in the norm of the exponent `α`, and so are their amplitudes. This is the argument of `DoublingPair` for any parameter space. -/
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
local instance localInstance_e5a1d119_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- **One family of surfaces in the spaces of two exponents**: `high` with the exponent and the weight of `B`, and the operators of the same surfaces for the exponent `α`, the weight `δ`, the radii `κ` and the matrices `Q`. -/
structure SurfacePair {X : Type*} (o : X) (EF EH I : Type) [Fintype EF] [Fintype EH] [Fintype I] (γ β : I → ℕ) {d : ℝ} (B : SheetBase d) (hβ1 : (B.α : ℝ) ≤ 1) (c0 : ℝ) (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (δ : ℝ) where
  high : SurfaceFamily o EF EH I γ β B hβ1 c0
  κ : X → ∀ i, Fin (γ i) ⊕ Fin (β i) → ℝ
  Q : X → ∀ i, (Fin (γ i) ⊕ Fin (β i) → ℝ) ≃L[ℝ] (Fin (γ i) ⊕ Fin (β i) → ℝ)
  D : ∀ x, PieceDifferences (high.hF x) (high.hH x) (reradius (fun i => (B.sheet (high.m x i)).T) (κ x) (Q x)) B.pos α δ c0 (high.𝔯 x) (high.h𝔯 x)
  reads : ∀ x, (D x).Reads hα1 ((high.G x).reradius (κ x) (Q x))

namespace SurfacePair
variable {X : Type*} {o : X} {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {γ β : I → ℕ} {d : ℝ} {B : SheetBase d} {hβ1 : (B.α : ℝ) ≤ 1} {c0 : ℝ} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {δ : ℝ}

/-- The family for the smaller exponent. -/
def low (𝓠 : SurfacePair o EF EH I γ β B hβ1 c0 α hα1 δ) : SurfaceFamily o EF EH I γ β (reBase B α δ) hα1 c0 where
  m := fun x => reMarks (𝓠.high.m x) (𝓠.κ x) (𝓠.Q x)
  SF := 𝓠.high.SF
  SH := 𝓠.high.SH
  hF := 𝓠.high.hF
  hH := 𝓠.high.hH
  𝔯 := 𝓠.high.𝔯
  h𝔯 := 𝓠.high.h𝔯
  Φ := 𝓠.high.Φ
  moved := 𝓠.high.moved
  G := fun x => (𝓠.high.G x).reradius (𝓠.κ x) (𝓠.Q x)
  D := 𝓠.D
  reads := 𝓠.reads

variable (𝓠 : SurfacePair o EF EH I γ β B hβ1 c0 α hα1 δ)
/-- The heights `v` and `u` are the same functions on the surface `x`. -/
def Same (x : X) (v : 𝓠.low.Heights x) (u : 𝓠.high.Heights x) : Prop :=
  SameHeights (T := fun i => (B.sheet (𝓠.high.m x i)).T) (κ' := 𝓠.κ x) (G' := 𝓠.Q x) (hR := B.pos) (hF := 𝓠.high.hF x) (hH := 𝓠.high.hH x) (α := α) (β := B.α) (δ := δ) (δ' := B.δ) v u

/-- The data `y` and `w` have the same sources on the surface `x`. -/
def SameData (x : X) (y : 𝓠.low.Data x) (w : 𝓠.high.Data x) : Prop :=
  SameSources (T := fun i => (B.sheet (𝓠.high.m x i)).T) (κ' := 𝓠.κ x) (G' := 𝓠.Q x) (hR := B.pos) (α := α) (β := B.α) (δ := δ) (δ' := B.δ) (c0 := c0) (𝔯 := 𝓠.high.𝔯 x) (h𝔯 := 𝓠.high.h𝔯 x) (SF := 𝓠.high.SF x) (SH := 𝓠.high.SH x) y w

variable {𝓠}
section transport
variable {eX : ∀ x, 𝓠.low.Heights x ≃L[ℝ] 𝓠.low.Heights o} {eY : ∀ x, 𝓠.low.Data x ≃L[ℝ] 𝓠.low.Data o} {eX' : ∀ x, 𝓠.high.Heights x ≃L[ℝ] 𝓠.high.Heights o} {eY' : ∀ x, 𝓠.high.Data x ≃L[ℝ] 𝓠.high.Data o}

theorem Same.transport (hαβ : α ≤ B.α) (t : 𝓠.low.IsTransport eX eY) (t' : 𝓠.high.IsTransport eX' eY') (lk : 𝓠.high.HasLinks) {x : X} {v : 𝓠.low.Heights x} {u : 𝓠.high.Heights x} (h : 𝓠.Same x v u) : 𝓠.Same o (eX x v) (eX' x u) := by
  choose kF LF using lk.neckF
  choose kH LH using lk.neckH
  exact SameHeights.transport (B := B) (α := α) (δ := δ) (m₀ := 𝓠.high.m o) (m := 𝓠.high.m x) (κ := 𝓠.κ x) (G := 𝓠.Q x) (κ₀ := 𝓠.κ o) (G₀ := 𝓠.Q o) hαβ (fun e => LF x e) (fun e => LH x e) (t.height x) (t'.height x) h

theorem Same.transport_symm (hαβ : α ≤ B.α) (t : 𝓠.low.IsTransport eX eY) (t' : 𝓠.high.IsTransport eX' eY') (lk : 𝓠.high.HasLinks) (inc : ∀ x, ∀ u : 𝓠.high.Heights x, ∃ v : 𝓠.low.Heights x, 𝓠.Same x v u)
    {v₀ : 𝓠.low.Heights o} {u₀ : 𝓠.high.Heights o} (h : 𝓠.Same o v₀ u₀) (x : X) : 𝓠.Same x ((eX x).symm v₀) ((eX' x).symm u₀) := by
  obtain ⟨v, hv⟩ := inc x ((eX' x).symm u₀)
  have a := hv.transport hαβ t t' lk
  rw [(eX' x).apply_symm_apply u₀] at a
  have e : eX x v = v₀ := SameHeights.unique a h
  have e' : (eX x).symm v₀ = v := by rw [← e, (eX x).symm_apply_apply]
  rw [e']
  exact hv

theorem SameData.transport (t : 𝓠.low.IsTransport eX eY) (t' : 𝓠.high.IsTransport eX' eY') (lk : 𝓠.high.HasLinks) {x : X} {y : 𝓠.low.Data x} {w : 𝓠.high.Data x} (h : 𝓠.SameData x y w) : 𝓠.SameData o (eY x y) (eY' x w) := by
  choose kF LF using lk.neckF
  choose kH LH using lk.neckH
  choose Cs Ks Ls using lk.sheet
  refine SameSources.transport (B := B) (α := α) (δ := δ) (m₀ := 𝓠.high.m o) (m := 𝓠.high.m x) (κ := 𝓠.κ x) (G := 𝓠.Q x) (κ₀ := 𝓠.κ o) (G₀ := 𝓠.Q o) (fun e => LF x e) (fun e => LH x e) (fun i p hp => ?_) (t.data x) (t'.data x) h
  obtain ⟨p, -, hp0, -, rfl, -⟩ := exists_lifts p p
  obtain ⟨s, f, H, hSh, -, hr⟩ := (Ls x i).exists_map
  have hp' (j) : sheetHole B.R (𝓠.high.m o i).tF j ≤ holeDist (sheetTau (𝓠.high.m o i).tF j) (mixAngle (𝓠.high.m o i).θF (𝓠.high.m o i).θH j) p := by
    rw [← centreDist_sheetJetPoint _ _ hp0]
    exact hp j
  have m := (Ls x i).mapsTo ⟨hp0, hp'⟩
  change cylinderMap (filledDoublingA d) (𝓠.high.Φ x i) (sheetJetPoint (filledDoublingA d) p) ∈ _
  rw [H.cylinderMap_apply hp0]
  exact fun j => (m.2 j).trans_eq (centreDist_sheetJetPoint _ _ m.1).symm
end transport

variable {χ : ForceProfileCutoff} {eF : EF × Bool ≃ Σ i, Fin (γ i)} {eH : EH × Bool ≃ Σ i, Fin (β i)} {flow : Phase × ℝ → Phase} {C Λ0 b C' Λ0' b' : ℝ}

/-- One height gives the same data in both families. -/
theorem Same.data (al : 𝓠.low.AreAdmissible C Λ0 b) (ah : 𝓠.high.AreAdmissible C' Λ0' b') {x : X} {v : 𝓠.low.Heights x} {u : 𝓠.high.Heights x} (h : 𝓠.Same x v u) {r : 𝓠.low.Data x} {r' : 𝓠.high.Data x}
    (hr : (𝓠.low.G x).ReadsEquation flow (𝓠.low.hF x) (𝓠.low.hH x) χ hα1 v r) (hr' : (𝓠.high.G x).ReadsEquation flow (𝓠.high.hF x) (𝓠.high.hH x) χ hβ1 u r') : 𝓠.SameData x r r' := by
  obtain ⟨K, r1, Kκ, -, a⟩ := al x
  obtain ⟨K', r1', Kκ', -, a'⟩ := ah x
  exact SameHeights.sameSources (hβ1 := hβ1) a a' (G := 𝓠.high.G x) h hr hr'

/-- The solutions for the larger exponent solve the equation in the smaller one, without jumps. -/
theorem Same.solution {s r K s' r' K' : ℝ} (mL : 𝓠.low.CurvatureMaps χ eF eH flow s r K) (mH : 𝓠.high.CurvatureMaps χ eF eH flow s' r' K') (ah : 𝓠.high.AreAdmissible C' Λ0' b') {x : X} {v : 𝓠.low.Heights x} {u : 𝓠.high.Heights x} (h : 𝓠.Same x v u)
    (hu : 𝓠.high.IsSolution χ flow x u) (j : (mH.𝒜 x u).2.2 = 0) : 𝓠.low.IsSolution χ flow x v ∧ (mL.𝒜 x v).2.2 = 0 := by
  obtain ⟨K, r1, Kκ, -, a⟩ := ah x
  constructor
  · exact SameHeights.projected (hβ1 := hβ1) (G := 𝓠.high.G x) h hu fun i p h1 h2 => ((a i).scale_pos (SheetOperatorData.mem_domain (O := ⟨B.sheet (𝓠.high.m x i), c0, 𝓠.high.𝔯 x i, 𝓠.high.h𝔯 x i⟩) ⟨h1.le, fun j => (h2.2 j).le⟩)).ne'
  · exact SameHeights.jumps_zero (hβ1 := hβ1) (G := 𝓠.high.G x) h (𝓠.low.reads x) (𝓠.high.reads x) ((mL.image x v _).mpr rfl) ((mH.image x u _).mpr rfl) j

/-- **The inclusion of the spaces of the larger exponent.** `b` bounds the inverse radii of both norms. -/
theorem exists_same (hα : 0 < (α : ℝ)) (hαβ : α ≤ B.α) (hδ : 0 ≤ δ) (hδδ : δ ≤ B.δ) (hδ1 : B.δ ≤ 1) (hT : 0 ≤ filledDoublingT d + 12) (al : 𝓠.low.AreAdmissible C Λ0 b) (ah : 𝓠.high.AreAdmissible C' Λ0' b) (hb : 1 ≤ b) (x : X) (u : 𝓠.high.Heights x) :
    ∃ v : 𝓠.low.Heights x, 𝓠.Same x v u ∧ ‖v‖ ≤ 26738688000 * b ^ 4 * (48 * (2 * ‖u‖)) := by
  obtain ⟨K, r1, k, hk, a⟩ := al x
  obtain ⟨K', r1', k', hk', a'⟩ := ah x
  have inv {t : ℝ} (h0 : 0 < t) (h : t⁻¹ ≤ b) : 1 / b ≤ t := by
    rw [one_div]; exact inv_le_of_inv_le₀ h0 h
  have w (i : I) := SheetOperatorData.Admissible.pieces (a i)
  have w' (i : I) := SheetOperatorData.Admissible.pieces (a' i)
  exact exists_sameHeights (T := fun i => (B.sheet (𝓠.high.m x i)).T) (hF := 𝓠.high.hF x) (hH := 𝓠.high.hH x) (hR := B.pos) (𝓠.κ x) (𝓠.Q x) hα hαβ hβ1 hδ hδδ hδ1 hb w' w
    (fun i j => inv (((w' i).hole_pos j).trans ((a' i).radii.above j)) (((a' i).radii.inv_le j).trans (hk' i))) (fun i j => inv (((w i).hole_pos j).trans ((a i).radii.above j)) (((a i).radii.inv_le j).trans (hk i))) (fun _ => hT) u

section topology
/-- **Norm convergence from the larger exponent.** -/
theorem tendsto_data (hαβ : α < B.α) (hδ : 0 ≤ δ) (hδδ : δ < B.δ) (hc0 : 0 < c0) (al : 𝓠.low.AreAdmissible C Λ0 b) {J : Type*} {l : Filter J} {y : J → 𝓠.low.Data o} {w : J → 𝓠.high.Data o} (same : ∀ j, 𝓠.SameData o (y j) (w j)) {R : ℝ}
    (bd : ∀ᶠ j in l, ‖w j‖ ≤ R) (hR : 0 ≤ R) (pts : 𝓠.high.PointsTendToZero l w) (gF : Tendsto (fun j => (y j).1.2.1) l (𝓝 0)) (gH : Tendsto (fun j => (y j).1.2.2.2) l (𝓝 0)) (jp : Tendsto (fun j => (y j).2.2) l (𝓝 0)) : Tendsto y l (𝓝 0) := by
  obtain ⟨K, r1, Kκ, -, a⟩ := al o
  refine tendsto_data_zero_of_points (T := fun i => (B.sheet (𝓠.high.m o i)).T) (κ' := 𝓠.κ o) (G' := 𝓠.Q o) (hR := B.pos) (𝔯 := 𝓠.high.𝔯 o) (h𝔯 := 𝓠.high.h𝔯 o) (α := α) (β := B.α) (δ := δ) (δ' := B.δ) (c0 := c0)
    (NNReal.coe_lt_coe.mpr hαβ) hδ hδδ hc0 hR (fun e => neckDN_pos (𝓠.high.hF _ e)) (fun e => neckDN_pos (𝓠.high.hH _ e)) a (v := w) (Eventually.of_forall same) bd (fun e p hp φ => ?_) (fun e p hp hφ => ?_) (fun i p h1 h2 => ?_) gF gH jp
  · exact (pts.neckF e p hp φ).congr fun j => ((same j).neckF e _).symm
  · exact (pts.neckH e p hp hφ).congr fun j => ((same j).neckH e _).symm
  · exact (pts.sheet i p h1 h2).congr fun j => ((same j).sheet i _ fun k => (h2 k).le.trans_eq (centreDist_sheetJetPoint _ _ h1.le).symm).symm

variable [TopologicalSpace X]
/-- **The moved solutions are continuous in the parameter.** -/
theorem continuous_solution (hαβ : α < B.α) (hδ : 0 ≤ δ) (hδδ : δ < B.δ) (hc0 : 0 < c0) {s r K M ρ s' r' K' M' ρ' η : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (hM : 0 ≤ M) (hK' : 0 ≤ K') (hM' : 0 ≤ M')
    (mL : 𝓠.low.CurvatureMaps χ eF eH flow s r K) (mH : 𝓠.high.CurvatureMaps χ eF eH flow s' r' K') (tL : 𝓠.low.Transports mL.𝒜 M) (tH : 𝓠.high.Transports mH.𝒜 M') (lk : 𝓠.high.HasLinks) (lim : ∀ x₀, 𝓠.high.HasCurvatureLimits flow η x₀) (ext : 𝓠.high.IsExterior)
    (al : 𝓠.low.AreAdmissible C Λ0 b) (ah : 𝓠.high.AreAdmissible C' Λ0' b') (inc : ∀ x, ∀ u : 𝓠.high.Heights x, ∃ v : 𝓠.low.Heights x, 𝓠.Same x v u) {v : ∀ x, 𝓠.low.Heights x} {u : ∀ x, 𝓠.high.Heights x} (same : ∀ x, 𝓠.Same x (v x) (u x))
    (hv : ∀ x, ‖v x‖ ≤ ρ) (hu : ∀ x, ‖u x‖ ≤ ρ') (solv : ∀ x, 𝓠.low.IsSolution χ flow x (v x)) (solu : ∀ x, 𝓠.high.IsSolution χ flow x (u x)) (jump : ∀ x, (mL.𝒜 x (v x)).2.2 = 0) (free : ∀ x, 𝓠.high.IsFree flow x (u x))
    (hρ : ρ ≤ r) (hr : M * (M * ρ) ≤ r) (sm : 2 * s * K * (M * (M * ρ) + ρ) ≤ 1) (hρ' : ρ' ≤ r') (hr' : M' * (M' * ρ') ≤ r') (small : 2 * (M' * ρ') < η) : Continuous fun x => tL.eX x (v x) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  have n0 : ‖tL.eX x₀ (v x₀)‖ ≤ M * ρ := (tL.n1 x₀ _).trans (mul_le_mul_of_nonneg_left (hv x₀) hM)
  have n0' : ‖tH.eX x₀ (u x₀)‖ ≤ M' * ρ' := (tH.n1 x₀ _).trans (mul_le_mul_of_nonneg_left (hu x₀) hM')
  have nl (x) : ‖(tL.eX x).symm (tL.eX x₀ (v x₀))‖ ≤ r := ((tL.n2 x _).trans (mul_le_mul_of_nonneg_left n0 hM)).trans hr
  have nh (x) : ‖(tH.eX x).symm (tH.eX x₀ (u x₀))‖ ≤ r' := ((tH.n2 x _).trans (mul_le_mul_of_nonneg_left n0' hM')).trans hr'
  have moved := ((same x₀).transport hαβ.le tL.is tH.is lk).transport_symm hαβ.le tL.is tH.is lk inc
  let y : ∀ x, 𝓠.low.Data x := fun x => (mL.𝒜 x ((tL.eX x).symm (tL.eX x₀ (v x₀))) + mL.f x ((tL.eX x).symm (tL.eX x₀ (v x₀)))) - (mL.𝒜 x (v x) + mL.f x (v x))
  let w : ∀ x, 𝓠.high.Data x := fun x => (mH.𝒜 x ((tH.eX x).symm (tH.eX x₀ (u x₀))) + mH.f x ((tH.eX x).symm (tH.eX x₀ (u x₀)))) - (mH.𝒜 x (u x) + mH.f x (u x))
  have sd (x) : 𝓠.SameData x (y x) (w x) := (moved x).data al ah (SurfaceCharts.ReadsCurvature.sub_projected (mL.reads x (nl x)) (mL.reads x ((hv x).trans hρ)) (solv x)) (SurfaceCharts.ReadsCurvature.sub_projected (mH.reads x (nh x)) (mH.reads x ((hu x).trans hρ')) (solu x))
  have pts : 𝓠.high.PointsTendToZero (𝓝 x₀) fun x => tH.eY x (w x) := mH.points (hδ.trans hδδ.le) hM' tH lk (lim x₀) ext hu hρ' hr' small solu (free x₀)
  have cb := (tH.cont.norm.tendsto x₀).eventually (eventually_le_nhds (lt_add_one _))
  have N0 : 0 ≤ ‖𝓠.high.conj (fun x => (mH.𝒜 x : 𝓠.high.Heights x →L[ℝ] 𝓠.high.Data x)) tH.eX tH.eY x₀‖ + 1 := by positivity
  have bd := eventually_bounded_residual (fun x => (mH.𝒜 x : 𝓠.high.Heights x →L[ℝ] 𝓠.high.Data x)) hK' hM' N0 mH.quad tH.eX tH.eY tH.n1 tH.n3 cb (fun x => (hu x).trans hρ') nh
  have r0 : 0 ≤ r' := (norm_nonneg _).trans (nh x₀)
  obtain ⟨g1, g2, g3⟩ := mL.linear_tendsto tL (fun x => (hv x).trans hρ) solv jump x₀ nl (y := y) fun x => rfl
  have res : Tendsto (fun x => tL.eY x (y x)) (𝓝 x₀) (𝓝 0) := tendsto_data hαβ hδ hδδ hc0 al (fun x => (sd x).transport tL.is tH.is lk) bd (by positivity) pts g1 g2 g3
  exact tendsto_of_residual mL.𝒜 hs hK hM mL.inv mL.quad tL.eX tL.eY tL.n1 tL.n2 tL.n4 hv hρ ((mul_le_mul_of_nonneg_left n0 hM).trans hr) ((mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left n0 hM) ρ) (by positivity)).trans sm) res

variable (𝓠 χ eF eH flow)
/-- **A continuous family of solutions.** `u x` solves the projected equation on the surface `x` in the space of the larger exponent, without jumps at the cuts, with the exact free boundary, `‖u x‖ ≤ R`. `v x` is the same function in the space of the smaller exponent; moved to the
surface `o` it is continuous in `x`, and so are the amplitudes. -/
structure IsContinuousSolution (R : ℝ) (u : ∀ x, 𝓠.high.Heights x) (v : ∀ x, 𝓠.low.Heights x) : Prop where
  bound : ∀ x, ‖u x‖ ≤ R
  solution : ∀ x, 𝓠.high.IsSolution χ flow x (u x)
  jumps : ∀ x, ∃ y, 𝓠.high.IsImage χ eF eH x (u x) y ∧ y.2.2 = 0
  free : ∀ x, 𝓠.high.IsFree flow x (u x)
  same : ∀ x, 𝓠.Same x (v x) (u x)
  height : ∃ eX eY, 𝓠.low.IsTransport eX eY ∧ Continuous fun x => eX x (v x)
  zF : Continuous fun x => (u x).1.2.1
  zH : Continuous fun x => (u x).1.2.2.2

variable {𝓠 χ eF eH flow}
/-- **Given solutions are continuous.** The solutions `u` may be chosen in any way: only the bound, the equation, the absence of jumps and the free boundary are used. -/
theorem isContinuousSolution {R J M M' s s' r r' K K' η : ℝ} (hR : 0 ≤ R) (hJ : 26738688000 * b ^ 4 * (48 * 2) ≤ J) (hM : 0 ≤ M) (hM' : 0 ≤ M') (hs : 0 ≤ s) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hα : 0 < (α : ℝ)) (hαβ : α < B.α) (hδ : 0 ≤ δ) (hδδ : δ < B.δ) (hδ1 : B.δ ≤ 1) (hc0 : 0 < c0)
    (hT : 0 ≤ filledDoublingT d + 12) (hb : 1 ≤ b) (oL : 𝓠.low.HasOperators χ eF eH s) (rL : 𝓠.low.HasRemainders flow r K) (oH : 𝓠.high.HasOperators χ eF eH s') (rH : 𝓠.high.HasRemainders flow r' K') (tL : 𝓠.low.Transport χ eF eH M) (tH : 𝓠.high.Transport χ eF eH M') (lk : 𝓠.high.HasLinks)
    (lim : ∀ x₀, 𝓠.high.HasCurvatureLimits flow η x₀) (ext : 𝓠.high.IsExterior) (al : 𝓠.low.AreAdmissible C Λ0 b) (ah : 𝓠.high.AreAdmissible C' Λ0' b) {u : ∀ x, 𝓠.high.Heights x} (hu : ∀ x, ‖u x‖ ≤ R) (solu : ∀ x, 𝓠.high.IsSolution χ flow x (u x))
    (ju : ∀ x, ∃ y, 𝓠.high.IsImage χ eF eH x (u x) y ∧ y.2.2 = 0) (free : ∀ x, 𝓠.high.IsFree flow x (u x)) (n1 : R ≤ r') (e1 : J * R ≤ r) (e2 : M * (M * (J * R)) ≤ r) (e3 : 2 * s * K * (M * (M * (J * R)) + J * R) ≤ 1) (e4 : M' * (M' * R) ≤ r') (e5 : 2 * (M' * R) < η) :
    ∃ v, 𝓠.IsContinuousSolution χ eF eH flow R u v := by
  obtain ⟨mL⟩ := SurfaceFamily.exists_maps oL rL
  obtain ⟨mH⟩ := SurfaceFamily.exists_maps oH rH
  obtain ⟨tL⟩ := SurfaceFamily.Transport.exists_transports (A := mL.𝒜) (fun x v => (mL.image x v _).mpr rfl) tL
  obtain ⟨tH⟩ := SurfaceFamily.Transport.exists_transports (A := mH.𝒜) (fun x v => (mH.image x v _).mpr rfl) tH
  have ju' (x) : (mH.𝒜 x (u x)).2.2 = 0 := by
    obtain ⟨y, h1, h2⟩ := ju x
    rw [(mH.image x _ _).mp h1]
    exact h2
  have inc (x) (w : 𝓠.high.Heights x) := exists_same hα hαβ.le hδ hδδ.le hδ1 hT al ah hb x w
  choose v same hv using fun x => inc x (u x)
  have hv' (x) : ‖v x‖ ≤ J * R := by
    refine (hv x).trans (le_trans (le_of_eq ?_) (mul_le_mul hJ (hu x) (norm_nonneg _) ((by positivity : (0 : ℝ) ≤ 26738688000 * b ^ 4 * (48 * 2)).trans hJ)))
    ring
  have sv (x) := (same x).solution mL mH ah (solu x) (ju' x)
  have c := continuous_solution hαβ hδ hδδ hc0 hs hK hM hK' hM' mL mH tL tH lk lim ext al ah (fun x w => (inc x w).imp fun _ h => h.1) same hv' hu (fun x => (sv x).1) solu (fun x => (sv x).2) free e1 e2 e3 n1 e4 e5
  have z1 : Continuous fun x => (v x).1.2.1 := ((continuous_fst.comp (continuous_snd.comp continuous_fst)).comp c).congr fun x => (tL.is.height x).zF (v x)
  have z2 : Continuous fun x => (v x).1.2.2.2 := ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).comp c).congr fun x => (tL.is.height x).zH (v x)
  exact ⟨v, hu, solu, ju, free, same, ⟨tL.eX, tL.eY, tL.is, c⟩, z1.congr fun x => (same x).zF, z2.congr fun x => (same x).zH⟩
end topology
end SurfacePair


end SteklovLean.Realization.Assembly

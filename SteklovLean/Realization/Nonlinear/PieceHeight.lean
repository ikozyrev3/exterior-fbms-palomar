module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.UniformSpace.Dini
public import SteklovLean.Realization.Nonlinear.GenusZeroAtlas

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Pointwise
end SteklovLean.Pointwise

@[expose] public section

/-! **The global height**: heights on the necks and sheets, each in the normal of its chart, give one function on the surface; its local properties are those of the pieces, and at the cuts those of the glued height. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open scoped Pointwise
open SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_612938b7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
variable {M : Set ExteriorAmbient}

/-- Near its point the derivative of an edge chart is that of its extension. -/
theorem IsEdgeExtension.deriv_near {D : Set Pl} {w : Pl} {ρ : ℝ} {Y E : Pl → ExteriorAmbient} {x : Pl} (h : IsEdgeExtension D w ρ Y x E) (cv : Convex ℝ D) (fat : (_root_.interior D).Nonempty) : ∀ᶠ y in 𝓝[D] x, Y y = E y ∧ fderivWithin ℝ Y D y = fderiv ℝ E y := by
  have dE : ∀ᶠ y in 𝓝[D] x, ContDiffAt ℝ 2 E y := (h.smooth.eventually (by simp)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_eventually_nhdsWithin.mpr h.eq, h.eq, dE, self_mem_nhdsWithin] with y h1 h2 h3 h4
  refine ⟨h2, ?_⟩
  rw [Filter.EventuallyEq.fderivWithin_eq h1 h2]
  exact (h3.differentiableAt (by norm_num)).fderivWithin (uniqueDiffOn_convex cv fat y h4)

/-- The normal of an edge chart is that of the surface, up to sign. -/
theorem EdgeChart.normal_sign {D : Set Pl} {w : Pl} {ρ : ℝ} {Y : Pl → ExteriorAmbient} {x : Pl} (h : EdgeChart M D w ρ Y x) (hρ : 0 < ρ) (cv : Convex ℝ D) (fat : (_root_.interior D).Nonempty) {N : ExteriorAmbient} (n1 : ‖N‖ = 1) (hN : normalAt M (Y x) N) :
    ∃ s : ℝ, |s| = 1 ∧ N = s • unitCross (fderivWithin ℝ Y D x) := by
  obtain ⟨E, hE⟩ := h.extends_
  obtain ⟨e0, dE⟩ := (hE.deriv_near cv fat).self_of_nhdsWithin h.mem
  have uD := uniqueDiffOn_convex cv fat x h.mem
  have inj : Injective (fderiv ℝ E x) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have k := hE.lower v
    rw [hv, norm_zero] at k
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k hρ)
  have hd : HasFDerivWithinAt Y (fderiv ℝ E x) D x := (hE.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hE.eq e0
  have t : Tendsto Y (𝓝[D] x) (𝓝[M] (Y x)) := tendsto_nhdsWithin_iff.mpr ⟨hd.continuousWithinAt, h.into⟩
  have o (v : Pl) : ⟪N, fderiv ℝ E x v⟫ = 0 := by
    have o1 : (fun z => ⟪Y z - Y x, N⟫) =o[𝓝[D] x] fun z => z - x := (hN.comp_tendsto t).trans_isBigO hd.isBigO_sub
    have h1 : HasFDerivWithinAt (fun z => ⟪N, Y z⟫) ((innerSL ℝ N).comp (fderiv ℝ E x)) D x := (innerSL ℝ N).hasFDerivAt.comp_hasFDerivWithinAt x hd
    have h2 : HasFDerivWithinAt (fun z => ⟪N, Y z⟫) (0 : Pl →L[ℝ] ℝ) D x := by
      refine HasFDerivWithinAt.of_isLittleO (o1.congr_left fun z => ?_)
      rw [real_inner_comm, inner_sub_right]
      simp
    exact congrArg (fun L : Pl →L[ℝ] ℝ => L v) (uD.eq h1 h2)
  obtain ⟨k1, k2⟩ := unit_normal_cases inj n1 o
  exact ⟨_, by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, k2, one_pow], by rw [dE]; exact k1⟩

variable {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R m : ℝ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- The normal of the chart of a piece. -/
def pieceNormal (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R : ℝ) : Piece T SH R → ExteriorAmbient :=
  Sum.elim (fun p => unitCross (fderivWithin ℝ (fun y => G.qH p.1 (G.YH p.1 y)) (halfBox (SH p.1)) p.2.1)) fun p => unitCross (fderivWithin ℝ (G.X p.1) {q | filledDoublingA (T p.1).d ≤ q.1} p.2.1)

/-- The heights on the pieces. -/
def pieceValue (uN : EH → Pl → ℝ) (uS : I → Pl → ℝ) : Piece T SH R → ℝ := Sum.elim (fun p => uN p.1 p.2.1) fun p => uS p.1 p.2.1

/-- **The global height**, in the normal `ν` of the surface. -/
def globalHeight (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R : ℝ) (uN : EH → Pl → ℝ) (uS : I → Pl → ℝ) (ν : ExteriorAmbient → ExteriorAmbient) (X : ExteriorAmbient) : ℝ :=
  open Classical in if h : ∃ p : Piece T SH R, pieceMap G SH R p = X then ⟪ν X, pieceNormal G SH R h.choose⟫ * pieceValue uN uS h.choose else 0

/-- The heights agree at the cuts and are periodic on the sheets. -/
structure Agrees (T : I → ReferenceSheet) (SH : EH → ℝ) (R : ℝ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (uN : EH → Pl → ℝ) (uS : I → Pl → ℝ) : Prop where
  periodic : ∀ i (a b : ℝ), uS i (a, b + 2 * Real.pi) = uS i (a, b)
  value : ∀ (c : EH × Bool) (φ : ℝ), |φ| ≤ Real.pi / 2 → uS (eH c).1 (cutOf T R eH c (0, φ)) = endSign c.2 * uN c.1 (endSign c.2 * SH c.1, φ)

/-- At the cuts the normal of the neck is that of the sheet, up to the sign of the end. -/
def Oriented (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R : ℝ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) : Prop :=
  ∀ (c : EH × Bool) (φ : ℝ), |φ| ≤ Real.pi / 2 → unitCross (fderivWithin ℝ (fun y => G.qH c.1 (G.YH c.1 y)) (halfBox (SH c.1)) (endSign c.2 * SH c.1, φ)) =
    endSign c.2 • unitCross (fderivWithin ℝ (G.X (eH c).1) {q | filledDoublingA (T (eH c).1).d ≤ q.1} (cutOf T R eH c (0, φ)))

theorem sideSet_convex (a : ℝ) : Convex ℝ {q : Pl | a ≤ q.1} := (convex_Ici a).is_linear_preimage (f := fun q : Pl => q.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem sideSet_interior (a : ℝ) {q : Pl} (h : a < q.1) : {q : Pl | a ≤ q.1} ∈ 𝓝 q := mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds h) fun _ (h : a < _) => h.le
theorem sideSet_fat (a : ℝ) : (_root_.interior {q : Pl | a ≤ q.1}).Nonempty := ⟨(a + 1, 0), mem_interior_iff_mem_nhds.mpr (sideSet_interior a (by simp))⟩

namespace Atlas
variable (h : G.IsBrokenAtlas SF SH R m M eH) {uN : EH → Pl → ℝ} {uS : I → Pl → ℝ} {ν : ExteriorAmbient → ExteriorAmbient}
include h

theorem sheetNormal_period (i : I) (q : Pl) (n : ℤ) : fderivWithin ℝ (G.X i) {q | filledDoublingA (T i).d ≤ q.1} (q.1, q.2 + 2 * Real.pi * n) = fderivWithin ℝ (G.X i) {q | filledDoublingA (T i).d ≤ q.1} q := by
  let a : Pl := (0, 2 * Real.pi * n)
  have e : (fun q => G.X i (q + a)) = G.X i := funext fun q => by
    have : q + a = (q.1, q.2 + 2 * Real.pi * n) := Prod.ext (add_zero _) rfl
    rw [this, period' h]
  have k := fderivWithin_comp_add_right (𝕜 := ℝ) (f := G.X i) (s := {q | filledDoublingA (T i).d ≤ q.1}) (x := q) a
  rw [e] at k
  have es : a +ᵥ {q : Pl | filledDoublingA (T i).d ≤ q.1} = {q | filledDoublingA (T i).d ≤ q.1} := by
    ext z
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change _ ≤ (-a + z).1 ↔ _
    simp [a]
  rw [es] at k
  rw [k]
  congr 1
  exact Prod.ext (add_zero _).symm rfl

theorem value_resp (hu : Agrees T SH R eH uN uS) (ho : Oriented G SH R eH) {a b : Piece T SH R} (r : pieceRel eH a b) : pieceValue uN uS a • pieceNormal G SH R a = pieceValue uN uS b • pieceNormal G SH R b := by
  have per (i : I) (q : Pl) (n : ℤ) : uS i (q.1, q.2 + 2 * Real.pi * n) = uS i q := by
    have k : Function.Periodic (fun b => uS i (q.1, b)) (2 * Real.pi) := hu.periodic i q.1
    have := k.int_mul n q.2
    rwa [mul_comm (n : ℝ)] at this
  have ns (a : Σ e : EH, ↥(halfBox (SH e))) (b : Σ i : I, ↥(sheetDom (T i) R)) (r : pieceRel eH (.inl a) (.inr b)) : pieceValue uN uS (.inl a : Piece T SH R) • pieceNormal G SH R (.inl a) = pieceValue uN uS (.inr b : Piece T SH R) • pieceNormal G SH R (.inr b) := by
    obtain ⟨e, x⟩ := a
    obtain ⟨i, q⟩ := b
    obtain ⟨s, h1, h2, n, h3⟩ := rel_neck_sheet h.length r
    dsimp only at h2 h3
    subst h2
    change uN e x.1 • unitCross (fderivWithin ℝ (fun y => G.qH e (G.YH e y)) (halfBox (SH e)) x.1) = uS _ q.1 • unitCross (fderivWithin ℝ (G.X _) _ q.1)
    have o := ho (e, s) x.1.2 x.2.2
    have v := hu.value (e, s) x.1.2 x.2.2
    rw [h3, per, sheetNormal_period h, v, h1, o, smul_smul]
    congr 1
    ring
  rcases a with a | ⟨i, q⟩ <;> rcases b with b | ⟨i', q'⟩
  · rw [rel_neck h r]
  · exact ns _ _ r
  · exact (ns _ _ ((pieceRel_equivalence eH).symm r)).symm
  · obtain ⟨rfl, n, hn⟩ := rel_sheet.mp r
    change uS i q.1 • unitCross (fderivWithin ℝ (G.X i) _ q.1) = uS i q'.1 • unitCross (fderivWithin ℝ (G.X i) _ q'.1)
    rw [hn, per, sheetNormal_period h]

/-- **The global height read in a piece.** -/
theorem height_eq (one : G.CoversOnce SH R M eH) (hu : Agrees T SH R eH uN uS) (ho : Oriented G SH R eH) (p : Piece T SH R) : globalHeight G SH R uN uS ν (pieceMap G SH R p) = ⟪ν (pieceMap G SH R p), pieceNormal G SH R p⟫ * pieceValue uN uS p := by
  have ex : ∃ q : Piece T SH R, pieceMap G SH R q = pieceMap G SH R p := ⟨p, rfl⟩
  rw [globalHeight, dif_pos ex, mul_comm, ← real_inner_smul_right, value_resp h hu ho (one.2 _ _ ex.choose_spec), real_inner_smul_right, mul_comm]

theorem normal_piece (hν : unitNormalOn M ν) (p : Piece T SH R) : ∃ s : ℝ, |s| = 1 ∧ ν (pieceMap G SH R p) = s • pieceNormal G SH R p := by
  obtain ⟨n1, n2⟩ := hν.2 _ (into h p)
  rcases p with ⟨e, x, hx⟩ | ⟨i, q, hq⟩
  · exact (neck_edge h e hx).normal_sign (neck_rate h e _) (halfBox_convex _) (halfBox_fat (h.length e)) n1 n2
  · exact (sheet_edge h i hq).normal_sign (sheet_rate h i _) (sideSet_convex _) (sideSet_fat _) n1 n2

/-- The normal of a piece is a unit vector. -/
theorem normal_unit (hν : unitNormalOn M ν) (p : Piece T SH R) : ⟪ν (pieceMap G SH R p), pieceNormal G SH R p⟫ ^ 2 = 1 := by
  obtain ⟨s, hs, e⟩ := normal_piece h hν p
  have n1 := (hν.2 _ (into h p)).1
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have e' : pieceNormal G SH R p = s • ν (pieceMap G SH R p) := by rw [e, smul_smul, ss, one_smul]
  rw [e', real_inner_smul_right, real_inner_self_eq_norm_sq, n1, one_pow, mul_one, sq, ss]

/-- The bound of the height. -/
theorem height_le (hν : unitNormalOn M ν) (one : G.CoversOnce SH R M eH) (hu : Agrees T SH R eH uN uS) (ho : Oriented G SH R eH) {B : ℝ} (b : ∀ p : Piece T SH R, |pieceValue uN uS p| ≤ B) : ∀ X ∈ M, |globalHeight G SH R uN uS ν X| ≤ B := by
  intro X hX
  obtain ⟨p, rfl⟩ := one.1 X hX
  rw [height_eq h one hu ho, abs_mul]
  have k : |⟪ν (pieceMap G SH R p), pieceNormal G SH R p⟫| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, normal_unit h hν p, one_pow]
  rw [k, one_mul]; exact b p
end Atlas


end Steklov.Realization.Nonlinear

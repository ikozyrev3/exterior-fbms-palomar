module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Analytic.AuxiliaryConormalReference
public import SteklovLean.Realization.Analytic.HalfSheetAssembly

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar
namespace SteklovLean.Realization.Finite.AnnulusGraph
end SteklovLean.Realization.Finite.AnnulusGraph
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale
namespace SteklovLean.Realization.Finite.StackOuter
end SteklovLean.Realization.Finite.StackOuter

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator, the derivative traces at a half cut.** For a height with value trace `Y ∈ T²` and derivative trace `W = -∂_ρ u ∈ T¹` on a half cut, the difference of the traces along the
auxiliary conormals of the catenoid and of the surface, both oriented into the hole, is `F₁ W - F₂ ∂_φ Y` with the coefficients of `CollarPiece.closed_cut_coefficients`. It is in `T¹`
and gives a bounded linear map into `T¹` of norm at most `C √τ |log τ|` (`CollarPiece.exists_trace_map`). -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The elements of `C^{1,α}` of the closed half cut as functions. -/
theorem halfIntervalC1_bounds {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (F : HalfIntervalC1Jet α) : ∃ f' : ℝ → ℝ, (∀ x : NeckHalfAngle, intervalC1JetFunction F x.val = F.val.1 x) ∧
    (∀ x : NeckHalfAngle, f' x.val = values F.val.2 x) ∧ (∀ t ∈ HalfAngle, HasDerivWithinAt (intervalC1JetFunction F) (f' t) HalfAngle t) ∧ HB HalfAngle (hd α) (4 * ‖F‖) (intervalC1JetFunction F) ∧ HB HalfAngle (hd α) (4 * ‖F‖) f' := by
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := lt_halfAngle.le
  have e (x : NeckHalfAngle) : intervalExtension hle (values F.val.2) x.val = values F.val.2 x := intervalExtension_on_interval hle _ x
  have e0 (x : NeckHalfAngle) : intervalC1JetFunction F x.val = F.val.1 x := intervalExtension_on_interval hle _ x
  have n1 : ‖F.val.1‖ ≤ ‖F‖ := le_max_left _ _
  have n2 : ‖F.val.2‖ ≤ ‖F‖ := le_max_right _ _
  have d (t) (ht : t ∈ HalfAngle) : HasDerivWithinAt (intervalC1JetFunction F) (intervalExtension hle (values F.val.2) t) HalfAngle t :=
    (intervalC1Jet_hasDerivWithinAt F ⟨t, ht⟩).congr_deriv (e ⟨t, ht⟩).symm
  have b1 (t) (ht : t ∈ HalfAngle) : |intervalExtension hle (values F.val.2) t| ≤ ‖F‖ := by
    rw [e ⟨t, ht⟩]
    exact ((values F.val.2).norm_coe_le_norm _).trans ((show ‖values F.val.2‖ ≤ ‖F.val.2‖ from le_max_left _ _).trans n2)
  refine ⟨_, e0, e, d, HB_of_deriv hα hα1 (norm_nonneg _) d (fun t ht => ?_) b1, ⟨fun t ht => (b1 t ht).trans ?_, fun x hx y hy => ?_⟩⟩
  · rw [e0 ⟨t, ht⟩]
    exact (F.val.1.norm_coe_le_norm _).trans n1
  · linarith [norm_nonneg F]
  · rw [e ⟨x, hx⟩, e ⟨y, hy⟩]
    refine (abs_values_sub_le_quotient_norm F.val.2 ⟨x, hx⟩ ⟨y, hy⟩).trans (mul_le_mul_of_nonneg_right ?_ (hd_nonneg _ _ _))
    linarith [norm_nonneg F, show ‖quotient F.val.2‖ ≤ ‖F.val.2‖ from le_max_right _ _]

/-- The derivative of a value trace. -/
def halfDerivativeJet {α : ℝ≥0} (Y : HalfIntervalC2Jet α) : HalfIntervalC1Jet α := ⟨(Y.val.2.1, Y.val.2.2), fun x y => (Y.property x y).2⟩

theorem norm_halfDerivativeJet_le {α : ℝ≥0} (Y : HalfIntervalC2Jet α) : ‖halfDerivativeJet Y‖ ≤ ‖Y‖ := le_max_right ‖Y.val.1‖ ‖Y.val.2‖

/-- The product of functions. -/
theorem inT1_combination {α B M : ℝ} {F₁ F₂ w w' y y' : ℝ → ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (h1 : InT1 α B F₁) (h2 : HB1 HalfAngle α B F₂) (e1 : F₂ (Real.pi / 2) = 0) (e2 : F₂ (-(Real.pi / 2)) = 0)
    (dw : ∀ t ∈ HalfAngle, HasDerivWithinAt w (w' t) HalfAngle t) (dy : ∀ t ∈ HalfAngle, HasDerivWithinAt y (y' t) HalfAngle t) (bw : HB HalfAngle (hd α) M w) (bw' : HB HalfAngle (hd α) M w')
    (by1 : HB HalfAngle (hd α) M y) (by1' : HB HalfAngle (hd α) M y') (w1 : w' (Real.pi / 2) = 0) (w2 : w' (-(Real.pi / 2)) = 0) (y1 : y (Real.pi / 2) = 0) (y2 : y (-(Real.pi / 2)) = 0) :
    InT1 α (8 * (B * M)) fun s => F₁ s * w s - F₂ s * y s := by
  obtain ⟨F₁', d1, a1, a1', z1, z2⟩ := h1
  obtain ⟨b2, F₂', d2, b2'⟩ := h2
  have hh := hd_nonneg (Y := ℝ) α
  have m := mul_nonneg hB hM
  refine ⟨fun s => F₁' s * w s + F₁ s * w' s - (F₂' s * y s + F₂ s * y' s), fun s hs => ((d1 s hs).mul (dw s hs)).sub ((d2 s hs).mul (dy s hs)), ?_, ?_, ?_, ?_⟩
  · exact (((a1.mul hh hB hM bw).add (b2.mul hh hB hM by1).neg).congr fun s _ => by ring).mono hh (by linarith)
  · exact ((((a1'.mul hh hB hM bw).add (a1.mul hh hB hM bw')).add ((b2'.mul hh hB hM by1).add (b2.mul hh hB hM by1')).neg).congr fun s _ => by ring).mono hh (by linarith)
  · simp only [z1, e1, w1, y1]; ring
  · simp only [z2, e2, w2, y2]; ring

/-- **Operators into `T¹`** given by a linear family of functions in `T¹`. -/
theorem exists_operator_of_inT1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (G : V → ℝ → ℝ) (ad : ∀ u v, ∀ x : NeckHalfAngle, G (u + v) x.val = G u x.val + G v x.val)
    (sm : ∀ (c : ℝ) u, ∀ x : NeckHalfAngle, G (c • u) x.val = c * G u x.val) {M : ℝ} (hM : 0 ≤ M) (h : ∀ u, InT1 α (M * ‖u‖) (G u)) :
    ∃ T : V →L[ℝ] HalfNeumannC1Jet α, (∀ u, ∀ x : NeckHalfAngle, (T u).val.val.1 x = G u x.val) ∧ ‖T‖ ≤ M := by
  choose F hF rF nF using fun u => (h u).exists_jet hα
  have inj {V V' : HalfNeumannC1Jet α} (h : ∀ x, V.val.val.1 x = V'.val.val.1 x) : V = V' := Subtype.ext (halfNormalReading_injective α (funext h))
  let Λ : V →ₗ[ℝ] HalfNeumannC1Jet α := {
    toFun := fun u => ⟨F u, hF u⟩
    map_add' := fun u v => inj fun x => by
      change (F (u + v)).val.1 x = (F u).val.1 x + (F v).val.1 x
      rw [rF, rF, rF, ad]
    map_smul' := fun c u => inj fun x => by
      change (F (c • u)).val.1 x = c * (F u).val.1 x
      rw [rF, rF, sm] }
  exact ⟨Λ.mkContinuous M nF, fun u x => rF u x, Λ.mkContinuous_norm_le hM nF⟩

/-- The function `F₁ W - F₂ ∂_φ Y`. -/
def traceProduct {α : ℝ≥0} (F₁ F₂ : ℝ → ℝ) (Y : HalfNeumannC2Jet α) (W : HalfNeumannC1Jet α) (s : ℝ) : ℝ :=
  F₁ s * intervalC1JetFunction W.val s - F₂ s * intervalC1JetFunction (halfDerivativeJet Y.val) s

theorem traceProduct_apply {α : ℝ≥0} (F₁ F₂ : ℝ → ℝ) (Y : HalfNeumannC2Jet α) (W : HalfNeumannC1Jet α) (x : NeckHalfAngle) :
    traceProduct F₁ F₂ Y W x.val = F₁ x.val * W.val.val.1 x - F₂ x.val * Y.val.val.2.1 x := by
  have h1 : intervalC1JetFunction W.val x.val = W.val.val.1 x := intervalExtension_on_interval lt_halfAngle.le _ x
  have h2 : intervalC1JetFunction (halfDerivativeJet Y.val) x.val = Y.val.val.2.1 x := intervalExtension_on_interval lt_halfAngle.le _ x
  rw [traceProduct, h1, h2]

theorem traceProduct_add {α : ℝ≥0} (F₁ F₂ : ℝ → ℝ) (Y Y' : HalfNeumannC2Jet α) (W W' : HalfNeumannC1Jet α) (x : NeckHalfAngle) :
    traceProduct F₁ F₂ (Y + Y') (W + W') x.val = traceProduct F₁ F₂ Y W x.val + traceProduct F₁ F₂ Y' W' x.val := by
  rw [traceProduct_apply F₁ F₂ (Y + Y') (W + W') x, traceProduct_apply F₁ F₂ Y W x, traceProduct_apply F₁ F₂ Y' W' x]
  change F₁ x.val * (W.val.val.1 x + W'.val.val.1 x) - F₂ x.val * (Y.val.val.2.1 x + Y'.val.val.2.1 x) = _
  ring

theorem traceProduct_smul {α : ℝ≥0} (F₁ F₂ : ℝ → ℝ) (c : ℝ) (Y : HalfNeumannC2Jet α) (W : HalfNeumannC1Jet α) (x : NeckHalfAngle) :
    traceProduct F₁ F₂ (c • Y) (c • W) x.val = c * traceProduct F₁ F₂ Y W x.val := by
  rw [traceProduct_apply F₁ F₂ (c • Y) (c • W) x, traceProduct_apply F₁ F₂ Y W x]
  change F₁ x.val * (c * W.val.val.1 x) - F₂ x.val * (c * Y.val.val.2.1 x) = _
  ring

theorem inT1_traceProduct {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {B N : ℝ} {F₁ F₂ : ℝ → ℝ} (h1 : InT1 α B F₁) (h2 : HB1 HalfAngle α B F₂) (e1 : F₂ (Real.pi / 2) = 0)
    (e2 : F₂ (-(Real.pi / 2)) = 0) (Y : HalfNeumannC2Jet α) (W : HalfNeumannC1Jet α) (hY : ‖Y.val‖ ≤ N) (hW : ‖W.val‖ ≤ N) : InT1 α (32 * B * N) (traceProduct F₁ F₂ Y W) := by
  have hB : 0 ≤ B := h2.1.nonneg_half
  have hh := hd_nonneg (Y := ℝ) α
  obtain ⟨w', -, v1', dw, bw, bw'⟩ := halfIntervalC1_bounds hα hα1 W.val
  obtain ⟨y', v2, -, dy, by1, by1'⟩ := halfIntervalC1_bounds hα hα1 (halfDerivativeJet Y.val)
  have nW : 4 * ‖W.val‖ ≤ 4 * N := by linarith
  have nY : 4 * ‖halfDerivativeJet Y.val‖ ≤ 4 * N := by linarith [norm_halfDerivativeJet_le Y.val]
  have n0 : 0 ≤ 4 * N := by linarith [norm_nonneg W.val]
  have wn := (mem_halfNeumannC1Submodule_iff α W.val).mp W.property
  have yn := (mem_halfNeumannC2Submodule_iff α Y.val).mp Y.property
  have w0 (r : Bool) : w' (halfAngleEndpoint r).val = 0 := (v1' _).trans (wn r)
  have y0 (r : Bool) : intervalC1JetFunction (halfDerivativeJet Y.val) (halfAngleEndpoint r).val = 0 := (v2 _).trans (yn r)
  have t := inT1_combination hB n0 h1 h2 e1 e2 dw dy (bw.mono hh nW) (bw'.mono hh nW) (by1.mono hh nY) (by1'.mono hh nY) (w0 true) (w0 false) (y0 true) (y0 false)
  rw [show 32 * B * N = 8 * (B * (4 * N)) by ring]
  exact t

/-- **Multiplication by the coefficients**, for heights in a normed space `V` with bounded value traces `P` and derivative traces `Q`. -/
theorem exists_trace_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {B K : ℝ} (hK : 0 ≤ K) (P : V →ₗ[ℝ] HalfNeumannC2Jet α)
    (Q : V →ₗ[ℝ] HalfNeumannC1Jet α) (hP : ∀ u, ‖(P u).val‖ ≤ K * ‖u‖) (hQ : ∀ u, ‖(Q u).val‖ ≤ K * ‖u‖) {F₁ F₂ : ℝ → ℝ} (h1 : InT1 α B F₁) (h2 : HB1 HalfAngle α B F₂) (e1 : F₂ (Real.pi / 2) = 0)
    (e2 : F₂ (-(Real.pi / 2)) = 0) : ∃ L : V →L[ℝ] HalfNeumannC1Jet α,
      (∀ (u : V) (x : NeckHalfAngle), (L u).val.val.1 x = F₁ x.val * (Q u).val.val.1 x - F₂ x.val * (P u).val.val.2.1 x) ∧ ‖L‖ ≤ 32 * B * K := by
  have hB : 0 ≤ B := h2.1.nonneg_half
  have ad (u v : V) (x : NeckHalfAngle) : traceProduct F₁ F₂ (P (u + v)) (Q (u + v)) x.val = traceProduct F₁ F₂ (P u) (Q u) x.val + traceProduct F₁ F₂ (P v) (Q v) x.val := by
    have e : traceProduct F₁ F₂ (P (u + v)) (Q (u + v)) x.val = traceProduct F₁ F₂ (P u + P v) (Q u + Q v) x.val :=
      congrArg₂ (fun Y W => traceProduct F₁ F₂ Y W x.val) (P.map_add u v) (Q.map_add u v)
    exact e.trans (traceProduct_add F₁ F₂ (P u) (P v) (Q u) (Q v) x)
  have sm (c : ℝ) (u : V) (x : NeckHalfAngle) : traceProduct F₁ F₂ (P (c • u)) (Q (c • u)) x.val = c * traceProduct F₁ F₂ (P u) (Q u) x.val := by
    have e : traceProduct F₁ F₂ (P (c • u)) (Q (c • u)) x.val = traceProduct F₁ F₂ (c • P u) (c • Q u) x.val :=
      congrArg₂ (fun Y W => traceProduct F₁ F₂ Y W x.val) (P.map_smul c u) (Q.map_smul c u)
    exact e.trans (traceProduct_smul F₁ F₂ c (P u) (Q u) x)
  have bd (u : V) : InT1 α (32 * B * K * ‖u‖) (traceProduct F₁ F₂ (P u) (Q u)) :=
    (mul_assoc (32 * B) K ‖u‖) ▸ inT1_traceProduct hα hα1 h1 h2 e1 e2 (P u) (Q u) (hP u) (hQ u)
  exact (exists_operator_of_inT1 hα (fun u => traceProduct F₁ F₂ (P u) (Q u)) ad sm (by positivity : 0 ≤ 32 * B * K) bd).imp fun L hL =>
    ⟨fun u x => (hL.1 u x).trans (traceProduct_apply F₁ F₂ (P u) (Q u) x), hL.2⟩

theorem difference_product {a₁ b₁ a₂ b₂ F₁ F₂ w y : ℝ} (h1 : a₁ - b₁ = F₁) (h2 : a₂ - b₂ = F₂) : F₁ * w - F₂ * y = (a₁ * w - a₂ * y) - (b₁ * w - b₂ * y) := by
  subst h1 h2
  ring

/-- The same for coefficients given as differences on the open half cut. -/
theorem exists_trace_difference {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {B K : ℝ} (hK : 0 ≤ K) (P : V →ₗ[ℝ] HalfNeumannC2Jet α)
    (Q : V →ₗ[ℝ] HalfNeumannC1Jet α) (hP : ∀ u, ‖(P u).val‖ ≤ K * ‖u‖) (hQ : ∀ u, ‖(Q u).val‖ ≤ K * ‖u‖) {a₁ b₁ a₂ b₂ : ℝ → ℝ} (h : ∃ F₁ F₂ : ℝ → ℝ, InT1 α B F₁ ∧ HB1 HalfAngle α B F₂ ∧
      F₂ (Real.pi / 2) = 0 ∧ F₂ (-(Real.pi / 2)) = 0 ∧ (∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), a₁ φ - b₁ φ = F₁ φ) ∧ ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), a₂ φ - b₂ φ = F₂ φ) :
    ∃ L : V →L[ℝ] HalfNeumannC1Jet α, (∀ (u : V) (x : NeckHalfAngle), |x.val| < Real.pi / 2 →
      (L u).val.val.1 x = (a₁ x.val * (Q u).val.val.1 x - a₂ x.val * (P u).val.val.2.1 x) - (b₁ x.val * (Q u).val.val.1 x - b₂ x.val * (P u).val.val.2.1 x)) ∧ ‖L‖ ≤ 32 * B * K := by
  obtain ⟨F₁, F₂, i1, i2, z1, z2, r1, r2⟩ := h
  exact (exists_trace_product hα hα1 hK P Q hP hQ i1 i2 z1 z2).imp fun L hL =>
    ⟨fun p x hx => (hL.1 p x).trans (difference_product (r1 _ (abs_lt.mp hx)) (r2 _ (abs_lt.mp hx))), hL.2⟩


end Steklov.Realization.Analytic

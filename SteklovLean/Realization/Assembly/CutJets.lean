module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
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
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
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
public import SteklovLean.Realization.Analytic.SheetHeightSpace

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Collar
end Steklov.Realization.Analytic.Collar
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets

@[expose] public section

/-! **Matching 2-jets at a cut.** `JetsMatch` compares the 2-jets of two functions at a common point of two charts `Y`, `X` of a surface: the values agree up to the sign `s`, and whenever two curves of the two charts have the same first and second derivative in
space, the second derivatives of the two functions along these curves agree. With constant curves this contains the agreement of the differentials. The condition does not depend on the coordinates and needs no transition map.

`SheetHeightData.CutJetMatch` is this condition at one inner point of one cut of a sheet, for the height of the sheet in polar coordinates around the centre; the condition is linear and closed. -/
noncomputable section
open scoped NNReal Topology
open Set Filter Function
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_93d748c2_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- The second derivative along a curve with velocity `v` and acceleration `a` of a function with the jet `J` (value, first derivatives, second derivatives). -/
def jetCurve (J : Fin 6 → ℝ) (v a : Pl) : ℝ := J 1 * a.1 + J 2 * a.2 + (J 3 * v.1 ^ 2 + 2 * J 4 * (v.1 * v.2) + J 5 * v.2 ^ 2)

/-- The second derivative in space of a curve of the chart `X` through `p` with velocity `v` and acceleration `a`. -/
def chartCurve (X : Pl → ExteriorAmbient) (p v a : Pl) : ExteriorAmbient := fderiv ℝ X p a + fderiv ℝ (fun q => fderiv ℝ X q v) p v

/-- The 2-jets `K` at the point `p` of the chart `X` and `s J` at the point `y` of the chart `Y` are the same jet on the surface. -/
structure JetsMatch (s : ℝ) (Y X : Pl → ExteriorAmbient) (y p : Pl) (J K : Fin 6 → ℝ) : Prop where
  value : K 0 = s * J 0
  curve : ∀ v a w b : Pl, fderiv ℝ Y y v = fderiv ℝ X p w → chartCurve Y y v a = chartCurve X p w b → jetCurve K w b = s * jetCurve J v a

theorem jetCurve_combination (J J' : Fin 6 → ℝ) (k : ℝ) (v a : Pl) : jetCurve (fun m => k * J m + J' m) v a = k * jetCurve J v a + jetCurve J' v a := by simp only [jetCurve]; ring

theorem JetsMatch.combination {s : ℝ} {Y X : Pl → ExteriorAmbient} {y p : Pl} {J J' K K' : Fin 6 → ℝ} (h : JetsMatch s Y X y p J K) (h' : JetsMatch s Y X y p J' K') (k : ℝ) :
    JetsMatch s Y X y p (fun m => k * J m + J' m) (fun m => k * K m + K' m) := by
  refine ⟨?_, fun v a w b h1 h2 => ?_⟩
  · beta_reduce; rw [h.value, h'.value]; ring
  · rw [jetCurve_combination, jetCurve_combination, h.curve v a w b h1 h2, h'.curve v a w b h1 h2]; ring


theorem isPatchJet_combination {D : Set Pl} {g g' : Pl → ℝ} {G G' : Fin 6 → Pl → ℝ} (h : IsPatchJet D g G) (h' : IsPatchJet D g' G') (k : ℝ) :
    IsPatchJet D (fun z => k * g z + g' z) (fun m z => k * G m z + G' m z) := by
  have e (a b c d : ℝ) : k • realCoordinateDifferential a b + realCoordinateDifferential c d = realCoordinateDifferential (k * a + c) (k * b + d) := by
    ext <;> simp [realCoordinateDifferential]
  obtain ⟨a0, a1, a2, a3⟩ := h
  obtain ⟨b0, b1, b2, b3⟩ := h'
  refine ⟨fun z hz => by change k * G 0 z + G' 0 z = _; rw [a0 z hz, b0 z hz], fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have := ((a1 z hz).const_mul k).add (b1 z hz); rwa [e] at this
  · have := ((a2 z hz).const_mul k).add (b2 z hz); rwa [e] at this
  · have := ((a3 z hz).const_mul k).add (b3 z hz); rwa [e] at this

/-- The closed ring around the centre `j` of a sheet, in polar coordinates, on which the height norm is taken. -/
def SheetHeightData.ring (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) : Set Pl :=
  {z | H.a ≤ (centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) z).1 ∧ sheetHole H.R H.T.tF j ≤ Real.exp (-z.1) ∧ Real.exp (-z.1) ≤ H.T.κ j}

/-- The height of a sheet in polar coordinates around the centre `j`. -/
def SheetHeightData.polar (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) (u : H.Space) (z : Pl) : ℝ := H.toFun u (centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) z)

/-- The point of the cut `j` with the angle `φ`. -/
def SheetHeightData.cut (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) (φ : ℝ) : Pl := (-Real.log (sheetHole H.R H.T.tF j), φ)

/-- Every height has jets on the ring, bounded by the norm. -/
theorem SheetHeightData.exists_jet (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) (u : H.Space) {M : ℝ} (hM : ‖u‖ < M) : ∃ K, IsPatchJet (H.ring j) (H.polar j u) K ∧ ∀ z ∈ H.ring j, ∀ m, |K m z| ≤ M := by
  obtain ⟨K, h1, h2, -⟩ := (H.bound_of_lt hM).1 j
  exact ⟨K, h1, h2⟩

/-- Jets are unique on sets with unique derivatives. -/
theorem isPatchJet_unique {D : Set Pl} (hD : UniqueDiffOn ℝ D) {g : Pl → ℝ} {G G' : Fin 6 → Pl → ℝ} (h : IsPatchJet D g G) (h' : IsPatchJet D g G') {z : Pl} (hz : z ∈ D) (m : Fin 6) : G m z = G' m z := by
  obtain ⟨a0, a1, a2, a3⟩ := h
  obtain ⟨b0, b1, b2, b3⟩ := h'
  have un {f f' : Pl → ℝ} {p q p' q' : ℝ} {z : Pl} (hz : z ∈ D) (e : ∀ z ∈ D, f z = f' z) (h1 : HasFDerivWithinAt f (realCoordinateDifferential p q) D z) (h2 : HasFDerivWithinAt f' (realCoordinateDifferential p' q') D z) : p = p' ∧ q = q' := by
    have k := (hD z hz).eq h1 (h2.congr (fun x hx => e x hx) (e z hz))
    exact ⟨by simpa [realCoordinateDifferential] using DFunLike.congr_fun k ((1, 0) : Pl), by simpa [realCoordinateDifferential] using DFunLike.congr_fun k ((0, 1) : Pl)⟩
  have e0 : ∀ z ∈ D, G 0 z = G' 0 z := fun z hz => (a0 z hz).trans (b0 z hz).symm
  have e1 : ∀ z ∈ D, G 1 z = G' 1 z := fun z hz => (un hz e0 (a1 z hz) (b1 z hz)).1
  have e2 : ∀ z ∈ D, G 2 z = G' 2 z := fun z hz => (un hz e0 (a1 z hz) (b1 z hz)).2
  obtain ⟨e3, e4⟩ := un hz e1 (a2 z hz) (b2 z hz)
  obtain ⟨-, e5⟩ := un hz e2 (a3 z hz) (b3 z hz)
  fin_cases m
  exacts [e0 z hz, e1 z hz, e2 z hz, e3, e4, e5]

namespace SheetHeightData
variable {H : SheetHeightData} {j : Fin H.T.γ ⊕ Fin H.T.β} {X Y : Pl → ExteriorAmbient} {s φ : ℝ} {y : Pl}

/-- The point `φ` of the cut `j` is an inner point: it does not lie on the boundary of the sheet, and the ring at the cut is not degenerate. -/
def Inner (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) (φ : ℝ) : Prop :=
  H.a < (centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) (H.cut j φ)).1 ∧ sheetHole H.R H.T.tF j < H.T.κ j

theorem exp_cut (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) (φ : ℝ) : Real.exp (-(H.cut j φ).1) = sheetHole H.R H.T.tF j := by
  change Real.exp (-(-Real.log _)) = _
  rw [neg_neg, Real.exp_log (H.hole_pos j)]

/-- The part of the ring next to the inner points of the cut. -/
def near (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) : Set Pl :=
  (Iic (-Real.log (sheetHole H.R H.T.tF j)) ×ˢ univ) ∩ {z | H.a < (centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) z).1 ∧ Real.exp (-z.1) < H.T.κ j}

theorem near_subset : H.near j ⊆ H.ring j := by
  rintro z ⟨⟨h1, -⟩, h2, h3⟩
  refine ⟨h2.le, ?_, h3.le⟩
  rw [← Real.exp_log (H.hole_pos j)]
  exact Real.exp_le_exp.mpr (le_neg_of_le_neg h1)

theorem Inner.mem (h : H.Inner j φ) : H.cut j φ ∈ H.near j := ⟨⟨mem_Iic.mpr (le_refl (H.cut j φ).1), trivial⟩, h.1, (H.exp_cut j φ).trans_lt h.2⟩

theorem near_unique : UniqueDiffOn ℝ (H.near j) := by
  refine ((uniqueDiffOn_Iic _).prod uniqueDiffOn_univ).inter ?_
  have c : Continuous fun z : Pl => (centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) z).1 := by unfold centrePolar; fun_prop
  exact (isOpen_lt continuous_const c).inter (isOpen_lt (f := fun z : Pl => Real.exp (-z.1)) (g := fun _ => H.T.κ j) (by fun_prop) continuous_const)

theorem jet_unique (h : H.Inner j φ) {g : Pl → ℝ} {K K' : Fin 6 → Pl → ℝ} (hK : IsPatchJet (H.ring j) g K) (hK' : IsPatchJet (H.ring j) g K') (m : Fin 6) : K m (H.cut j φ) = K' m (H.cut j φ) := by
  have r {K : Fin 6 → Pl → ℝ} (h : IsPatchJet (H.ring j) g K) : IsPatchJet (H.near j) g K :=
    ⟨fun z hz => h.1 z (near_subset hz), fun z hz => (h.2.1 z (near_subset hz)).mono near_subset, fun z hz => (h.2.2.1 z (near_subset hz)).mono near_subset, fun z hz => (h.2.2.2 z (near_subset hz)).mono near_subset⟩
  exact isPatchJet_unique near_unique (r hK) (r hK') h.mem m

/-- **The cut condition** at the inner point `φ` of the cut `j` of a sheet with the chart `X` and the height `u`: the jets of `u` match the jet `s J` at the point `y` of the chart `Y`. The jets `K` of `u` exist by `exists_jet` and are unique at the cut by `jet_unique`. -/
def CutJetMatch (H : SheetHeightData) (j : Fin H.T.γ ⊕ Fin H.T.β) (X : Pl → ExteriorAmbient) (s : ℝ) (Y : Pl → ExteriorAmbient) (y : Pl) (φ : ℝ) (J : Fin 6 → ℝ) (u : H.Space) : Prop :=
  H.Inner j φ → ∀ K, IsPatchJet (H.ring j) (H.polar j u) K →
    JetsMatch s Y (fun z => X (centrePolar (sheetTau H.T.tF j) (mixAngle H.T.θF H.T.θH j) z)) y (H.cut j φ) J fun m => K m (H.cut j φ)

theorem polar_combination (k : ℝ) (u u' : H.Space) : H.polar j (k • u + u') = fun z => k * H.polar j u z + H.polar j u' z := funext fun z => by
  simp only [polar, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem CutJetMatch.combination {J J' : Fin 6 → ℝ} {u u' : H.Space} (h : H.CutJetMatch j X s Y y φ J u) (h' : H.CutJetMatch j X s Y y φ J' u') (k : ℝ) : H.CutJetMatch j X s Y y φ (fun m => k * J m + J' m) (k • u + u') := by
  intro hc K hK
  obtain ⟨L, L1, -⟩ := H.exists_jet j u (lt_add_one _)
  obtain ⟨L', L1', -⟩ := H.exists_jet j u' (lt_add_one _)
  rw [polar_combination] at hK
  have e := funext fun m => jet_unique hc hK (isPatchJet_combination L1 L1' k) m
  rw [e]
  exact (h hc L L1).combination (h' hc L' L1') k

theorem cutMatch_zero : H.CutJetMatch j X s Y y φ (fun _ => 0) 0 := by
  intro hc K hK
  have z : IsPatchJet (H.ring j) (H.polar j 0) fun _ _ => 0 := by
    have e : realCoordinateDifferential 0 0 = 0 := by ext <;> simp [realCoordinateDifferential]
    refine ⟨fun z _ => by simp [polar], ?_, ?_, ?_⟩ <;> · intro z _; rw [e]; exact hasFDerivWithinAt_const _ _ _
  have e := funext fun m => jet_unique hc hK z m
  rw [e]
  exact ⟨by simp, fun v a w b _ _ => by simp [jetCurve]⟩

end SheetHeightData


end Steklov.Realization.Analytic

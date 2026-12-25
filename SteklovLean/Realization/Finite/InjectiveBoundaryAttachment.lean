module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

/-! General topological attachment along injective boundary maps. The quotient
is specified independently of any genus, sphere model or desired conclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace SteklovLean.Realization.Finite.BoundaryAttachment
variable {B X Y : Type*}

/-- Exact gluing relation along two injective maps, with no extra
identifications inside either piece. -/
def Rel (f : B → X) (g : B → Y) : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl x' => x = x'
  | .inr y, .inr y' => y = y'
  | .inl x, .inr y => ∃ b, f b = x ∧ g b = y
  | .inr y, .inl x => ∃ b, f b = x ∧ g b = y

def setoid (f : B → X) (g : B → Y) (hf : Function.Injective f) (hg : Function.Injective g) :
    Setoid (X ⊕ Y) where
  r := Rel f g
  iseqv := {
    refl := fun a => by cases a <;> rfl
    symm := fun {a b} h => by
      cases a <;> cases b <;> dsimp [Rel] at *
      · exact h.symm
      · exact h
      · exact h
      · exact h.symm
    trans := fun {a b c} h k => by
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          cases c with
          | inl c => exact h.trans k
          | inr c =>
            obtain ⟨u, hu, hv⟩ := k
            exact ⟨u, hu.trans h.symm, hv⟩
        | inr b =>
          cases c with
          | inl c =>
            obtain ⟨u, huf, hug⟩ := h
            obtain ⟨v, hvf, hvg⟩ := k
            have huv := hg (hug.trans hvg.symm)
            subst v
            exact huf.symm.trans hvf
          | inr c =>
            obtain ⟨u, hu, hv⟩ := h
            exact ⟨u, hu, hv.trans k⟩
      | inr a =>
        cases b with
        | inl b =>
          cases c with
          | inl c =>
            obtain ⟨u, hu, hv⟩ := h
            exact ⟨u, hu.trans k, hv⟩
          | inr c =>
            obtain ⟨u, huf, hug⟩ := h
            obtain ⟨v, hvf, hvg⟩ := k
            have huv := hf (huf.trans hvf.symm)
            subst v
            exact hug.symm.trans hvg
        | inr b =>
          cases c with
          | inl c =>
            obtain ⟨u, hu, hv⟩ := k
            exact ⟨u, hu, hv.trans h.symm⟩
          | inr c => exact h.trans k }

abbrev Space (f : B → X) (g : B → Y) (hf : Function.Injective f) (hg : Function.Injective g) :=
  Quotient (setoid f g hf hg)

variable (f : B → X) (g : B → Y) (hf : Function.Injective f) (hg : Function.Injective g)

def original (x : X) : Space f g hf hg := Quotient.mk _ (.inl x)
def attached (y : Y) : Space f g hf hg := Quotient.mk _ (.inr y)

theorem original_injective : Function.Injective (original f g hf hg) := by
  intro x y h
  exact Quotient.exact h

theorem attached_injective : Function.Injective (attached f g hf hg) := by
  intro x y h
  exact Quotient.exact h

/-- The cross-piece identifications are EXACTLY the prescribed attaching map. -/
theorem cross_iff (x : X) (y : Y) : original f g hf hg x = attached f g hf hg y ↔
    ∃ b, f b = x ∧ g b = y :=
  by
    constructor
    · intro h; exact Quotient.exact h
    · intro h; apply Quotient.sound; exact h

theorem glue (b : B) : original f g hf hg (f b) = attached f g hf hg (g b) :=
  Quotient.sound ⟨b, rfl, rfl⟩

theorem cover (p : Space f g hf hg) :
    p ∈ range (original f g hf hg) ∨ p ∈ range (attached f g hf hg) := by
  induction p using Quotient.inductionOn with
  | h p => cases p with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr y => exact Or.inr ⟨y, rfl⟩


/-- The universal map from compatible maps on the actual pieces. -/
def lift {Z : Type*} (u : X → Z) (v : Y → Z) (h : ∀ b, u (f b) = v (g b)) :
    Space f g hf hg → Z :=
  Quotient.lift (Sum.elim u v) (by
    intro a b hab
    cases a with
    | inl a => cases b with
      | inl b => exact congrArg u hab
      | inr b =>
        obtain ⟨c, rfl, rfl⟩ := hab
        exact h c
    | inr a => cases b with
      | inl b =>
        obtain ⟨c, rfl, rfl⟩ := hab
        exact (h c).symm
      | inr b => exact congrArg v hab)

@[simp] theorem lift_original {Z : Type*} (u : X → Z) (v : Y → Z)
    (h : ∀ b, u (f b) = v (g b)) (x : X) : lift f g hf hg u v h (original f g hf hg x) = u x := rfl

@[simp] theorem lift_attached {Z : Type*} (u : X → Z) (v : Y → Z)
    (h : ∀ b, u (f b) = v (g b)) (y : Y) : lift f g hf hg u v h (attached f g hf hg y) = v y := rfl


section Topology
variable [TopologicalSpace X] [TopologicalSpace Y]

theorem original_continuous : Continuous (original f g hf hg) :=
  continuous_quotient_mk'.comp continuous_inl

theorem attached_continuous : Continuous (attached f g hf hg) :=
  continuous_quotient_mk'.comp continuous_inr

theorem compact [CompactSpace X] [CompactSpace Y] : CompactSpace (Space f g hf hg) := by
  infer_instance


end Topology
end SteklovLean.Realization.Finite.BoundaryAttachment



module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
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
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

/-! The single-gap band count as the orbit count of an explicit finite dart
permutation. This is combinatorial data; identifying it with the article's
geometric pregluing is a separate obligation. -/
noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Finite

/-- The four directed ends of the two families of bands joining three sheet
disks: lower and upper ends of the first interface, then upper and lower ends
of the second interface. -/
inductive SameGapBandDart (n₁ n₂ : ℕ) where
  | lower (i : Fin n₁)
  | firstUpper (i : Fin n₁)
  | secondUpper (j : Fin n₂)
  | upper (j : Fin n₂)
deriving DecidableEq, Fintype

namespace SameGapBandDart

/-- Cyclic successor on a nonempty finite circle, written in values so its
wrap case remains explicit. -/
def cycleNext {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, by have := i.isLt; omega⟩

/-- Cyclic predecessor on a nonempty finite circle. -/
def cyclePrev {n : ℕ} (i : Fin n) : Fin n :=
  if h : i.val = 0 then ⟨n - 1, by have := i.isLt; omega⟩
  else ⟨i.val - 1, by have := i.isLt; omega⟩

theorem cycleNext_last {n : ℕ} (hn : 0 < n) :
    cycleNext (⟨n - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ := by
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  have hnot : ¬ n - 1 + 1 < n := by omega
  apply Fin.ext
  simp [cycleNext, hsub]

theorem cycleNext_succ {n : ℕ} (i : Fin (n - 1)) :
    cycleNext (⟨i.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := by
  have hlt : i.val + 1 < n := by have hi := i.isLt; omega
  apply Fin.ext
  simp [cycleNext, hlt]

theorem cyclePrev_succ {n : ℕ} (i : Fin (n - 1)) :
    cyclePrev (⟨i.val + 1, by omega⟩ : Fin n) = ⟨i.val, by omega⟩ := by
  have hne : i.val + 1 ≠ 0 := by omega
  apply Fin.ext
  simp [cyclePrev]

theorem cyclePrev_ne_zero {n : ℕ} (i : Fin n) (hi : i.val ≠ 0) :
    (cyclePrev i).val + 1 = i.val := by
  simp [cyclePrev, hi]
  omega


theorem cycleNext_cyclePrev {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cycleNext (cyclePrev i) = i := by
  by_cases hzero : i.val = 0
  · have hi : i = ⟨0, hn⟩ := Fin.ext hzero
    subst i
    have hp : cyclePrev (⟨0, hn⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      simp [cyclePrev]
    rw [hp]
    exact cycleNext_last hn
  · apply Fin.ext
    have hp : (cyclePrev i).val = i.val - 1 := by simp [cyclePrev, hzero]
    let k : Fin (n - 1) := ⟨i.val - 1, by have hi := i.isLt; omega⟩
    have hk : cyclePrev i = (⟨k.val, by omega⟩ : Fin n) := by
      apply Fin.ext
      simp [k]
      omega
    rw [hk, cycleNext_succ k]
    simp [k]
    omega

theorem cyclePrev_cycleNext {n : ℕ} (hn : 0 < n) (i : Fin n) :
    cyclePrev (cycleNext i) = i := by
  by_cases hnext : i.val + 1 < n
  · have hsucc : cycleNext i = ⟨i.val + 1, by omega⟩ := by
      simp [cycleNext, hnext]
    rw [hsucc]
    let k : Fin (n - 1) := ⟨i.val, by omega⟩
    rw [cyclePrev_succ k]
  · have hlast : i.val = n - 1 := by have hi := i.isLt; omega
    have hi : i = ⟨n - 1, by omega⟩ := Fin.ext hlast
    rw [hi, cycleNext_last hn]
    apply Fin.ext
    simp [cyclePrev]

end SameGapBandDart

open SameGapBandDart

/-- Chosen oriented successor for the four-type finite dart system modeling
the case where all second-interface bands occupy the gap between first-
interface bands `0` and `1`. -/
def sameGapBandBoundaryNext {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    SameGapBandDart n₁ n₂ → SameGapBandDart n₁ n₂
  | .lower i =>
      if h : i.val = 0 then .secondUpper ⟨n₂ - 1, by omega⟩
      else .firstUpper (cyclePrev i)
  | .firstUpper i => .lower (cycleNext i)
  | .secondUpper j => .upper (cycleNext j)
  | .upper j =>
      if h : j.val = 0 then .firstUpper ⟨n₁ - 1, by omega⟩
      else .secondUpper (cyclePrev j)


/-- Tags for the successor cycles in the declared same-gap dart system.
`none` is the central cycle; the other tags are the cycles between consecutive
bands on one of the two outer sheets. -/
def sameGapBandCycleTag {n₁ n₂ : ℕ} (_hn₁ : 0 < n₁) (_hn₂ : 0 < n₂) :
    SameGapBandDart n₁ n₂ → Option (Fin (n₁ - 1) ⊕ Fin (n₂ - 1))
  | .lower i =>
      if h : i.val = 0 then none else some (Sum.inl ⟨i.val - 1, by omega⟩)
  | .firstUpper i =>
      if h : i.val < n₁ - 1 then some (Sum.inl ⟨i.val, h⟩) else none
  | .secondUpper j =>
      if h : j.val < n₂ - 1 then some (Sum.inr ⟨j.val, h⟩) else none
  | .upper j =>
      if h : j.val = 0 then none else some (Sum.inr ⟨j.val - 1, by omega⟩)

theorem sameGapBandBoundaryNext_tag {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (d : SameGapBandDart n₁ n₂) :
    sameGapBandCycleTag hn₁ hn₂ (sameGapBandBoundaryNext hn₁ hn₂ d) =
      sameGapBandCycleTag hn₁ hn₂ d := by
  cases d with
  | lower i =>
      by_cases hi : i.val = 0
      · have hz : i = ⟨0, hn₁⟩ := Fin.ext hi
        subst i
        simp [sameGapBandBoundaryNext, sameGapBandCycleTag]
      · have hpred := cyclePrev_ne_zero i hi
        have hpredval : (cyclePrev i).val = i.val - 1 := by omega
        have hlt : (cyclePrev i).val < n₁ - 1 := by rw [hpredval]; have hx := i.isLt; omega
        have hlt' : i.val - 1 < n₁ - 1 := by have hx := i.isLt; omega
        simp [sameGapBandBoundaryNext, sameGapBandCycleTag, hi, hpredval, hlt']
  | firstUpper i =>
      by_cases hi : i.val < n₁ - 1
      · have hnext : cycleNext i = ⟨i.val + 1, by omega⟩ := by
          have hlt : i.val + 1 < n₁ := by omega
          simp [cycleNext, hlt]
        change sameGapBandCycleTag hn₁ hn₂ (.lower (cycleNext i)) =
          sameGapBandCycleTag hn₁ hn₂ (.firstUpper i)
        rw [hnext]
        simp [sameGapBandCycleTag, hi]
      · have hlast : i.val = n₁ - 1 := by have hx := i.isLt; omega
        have hnext : cycleNext i = ⟨0, hn₁⟩ := by
          rw [show i = ⟨n₁ - 1, by omega⟩ from Fin.ext hlast]
          exact cycleNext_last hn₁
        change sameGapBandCycleTag hn₁ hn₂ (.lower (cycleNext i)) =
          sameGapBandCycleTag hn₁ hn₂ (.firstUpper i)
        rw [hnext]
        simp [sameGapBandCycleTag, hlast]
  | secondUpper j =>
      by_cases hj : j.val < n₂ - 1
      · have hnext : cycleNext j = ⟨j.val + 1, by omega⟩ := by
          have hlt : j.val + 1 < n₂ := by omega
          simp [cycleNext, hlt]
        change sameGapBandCycleTag hn₁ hn₂ (.upper (cycleNext j)) =
          sameGapBandCycleTag hn₁ hn₂ (.secondUpper j)
        rw [hnext]
        simp [sameGapBandCycleTag, hj]
      · have hlast : j.val = n₂ - 1 := by have hx := j.isLt; omega
        have hnext : cycleNext j = ⟨0, hn₂⟩ := by
          rw [show j = ⟨n₂ - 1, by omega⟩ from Fin.ext hlast]
          exact cycleNext_last hn₂
        change sameGapBandCycleTag hn₁ hn₂ (.upper (cycleNext j)) =
          sameGapBandCycleTag hn₁ hn₂ (.secondUpper j)
        rw [hnext]
        simp [sameGapBandCycleTag, hlast]
  | upper j =>
      by_cases hj : j.val = 0
      · have hz : j = ⟨0, hn₂⟩ := Fin.ext hj
        subst j
        simp [sameGapBandBoundaryNext, sameGapBandCycleTag]
      · have hpred := cyclePrev_ne_zero j hj
        have hpredval : (cyclePrev j).val = j.val - 1 := by omega
        have hlt : (cyclePrev j).val < n₂ - 1 := by rw [hpredval]; have hx := j.isLt; omega
        have hlt' : j.val - 1 < n₂ - 1 := by have hx := j.isLt; omega
        simp [sameGapBandBoundaryNext, sameGapBandCycleTag, hj, hpredval, hlt']

/-- The exact equivalence relation generated by following the finite dart
successor, with reversal allowed in the generated orbit relation. -/
def sameGapBandBoundaryOrbits {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    SameGapBandDart n₁ n₂ → SameGapBandDart n₁ n₂ → Prop :=
  Relation.EqvGen (fun a b : SameGapBandDart n₁ n₂ =>
    sameGapBandBoundaryNext hn₁ hn₂ a = b)

theorem sameGapBandBoundaryOrbits_tag {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {a b : SameGapBandDart n₁ n₂} (h : sameGapBandBoundaryOrbits hn₁ hn₂ a b) :
    sameGapBandCycleTag hn₁ hn₂ a = sameGapBandCycleTag hn₁ hn₂ b := by
  induction h with
  | rel a b hab => subst b; exact (sameGapBandBoundaryNext_tag hn₁ hn₂ a).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def sameGapBandRepresentative {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Option (Fin (n₁ - 1) ⊕ Fin (n₂ - 1)) → SameGapBandDart n₁ n₂
  | none => .lower ⟨0, hn₁⟩
  | some (.inl i) => .lower ⟨i.val + 1, by omega⟩
  | some (.inr j) => .secondUpper ⟨j.val, by omega⟩

theorem sameGapBandRepresentative_tag {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (x : Option (Fin (n₁ - 1) ⊕ Fin (n₂ - 1))) :
    sameGapBandCycleTag hn₁ hn₂ (sameGapBandRepresentative hn₁ hn₂ x) = x := by
  cases x with
  | none => simp [sameGapBandRepresentative, sameGapBandCycleTag]
  | some x => cases x with
    | inl i => simp [sameGapBandRepresentative, sameGapBandCycleTag]
    | inr i => simp [sameGapBandRepresentative, sameGapBandCycleTag]

theorem sameGapBandOrbit_to_representative {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (d : SameGapBandDart n₁ n₂) :
    sameGapBandBoundaryOrbits hn₁ hn₂ d
      (sameGapBandRepresentative hn₁ hn₂ (sameGapBandCycleTag hn₁ hn₂ d)) := by
  cases d with
  | lower i =>
      by_cases h : i.val = 0
      · have hi : i = ⟨0, hn₁⟩ := Fin.ext h
        rw [hi]
        simpa [sameGapBandCycleTag, sameGapBandRepresentative,
          sameGapBandBoundaryOrbits] using
          (Relation.EqvGen.refl (SameGapBandDart.lower (⟨0, hn₁⟩ : Fin n₁)))
      · have htag : sameGapBandCycleTag hn₁ hn₂ (.lower i) =
            some (Sum.inl (⟨i.val - 1, by omega⟩ : Fin (n₁ - 1))) := by
          simp [sameGapBandCycleTag, h]
        rw [htag]
        have hrep : sameGapBandRepresentative hn₁ hn₂
            (some (Sum.inl (⟨i.val - 1, by omega⟩ : Fin (n₁ - 1))) :
              Option (Fin (n₁ - 1) ⊕ Fin (n₂ - 1))) = .lower i := by
          apply congrArg SameGapBandDart.lower
          apply Fin.ext
          simp
          omega
        rw [hrep]
        exact Relation.EqvGen.refl _
  | firstUpper i =>
      by_cases h : i.val < n₁ - 1
      · have htag : sameGapBandCycleTag hn₁ hn₂ (.firstUpper i) =
            some (Sum.inl (⟨i.val, h⟩ : Fin (n₁ - 1))) := by
          simp [sameGapBandCycleTag, h]
        rw [htag]
        have hnext : sameGapBandBoundaryNext hn₁ hn₂ (.firstUpper i) =
            .lower (⟨i.val + 1, by omega⟩ : Fin n₁) := by
          have hlt : i.val + 1 < n₁ := by omega
          simp [sameGapBandBoundaryNext, cycleNext, hlt]
        have hrep : sameGapBandRepresentative hn₁ hn₂
            (some (Sum.inl (⟨i.val, h⟩ : Fin (n₁ - 1))) :
              Option (Fin (n₁ - 1) ⊕ Fin (n₂ - 1))) =
                .lower (⟨i.val + 1, by omega⟩ : Fin n₁) := by
          rfl
        rw [hrep]
        exact Relation.EqvGen.rel _ _ hnext
      · have hlast : i.val = n₁ - 1 := by have := i.isLt; omega
        have hi : i = ⟨n₁ - 1, by omega⟩ := Fin.ext hlast
        rw [hi]
        have htag : sameGapBandCycleTag hn₁ hn₂
            (.firstUpper (⟨n₁ - 1, by omega⟩ : Fin n₁)) = none := by
          simp [sameGapBandCycleTag]
        rw [htag]
        have hnext : sameGapBandBoundaryNext hn₁ hn₂
            (.firstUpper (⟨n₁ - 1, by omega⟩ : Fin n₁)) = .lower ⟨0, hn₁⟩ := by
          change SameGapBandDart.lower (cycleNext (⟨n₁ - 1, by omega⟩ : Fin n₁)) =
            SameGapBandDart.lower (⟨0, hn₁⟩ : Fin n₁)
          rw [cycleNext_last hn₁]
        exact Relation.EqvGen.rel _ _ hnext
  | secondUpper j =>
      by_cases h : j.val < n₂ - 1
      · have htag : sameGapBandCycleTag hn₁ hn₂ (.secondUpper j) =
            some (Sum.inr (⟨j.val, h⟩ : Fin (n₂ - 1))) := by
          simp [sameGapBandCycleTag, h]
        rw [htag]
        have hrep : sameGapBandRepresentative hn₁ hn₂
            (some (Sum.inr (⟨j.val, h⟩ : Fin (n₂ - 1))) :
              Option (Fin (n₁ - 1) ⊕ Fin (n₂ - 1))) = .secondUpper j := by
          congr 1
        rw [hrep]
        exact Relation.EqvGen.refl _
      · have hlast : j.val = n₂ - 1 := by have := j.isLt; omega
        have hj : j = ⟨n₂ - 1, by omega⟩ := Fin.ext hlast
        rw [hj]
        have htag : sameGapBandCycleTag hn₁ hn₂
            (.secondUpper (⟨n₂ - 1, by omega⟩ : Fin n₂)) = none := by
          simp [sameGapBandCycleTag]
        rw [htag]
        have hnext : sameGapBandBoundaryNext hn₁ hn₂ (.lower ⟨0, hn₁⟩) =
            .secondUpper (⟨n₂ - 1, by omega⟩ : Fin n₂) := by
          simp [sameGapBandBoundaryNext]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hnext)
  | upper j =>
      by_cases h : j.val = 0
      · have hj : j = ⟨0, hn₂⟩ := Fin.ext h
        rw [hj]
        have htag : sameGapBandCycleTag hn₁ hn₂
            (.upper (⟨0, hn₂⟩ : Fin n₂)) = none := by
          simp [sameGapBandCycleTag]
        rw [htag]
        have h₁ : sameGapBandBoundaryNext hn₁ hn₂
            (.upper (⟨0, hn₂⟩ : Fin n₂)) =
              .firstUpper (⟨n₁ - 1, by omega⟩ : Fin n₁) := by
          simp [sameGapBandBoundaryNext]
        have h₂ : sameGapBandBoundaryNext hn₁ hn₂
            (.firstUpper (⟨n₁ - 1, by omega⟩ : Fin n₁)) = .lower ⟨0, hn₁⟩ := by
          have hz : cycleNext (⟨n₁ - 1, by omega⟩ : Fin n₁) = ⟨0, hn₁⟩ :=
            cycleNext_last hn₁
          change SameGapBandDart.lower (cycleNext (⟨n₁ - 1, by omega⟩ : Fin n₁)) =
            SameGapBandDart.lower (⟨0, hn₁⟩ : Fin n₁)
          rw [hz]
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h₁)
          (Relation.EqvGen.rel _ _ h₂)
      · have htag : sameGapBandCycleTag hn₁ hn₂ (.upper j) =
            some (Sum.inr (⟨j.val - 1, by omega⟩ : Fin (n₂ - 1))) := by
          simp [sameGapBandCycleTag, h]
        rw [htag]
        have hnext : sameGapBandBoundaryNext hn₁ hn₂ (.upper j) =
            .secondUpper (⟨j.val - 1, by omega⟩ : Fin n₂) := by
          simp [sameGapBandBoundaryNext, cyclePrev, h]
        have hrep : sameGapBandRepresentative hn₁ hn₂
            (some (Sum.inr (⟨j.val - 1, by omega⟩ : Fin (n₂ - 1))) :
              Option (Fin (n₁ - 1) ⊕ Fin (n₂ - 1))) =
                .secondUpper (⟨j.val - 1, by omega⟩ : Fin n₂) := by
          rfl
        rw [hrep]
        exact Relation.EqvGen.rel _ _ hnext

theorem sameGapBandBoundaryOrbit_iff_tag_eq {n₁ n₂ : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (a b : SameGapBandDart n₁ n₂) :
    sameGapBandBoundaryOrbits hn₁ hn₂ a b ↔
      sameGapBandCycleTag hn₁ hn₂ a = sameGapBandCycleTag hn₁ hn₂ b := by
  constructor
  · exact sameGapBandBoundaryOrbits_tag hn₁ hn₂
  · intro h
    have ha := sameGapBandOrbit_to_representative hn₁ hn₂ a
    have hb := sameGapBandOrbit_to_representative hn₁ hn₂ b
    rw [h] at ha
    exact Relation.EqvGen.trans _ _ _ ha hb.symm

def sameGapBandBoundaryOrbitSetoid {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Setoid (SameGapBandDart n₁ n₂) :=
  Relation.EqvGen.setoid (fun a b : SameGapBandDart n₁ n₂ =>
    sameGapBandBoundaryNext hn₁ hn₂ a = b)

def sameGapBandBoundaryOrbitEquiv {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Quotient (sameGapBandBoundaryOrbitSetoid hn₁ hn₂) ≃
      Option (Fin (n₁ - 1) ⊕ Fin (n₂ - 1)) := by
  classical
  apply Equiv.ofBijective
    (Quotient.lift (sameGapBandCycleTag hn₁ hn₂) (by
      intro a b h
      exact sameGapBandBoundaryOrbits_tag hn₁ hn₂ h))
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := Quotient.exists_rep a
    obtain ⟨y, rfl⟩ := Quotient.exists_rep b
    change sameGapBandCycleTag hn₁ hn₂ x = sameGapBandCycleTag hn₁ hn₂ y at hab
    apply Quotient.sound
    exact (sameGapBandBoundaryOrbit_iff_tag_eq hn₁ hn₂ x y).mpr hab
  · intro x
    refine ⟨Quotient.mk _ (sameGapBandRepresentative hn₁ hn₂ x), ?_⟩
    exact sameGapBandRepresentative_tag hn₁ hn₂ x

/-- The declared finite dart permutation has exactly `n₁+n₂-1` cycles.
This is not yet a theorem identifying those cycles with the boundary
components of the article's geometric pregluing. -/
theorem sameGapRibbon_boundary_cycle_count {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Nat.card (Quotient (sameGapBandBoundaryOrbitSetoid hn₁ hn₂)) = n₁ + n₂ - 1 := by
  rw [Nat.card_congr (sameGapBandBoundaryOrbitEquiv hn₁ hn₂)]
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  omega


end SteklovLean.Realization.Finite



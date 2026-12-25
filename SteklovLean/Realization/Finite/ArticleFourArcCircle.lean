module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import SteklovLean.Realization.Finite.NormalizedWalkCircle
public import SteklovLean.Realization.Finite.PhysicalWalkCircle

@[expose] public section

/-! A four-arc circle criterion for the physical sphere slice. -/
noncomputable section
open Set Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open NormalizedWalkCircle PhysicalWalkCircle

variable {X : Type} [TopologicalSpace X] {a b c d : X}

theorem simple_join (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hne : a ≠ c) (hmeet : ∀ x ∈ range p, x ∈ range q → x = b) :
    Function.Injective (p.trans q) := by
  have hm (s t : unitInterval) (h : p s = q t) : (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
    have e := hmeet _ (mem_range_self s) ⟨t,h.symm⟩
    exact .inl ⟨hp (e.trans p.target.symm),hq (h.symm.trans (e.trans q.source.symm))⟩
  intro s t h
  rcases path_trans_eq_implies_same_or_outer_endpoints p q hp hq hm s t h with h'|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h'
  · simp [hne] at h
  · simp [Ne.symm hne] at h

theorem simple_double_arc [T2Space X] (p q : Path a b)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ x ∈ range p, x ∈ range q → x = a ∨ x = b) :
    Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(range p ∪ range q)) := by
  have hr : Function.Injective q.symm := by
    intro s t h
    exact unitInterval.symm_bijective.injective (hq h)
  have hm (s t : unitInterval) (h : p s = q.symm t) :
      (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
    have hq' : p s ∈ range q.symm := ⟨t,h.symm⟩
    rw [Path.symm_range] at hq'
    rcases hmeet _ (mem_range_self s) hq' with e|e
    · exact .inr ⟨hp (e.trans p.source.symm),hr (h.symm.trans (e.trans q.symm.target.symm))⟩
    · exact .inl ⟨hp (e.trans p.target.symm),hr (h.symm.trans (e.trans q.symm.source.symm))⟩
  let γ := p.trans q.symm
  have hi : Function.Injective (closedPathCircle γ) := by
    have rep (z : AddCircle (1:ℝ)) : ∃ t : unitInterval, (t.val : AddCircle (1:ℝ)) = z := by
      have hz : z ∈ ((↑) : ℝ → AddCircle (1:ℝ)) '' Ico 0 (0+1) := by
        rw [AddCircle.coe_image_Ico_eq]
        exact mem_univ _
      obtain ⟨t,ht,rfl⟩ := hz
      exact ⟨⟨t,ht.1,by simpa using ht.2.le⟩,rfl⟩
    intro z w h
    obtain ⟨s,rfl⟩ := rep z
    obtain ⟨t,rfl⟩ := rep w
    rw [closedPathCircle_apply,closedPathCircle_apply] at h
    rcases path_trans_eq_implies_same_or_outer_endpoints p q.symm hp hr hm s t h with
      rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [AddCircle.coe_period]
  have emb := (closedPathCircle_continuous γ).isClosedEmbedding hi
  have e : range (closedPathCircle γ) = range p ∪ range q := by
    rw [closedPathCircle_range,Path.trans_range,Path.symm_range]
  exact ⟨emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr e)⟩

theorem four_arc_circle [T2Space X] (p : Path a b) (q : Path b d) (u : Path a c) (v : Path c d)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hpv : Disjoint (range p) (range v)) (hqu : Disjoint (range q) (range u))
    (hs : ∀ x ∈ range p ∪ range v, x ∈ range u → x = a ∨ x = c)
    (ht : ∀ x ∈ range p ∪ range v, x ∈ range q → x = b ∨ x = d) :
    Nonempty (AddCircle (1:ℝ) ≃ₜ ↥(range p ∪ range u ∪ range v ∪ range q)) := by
  have ha : a ∈ range p := ⟨0,p.source⟩
  have hb : b ∈ range p := ⟨1,p.target⟩
  have hc : c ∈ range v := ⟨0,v.source⟩
  have hd : d ∈ range v := ⟨1,v.target⟩
  have ne : a ≠ d := fun h => disjoint_left.mp hpv ha (h.symm ▸ hd)
  have i := simple_join p q hp hq ne (fun x hx hy =>
    (ht x (.inl hx) hy).resolve_right (fun h => disjoint_left.mp hpv hx (h.symm ▸ hd)))
  have j := simple_join u v hu hv ne (fun x hx hy =>
    (hs x (.inr hy) hx).resolve_left (fun h => disjoint_left.mp hpv (h.symm ▸ ha) hy))
  have e : range p ∪ range u ∪ range v ∪ range q =
      range (p.trans q) ∪ range (u.trans v) := by
    rw [Path.trans_range,Path.trans_range]
    ext
    simp only [mem_union]
    tauto
  rw [e]
  apply simple_double_arc _ _ i j
  rw [Path.trans_range,Path.trans_range]
  rintro x (hx|hx) (hy|hy)
  · exact .inl ((hs _ (.inl hx) hy).resolve_right (fun h => disjoint_left.mp hpv hx (h.symm ▸ hc)))
  · exact (disjoint_left.mp hpv hx hy).elim
  · exact (disjoint_left.mp hqu hx hy).elim
  · exact .inr ((ht _ (.inr hy) hx).resolve_left (fun h => disjoint_left.mp hpv (h.symm ▸ hb) hy))

end SteklovLean.Realization.Finite.BridgeScale

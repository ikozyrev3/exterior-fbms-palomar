module

public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ArticleForcedCoreIntersection

@[expose] public section

/-! A single embedded rectangle for the forced half-core and both
collars. Binary gluing keeps the angular parameter on the attaching arc. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

abbrev RectMap := coreRectangle → ExteriorAmbient

section
variable {A : Type}

def startEdge (F : (Icc (0:ℝ) 1 × A → ExteriorAmbient)) (φ : A) := F (⟨0,by simp⟩,φ)
def endEdge (F : (Icc (0:ℝ) 1 × A → ExteriorAmbient)) (φ : A) := F (⟨1,by simp⟩,φ)

def leftRect (p : (Icc (0:ℝ) 1 × A)) : (Icc (0:ℝ) 1 × A) :=
  (⟨min (2*p.1.val) 1,le_min (by linarith [p.1.property.1]) zero_le_one,
    min_le_right _ _⟩,p.2)

def rightRect (p : (Icc (0:ℝ) 1 × A)) : (Icc (0:ℝ) 1 × A) :=
  (⟨max (2*p.1.val-1) 0,le_max_right _ _,max_le (by linarith [p.1.property.2])
    zero_le_one⟩,p.2)

def appendRect (F G : (Icc (0:ℝ) 1 × A → ExteriorAmbient)) (p : (Icc (0:ℝ) 1 × A)) :=
  if 2*p.1.val ≤ 1 then F (leftRect p) else G (rightRect p)

theorem append_edges (F G : (Icc (0:ℝ) 1 × A → ExteriorAmbient)) :
    startEdge (appendRect F G) = startEdge F ∧ endEdge (appendRect F G) = endEdge G := by
  constructor <;> funext φ
  · unfold startEdge appendRect
    rw [ite_eq_left (by norm_num)]
    exact congrArg F (Prod.ext (Subtype.ext (by norm_num [leftRect])) rfl)
  · unfold endEdge appendRect
    rw [ite_eq_right (by norm_num)]
    exact congrArg G (Prod.ext (Subtype.ext (by norm_num [rightRect])) rfl)

theorem append_cross {F G : (Icc (0:ℝ) 1 × A → ExteriorAmbient)}
    (hg : Function.Injective G) (hjoin : endEdge F = startEdge G)
    (hi : range F ∩ range G = range (endEdge F))
    {p q : (Icc (0:ℝ) 1 × A)} (hq : ¬ 2*q.1.val ≤ 1)
    (he : F (leftRect p) = G (rightRect q)) : False := by
  have h : F (leftRect p) ∈ range F ∩ range G :=
    ⟨⟨_,rfl⟩,⟨_,he.symm⟩⟩
  rw [hi,hjoin] at h
  obtain ⟨φ,hφ⟩ := h
  have E := hg (hφ.trans he)
  have hz : 0 = max (2*q.1.val-1) 0 := congrArg (fun x : (Icc (0:ℝ) 1 × A) => x.1.val) E
  linarith [le_max_left (2*q.1.val-1) 0]

variable [TopologicalSpace A] [CompactSpace A]

theorem append_geometry (F G : (Icc (0:ℝ) 1 × A → ExteriorAmbient)) (hf : IsClosedEmbedding F)
    (hg : IsClosedEmbedding G) (hjoin : endEdge F = startEdge G)
    (hi : range F ∩ range G = range (endEdge F)) :
    IsClosedEmbedding (appendRect F G) ∧ range (appendRect F G) = range F ∪ range G := by
  have hl : Continuous (leftRect (A := A)) := by unfold leftRect; fun_prop
  have hr : Continuous (rightRect (A := A)) := by unfold rightRect; fun_prop
  have hmid (p : (Icc (0:ℝ) 1 × A)) (h : 2*p.1.val = 1) :
      F (leftRect p) = G (rightRect p) := by
    have e := congrFun hjoin p.2
    unfold endEdge startEdge at e
    have L : leftRect p = (⟨1,by simp⟩,p.2) := Prod.ext (Subtype.ext (by simp [leftRect,h])) rfl
    have R : rightRect p = (⟨0,by simp⟩,p.2) := Prod.ext (Subtype.ext (by simp [rightRect,h])) rfl
    rw [L,R]
    exact e
  have hcont : Continuous (appendRect F G) :=
    (hf.continuous.comp hl).if_le (hg.continuous.comp hr)
      (show Continuous (fun p : (Icc (0:ℝ) 1 × A) => 2*p.1.val) by fun_prop) continuous_const hmid
  constructor
  · apply hcont.isClosedEmbedding
    intro p q h
    unfold appendRect at h
    split at h <;> rename_i hp <;> split at h <;> rename_i hq
    · have E := hf.injective h
      have H := congrArg (fun x : (Icc (0:ℝ) 1 × A) => x.1.val) E
      simp only [leftRect,min_eq_left hp,min_eq_left hq] at H
      exact Prod.ext (Subtype.ext (by linarith)) (by simpa [leftRect,rightRect] using congrArg Prod.snd E)
    · exact (append_cross hg.injective hjoin hi hq h).elim
    · exact (append_cross hg.injective hjoin hi hp h.symm).elim
    · have E := hg.injective h
      have H := congrArg (fun x : (Icc (0:ℝ) 1 × A) => x.1.val) E
      simp only [rightRect,max_eq_left (show 0 ≤ 2*p.1.val-1 by linarith),
        max_eq_left (show 0 ≤ 2*q.1.val-1 by linarith)] at H
      exact Prod.ext (Subtype.ext (by linarith)) (by simpa [leftRect,rightRect] using congrArg Prod.snd E)
  ext X
  constructor
  · rintro ⟨p,rfl⟩
    unfold appendRect
    split
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  rintro (⟨p,rfl⟩ | ⟨p,rfl⟩)
  · let q : (Icc (0:ℝ) 1 × A) := (⟨p.1.val/2,by constructor <;> linarith [p.1.property.1,
        p.1.property.2]⟩,p.2)
    have hq : 2*q.1.val = p.1.val := by dsimp [q]; ring
    refine ⟨q,?_⟩
    unfold appendRect
    rw [ite_eq_left (hq.le.trans p.1.property.2)]
    exact congrArg F (Prod.ext (Subtype.ext (by simp [leftRect,hq,min_eq_left p.1.property.2])) rfl)
  · let q : (Icc (0:ℝ) 1 × A) := (⟨(p.1.val+1)/2,by constructor <;> linarith [p.1.property.1,
        p.1.property.2]⟩,p.2)
    have hq : 2*q.1.val = p.1.val+1 := by dsimp [q]; ring
    have E : rightRect q = p := Prod.ext (Subtype.ext (by
      simp [rightRect,hq,max_eq_left p.1.property.1])) rfl
    refine ⟨q,?_⟩
    unfold appendRect
    split
    · rename_i h
      rw [hmid q (by linarith [p.1.property.1]),E]
    · rw [E]

theorem triple_geometry (F G H : (Icc (0:ℝ) 1 × A → ExteriorAmbient)) (hf : IsClosedEmbedding F)
    (hg : IsClosedEmbedding G) (hh : IsClosedEmbedding H)
    (hl : endEdge F = startEdge G) (hr : endEdge G = startEdge H)
    (hi : range G ∩ range F = range (startEdge G))
    (hj : range G ∩ range H = range (endEdge G))
    (hd : Disjoint (range F) (range H)) :
    IsClosedEmbedding (appendRect (appendRect F G) H) ∧
    range (appendRect (appendRect F G) H) = range G ∪ range H ∪ range F := by
  obtain ⟨he,hfg⟩ := append_geometry F G hf hg hl (by rw [inter_comm,hi,hl])
  have E := (append_edges F G).2
  obtain ⟨h,h'⟩ := append_geometry _ H he hh (E.trans hr) (by
    rw [hfg,union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp hd,empty_union,hj,E])
  exact ⟨h,by rw [h',hfg,union_assoc,union_comm]⟩

end

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)
    (B : ℝ → ℝ → ℝ) (hsmall : 4*ρ < 1)
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ)

def extendedRectangle (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ)
    (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) : RectMap :=
  let f := interpolant χ a k c ρ B gap outer
  appendRect (appendRect (collarRectangle ρ true (f (-1))) (rectangleMap χ a k c ρ B))
    (collarRectangle ρ false (f 1))

include hc he hs hn hm ha hk hb hr hsmall in
theorem extendedRectangle_geometry
    (hcore : IsClosedEmbedding (coreMap χ a k c ρ B))
    (hcollar : ∀ d : ℝ, |d| = 1 →
      IsClosedEmbedding (collarMap ρ (interpolant χ a k c ρ B gap outer d)))
    (hd : Disjoint (collarImage ρ (interpolant χ a k c ρ B gap outer (-1)))
      (collarImage ρ (interpolant χ a k c ρ B gap outer 1))) :
    IsClosedEmbedding (extendedRectangle χ a k c ρ B gap outer) ∧
    range (extendedRectangle χ a k c ρ B gap outer) = extendedPatch χ a k c ρ B gap outer := by
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hr
  let f := interpolant χ a k c ρ B gap outer
  let F := collarRectangle ρ true (f (-1))
  let G := rectangleMap χ a k c ρ B
  let H := collarRectangle ρ false (f 1)
  obtain ⟨hf,ef⟩ := collarRectangle_geometry hρ true (f (-1)) (hcollar _ (by norm_num))
  obtain ⟨hh,eh⟩ := collarRectangle_geometry hρ false (f 1) (hcollar _ abs_one)
  obtain ⟨hg,eg,_⟩ := rectangle_geometry hc he hs hn hm ha hk hb hr B hcore
  have hl : endEdge F = startEdge G := by
    funext φ
    have e := (rectangle_seam hc he hs hn hm ha hk hb hr B φ ⟨0,by simp⟩ (-1)
      (.inl ⟨rfl,rfl⟩) gap outer).2
    simpa [endEdge,startEdge,F,G,collarRectangle,radialPoint,f] using e.symm
  have hu : endEdge G = startEdge H := by
    funext φ
    have e := (rectangle_seam hc he hs hn hm ha hk hb hr B φ ⟨1,by simp⟩ 1
      (.inr ⟨rfl,rfl⟩) gap outer).2
    simpa [endEdge,startEdge,H,G,collarRectangle,radialPoint,f] using e
  have hi : range G ∩ range F = range (startEdge G) := by
    unfold G F
    rw [eg,ef]
    exact core_collar_inter hc he hs hn hm ha hk hb hr B hsmall ⟨0,by simp⟩ (-1)
      (.inl ⟨rfl,rfl⟩) gap outer
  have hj : range G ∩ range H = range (endEdge G) := by
    unfold G H
    rw [eg,eh]
    exact core_collar_inter hc he hs hn hm ha hk hb hr B hsmall ⟨1,by simp⟩ 1
      (.inr ⟨rfl,rfl⟩) gap outer
  obtain ⟨h,heq⟩ := triple_geometry F G H hf hg hh hl hu hi hj (by unfold F H; rw [ef,eh]; exact hd)
  unfold F G H at heq
  rw [eg,ef,eh] at heq
  exact ⟨h,heq⟩

open ScaledHolder


/-- The two attaching maps on the original sheets at radius 4ρ. -/
def outerArc (ρ : ℝ) (f : ℝ × ℝ → ℝ) (φ : coreAngles) :=
  sphereChart (articlePregluingVerticalGraphPoint f (ray φ (4*ρ)))

theorem outer_value (hρ : 0 < ρ) (d : ℝ) (φ : coreAngles) :
    sphereChart (articlePregluingVerticalGraphPoint (interpolant χ a k c ρ B gap outer d)
      (ray φ (4*ρ))) = outerArc ρ (outer d) φ := by
  unfold outerArc articlePregluingVerticalGraphPoint interpolant
  rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _
    (by rw [ray_square]; nlinarith),
    articlePregluingOuterInterpolation_eq_outer hρ _ _ _ (ray_square _ _).ge]

theorem extendedRectangle_ends (χ : ℝ → ℝ) (a k c : ℝ) (hρ : 0 < ρ) :
    startEdge (extendedRectangle χ a k c ρ B gap outer) = outerArc ρ (outer (-1)) ∧
    endEdge (extendedRectangle χ a k c ρ B gap outer) = outerArc ρ (outer 1) := by
  unfold extendedRectangle
  dsimp only
  rw [(append_edges _ _).1,(append_edges _ _).1,(append_edges _ _).2]
  constructor <;> funext φ
  · change sphereChart (articlePregluingVerticalGraphPoint _
      (ray φ (ρ+3*ρ*(1-0)))) = _
    rw [show ρ+3*ρ*(1-0) = 4*ρ by ring]
    exact outer_value B gap outer hρ (-1) φ
  · change sphereChart (articlePregluingVerticalGraphPoint _
      (ray φ (ρ+3*ρ*1))) = _
    rw [show ρ+3*ρ*1 = 4*ρ by ring]
    exact outer_value B gap outer hρ 1 φ

end SteklovLean.Realization.Finite.BridgeScale

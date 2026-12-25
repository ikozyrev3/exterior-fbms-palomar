module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Topology.VectorBundle.FiniteDimensional

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-!
# The gradient of a covector field on a Riemannian bundle is continuous

This is the piece of infrastructure a Sobolev space on a manifold cannot do without.  `|df|_g` and
the gradient field are what `W^{1,2}` is built from, and both are meaningless until one knows that
raising an index — passing from `df` to `∇f` through the metric — preserves continuity.  Mathlib
has Riemannian bundles (`IsContinuousRiemannianBundle`) and it has the fibrewise Riesz
isomorphism, but nothing joining them: no statement that the fibrewise Riesz map varies
continuously with the base point.

The proof is the classical one, made explicit.  Over a trivialization the metric is a continuous
family of Gram matrices in a frame, raising an index is solving a linear system, and inverting a
matrix is continuous.  Nothing here is about manifolds; it is a statement about vector bundles.

## Main results

* `frame`, `gram` — the frame induced by a trivialization and its Gram matrix, both continuous.
* `isUnit_gramOp` — the Gram operator is invertible: a Gram matrix of a basis is nondegenerate.
* `continuousAt_gradient` — **if the components of a covector field along a continuous frame are
  continuous, its metric dual is a continuous section.**
* `tendsto_norm_of_tendsto_components` — pointwise: a covector whose components along the frame
  are small is small.  This is what turns "the components of `df` vanish" into "`|df|_g` vanishes",
  and it needs no uniformity in the base point, so no continuity.
-/

open Bundle Set Module Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace SteklovLean.RiemannianGradient

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-! ## 1. The frame of a trivialization -/

/-- the frame of `E x` obtained by pushing a basis of the model fibre through a trivialization -/
def frame (τ : Trivialization F (π F E)) [τ.IsLinear ℝ] (eb : Basis ι ℝ F) (i : ι) (x : B) :
    E x := τ.symmL ℝ x (eb i)

variable (τ : Trivialization F (π F E)) [τ.IsLinear ℝ] (eb : Basis ι ℝ F)


/-- the frame really is a basis of the fibre -/
def frameBasis {x : B} (hx : x ∈ τ.baseSet) : Basis ι ℝ (E x) :=
  eb.map (τ.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
theorem frameBasis_apply {x : B} (hx : x ∈ τ.baseSet) (i : ι) :
    frameBasis τ eb hx i = frame τ eb i x := by
  have h : ((τ.continuousLinearEquivAt ℝ x hx).symm : F → E x) = τ.symmL ℝ x :=
    τ.symm_continuousLinearEquivAt_eq hx
  show (τ.continuousLinearEquivAt ℝ x hx).symm (eb i) = τ.symmL ℝ x (eb i)
  rw [← h]


section GramSchmidtFin2

variable [FiniteDimensional ℝ F]


end GramSchmidtFin2

omit [Fintype ι] [DecidableEq ι] in
/-- On the base set, the frame used for the Gram calculation is exactly Mathlib's atlas local
frame.  The equality makes the existing smooth-local-frame API available without claiming that a
trivialization's junk values outside its base set carry geometric meaning. -/
theorem frame_eq_localFrame_of_mem [MemTrivializationAtlas τ] {x : B} (hx : x ∈ τ.baseSet)
    (i : ι) : frame τ eb i x = τ.localFrame eb i x := by
  rw [τ.localFrame_apply_of_mem_baseSet eb hx]
  change τ.symmL ℝ x (eb i) = (τ.linearEquivAt ℝ x hx).symm (eb i)
  rw [τ.linearEquivAt_symm_apply]
  exact τ.symmL_apply (R := ℝ) hx (eb i)

omit [Fintype ι] [DecidableEq ι] in
/-- An atlas local trivialization supplies `C^n` regularity for the Gram frame at every point of
its base set.  This is a local fact about the actual frame used in the Riesz construction, not a
global frame or a chart-overlap assertion. -/
theorem contMDiffAt_frame_of_mem
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B] {n : ℕ∞ω}
    [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ] {x : B}
    (hx : x ∈ τ.baseSet) (i : ι) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x := by
  have hlocal := contMDiffAt_localFrame_of_mem (I := IB) n τ eb i hx
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' F y) (frame_eq_localFrame_of_mem τ eb hy i)

/-- A vector-bundle section which is regular on an open neighbourhood has a globally regular
representative with the same germ at the chosen point.  The construction is the actual local
section multiplied by a smooth bump whose topological support stays inside the open set. -/
theorem exists_contMDiff_global_germ_of_contMDiffOn
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    [T2Space B] [IsManifold IB ∞ B] {n : ℕ∞ω} [ENat.LEInfty n]
    [ContMDiffVectorBundle n F E IB]
    {u : Set B} (hu : IsOpen u) {s : Π y : B, E y}
    (hs : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) n (T% s) u) {x : B} (hx : x ∈ u) :
    ∃ s' : Π y : B, E y, ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (T% s') ∧
      ∀ᶠ y in nhds x, s y = s' y := by
  have huN : u ∈ nhds x := hu.mem_nhds hx
  rcases (SmoothBumpFunction.nhds_basis_support (I := IB) huN).mem_iff.mp huN with
    ⟨φ, hφsub, _⟩
  refine ⟨(φ : B → ℝ) • s, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport
      (((φ.contMDiff).of_le ENat.LEInfty.out).contMDiffOn) hu hφsub hs
  · filter_upwards [φ.eventuallyEq_one] with y hy
    change s y = φ y • s y
    have hy' : φ y = (1 : ℝ) := by simpa using hy
    rw [hy', one_smul]

omit [Fintype ι] [DecidableEq ι] in
/-- The actual frame of an atlas trivialization has a globally regular representative with the
same germ at each point of its base set.  Values outside the base set remain irrelevant: the bump
support is contained in that base set before the local frame is multiplied. -/
theorem exists_contMDiff_global_germ_frame_of_mem
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    [T2Space B] [IsManifold IB ∞ B] {n : ℕ∞ω} [ENat.LEInfty n]
    [ContMDiffVectorBundle n F E IB]
    [MemTrivializationAtlas τ] {x : B} (hx : x ∈ τ.baseSet) (i : ι) :
    ∃ s : Π y : B, E y, ContMDiff IB (IB.prod 𝓘(ℝ, F)) n (T% s) ∧
      ∀ᶠ y in nhds x, frame τ eb i y = s y := by
  apply exists_contMDiff_global_germ_of_contMDiffOn IB τ.open_baseSet
    (s := fun y ↦ frame τ eb i y) _ hx
  refine (τ.contMDiffOn_localFrame_baseSet (n := n) eb i).congr ?_
  intro y hy
  exact congrArg (TotalSpace.mk' F y) (frame_eq_localFrame_of_mem τ eb hy i)


omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
/-- a vector orthogonal to the whole frame is zero -/
theorem eq_zero_of_inner_frame_eq_zero {x : B} (hx : x ∈ τ.baseSet) {w : E x}
    (h : ∀ i, ⟪w, frame τ eb i x⟫ = 0) : w = 0 := by
  have hbasis := frameBasis τ eb hx
  have hspan : ∀ v : E x, ⟪w, v⟫ = 0 := by
    intro v
    have hv : v ∈ Submodule.span ℝ (Set.range (fun i ↦ frame τ eb i x)) := by
      have hr : Set.range (fun i ↦ frame τ eb i x) = Set.range (frameBasis τ eb hx) := by
        ext y
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i, (frameBasis_apply τ eb hx i)⟩
        · rintro ⟨i, rfl⟩
          exact ⟨i, (frameBasis_apply τ eb hx i).symm⟩
      rw [hr, (frameBasis τ eb hx).span_eq]
      trivial
    induction hv using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact h i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_right, ha, mul_zero]
  exact inner_self_eq_zero.1 (hspan w)

omit [VectorBundle ℝ F E] [Fintype ι] [DecidableEq ι] in
theorem eq_of_inner_frame_eq {x : B} (hx : x ∈ τ.baseSet) {u u' : E x}
    (h : ∀ i, ⟪u, frame τ eb i x⟫ = ⟪u', frame τ eb i x⟫) : u = u' := by
  have hsub : u - u' = 0 := by
    refine eq_zero_of_inner_frame_eq_zero τ eb hx (fun i ↦ ?_)
    rw [inner_sub_left, h i, sub_self]
  exact sub_eq_zero.1 hsub

/-! ## 2. The Gram operator -/

variable [IsContinuousRiemannianBundle F E]

/-- the Gram matrix of the frame -/
def gram (i j : ι) (x : B) : ℝ := ⟪frame τ eb i x, frame τ eb j x⟫


omit [Fintype ι] [DecidableEq ι] [IsContinuousRiemannianBundle F E] in
/-- A Gram coefficient is `C^n` at a point as soon as the two frame sections are `C^n` there.
This uses the smooth Riemannian-metric hypothesis, but does not claim that an arbitrary continuous
trivialization frame is smooth; that separate local-frame premise is retained explicitly. -/
theorem contMDiffAt_gram_of_contMDiff_frame
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F E] {x : B} (i j : ι)
    (hi : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x)
    (hj : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb j y : TotalSpace F E)) x) :
    ContMDiffAt IB 𝓘(ℝ, ℝ) n (gram τ eb i j) x := by
  change ContMDiffAt IB 𝓘(ℝ, ℝ) n
    (fun y ↦ ⟪frame τ eb i y, frame τ eb j y⟫) x
  exact hi.inner_bundle hj

/-- the Gram matrix, as an operator on coordinate space -/
def gramOp (x : B) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ∑ i, ∑ j, (gram τ eb i j x) •
    ((ContinuousLinearMap.single ℝ (fun _ : ι ↦ ℝ) i).comp (ContinuousLinearMap.proj j))

omit [IsContinuousRiemannianBundle F E] in
/-- The coordinate Gram operator is `C^n` at a point when its frame sections are `C^n` there.
This is the smooth-metric half of the local Riesz calculation: it remains conditional on the
chosen frame's bundle regularity and does not assert a globally smooth trivialization. -/
theorem contMDiffAt_gramOp_of_contMDiff_frame
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [IsContMDiffRiemannianBundle IB n F E] {x : B}
    (hframe : ∀ i, ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x := by
  unfold gramOp
  apply ContMDiffAt.sum
  intro i _
  apply ContMDiffAt.sum
  intro j _
  exact (contMDiffAt_gram_of_contMDiff_frame τ eb IB i j (hframe i) (hframe j)).smul
    contMDiffAt_const

omit [IsContinuousRiemannianBundle F E] in
/-- For an atlas trivialization, the local Gram operator is `C^n` without a separately supplied
frame-smoothness premise.  It uses precisely the standard smooth local frame of a
`ContMDiffVectorBundle`; this remains a pointwise chart statement. -/
theorem contMDiffAt_gramOp_of_atlas
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ]
    [IsContMDiffRiemannianBundle IB n F E] {x : B} (hx : x ∈ τ.baseSet) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x :=
  contMDiffAt_gramOp_of_contMDiff_frame τ eb IB
    (fun i ↦ contMDiffAt_frame_of_mem τ eb IB hx i)

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
theorem gramOp_apply (x : B) (a : ι → ℝ) (k : ι) :
    gramOp τ eb x a k = ∑ j, gram τ eb k j x * a j := by
  simp only [gramOp, sum_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  simp [Pi.single_apply]


omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- **The Gram operator of a frame is invertible.** -/
theorem isUnit_gramOp {x : B} (hx : x ∈ τ.baseSet) : IsUnit (gramOp τ eb x) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective ((gramOp τ eb x) : (ι → ℝ) → (ι → ℝ)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha'
    set u : E x := ∑ j, a j • frame τ eb j x with hu
    have hzero : ∀ i, ⟪frame τ eb i x, u⟫ = 0 := by
      intro i
      rw [hu, inner_sum]
      have : ∀ j, ⟪frame τ eb i x, a j • frame τ eb j x⟫ = gram τ eb i j x * a j := by
        intro j
        rw [real_inner_smul_right, gram]
        ring
      rw [Finset.sum_congr rfl (fun j _ ↦ this j), ← gramOp_apply τ eb x a i, ha']
      rfl
    have hu0 : u = 0 := by
      refine eq_zero_of_inner_frame_eq_zero τ eb hx (fun i ↦ ?_)
      rw [real_inner_comm]
      exact hzero i
    have hli := (frameBasis τ eb hx).linearIndependent
    have hrep : ∑ j, a j • (frameBasis τ eb hx) j = 0 := by
      rw [Finset.sum_congr rfl (fun j _ ↦ by rw [frameBasis_apply])]
      exact hu0
    have hzeroa := (Fintype.linearIndependent_iff.1 hli) a hrep
    funext k
    exact hzeroa k
  refine ⟨hinj, ?_⟩
  have hlin : Function.Injective ((gramOp τ eb x : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) → (ι → ℝ)) :=
    hinj
  exact (LinearMap.injective_iff_surjective).1 hlin

omit [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] in
/-- On a manifold base, inversion preserves the `C^n` regularity of an invertible Gram operator.
Unlike the Euclidean `ContDiffAt` version, this keeps the manifold source model explicit. -/
theorem contMDiffAt_inverse_gramOp_of_contMDiff_frame
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} {x : B} (hx : x ∈ τ.baseSet)
    (hgram : ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n
      (fun y ↦ Ring.inverse (gramOp τ eb y)) x := by
  obtain ⟨u, hu⟩ := isUnit_gramOp τ eb hx
  have hinv : ContMDiffAt 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ))
      𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n Ring.inverse (gramOp τ eb x) := by
    rw [← hu]
    exact (contDiffAt_ringInverse ℝ u).contMDiffAt
  exact hinv.comp x hgram

omit [IsContinuousRiemannianBundle F E] in
/-- The actual atlas frame makes the inverse Gram operator `C^n` at each base-set point. -/
theorem contMDiffAt_inverse_gramOp_of_atlas
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ]
    [IsContMDiffRiemannianBundle IB n F E] {x : B} (hx : x ∈ τ.baseSet) :
    ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n
      (fun y ↦ Ring.inverse (gramOp τ eb y)) x :=
  contMDiffAt_inverse_gramOp_of_contMDiff_frame τ eb IB hx
    (contMDiffAt_gramOp_of_atlas τ eb IB hx)

omit [IsContinuousRiemannianBundle F E] in
/-- Solving a Gram system on an atlas chart preserves the `C^n` regularity of its coordinate
right-hand side.  This is the local Riesz-coordinate conclusion; it does not yet identify that
right-hand side with the derivative coordinates of a particular scalar field. -/
theorem contMDiffAt_inverse_gramOp_apply_of_atlas
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n F E IB] [MemTrivializationAtlas τ]
    [IsContMDiffRiemannianBundle IB n F E] {x : B} (hx : x ∈ τ.baseSet)
    {c : B → (ι → ℝ)} (hc : ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n c x) :
    ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n
      (fun y ↦ Ring.inverse (gramOp τ eb y) (c y)) x :=
  (contMDiffAt_inverse_gramOp_of_atlas τ eb IB hx).clm_apply hc

omit [IsContinuousRiemannianBundle F E] in
/-- A vector field characterized by a metric-dual coordinate system is `C^n` at a manifold-base
point when that coordinate system and the local frame are `C^n`.  This is the bundle-level
assembly part of smooth fibrewise Riesz raising: unlike the Euclidean-base corollary below, the
source model is arbitrary.  It still requires the displayed covector-coordinate regularity and
does not assert that a differentiated metric tensor supplies it. -/
theorem contMDiffAt_gradient_of_contMDiff_frame_manifold
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} {x : B} (hx : x ∈ τ.baseSet)
    [IsContMDiffRiemannianBundle IB n F E]
    {X : Π y : B, E y} {c : B → (ι → ℝ)}
    (hdual : ∀ y i, c y i = ⟪X y, frame τ eb i y⟫)
    (hframe : ∀ i, ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (frame τ eb i y : TotalSpace F E)) x)
    (hc : ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n c x) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (X y : TotalSpace F E)) x := by
  let a : B → (ι → ℝ) := fun y ↦ Ring.inverse (gramOp τ eb y) (c y)
  have hgram : ContMDiffAt IB 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ)) n (gramOp τ eb) x :=
    contMDiffAt_gramOp_of_contMDiff_frame τ eb IB hframe
  have ha : ContMDiffAt IB 𝓘(ℝ, ι → ℝ) n a x := by
    exact (contMDiffAt_inverse_gramOp_of_contMDiff_frame τ eb IB hx hgram).clm_apply hc
  have hcoeff : ∀ i, ContMDiffAt IB 𝓘(ℝ, ℝ) n (fun y ↦ a y i) x := by
    intro i
    exact (contMDiffAt_pi_space.mp ha) i
  have hsum : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ ((∑ i, a y i • frame τ eb i y : E y) : TotalSpace F E)) x := by
    apply ContMDiffAt.sum_section
    intro i _
    exact (hcoeff i).smul_section (hframe i)
  have hEq : ∀ y ∈ τ.baseSet, X y = ∑ j, a y j • frame τ eb j y := by
    intro y hy
    apply eq_of_inner_frame_eq τ eb hy
    intro i
    rw [← hdual y i, sum_inner]
    have hterm : ∀ j, ⟪a y j • frame τ eb j y, frame τ eb i y⟫ =
        gram τ eb i j y * a y j := by
      intro j
      rw [real_inner_smul_left, gram, real_inner_comm]
      ring
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), ← gramOp_apply τ eb y (a y) i]
    have hsolve : gramOp τ eb y (a y) = c y := by
      have h1 : ((gramOp τ eb y) * Ring.inverse (gramOp τ eb y)) (c y)
          = (1 : (ι → ℝ) →L[ℝ] (ι → ℝ)) (c y) := by
        rw [Ring.mul_inverse_cancel _ (isUnit_gramOp τ eb hy)]
      exact h1
    exact (congrFun hsolve i).symm
  apply hsum.congr_of_eventuallyEq
  filter_upwards [τ.open_baseSet.mem_nhds hx] with y hy
  exact congrArg (TotalSpace.mk' F y) (hEq y hy)


section ContinuousGramSchmidtFin2


end ContinuousGramSchmidtFin2

/-! ## 3. Components control the norm, pointwise -/


/-! ## 4. Raising an index preserves continuity -/


/-! ## 5. The bound, uniform on a compact

§3 controls a covector by its components at a single point, with a constant depending on that
point.  A gluing argument needs one constant for a whole compact piece — otherwise "each component
is small in `L²`" does not give "`|df|_g` is small".  The constant is `√‖(gram)⁻¹‖`, and it is
bounded on a compact because inverting is continuous. -/


omit [IsContinuousRiemannianBundle F E] in
/-- A fibrewise linear action is `C^n` at a point once its values on an actual local source
frame are `C^n`.  The proof assembles the coordinate matrix in the Hom bundle and therefore
does not posit any regularity of the action beyond those explicit frame-value hypotheses. -/
theorem contMDiffAt_hom_of_contMDiff_apply_frame
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {W : B → Type*} [TopologicalSpace (TotalSpace G W)]
    [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
    [FiberBundle G W] [VectorBundle ℝ G W]
    [FiniteDimensional ℝ G] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (gb : Module.Basis κ ℝ G)
    {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
    {n : ℕ∞ω} [ContMDiffVectorBundle n G W IB]
    [ContMDiffVectorBundle n F E IB]
    {A : ∀ y : B, W y →L[ℝ] E y} {x : B}
    (happly : ∀ i, ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun y ↦ (A y (frame (trivializationAt G W x) gb i y) : TotalSpace F E)) x) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n
      (fun y ↦ (TotalSpace.mk' (G →L[ℝ] F) y (A y))) x := by
  have hxτ : x ∈ (trivializationAt G W x).baseSet := mem_baseSet_trivializationAt G W x
  let η := trivializationAt F E x
  have hxη : x ∈ η.baseSet := mem_baseSet_trivializationAt F E x
  let c : κ → B → F := fun i y ↦
    (η ⟨y, A y (frame (trivializationAt G W x) gb i y)⟩).2
  have hc : ∀ i, ContMDiffAt IB 𝓘(ℝ, F) n (c i) x := by
    intro i
    exact (η.contMDiffAt_section_iff hxη).mp (happly i)
  let L : B → G →L[ℝ] F := fun y ↦ ∑ i,
    (LinearMap.toContinuousLinearMap (gb.coord i)).smulRight (c i y)
  have hL : ContMDiffAt IB 𝓘(ℝ, G →L[ℝ] F) n L x := by
    apply contMDiffAt_finsetSum
    intro i _
    change ContMDiffAt IB 𝓘(ℝ, G →L[ℝ] F) n
      (fun y ↦ (LinearMap.toContinuousLinearMap (gb.coord i)).smulRight (c i y)) x
    exact ((ContinuousLinearMap.smulRightL ℝ G F).contMDiffAt.comp x
      contMDiffAt_const).clm_apply (hc i)
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply hL.congr_of_eventuallyEq
  filter_upwards [(trivializationAt G W x).open_baseSet.mem_nhds hxτ,
    η.open_baseSet.mem_nhds hxη] with y hy hη
  rw [ContinuousLinearMap.inCoordinates_eq hy hη]
  ext z
  rw [← gb.sum_repr z]
  simp only [ContinuousLinearMap.comp_apply, map_sum, map_smul]
  have hsource : ∀ i : κ,
      (((trivializationAt G W x).continuousLinearEquivAt ℝ y hy).symm : G →L[ℝ] W y) (gb i) =
        frame (trivializationAt G W x) gb i y := by
    intro i
    rw [(trivializationAt G W x).symm_continuousLinearEquivAt_eq' hy]
    rfl
  have htarget : ∀ i, (η.continuousLinearEquivAt ℝ y hη : E y →L[ℝ] F)
      (A y (frame (trivializationAt G W x) gb i y)) = c i y := by
    intro i
    change (η.continuousLinearEquivAt ℝ y hη : E y →L[ℝ] F)
      (A y (frame (trivializationAt G W x) gb i y)) =
        (η ⟨y, A y (frame (trivializationAt G W x) gb i y)⟩).2
    rw [η.apply_eq_prod_continuousLinearEquivAt ℝ y hη]
    rfl
  have hLbasis : ∀ i, L y (gb i) = c i y := by
    intro i
    simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i ≠ j := fun h => hji h.symm
      simp [hij]
    · simp
  apply Finset.sum_congr rfl
  intro i _
  rw [hsource i, htarget i, hLbasis i]

end SteklovLean.RiemannianGradient

section AxiomCheck


end AxiomCheck

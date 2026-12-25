module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.BridgeHeightJets
public import SteklovLean.Realization.Finite.NativeAnnulusChartParameters

@[expose] public section

/-! Families of surfaces with horizontal first jet the identity are graphs with
uniform jets, over a compact set of parameters. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `X` and `G` present the surface `S (π, ·)` as a graph over the ball of radius
`ε`, with jets of `G` up to order `n` bounded by `C` and base points in the
ball of radius `δ`. -/
structure graphData (S : P × E → E × ℝ) (n : ℕ) (δ ε C : ℝ) (π : P) (X : E → E) (G : E → ℝ) :
    Prop where
  graph : ∀ y ∈ ball (0:E) ε, S (π,X y) = (y,G y)
  base : ∀ y ∈ ball (0:E) ε, ‖X y‖ < δ
  smooth_base : ∀ y ∈ ball (0:E) ε, ContDiffAt ℝ n X y
  smooth : ∀ y ∈ ball (0:E) ε, ContDiffAt ℝ n G y
  jets : ∀ y ∈ ball (0:E) ε, ∀ j ≤ n, ‖iteratedFDeriv ℝ j G y‖ ≤ C
  inverse : ∀ x ∈ ball (0:E) ε, X (S (π,x)).1 = x

theorem graphData.mono {S : P × E → E × ℝ} {n : ℕ} {δ ε ε' C C' : ℝ} {π : P} {X : E → E}
    {G : E → ℝ} (h : graphData S n δ ε C π X G) (he : ε' ≤ ε) (hC : C ≤ C') :
    graphData S n δ ε' C' π X G := by
  have sub := ball_subset_ball (x := (0:E)) he
  exact ⟨fun y hy => h.graph y (sub hy),fun y hy => h.base y (sub hy),
    fun y hy => h.smooth_base y (sub hy),fun y hy => h.smooth y (sub hy),
    fun y hy j hj => (h.jets y (sub hy) j hj).trans hC,fun x hx => h.inverse x (sub hx)⟩

theorem jets_near_point {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : F → G} {x : F} (hf : ContDiffAt ℝ ∞ f x)
    (n : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ n f y ∧
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j f y‖ ≤ C := by
  have h (j : Fin (n+1)) := compact_chart_jet_bound f {x} isCompact_singleton j
    (by rintro y rfl; exact hf)
  choose ε C hε hC H using h
  refine ⟨∑ j, C j,Finset.sum_pos (fun j _ => hC j) Finset.univ_nonempty,?_⟩
  have near (j) : ∀ᶠ y in 𝓝 x, y ∈ thickening (ε j) ({x} : Set F) := by
    rw [thickening_singleton]
    exact ball_mem_nhds x (hε j)
  filter_upwards [eventually_all.mpr near,hf.of_le (by exact_mod_cast le_top :
    (n : ℕ∞ω) ≤ ∞) |>.eventually (by simp)] with y hy hs
  refine ⟨hs,fun j hj => ?_⟩
  let i : Fin (n+1) := ⟨j,by omega⟩
  exact (H i y (hy i)).2.trans (Finset.single_le_sum (fun l _ => (hC l).le) (Finset.mem_univ i))

/-- The local statement at one parameter. -/
theorem graphData_near {S : P × E → E × ℝ} {π₀ : P} (hS : ContDiffAt ℝ ∞ S (π₀,0))
    (h0 : (S (π₀,0)).1 = 0)
    (hd : HasFDerivAt (fun x => (S (π₀,x)).1) (ContinuousLinearMap.id ℝ E) 0)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ᶠ π in 𝓝 π₀, ∃ X G, graphData S n δ ε C π X G := by
  let Φ : P × E → P × E := fun z => (z.1,(S z).1)
  have cΦ : ContDiffAt ℝ ∞ Φ (π₀,0) := contDiffAt_fst.prodMk hS.fst
  have sΦ : ContDiffAt ℝ 1 Φ (π₀,0) := cΦ.of_le (by simp)
  let D := fderiv ℝ Φ (π₀,0)
  have dΦ : HasFDerivAt Φ D (π₀,0) := (cΦ.differentiableAt (by simp)).hasFDerivAt
  have D1 (v : P × E) : (D v).1 = v.1 := by
    have h := (ContinuousLinearMap.fst ℝ P E).hasFDerivAt.comp (π₀,(0:E)) dΦ
    have h' : HasFDerivAt (fun z : P × E => z.1) (ContinuousLinearMap.fst ℝ P E) (π₀,(0:E)) :=
      hasFDerivAt_fst
    exact congrArg (fun L : P × E →L[ℝ] P => L v) (h.unique h')
  have D2 (v : E) : D (0,v) = (0,v) := by
    have hl : HasFDerivAt (fun x : E => (π₀,x)) (ContinuousLinearMap.inr ℝ P E) 0 :=
      hasFDerivAt_prodMk_right π₀ 0
    have h := dΦ.comp (0:E) hl
    have h' : HasFDerivAt (fun x : E => (π₀,(S (π₀,x)).1))
        ((0 : E →L[ℝ] P).prod (ContinuousLinearMap.id ℝ E)) 0 :=
      (hasFDerivAt_const π₀ (0:E)).prodMk hd
    exact congrArg (fun L : E →L[ℝ] P × E => L v) (h.unique h')
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    have h1 : v.1 = 0 := by rw [← D1 v,hv]; rfl
    have e : v = (0,v.2) := Prod.ext h1 rfl
    rw [e,D2] at hv
    rw [e]
    exact hv
  let L : (P × E) ≃L[ℝ] (P × E) :=
    (LinearEquiv.ofInjectiveEndo D.toLinearMap inj).toContinuousLinearEquiv
  have dL : HasFDerivAt Φ (L : (P × E) →L[ℝ] (P × E)) (π₀,0) := by
    convert dΦ using 1
    ext v <;> rfl
  let e := cΦ.toOpenPartialHomeomorph Φ dL (by simp)
  have es : (π₀,(0:E)) ∈ e.source := cΦ.mem_toOpenPartialHomeomorph_source dL (by simp)
  have ecoe : ∀ z, e z = Φ z := fun _ => rfl
  have e0 : e (π₀,0) = (π₀,0) := Prod.ext rfl h0
  have et : (π₀,(0:E)) ∈ e.target := by
    have := e.map_source es
    rwa [e0] at this
  have ei : e.symm (π₀,0) = (π₀,0) := by
    have := e.left_inv es
    rwa [e0] at this
  have cs : ContDiffAt ℝ ∞ e.symm (π₀,0) := by
    have := cΦ.to_localInverse dL (by simp)
    have h1 : Φ (π₀,0) = (π₀,0) := e0
    rw [h1] at this
    exact this
  let G : P × E → ℝ := fun z => (S (e.symm z)).2
  have cG : ContDiffAt ℝ ∞ G (π₀,0) := by
    have : ContDiffAt ℝ ∞ (fun z => S (e.symm z)) (π₀,0) :=
      ContDiffAt.comp (g := S) (f := e.symm) _ (by rw [ei]; exact hS) cs
    exact this.snd
  obtain ⟨C,hC,jG⟩ := jets_near_point cG n
  obtain ⟨_,_,jX⟩ := jets_near_point cs.snd n
  have near : ∀ᶠ z in 𝓝 (π₀,(0:E)), ‖(e.symm z).2‖ < δ := by
    have h : ContinuousAt (fun z => ‖(e.symm z).2‖) (π₀,(0:E)) := cs.continuousAt.snd.norm
    exact h.eventually_lt_const (by change ‖(e.symm (π₀,0)).2‖ < δ; rw [ei]; simpa using hδ)
  have ot : ∀ᶠ z in 𝓝 (π₀,(0:E)), z ∈ e.target := e.open_target.mem_nhds et
  have os : ∀ᶠ z in 𝓝 (π₀,(0:E)), z ∈ e.source := e.open_source.mem_nhds es
  have all := ot.and (jG.and (jX.and (near.and os)))
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff_ball.mp all
  refine ⟨ε,C,hε,hC,?_⟩
  filter_upwards [ball_mem_nhds π₀ hε] with π hπ
  have mem (y : E) (hy : y ∈ ball (0:E) ε) : (π,y) ∈ ball (π₀,(0:E)) ε := by
    rw [← ball_prod_same]
    exact ⟨hπ,hy⟩
  have fst (y : E) (hy : y ∈ ball (0:E) ε) : (e.symm (π,y)).1 = π :=
    congrArg Prod.fst (e.right_inv (H _ (mem y hy)).1)
  have pair (y : E) (hy : y ∈ ball (0:E) ε) : (π,(e.symm (π,y)).2) = e.symm (π,y) :=
    Prod.ext (fst y hy).symm rfl
  have line (y : E) : ContDiffAt ℝ n (fun y : E => (π,y)) y := by fun_prop
  refine ⟨fun y => (e.symm (π,y)).2,fun y => G (π,y),?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    rw [pair y hy]
    exact Prod.ext (congrArg Prod.snd (e.right_inv (H _ (mem y hy)).1)) rfl
  · exact fun y hy => (H _ (mem y hy)).2.2.2.1
  · exact fun y hy => ContDiffAt.comp (g := fun z => (e.symm z).2) (f := fun y : E => (π,y)) y
      (H _ (mem y hy)).2.2.1.1 (line y)
  · exact fun y hy => ContDiffAt.comp (g := G) (f := fun y : E => (π,y)) y
      (H _ (mem y hy)).2.1.1 (line y)
  · intro y hy j hj
    exact (finite_slice_norm_le π y j ((H _ (mem y hy)).2.1.1.of_le (by exact_mod_cast hj))).trans
      ((H _ (mem y hy)).2.1.2 j hj)
  · intro x hx
    exact congrArg Prod.snd (e.left_inv (H _ (mem x hx)).2.2.2.2)

/-- Uniform graphs over a compact set of parameters. -/
theorem uniform_graph_family {S : P × E → E × ℝ} {K : Set P} (hK : IsCompact K)
    (hS : ∀ π ∈ K, ContDiffAt ℝ ∞ S (π,0)) (h0 : ∀ π ∈ K, (S (π,0)).1 = 0)
    (hd : ∀ π ∈ K, HasFDerivAt (fun x => (S (π,x)).1) (ContinuousLinearMap.id ℝ E) 0)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ π ∈ thickening ε K, ∃ X G, graphData S n δ ε C π X G := by
  have loc (π : K) := graphData_near (hS π π.2) (h0 π π.2) (hd π π.2) n hδ
  choose ε C hε hC H using loc
  classical
  let U : K → Set P := fun π => interior {ρ | ∃ X G, graphData S n δ (ε π) (C π) ρ X G}
  obtain ⟨t,ht⟩ := hK.elim_nhds_subcover' (fun π hπ => U ⟨π,hπ⟩)
    (fun π hπ => interior_mem_nhds.mpr (H ⟨π,hπ⟩))
  have cover : ∃ ε' C' : ℝ, 0 < ε' ∧ 0 < C' ∧ ∀ π ∈ t, ε' ≤ ε π ∧ C π ≤ C' := by
    clear ht
    induction t using Finset.induction_on with
    | empty => exact ⟨1,1,one_pos,one_pos,by simp⟩
    | insert a s _ ih =>
      obtain ⟨e,c,he,hc,h⟩ := ih
      refine ⟨min e (ε a),max c (C a),lt_min he (hε a),lt_max_of_lt_left hc,?_⟩
      intro π hπ
      rcases Finset.mem_insert.mp hπ with rfl|hπ
      · exact ⟨min_le_right _ _,le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (h π hπ).1,(h π hπ).2.trans (le_max_left _ _)⟩
  obtain ⟨e,c,he,hc,bd⟩ := cover
  have hU : IsOpen (⋃ π ∈ t, U π) := isOpen_biUnion fun _ _ => isOpen_interior
  obtain ⟨s,hs,sub⟩ := hK.exists_thickening_subset_open hU ht
  refine ⟨min s e,c,lt_min hs he,hc,fun ρ hρ => ?_⟩
  obtain ⟨π,hπ,mem⟩ := mem_iUnion₂.mp (sub (thickening_mono (min_le_left _ _) K hρ))
  obtain ⟨X,G,h⟩ := interior_subset mem
  exact ⟨X,G,h.mono ((min_le_right _ _).trans (bd π hπ).1) (bd π hπ).2⟩

end SteklovLean.Realization.Finite.BridgeScale

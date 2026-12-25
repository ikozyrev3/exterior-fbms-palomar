module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.AnnulusGraphTrace
public import SteklovLean.Realization.Finite.ExteriorTarget

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
local notation "E" => ExteriorAmbient

abbrev SurfaceJet := E × E × E × E × E × E

def detJet (z : SurfaceJet) :=
  let u := z.2.1
  let v := z.2.2.1
  inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2

/-- Gram determinant times the orthogonal projection of the reference
normal onto the normal line of the new tangent plane. -/
def projected (z : SurfaceJet) :=
  let n := z.1
  let u := z.2.1
  let v := z.2.2.1
  detJet z • n -
    (inner ℝ v v * inner ℝ n u - inner ℝ u v * inner ℝ n v) • u -
    (inner ℝ u u * inner ℝ n v - inner ℝ u v * inner ℝ n u) • v

def oriented (z : SurfaceJet) := ‖projected z‖⁻¹ • projected z

def jetTrace (z : SurfaceJet) :=
  let u := z.2.1
  let v := z.2.2.1
  let n := oriented z
  traceForm (inner ℝ u u) (inner ℝ u v) (inner ℝ v v)
    (inner ℝ n z.2.2.2.1) (inner ℝ n z.2.2.2.2.1) (inner ℝ n z.2.2.2.2.2)

theorem oriented_normal {z : SurfaceJet} (hp : projected z ≠ 0) :
    ‖oriented z‖ = 1 ∧ inner ℝ (oriented z) z.2.1 = 0 ∧
      inner ℝ (oriented z) z.2.2.1 = 0 := by
  refine ⟨by simp [oriented,norm_smul,hp],?_,?_⟩
  all_goals
    simp only [oriented,projected,detJet,real_inner_smul_left,inner_sub_left,
      real_inner_comm z.2.2.1 z.2.1]
    ring

def regularJet (z : SurfaceJet) : Prop :=
  ‖z.1‖ = 1 ∧ inner ℝ z.1 z.2.1 = 0 ∧ inner ℝ z.1 z.2.2.1 = 0

theorem oriented_eq {z : SurfaceJet} (h : regularJet z) (hd : 0 < detJet z) :
    oriented z = z.1 := by
  have he : projected z = detJet z • z.1 := by simp [projected,h.2.1,h.2.2]
  simp [oriented,he,norm_smul,h.1,smul_smul,abs_of_pos hd,hd.ne']


theorem det_smooth : ContDiff ℝ ∞ detJet := by
  have hu : ContDiff ℝ ∞ (fun x : SurfaceJet => x.2.1) := contDiff_snd.fst
  have hv : ContDiff ℝ ∞ (fun x : SurfaceJet => x.2.2.1) := contDiff_snd.snd.fst
  exact ((hu.inner ℝ hu).mul (hv.inner ℝ hv)).sub ((hu.inner ℝ hv).pow 2)

theorem projected_smooth : ContDiff ℝ ∞ projected := by
  have hn : ContDiff ℝ ∞ (fun x : SurfaceJet => x.1) := contDiff_fst
  have hu : ContDiff ℝ ∞ (fun x : SurfaceJet => x.2.1) := contDiff_snd.fst
  have hv : ContDiff ℝ ∞ (fun x : SurfaceJet => x.2.2.1) := contDiff_snd.snd.fst
  exact ((det_smooth.smul hn).sub ((((hv.inner ℝ hv).mul (hn.inner ℝ hu)).sub
    ((hu.inner ℝ hv).mul (hn.inner ℝ hv))).smul hu)).sub
      ((((hu.inner ℝ hu).mul (hn.inner ℝ hv)).sub ((hu.inner ℝ hv).mul (hn.inner ℝ hu))).smul hv)

theorem trace_smooth {z : SurfaceJet} (hd : 0 < detJet z) (hp : projected z ≠ 0) :
    ContDiffAt ℝ 1 jetTrace z := by
  have hn : ContDiffAt ℝ 1 oriented z :=
    (((projected_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.norm ℝ hp).inv
      (norm_ne_zero_iff.mpr hp)).smul (projected_smooth.of_le (by simp)).contDiffAt
  have hu : ContDiffAt ℝ 1 (fun x : SurfaceJet => x.2.1) z := by fun_prop
  have hv : ContDiffAt ℝ 1 (fun x : SurfaceJet => x.2.2.1) z := by fun_prop
  have hh (f : SurfaceJet → E) (hf : ContDiffAt ℝ 1 f z) := hn.inner ℝ hf
  exact ((((hv.inner ℝ hv).mul (hh (fun x => x.2.2.2.1) (by fun_prop))).add
    ((hu.inner ℝ hu).mul (hh (fun x => x.2.2.2.2.1) (by fun_prop)))).sub
    ((contDiffAt_const.mul (hu.inner ℝ hv)).mul (hh (fun x => x.2.2.2.2.2) (by fun_prop)))).div
      (det_smooth.of_le (by simp)).contDiffAt hd.ne'

theorem compact_lipschitz {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set X} (hc : IsCompact K)
    {f : X → Y} (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ x ∈ K, ∀ y, dist y x < δ →
      dist (f y) (f x) ≤ L * dist y x := by
  classical
  choose M U hU hL using fun x : K => (hf x x.2).exists_lipschitzOnWith
  choose r hr hsub using fun x : K => Metric.mem_nhds_iff.mp (hU x)
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x : K => ball x.val (r x/2))
    (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (hr _))⟩)
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ s, t < r p/2 :=
    (Filter.eventually_all_finset s).mpr fun p _ =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos (hr p)))
  obtain ⟨d,hdp,hd⟩ := (eventually_mem_nhdsWithin.and hd).exists
  refine ⟨d,∑ p ∈ s, (M p : ℝ),hdp,by positivity,?_⟩
  intro x hx y hy
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hm,hxp⟩ := mem_iUnion.mp hp
  have hx' : dist x p.val < r p/2 := mem_ball.mp hxp
  have hy' : dist y p.val < r p := by linarith [dist_triangle y x p.val,hd p hm]
  apply ((hL p).dist_le_mul y (hsub p (mem_ball.mpr hy')) x
    (hsub p (mem_ball.mpr (by linarith [hr p])))).trans
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => (M i : ℝ))
    (fun _ _ => by positivity) hm) dist_nonneg

theorem stable_trace (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ x : SurfaceJet, ‖x‖ ≤ R → regularJet x → b ≤ detJet x →
      ∀ y : SurfaceJet, dist y x < δ →
      0 < detJet y ∧ ‖oriented y‖ = 1 ∧ inner ℝ (oriented y) y.2.1 = 0 ∧
      inner ℝ (oriented y) y.2.2.1 = 0 ∧ 0 < inner ℝ (oriented y) x.1 ∧
      |jetTrace y - jetTrace x| ≤ L * dist y x := by
  let K := closedBall (0 : SurfaceJet) R ∩ {z | regularJet z ∧ b ≤ detJet z}
  have cn : Continuous (fun z : SurfaceJet => z.1) := continuous_fst
  have cu : Continuous (fun z : SurfaceJet => z.2.1) := continuous_snd.fst
  have cv : Continuous (fun z : SurfaceJet => z.2.2.1) := continuous_snd.snd.fst
  have hc : IsCompact K := by
    apply (isCompact_closedBall (0 : SurfaceJet) R).inter_right
    exact ((isClosed_eq cn.norm (continuous_const (y := 1))).inter
      ((isClosed_eq (cn.inner cu) (continuous_const (y := (0:ℝ)))).inter
        (isClosed_eq (cn.inner cv) (continuous_const (y := (0:ℝ)))))).inter
      (isClosed_le (continuous_const (y := b)) det_smooth.continuous)
  have hn (x) (hx : x ∈ K) : projected x ≠ 0 := by
    have h := oriented_eq hx.2.1 (hb.trans_le hx.2.2)
    intro he
    have hh := congrArg norm h
    simp [oriented,he,hx.2.1.1] at hh
  obtain ⟨δ,L,hδ,hL,h⟩ := compact_lipschitz hc (f := jetTrace)
    (fun x hx => trace_smooth (hb.trans_le hx.2.2) (hn x hx))
  let V := {z : SurfaceJet × SurfaceJet |
    0 < detJet z.1 ∧ 0 < inner ℝ (projected z.1) z.2.1}
  have c₁ : Continuous (fun z : SurfaceJet × SurfaceJet => z.1) := continuous_fst
  have c₂ : Continuous (fun z : SurfaceJet × SurfaceJet => z.2.1) := continuous_snd.fst
  have ho : IsOpen V := (isOpen_lt (continuous_const (y := (0:ℝ))) (det_smooth.continuous.comp c₁)).inter
    (isOpen_lt (continuous_const (y := (0:ℝ))) ((projected_smooth.continuous.comp c₁).inner
      c₂))
  have hh := hc.image (show Continuous (fun z : SurfaceJet => (z,z)) by fun_prop)
  obtain ⟨ε,hε,hV⟩ := hh.exists_thickening_subset_open ho (by
    rintro _ ⟨x,hx,rfl⟩
    have hd := hb.trans_le hx.2.2
    refine ⟨hd,?_⟩
    change 0 < inner ℝ (projected x) x.1
    simpa [projected,hx.2.1.2.1,hx.2.1.2.2,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hx.2.1.1] using hd)
  refine ⟨min δ ε,L,by positivity,hL,?_⟩
  intro x hx hr hd y hy
  have hxK : x ∈ K := ⟨by simpa [mem_closedBall] using hx,hr,hd⟩
  have hv : (y,x) ∈ V := hV (mem_thickening_iff.mpr
    ⟨(x,x),⟨x,hxK,rfl⟩,by simpa [Prod.dist_eq] using (lt_min_iff.mp hy).2⟩)
  have hp : 0 < inner ℝ (projected y) x.1 := hv.2
  have hne : projected y ≠ 0 := by intro he; simp [he] at hp
  obtain ⟨h1,h2,h3⟩ := oriented_normal hne
  refine ⟨hv.1,h1,h2,h3,?_,?_⟩
  · rw [oriented,real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hne)) hp
  · simpa only [Real.dist_eq] using h x hxK y (lt_min_iff.mp hy).1

def surfaceJet (n : E) (X : ℝ → ℝ → E) (t θ r : ℝ) : SurfaceJet :=
  (n,deriv (fun s => X s θ) t,deriv (X t) θ,
    r • deriv (deriv (fun s => X s θ)) t,r • deriv (deriv (X t)) θ,
    r • deriv (fun s => deriv (X s) θ) t)

theorem trace_scale (n : E) (X : ℝ → ℝ → E) (t θ r : ℝ) :
    jetTrace (surfaceJet n X t θ r) = r * jetTrace (surfaceJet n X t θ 1) := by
  have he : oriented (surfaceJet n X t θ r) = oriented (surfaceJet n X t θ 1) := rfl
  unfold jetTrace
  rw [he]
  simp only [surfaceJet,one_smul,traceForm,real_inner_smul_right]
  ring

theorem graph_trace_eq {c t θ p q a : ℝ} {f : ℝ → ℝ → ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hp : HasDerivAt (fun x => f x θ) p t) (hq : HasDerivAt (f t) q θ)
    (hs : |a*f t θ * curvature c t| ≤ 1/2) (r : ℝ) :
    let n := unitNormal c t θ (a*(f t θ*curvature c t)) (a*p) (a*q)
    let X := graph c (fun x y => a*f x y)
    let z := surfaceJet n X t θ r
    regularJet z ∧ annulusRadius c t ^ 4 / 2 ≤ detJet z ∧
      jetTrace z = r * trace c f t θ p q a := by
  intro n X z
  have hn := unit_normal (f := fun x y => a*f x y) hc hc1 (hp.const_mul a) (hq.const_mul a) hs
  have hr : regularJet z := by
    simpa only [regularJet,z,n,X,surfaceJet,mul_assoc] using hn
  have hl := annulusRadius_pos hc hc1 t
  have hd : annulusRadius c t ^ 4 / 2 ≤ detJet z := by
    change _ ≤ gram c (fun x y => a*f x y) t θ
    apply le_trans _ (gram_lower (f := fun x y => a*f x y) hc hc1 (hp.const_mul a) (hq.const_mul a) hs)
    nlinarith [show 0 ≤ annulusRadius c t ^ 4 by positivity]
  refine ⟨hr,hd,?_⟩
  have he := oriented_eq hr ((by positivity : 0 < annulusRadius c t ^ 4 / 2).trans_le hd)
  change oriented z = n at he
  unfold jetTrace
  rw [he]
  simp only [trace,z,n,X,surfaceJet,traceForm,real_inner_smul_right]
  ring



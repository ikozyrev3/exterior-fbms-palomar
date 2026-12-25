module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.ContinuousMap.Units
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.ActualAnnulusChartDifferential
public import SteklovLean.Realization.Finite.AnnulusGraphSecond
public import SteklovLean.Realization.Finite.BridgeHalfChartPhysicalTrace

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The mean curvature trace of a reparametrized conformal harmonic surface

A graph which is a reparametrization of a conformal harmonic immersion has zero mean curvature.
It is applied to the graph of the critical annulus in the sphere chart at a boundary point.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

/-- Chain rule for the second derivative. -/
theorem second_comp {V W G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {P : W → G} {q : V → W} {z : V} (hP : ContDiffAt ℝ 2 P (q z)) (hq : ContDiffAt ℝ 2 q z) (a b : V) :
    fderiv ℝ (fderiv ℝ (P ∘ q)) z a b =
      fderiv ℝ (fderiv ℝ P) (q z) (fderiv ℝ q z a) (fderiv ℝ q z b) +
        fderiv ℝ P (q z) (fderiv ℝ (fderiv ℝ q) z a b) := by
  have eq : fderiv ℝ (P ∘ q) =ᶠ[𝓝 z] fun y => (fderiv ℝ P (q y)).comp (fderiv ℝ q y) := by
    filter_upwards [hq.continuousAt.eventually (hP.eventually (by simp)),
      hq.eventually (by simp)] with y h1 h2
    exact fderiv_comp y (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
  have dP : HasFDerivAt (fderiv ℝ P) (fderiv ℝ (fderiv ℝ P) (q z)) (q z) :=
    ((hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have dq : HasFDerivAt (fderiv ℝ q) (fderiv ℝ (fderiv ℝ q) z) z :=
    ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have d1 : HasFDerivAt q (fderiv ℝ q z) z := (hq.differentiableAt (by simp)).hasFDerivAt
  have h := (dP.comp z d1).clm_comp dq
  have e := (h.congr_of_eventuallyEq eq).fderiv
  rw [e]
  simp [add_comm]

namespace ConformalArith

theorem square {p₁ p₂ r₁ r₂ : ℝ} (h : p₁*r₁+p₂*r₂ = 0) (hn : p₁^2+p₂^2 = r₁^2+r₂^2)
    (hp : p₁^2+p₂^2 ≠ 0) : p₁^2+r₁^2 = p₂^2+r₂^2 ∧ p₁*p₂+r₁*r₂ = 0 := by
  have e : (p₁*r₂-p₂*r₁)^2 = (p₁^2+p₂^2)^2 := by
    linear_combination (-(p₁*r₁+p₂*r₂))*h - (p₁^2+p₂^2)*hn
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with k | k
  · have a : r₁ = -p₂ := mul_left_cancel₀ hp (by linear_combination p₁*h-p₂*k)
    have b : r₂ = p₁ := mul_left_cancel₀ hp (by linear_combination p₂*h+p₁*k)
    subst a b; constructor <;> ring
  · have a : r₁ = p₂ := mul_left_cancel₀ hp (by linear_combination p₁*h-p₂*k)
    have b : r₂ = -p₁ := mul_left_cancel₀ hp (by linear_combination p₂*h+p₁*k)
    subst a b; constructor <;> ring

theorem solve {p₁ p₂ r₁ r₂ x y : ℝ} (h : p₁*r₁+p₂*r₂ = 0) (hn : p₁^2+p₂^2 = r₁^2+r₂^2)
    (hp : p₁^2+p₂^2 ≠ 0) (h1 : p₁*x+p₂*y = 0) (h2 : r₁*x+r₂*y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨e,f⟩ := square h hn hp
  have hs : p₁^2+r₁^2 ≠ 0 := by
    intro k
    apply hp
    linarith
  exact ⟨mul_left_cancel₀ hs (by linear_combination p₁*h1+r₁*h2-y*f),
    mul_left_cancel₀ hs (by linear_combination p₂*h1+r₂*h2-x*f+y*e)⟩

end ConformalArith

/-- The trace of the second form of a reparametrized conformal harmonic map, in any
orthogonal frame of equal lengths, vanishes. -/
theorem conformal_trace {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Plane → E} {q : V → Plane} {z a b : V} {N : E}
    {l : ℝ} (hP : ContDiffAt ℝ 2 P (q z)) (hq : ContDiffAt ℝ 2 q z)
    (harm : fderiv ℝ (fderiv ℝ P) (q z) (1,0) (1,0) + fderiv ℝ (fderiv ℝ P) (q z) (0,1) (0,1) = 0)
    (conf : ∀ u v : Plane, ⟪fderiv ℝ P (q z) u,fderiv ℝ P (q z) v⟫ = l*(u.1*v.1+u.2*v.2))
    (hab : ⟪fderiv ℝ (P ∘ q) z a,fderiv ℝ (P ∘ q) z b⟫ = 0)
    (hn : ⟪fderiv ℝ (P ∘ q) z a,fderiv ℝ (P ∘ q) z a⟫ = ⟪fderiv ℝ (P ∘ q) z b,fderiv ℝ (P ∘ q) z b⟫)
    (h0 : ⟪fderiv ℝ (P ∘ q) z a,fderiv ℝ (P ∘ q) z a⟫ ≠ 0)
    (hN : ∀ v, ⟪N,fderiv ℝ (P ∘ q) z v⟫ = 0) :
    ⟪N,fderiv ℝ (fderiv ℝ (P ∘ q)) z a a⟫ + ⟪N,fderiv ℝ (fderiv ℝ (P ∘ q)) z b b⟫ = 0 := by
  have ch (v : V) : fderiv ℝ (P ∘ q) z v = fderiv ℝ P (q z) (fderiv ℝ q z v) := by
    rw [fderiv_comp z (hP.differentiableAt (by simp)) (hq.differentiableAt (by simp))]
    rfl
  set p := fderiv ℝ q z a with hp
  set r := fderiv ℝ q z b with hr
  rw [ch a] at h0 hn hab
  rw [ch b] at hn hab
  rw [conf] at h0 hn hab
  rw [conf] at hn
  have hl : l ≠ 0 := left_ne_zero_of_mul h0
  have e1 : p.1*r.1+p.2*r.2 = 0 := (mul_eq_zero.mp hab).resolve_left hl
  have e2 : p.1^2+p.2^2 = r.1^2+r.2^2 := by
    have := mul_left_cancel₀ hl hn
    linear_combination this
  have e3 : p.1^2+p.2^2 ≠ 0 := by
    have := right_ne_zero_of_mul h0
    intro k
    apply this
    linear_combination k
  have sp (u : Plane) : u = u.1 • ((1,0) : Plane) + u.2 • ((0,1) : Plane) := by ext <;> simp
  have exp (u : Plane) : ⟪N,fderiv ℝ P (q z) u⟫ =
      u.1*⟪N,fderiv ℝ P (q z) (1,0)⟫+u.2*⟪N,fderiv ℝ P (q z) (0,1)⟫ := by
    conv_lhs => rw [sp u]
    simp only [map_add,map_smul,inner_add_right,real_inner_smul_right]
  have n1 := hN a
  have n2 := hN b
  rw [ch,exp] at n1 n2
  obtain ⟨x0,y0⟩ := ConformalArith.solve e1 e2 e3 n1 n2
  have nz (u : Plane) : ⟪N,fderiv ℝ P (q z) u⟫ = 0 := by rw [exp,x0,y0]; ring
  rw [second_comp hP hq,second_comp hP hq,inner_add_right,inner_add_right,nz,nz]
  have sym : fderiv ℝ (fderiv ℝ P) (q z) (1,0) (0,1) = fderiv ℝ (fderiv ℝ P) (q z) (0,1) (1,0) :=
    (hP.isSymmSndFDerivAt (by simp)) _ _
  have quad (u : Plane) : ⟪N,fderiv ℝ (fderiv ℝ P) (q z) u u⟫ =
      u.1^2*⟪N,fderiv ℝ (fderiv ℝ P) (q z) (1,0) (1,0)⟫ +
      2*(u.1*u.2)*⟪N,fderiv ℝ (fderiv ℝ P) (q z) (1,0) (0,1)⟫ +
      u.2^2*⟪N,fderiv ℝ (fderiv ℝ P) (q z) (0,1) (0,1)⟫ := by
    conv_lhs => rw [sp u]
    simp only [map_add,map_smul,add_apply,smul_apply,
      inner_add_right,real_inner_smul_right,← sym]
    ring
  have hh : ⟪N,fderiv ℝ (fderiv ℝ P) (q z) (1,0) (1,0)⟫ +
      ⟪N,fderiv ℝ (fderiv ℝ P) (q z) (0,1) (0,1)⟫ = 0 := by
    rw [← inner_add_right,harm,inner_zero_right]
  obtain ⟨s1,s2⟩ := ConformalArith.square e1 e2 e3
  rw [← hp,← hr,quad p,quad r]
  linear_combination (p.1^2+r.1^2)*hh +
    2*⟪N,fderiv ℝ (fderiv ℝ P) (q z) (1,0) (0,1)⟫*s2 -
    ⟪N,fderiv ℝ (fderiv ℝ P) (q z) (0,1) (0,1)⟫*s1

/-- The annulus after an affine map. -/
def place (L : ExteriorAmbient →L[ℝ] ExteriorAmbient) (k : ExteriorAmbient) (c : ℝ) (p : Plane) :
    ExteriorAmbient := L (annulusPosition c p.1 p.2) + k

variable (L : ExteriorAmbient →L[ℝ] ExteriorAmbient) (k : ExteriorAmbient)

theorem place_smooth (c : ℝ) : ContDiff ℝ ∞ (place L k c) := by
  refine ContDiff.add (L.contDiff.comp (f := fun q : ℝ × ℝ => annulusPosition c q.1 q.2) ?_)
    contDiff_const
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;> simp [annulusPosition,annulusCoordinates,annulusRadius,annulusHeight] <;> fun_prop

theorem line_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Plane → G} {p : Plane}
    (hf : DifferentiableAt ℝ f p) : HasDerivAt (fun s => f (s,p.2)) (fderiv ℝ f p (1,0)) p.1 ∧
      HasDerivAt (fun s => f (p.1,s)) (fderiv ℝ f p (0,1)) p.2 :=
  ⟨hf.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s,p.2) : Plane)) p.1
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)),
    hf.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((p.1,s) : Plane)) p.2
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))⟩

theorem place_time (c : ℝ) (p : Plane) : fderiv ℝ (place L k c) p (1,0) =
    L (annulusTimeVector c p.1 p.2) :=
  (line_deriv ((place_smooth L k c).differentiable (by simp) p)).1.unique
    ((L.hasFDerivAt.comp_hasDerivAt _ (annulus_time_derivative c p.1 p.2)).add_const k)

theorem place_angle (c : ℝ) (p : Plane) : fderiv ℝ (place L k c) p (0,1) =
    L (annulusAngleVector c p.1 p.2) :=
  (line_deriv ((place_smooth L k c).differentiable (by simp) p)).2.unique
    ((L.hasFDerivAt.comp_hasDerivAt _ (annulus_angle_derivative c p.1 p.2)).add_const k)

theorem place_harmonic (c : ℝ) (p : Plane) :
    fderiv ℝ (fderiv ℝ (place L k c)) p (1,0) (1,0) +
      fderiv ℝ (fderiv ℝ (place L k c)) p (0,1) (0,1) = 0 := by
  have d := line_deriv ((((place_smooth L k c).fderiv_right (m := ∞) (by simp)).differentiable (by simp)) p)
  have a := d.1.clm_apply (hasDerivAt_const p.1 ((1,0) : Plane))
  have b := d.2.clm_apply (hasDerivAt_const p.2 ((0,1) : Plane))
  simp only [map_zero,add_zero,place_time,place_angle] at a b
  have a' := a.unique (L.hasFDerivAt.comp_hasDerivAt p.1 (AnnulusGraph.time_second c p.1 p.2))
  have b' := b.unique (L.hasFDerivAt.comp_hasDerivAt p.2 (AnnulusGraph.angle_second c p.1 p.2))
  rw [a',b',map_neg,add_neg_cancel]

variable {L} in
theorem place_conformal (hL : ∀ x y, ⟪L x,L y⟫ = ⟪x,y⟫) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (p u v : Plane) : ⟪fderiv ℝ (place L k c) p u,fderiv ℝ (place L k c) p v⟫ =
      annulusRadius c p.1^2*(u.1*v.1+u.2*v.2) := by
  have sp (u : Plane) : u = u.1 • ((1,0) : Plane) + u.2 • ((0,1) : Plane) := by ext <;> simp
  have o := annulus_metric_orthogonal hc hc1 p.1 p.2
  conv_lhs => rw [sp u,sp v]
  simp only [map_add,map_smul,place_time,place_angle,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hL,annulus_time_metric hc hc1,
    annulus_angle_metric hc hc1,o,real_inner_comm (annulusTimeVector c p.1 p.2)]
  ring

/-- The annulus in the frame of a boundary mark. -/
abbrev framed (c θ : ℝ) : Plane → ExteriorAmbient := place (articleAnnulusInverseFrameLinear c θ 0) 0 c

theorem frame_inner (c θ : ℝ) (x y : ExteriorAmbient) :
    ⟪articleAnnulusInverseFrameLinear c θ 0 x,articleAnnulusInverseFrameLinear c θ 0 y⟫ = ⟪x,y⟫ := by
  let L : ExteriorAmbient →ₗᵢ[ℝ] ExteriorAmbient :=
    ⟨(articleAnnulusInverseFrameLinear c θ 0).toLinearMap,
      fun x => articleAnnulusHalfCenterFrame_symm_norm c θ 0 x⟩
  exact L.inner_map_map x y

variable {L} in
/-- A Euclidean graph which is a reparametrization of a moved annulus has zero mean curvature. -/
theorem graph_minimal_euclidean (hL : ∀ x y, ⟪L x,L y⟫ = ⟪x,y⟫) {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    {f : ℂ → ℝ} {q : ℂ → Plane} {s : Set ℂ} {z : ℂ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (hz : z ∈ s) (hq : ContDiffAt ℝ 2 q z)
    (eq : horizontalEndGraphPoint f =ᶠ[𝓝 z] place L k c ∘ q) :
    heightGraphMeanCurvatureTrace f z = 0 := by
  rw [← horizontalEndGraphPoint_normalized_trace hs hf hz]
  set D := fderiv ℝ f z with hD
  have hfd : DifferentiableAt ℝ f z := (hf.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have dX : fderiv ℝ (place L k c ∘ q) z = heightGraphDifferential D := by
    rw [← eq.fderiv_eq]
    exact (horizontalEndGraphPoint_hasFDerivAt hfd).fderiv
  have ortho := graphMetricNormalizingEquiv_orthonormal D
  rw [(eq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  refine conformal_trace (l := annulusRadius c (q z).1^2)
    ((place_smooth L k c).contDiffAt.of_le (by simp)) hq (place_harmonic L k c _)
    (place_conformal k hL hc hc1 _) ?_ ?_ ?_ (fun v => ?_)
  · rw [dX]
    simpa using (orthonormal_iff_ite.mp ortho 0 1)
  · rw [dX]
    have aa := orthonormal_iff_ite.mp ortho 0 0
    have bb := orthonormal_iff_ite.mp ortho 1 1
    simp only [if_true,Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero,Matrix.cons_val_one] at aa bb
    exact aa.trans bb.symm
  · rw [dX]
    have aa := orthonormal_iff_ite.mp ortho 0 0
    simp only [if_true,Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero] at aa
    exact aa.trans_ne one_ne_zero
  · rw [dX]
    have h := heightGraphUnitNormal_orthogonal_actual_derivative hfd v
    rwa [(horizontalEndGraphPoint_hasFDerivAt hfd).fderiv] at h

/-- A graph in the sphere chart whose image is a reparametrization of the annulus has zero
Euclidean mean curvature. -/
theorem graph_minimal {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) {f : ℂ → ℝ} {q : ℂ → Plane} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hq : ContDiffAt ℝ 2 q z)
    (hd : sphereChartDenom (horizontalEndGraphPoint f z) ≠ 0)
    (eq : sphereChart ∘ horizontalEndGraphPoint f =ᶠ[𝓝 z] framed c θ ∘ q) :
    articleSphereChartGraphEuclideanTrace f z = 0 := by
  set Y := horizontalEndGraphPoint f z with hY
  set D := fderiv ℝ f z with hD
  let a := graphMetricNormalizingEquiv D 1
  let b := graphMetricNormalizingEquiv D Complex.I
  let N := fderiv ℝ sphereChart Y (heightGraphUnitNormal D)
  have hfd := hf.differentiableAt (by simp)
  have dY := horizontalEndGraphPoint_hasFDerivAt hfd
  have dX : fderiv ℝ (framed c θ ∘ q) z =
      (fderiv ℝ sphereChart Y).comp (heightGraphDifferential D) := by
    rw [← eq.fderiv_eq]
    exact (((sphereChart_contDiffAt_of_denom_ne Y hd).differentiableAt (by simp)).hasFDerivAt.comp z
      dY).fderiv
  have ortho := graphMetricNormalizingEquiv_orthonormal D
  have g (u v : ℂ) : ⟪fderiv ℝ (framed c θ ∘ q) z u,fderiv ℝ (framed c θ ∘ q) z v⟫ =
      ⟪heightGraphDifferential D u,heightGraphDifferential D v⟫/(sphereChartDenom Y)^2 := by
    rw [dX]
    exact sphereChart_fderiv_inner Y _ _ hd
  have aa : ⟪heightGraphDifferential D a,heightGraphDifferential D a⟫ = 1 := by
    simpa [a] using (orthonormal_iff_ite.mp ortho 0 0)
  have bb : ⟪heightGraphDifferential D b,heightGraphDifferential D b⟫ = 1 := by
    simpa [b] using (orthonormal_iff_ite.mp ortho 1 1)
  have ab : ⟪heightGraphDifferential D a,heightGraphDifferential D b⟫ = 0 := by
    simpa [a,b] using (orthonormal_iff_ite.mp ortho 0 1)
  have main := conformal_trace (P := framed c θ) (q := q) (z := z) (a := a) (b := b) (N := N)
    (l := annulusRadius c (q z).1^2)
    ((place_smooth _ 0 c).contDiffAt.of_le (by simp)) hq (place_harmonic _ 0 c _)
    (place_conformal 0 (frame_inner c θ) hc hc1 _) (by rw [g,ab,zero_div]) (by rw [g,g,aa,bb])
    (by rw [g,aa]; positivity)
    (fun v => by
      rw [dX]
      change ⟪fderiv ℝ sphereChart Y _,fderiv ℝ sphereChart Y _⟫ = 0
      rw [sphereChart_fderiv_inner Y _ _ hd]
      have h : ⟪heightGraphUnitNormal D,heightGraphDifferential D v⟫ = 0 := by
        have k := heightGraphUnitNormal_orthogonal_actual_derivative hfd v
        rwa [dY.fderiv] at k
      exact (congrArg (· / (sphereChartDenom Y)^2) h).trans (zero_div _))
  have e2 := (eq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  unfold articleSphereChartGraphEuclideanTrace
  simp only [← hY,← hD]
  rw [e2]
  simp only [real_inner_smul_left,real_inner_smul_right]
  change _*(_*⟪N,_⟫)+_*(_*⟪N,_⟫) = 0
  linear_combination (sphereChartDenom Y*sphereChartDenom Y^2)*main

end SteklovLean.Realization.Finite.InitialError

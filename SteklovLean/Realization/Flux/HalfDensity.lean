module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.OrientedTangentNormal
public import SteklovLean.Realization.Finite.SphereChartAlgebra
public import SteklovLean.Realization.Flux.SecondDifference

@[expose] public section

/-!
# The flux density of a rotation field at a half centre

Let `Ξ` be the sphere chart and `K(X) = ω × X`. For the image under `Ξ` of a graph with height `z` and gradient `p` over the
point `y` of the half plane, and for a cut through `y` with unit normal `n`, `halfDensity (n,ω,y,z,p)` is `⟨K,η⟩` times the
length element, where `η` is the outward conormal. No approximation is made: `K`, the chart and the normal are the exact ones.

* `halfDensity_smooth`: it is smooth where the chart is defined;
* `halfDensity_odd`: it is odd under the reflection `(x,y,z) ↦ (x,-y,z)`;
* `halfDensity_centre`, `hess_centre`, `fderiv_centre`: its value and its derivatives at the centre.
-/

noncomputable section
open Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite
local notation "E3" => ExteriorAmbient
local notation "cross" => articleAmbientCross

/-- The jets on a cut: the normal `n` of the cut, the axis `ω`, the point `y`, the height `z`, the gradient `p`. -/
abbrev Jet := (ℝ × ℝ) × ExteriorAmbient × (ℝ × ℝ) × ℝ × (ℝ × ℝ)

/-- The vector with coordinates `(a,b,c)`. -/
def vec3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a,b,c]

/-- The derivative of the chart, as a function of both variables. -/
def dXi (Y v : E3) : E3 := sphereChartDerivative Y v

def jetPoint (x : Jet) : E3 := vec3 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1
/-- The two tangent vectors of the surface. -/
def tangent₁ (x : Jet) : E3 := dXi (jetPoint x) (vec3 1 0 x.2.2.2.2.1)
def tangent₂ (x : Jet) : E3 := dXi (jetPoint x) (vec3 0 1 x.2.2.2.2.2)
def jetNormal (x : Jet) : E3 := cross (tangent₁ x) (tangent₂ x)
/-- The tangent vector of the cut. -/
def jetTangent (x : Jet) : E3 := (-x.1.2) • tangent₁ x+x.1.1 • tangent₂ x

/-- **The flux density of `K(X) = ω × X`** through a cut of the image of a graph under the sphere chart. -/
def halfDensity (x : Jet) : ℝ :=
  ⟪cross x.2.1 (sphereChart (jetPoint x)),cross (jetTangent x) (‖jetNormal x‖⁻¹ • jetNormal x)⟫

/-! ### The cross product -/

@[simp] theorem vec3_0 (a b c : ℝ) : (vec3 a b c).ofLp 0 = a := rfl
@[simp] theorem vec3_1 (a b c : ℝ) : (vec3 a b c).ofLp 1 = b := rfl
@[simp] theorem vec3_2 (a b c : ℝ) : (vec3 a b c).ofLp 2 = c := rfl

theorem cross_eq (u v : E3) : cross u v = vec3 (u.ofLp 1*v.ofLp 2-u.ofLp 2*v.ofLp 1)
    (u.ofLp 2*v.ofLp 0-u.ofLp 0*v.ofLp 2) (u.ofLp 0*v.ofLp 1-u.ofLp 1*v.ofLp 0) := by
  ext i
  fin_cases i <;> simp [articleAmbientCross,vec3,cross_apply]

theorem inner_eq (u v : E3) : ⟪u,v⟫ = u.ofLp 0*v.ofLp 0+u.ofLp 1*v.ofLp 1+u.ofLp 2*v.ofLp 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [mul_comm]

theorem cross_smul_right (r : ℝ) (u v : E3) : cross u (r • v) = r • cross u v := by
  rw [cross_eq,cross_eq]
  ext i
  fin_cases i <;> simp [vec3] <;> ring

theorem cross_contDiff : ContDiff ℝ ∞ fun q : E3 × E3 => cross q.1 q.2 := by
  simp only [cross_eq]
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i <;> simp [vec3] <;> fun_prop

theorem vec3_contDiff : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => vec3 q.1 q.2.1 q.2.2 := by
  refine contDiff_euclidean.mpr fun i => ?_
  fin_cases i <;> simp [vec3] <;> fun_prop

/-! ### Smoothness -/

theorem dXi_injective {Y : E3} (h : sphereChartDenom Y ≠ 0) {v : E3} (e : dXi Y v = 0) : v = 0 := by
  have := sphereChartDerivative_inner Y v v h
  change ⟪dXi Y v,dXi Y v⟫ = _ at this
  rw [e,inner_zero_left,eq_comm,div_eq_zero_iff] at this
  exact inner_self_eq_zero.mp (this.resolve_right (pow_ne_zero 2 h))

theorem dXi_linear (Y : E3) (a b : ℝ) (u v : E3) : a • dXi Y u+b • dXi Y v = dXi Y (a • u+b • v) := by
  simp [dXi]

theorem jetNormal_ne_zero {x : Jet} (h : sphereChartDenom (jetPoint x) ≠ 0) : jetNormal x ≠ 0 := by
  apply articleAmbientCross_ne_zero
  rw [LinearIndependent.pair_iff]
  intro s t e
  rw [tangent₁,tangent₂,dXi_linear] at e
  have z := dXi_injective h e
  have z₀ := congrArg (fun v : E3 => v.ofLp 0) z
  have z₁ := congrArg (fun v : E3 => v.ofLp 1) z
  simp at z₀ z₁
  exact ⟨z₀,z₁⟩

theorem jetPoint_contDiff : ContDiff ℝ ∞ jetPoint :=
  vec3_contDiff.comp (g := fun q : ℝ × ℝ × ℝ => vec3 q.1 q.2.1 q.2.2)
    (f := fun x : Jet => (x.2.2.1.1,x.2.2.1.2,x.2.2.2.1)) (by fun_prop)

theorem dXi_contDiffAt {Y v : E3} (h : sphereChartDenom Y ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : E3 × E3 => dXi q.1 q.2) (Y,v) := by
  have d : ContDiff ℝ ∞ sphereChartDenom := sphereChartDenom_contDiff.of_le (by simp)
  have n : ContDiff ℝ ∞ sphereChartNumerator := sphereChartNumerator_contDiff.of_le (by simp)
  have d₁ : ContDiffAt ℝ ∞ (fun q : E3 × E3 => sphereChartDenom q.1) (Y,v) := (d.comp contDiff_fst).contDiffAt
  have n₁ : ContDiffAt ℝ ∞ (fun q : E3 × E3 => sphereChartNumerator q.1) (Y,v) := (n.comp contDiff_fst).contDiffAt
  have i : ContDiffAt ℝ ∞ (fun q : E3 × E3 => (⟪q.1,q.2⟫ : ℝ)) (Y,v) := (contDiff_fst.inner ℝ contDiff_snd).contDiffAt
  have c : ContDiffAt ℝ ∞ (fun q : E3 × E3 => q.2.ofLp 0) (Y,v) := by fun_prop
  have h' : sphereChartDenom (Y,v).1 ≠ 0 := h
  simp only [dXi,sphereChartDerivative_apply]
  exact ((d₁.inv h').smul (contDiff_snd.contDiffAt.sub (i.smul contDiffAt_const))).add
    (((c.sub (i.div_const 2)).div (d₁.pow 2) (pow_ne_zero 2 h')).smul n₁)

theorem halfDensity_smooth {x : Jet} (h : sphereChartDenom (jetPoint x) ≠ 0) : ContDiffAt ℝ ∞ halfDensity x := by
  have P := jetPoint_contDiff.contDiffAt (x := x)
  have t₁ : ContDiffAt ℝ ∞ tangent₁ x := by
    have v : ContDiff ℝ ∞ fun x : Jet => vec3 1 0 x.2.2.2.2.1 :=
      vec3_contDiff.comp (g := fun q : ℝ × ℝ × ℝ => vec3 q.1 q.2.1 q.2.2) (f := fun x : Jet => (1,0,x.2.2.2.2.1)) (by fun_prop)
    exact ContDiffAt.comp (g := fun q : E3 × E3 => dXi q.1 q.2) (f := fun x : Jet => (jetPoint x,vec3 1 0 x.2.2.2.2.1)) x
      (dXi_contDiffAt h) (P.prodMk v.contDiffAt)
  have t₂ : ContDiffAt ℝ ∞ tangent₂ x := by
    have v : ContDiff ℝ ∞ fun x : Jet => vec3 0 1 x.2.2.2.2.2 :=
      vec3_contDiff.comp (g := fun q : ℝ × ℝ × ℝ => vec3 q.1 q.2.1 q.2.2) (f := fun x : Jet => (0,1,x.2.2.2.2.2)) (by fun_prop)
    exact ContDiffAt.comp (g := fun q : E3 × E3 => dXi q.1 q.2) (f := fun x : Jet => (jetPoint x,vec3 0 1 x.2.2.2.2.2)) x
      (dXi_contDiffAt h) (P.prodMk v.contDiffAt)
  have N : ContDiffAt ℝ ∞ jetNormal x := cross_contDiff.contDiffAt.comp x (t₁.prodMk t₂)
  have N0 := jetNormal_ne_zero h
  have T : ContDiffAt ℝ ∞ jetTangent x := by
    have a : ContDiffAt ℝ ∞ (fun x : Jet => -x.1.2) x := by fun_prop
    have b : ContDiffAt ℝ ∞ (fun x : Jet => x.1.1) x := by fun_prop
    exact (a.smul t₁).add (b.smul t₂)
  have Ξ : ContDiffAt ℝ ∞ (fun x : Jet => sphereChart (jetPoint x)) x :=
    ((sphereChart_contDiffAt_of_denom_ne _ h).of_le (by simp)).comp x P
  have ax : ContDiffAt ℝ ∞ (fun x : Jet => x.2.1) x := by fun_prop
  exact (cross_contDiff.contDiffAt.comp x (ax.prodMk Ξ)).inner ℝ
    (cross_contDiff.contDiffAt.comp x (T.prodMk (((N.norm ℝ N0).inv (norm_ne_zero_iff.mpr N0)).smul N)))

/-- The set of small jets. -/
def smallJets : Set Jet := closedBall 0 1 ×ˢ closedBall 0 8 ×ˢ closedBall 0 (1/4) ×ˢ closedBall 0 (1/4) ×ˢ closedBall 0 1

theorem smallJets_convex : Convex ℝ smallJets :=
  (convex_closedBall _ _).prod ((convex_closedBall _ _).prod ((convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod (convex_closedBall _ _))))

theorem smallJets_compact : IsCompact smallJets :=
  (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))

theorem smallJets_denom {x : Jet} (h : x ∈ smallJets) : sphereChartDenom (jetPoint x) ≠ 0 := by
  have h₁ : ‖x.2.2.1‖ ≤ 1/4 := by simpa using h.2.2.1
  have h₂ : |x.2.2.1.1| ≤ 1/4 := (norm_fst_le _).trans h₁
  have h₃ : (jetPoint x).ofLp 0 = x.2.2.1.1 := rfl
  have : 0 < sphereChartDenom (jetPoint x) := by
    rw [sphereChartDenom,h₃]
    nlinarith [sq_nonneg ‖jetPoint x‖,(abs_le.mp h₂).2]
  exact this.ne'

/-- One constant bounds the derivatives of the density on the small jets. -/
theorem halfDensity_bound : ∃ M : ℝ, 0 < M ∧ jetBound halfDensity smallJets M :=
  exists_jetBound smallJets_compact fun _ hx => by
    exact_mod_cast contDiffAt_infty.mp (halfDensity_smooth (smallJets_denom hx)) 4

/-! ### The reflection -/

/-- The reflection `(x,y,z) ↦ (x,-y,z)`. -/
def mirror (v : E3) : E3 := vec3 (v.ofLp 0) (-v.ofLp 1) (v.ofLp 2)

theorem mirror_linear (a b : ℝ) (u v : E3) : mirror (a • u+b • v) = a • mirror u+b • mirror v := by
  ext i
  fin_cases i <;> simp [mirror,vec3] <;> ring

theorem mirror_mirror (v : E3) : mirror (mirror v) = v := by
  ext i
  fin_cases i <;> simp [mirror,vec3]

theorem mirror_smul (a : ℝ) (v : E3) : mirror (a • v) = a • mirror v := by
  simpa using mirror_linear a 0 v 0

theorem mirror_inner (u v : E3) : ⟪mirror u,mirror v⟫ = ⟪u,v⟫ := by
  rw [inner_eq,inner_eq]
  simp [mirror]

theorem mirror_norm (v : E3) : ‖mirror v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,mirror_inner]

theorem mirror_cross (u v : E3) : cross (mirror u) (mirror v) = -mirror (cross u v) := by
  rw [cross_eq,cross_eq]
  ext i
  fin_cases i <;> simp [mirror,vec3] <;> ring

theorem mirror_axis : mirror sphereChartXAxis = sphereChartXAxis := by
  ext i
  fin_cases i <;> simp [mirror,vec3,sphereChartXAxis]

theorem mirror_denom (Y : E3) : sphereChartDenom (mirror Y) = sphereChartDenom Y := by
  unfold sphereChartDenom
  rw [mirror_norm]
  rfl

theorem mirror_sub (u v : E3) : mirror (u-v) = mirror u-mirror v := by
  have := mirror_linear 1 (-1) u v
  simpa [sub_eq_add_neg] using this

theorem mirror_numerator (Y : E3) : sphereChartNumerator (mirror Y) = mirror (sphereChartNumerator Y) := by
  unfold sphereChartNumerator
  rw [mirror_sub,mirror_smul,mirror_axis,mirror_norm]

theorem mirror_chart (Y : E3) : sphereChart (mirror Y) = mirror (sphereChart Y) := by
  unfold sphereChart
  have := mirror_linear 1 (sphereChartDenom Y)⁻¹ sphereChartXAxis (sphereChartNumerator Y)
  rw [one_smul,one_smul,mirror_axis] at this
  rw [this,mirror_denom,mirror_numerator]

theorem mirror_dXi (Y v : E3) : dXi (mirror Y) (mirror v) = mirror (dXi Y v) := by
  simp only [dXi,sphereChartDerivative_apply]
  rw [mirror_linear,mirror_denom,mirror_numerator,mirror_inner,mirror_sub,mirror_smul,mirror_axis]
  rfl

/-- The reflection of the plane. -/
def planeMirror : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)

def spaceMirror : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofInvolutive
    { toFun := mirror
      map_add' := fun u v => by simpa using mirror_linear 1 1 u v
      map_smul' := fun a v => mirror_smul a v } mirror_mirror).toContinuousLinearEquiv

/-- The reflection of the jets. -/
def jetMirror : Jet ≃L[ℝ] Jet :=
  planeMirror.prodCongr (spaceMirror.prodCongr (planeMirror.prodCongr ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr planeMirror)))

theorem jetMirror_apply (x : Jet) : jetMirror x =
    ((x.1.1,-x.1.2),mirror x.2.1,(x.2.2.1.1,-x.2.2.1.2),x.2.2.2.1,(x.2.2.2.2.1,-x.2.2.2.2.2)) := rfl

/-- **The density is odd under the reflection.** -/
theorem halfDensity_odd (x : Jet) : halfDensity (jetMirror x) = -halfDensity x := by
  have P : jetPoint (jetMirror x) = mirror (jetPoint x) := rfl
  have t₁ : tangent₁ (jetMirror x) = mirror (tangent₁ x) := by
    unfold tangent₁
    rw [P,← mirror_dXi]
    congr 1
    ext i
    fin_cases i <;> simp [mirror,vec3,jetMirror_apply]
  have t₂ : tangent₂ (jetMirror x) = -mirror (tangent₂ x) := by
    unfold tangent₂
    have e : vec3 0 1 (jetMirror x).2.2.2.2.2 = (-1:ℝ) • mirror (vec3 0 1 x.2.2.2.2.2) := by
      ext i
      fin_cases i <;> simp [mirror,vec3,jetMirror_apply]
    rw [P,e,← mirror_dXi]
    simp [dXi]
  have N : jetNormal (jetMirror x) = mirror (jetNormal x) := by
    unfold jetNormal
    have := mirror_cross (tangent₁ x) (tangent₂ x)
    rw [t₁,t₂,← neg_one_smul ℝ (mirror (tangent₂ x)),cross_smul_right,this]
    simp
  have T : jetTangent (jetMirror x) = (-1:ℝ) • mirror (jetTangent x) := by
    unfold jetTangent
    rw [t₁,t₂,mirror_linear]
    simp only [jetMirror_apply]
    module
  have K : cross (jetMirror x).2.1 (sphereChart (jetPoint (jetMirror x))) =
      -mirror (cross x.2.1 (sphereChart (jetPoint x))) := by
    rw [P,mirror_chart,← mirror_cross]
    rfl
  unfold halfDensity
  rw [K,N,T,mirror_norm,← mirror_smul ‖jetNormal x‖⁻¹]
  have c := mirror_cross (jetTangent x) (‖jetNormal x‖⁻¹ • jetNormal x)
  have e : cross ((-1:ℝ) • mirror (jetTangent x)) (mirror (‖jetNormal x‖⁻¹ • jetNormal x)) =
      mirror (cross (jetTangent x) (‖jetNormal x‖⁻¹ • jetNormal x)) := by
    have s : cross ((-1:ℝ) • mirror (jetTangent x)) (mirror (‖jetNormal x‖⁻¹ • jetNormal x)) =
        -cross (mirror (jetTangent x)) (mirror (‖jetNormal x‖⁻¹ • jetNormal x)) := by
      rw [cross_eq,cross_eq]
      ext i
      fin_cases i <;> simp [vec3] <;> ring
    rw [s,c,neg_neg]
  rw [e,inner_neg_left,mirror_inner]

/-! ### The centre -/

/-- The central jet with cut normal `n`; the axis of the rotation is `(h,0,1)`. -/
def centreJet (n : ℝ × ℝ) (h : ℝ) : Jet := (n,vec3 h 0 1,0,0,0)

/-- The jet direction with gradient `p`. -/
def slopeDir (p : ℝ × ℝ) : Jet := (0,0,0,0,p)

theorem dXi_zero (v : E3) : dXi 0 v = v := by
  have h := sphereChart_fderiv 0 (by simp [sphereChartDenom])
  rw [sphereChart_fderiv_zero] at h
  change sphereChartDerivative 0 v = v
  rw [← h]
  rfl

/-- The density at the centre is that of the flat chart with `K = e₂`. -/
theorem halfDensity_centre (n p : ℝ × ℝ) (h : ℝ) : halfDensity (centreJet n h+slopeDir p) =
    (n.2*(1+p.1^2)-n.1*p.1*p.2)*(Real.sqrt (1+(p.1^2+p.2^2)))⁻¹ := by
  have e : centreJet n h+slopeDir p = (n,vec3 h 0 1,0,0,p) := by simp [centreJet,slopeDir]
  have P : jetPoint (n,vec3 h 0 1,0,0,p) = 0 := by
    ext i
    fin_cases i <;> simp [jetPoint,vec3]
  have N : jetNormal (n,vec3 h 0 1,0,0,p) = vec3 (-p.1) (-p.2) 1 := by
    rw [jetNormal,tangent₁,tangent₂,P,dXi_zero,dXi_zero,cross_eq]
    simp
  have w : ‖vec3 (-p.1) (-p.2) 1‖ = Real.sqrt (1+(p.1^2+p.2^2)) := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
    congr 1
    simp
    ring
  rw [e,halfDensity,N,w,jetTangent,tangent₁,tangent₂,P,dXi_zero,dXi_zero,sphereChart_zero,cross_eq,cross_eq,inner_eq]
  simp [sphereChartXAxis]
  ring

theorem inv_sqrt_bounds {s : ℝ} (hs : 0 ≤ s) :
    |(Real.sqrt (1+s))⁻¹-1| ≤ s ∧ |(Real.sqrt (1+s))⁻¹-1+s/2| ≤ s^2 := by
  set w := (Real.sqrt (1+s))⁻¹ with hw
  have h1 : 0 < Real.sqrt (1+s) := Real.sqrt_pos.mpr (by linarith)
  have w0 : 0 < w := inv_pos.mpr h1
  have e : w^2*(1+s) = 1 := by
    rw [hw,inv_pow,Real.sq_sqrt (by linarith)]
    exact inv_mul_cancel₀ (by linarith)
  have w1 : w ≤ 1 := by nlinarith
  have a : 1-w ≤ s := by nlinarith [mul_nonneg hs w0.le,mul_nonneg hs (sq_nonneg w)]
  have e₂ : (w-1+s/2)*(2*(1+w)) = s*(1-w)*(1+2*w) := by nlinarith
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  have p₁ : 0 ≤ s*(1-w) := mul_nonneg hs (by linarith)
  have b₁ : 0 ≤ w-1+s/2 := by
    by_contra! k
    nlinarith [mul_nonneg p₁ (by linarith : 0 ≤ 1+2*w)]
  rw [abs_of_nonneg b₁]
  have b₂ : (w-1+s/2)*(2*(1+w)) ≤ s*(1-w)*(2*(1+w)) := by
    rw [e₂]
    exact mul_le_mul_of_nonneg_left (by linarith) p₁
  have b₃ := le_of_mul_le_mul_right b₂ (by linarith)
  nlinarith

theorem centre_mem {n p : ℝ × ℝ} {h : ℝ} (hx : centreJet n h ∈ smallJets) (hp : ‖p‖ ≤ 1) :
    centreJet n h+slopeDir p ∈ smallJets := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hx
  exact ⟨by simpa [centreJet,slopeDir] using h₁,by simpa [centreJet,slopeDir] using h₂,
    by simp [centreJet,slopeDir],by simp [centreJet,slopeDir],by simpa [centreJet,slopeDir] using hp⟩

theorem slopeDir_smul (t : ℝ) (p : ℝ × ℝ) : t • slopeDir p = slopeDir (t • p) := by simp [slopeDir]
theorem slopeDir_neg (p : ℝ × ℝ) : -slopeDir p = slopeDir (-p) := by simp [slopeDir]
theorem slopeDir_add (p q : ℝ × ℝ) : slopeDir p+slopeDir q = slopeDir (p+q) := by simp [slopeDir]

theorem small_slopes (p : ℝ × ℝ) : ∀ᶠ t : ℝ in 𝓝 0, ‖t • p‖ ≤ 1 := by
  have c : Continuous fun t : ℝ => ‖t • p‖ := by fun_prop
  have := c.tendsto 0
  rw [zero_smul,norm_zero] at this
  exact this.eventually_le_const one_pos

theorem hess_centre_diag {n : ℝ × ℝ} {h : ℝ} (hx : centreJet n h ∈ smallJets) (p : ℝ × ℝ) :
    hess halfDensity (centreJet n h) (slopeDir p) (slopeDir p) = n.2*(p.1^2-p.2^2)-2*n.1*p.1*p.2 := by
  obtain ⟨M,hM,jb⟩ := halfDensity_bound
  let Q := n.2*(p.1^2-p.2^2)-2*n.1*p.1*p.2
  let A := n.2*p.1^2-n.1*p.1*p.2
  let T := p.1^2+p.2^2
  have T0 : 0 ≤ T := by positivity
  set H := hess halfDensity (centreJet n h) (slopeDir p) (slopeDir p) with hH
  let D := 2*M*‖slopeDir p‖^4+2*|n.2| * T^2+2*|A| * T
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, |H-Q| ≤ D*t^2 := by
    filter_upwards [(small_slopes p).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht t0
    change 0 < t at t0
    have m₁ : centreJet n h+t • slopeDir p ∈ smallJets := by rw [slopeDir_smul]; exact centre_mem hx ht
    have m₂ : centreJet n h-t • slopeDir p ∈ smallJets := by
      rw [sub_eq_add_neg,slopeDir_smul,slopeDir_neg]
      exact centre_mem hx (by rwa [norm_neg])
    have k := taylor_second_diff smallJets_convex jb hx m₁ m₂
    have v₀ : halfDensity (centreJet n h) = n.2 := by
      have := halfDensity_centre n 0 h
      rw [show slopeDir 0 = 0 from rfl,add_zero] at this
      simpa using this
    rw [sub_eq_add_neg _ (t • slopeDir p),slopeDir_smul,slopeDir_neg,halfDensity_centre,halfDensity_centre,v₀,
      ← slopeDir_smul,norm_smul,Real.norm_eq_abs,abs_of_pos t0] at k
    have hs : hess halfDensity (centreJet n h) (t • slopeDir p) (t • slopeDir p) = t^2*H := by
      rw [hH]
      simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    have eT : (t • p).1^2+(t • p).2^2 = t^2*T := by simp [T]; ring
    have eT' : (-(t • p)).1^2+(-(t • p)).2^2 = t^2*T := by simp [T]; ring
    obtain ⟨w₁,w₂⟩ := inv_sqrt_bounds (mul_nonneg (sq_nonneg t) T0)
    rw [hs,eT,eT'] at k
    set w := (Real.sqrt (1+t^2*T))⁻¹
    have id : t^2*(H-Q) = -((n.2*(1+(t • p).1^2)-(n.1*(t • p).1*(t • p).2))*w+
        (n.2*(1+(-(t • p)).1^2)-(n.1*(-(t • p)).1*(-(t • p)).2))*w-2*n.2-t^2*H)+
        (2*n.2*(w-1+t^2*T/2)+2*t^2*A*(w-1)) := by
      simp [Q,A,T]
      ring
    have b₁ : |2*n.2*(w-1+t^2*T/2)| ≤ 2*|n.2| * (t^2*T)^2 := by
      rw [abs_mul,abs_mul,abs_two]
      gcongr
    have b₂ : |2*t^2*A*(w-1)| ≤ 2*t^2*|A| * (t^2*T) := by
      rw [abs_mul,abs_mul,abs_mul,abs_two,abs_of_nonneg (sq_nonneg t)]
      gcongr
    have b₃ : |t^2*(H-Q)| ≤ t^2*(D*t^2) := by
      rw [id]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      refine (add_le_add k ((abs_add_le _ _).trans (add_le_add b₁ b₂))).trans (le_of_eq ?_)
      simp only [D]
      ring
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)] at b₃
    exact le_of_mul_le_mul_left b₃ (by positivity)
  have lim : Tendsto (fun t : ℝ => D*t^2) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun t : ℝ => D*t^2 := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have z := ge_of_tendsto lim small
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm z (abs_nonneg _)))

/-- **The second derivative of the density at the centre**, in the gradient. -/
theorem hess_centre {n : ℝ × ℝ} {h : ℝ} (hx : centreJet n h ∈ smallJets) (p q : ℝ × ℝ) :
    hess halfDensity (centreJet n h) (slopeDir p) (slopeDir q)+hess halfDensity (centreJet n h) (slopeDir q) (slopeDir p) =
      2*(n.2*(p.1*q.1-p.2*q.2)-n.1*(p.1*q.2+p.2*q.1)) := by
  have h₁ := hess_centre_diag hx (p+q)
  have h₂ := hess_centre_diag hx p
  have h₃ := hess_centre_diag hx q
  rw [← slopeDir_add] at h₁
  simp only [map_add,ContinuousLinearMap.add_apply,Prod.fst_add,Prod.snd_add] at h₁
  linear_combination h₁-h₂-h₃

/-- The first derivative in the gradient vanishes at the centre. -/
theorem fderiv_centre {n : ℝ × ℝ} {h : ℝ} (hx : centreJet n h ∈ smallJets) (p : ℝ × ℝ) :
    fderiv ℝ halfDensity (centreJet n h) (slopeDir p) = 0 := by
  have d : DifferentiableAt ℝ halfDensity (centreJet n h) :=
    (halfDensity_smooth (smallJets_denom hx)).differentiableAt (by simp)
  have d₁ := line_deriv (f := halfDensity) (b := centreJet n h) (u := slopeDir p) (t := 0) (by simpa using d)
  have d₂ := line_deriv_sub (f := halfDensity) (b := centreJet n h) (u := slopeDir p) (t := 0) (by simpa using d)
  have e : (fun s : ℝ => halfDensity (centreJet n h-s • slopeDir p)) =
      fun s : ℝ => halfDensity (centreJet n h+s • slopeDir p) := by
    funext s
    rw [sub_eq_add_neg,slopeDir_smul,slopeDir_neg,halfDensity_centre,halfDensity_centre]
    simp
  rw [e] at d₂
  have u := d₁.unique d₂
  simp only [zero_smul,add_zero,sub_zero] at u
  linarith

end SteklovLean.Realization.Flux

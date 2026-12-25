module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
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
public import SteklovLean.Realization.Finite.BridgeForceMonotone
public import SteklovLean.Realization.Finite.BridgeRadialProfile

@[expose] public section

/-!
# Smoothness of the tail graphs

The radius equation of the bridge tail is solved by the implicit function theorem, so the tail is
a smooth graph wherever the middle graph is smooth.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open BridgeScale
set_option maxHeartbeats 1000000

/-- A scalar implicit function theorem with smooth dependence. -/
theorem implicit_scalar {G : ℂ × ℝ → ℝ} {x : ℂ} {s D : ℝ} (hG : ContDiffAt ℝ ∞ G (x,s))
    (hD : HasDerivAt (fun t => G (x,t)) D s) (h0 : D ≠ 0) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ ∞ g x ∧ g x = s ∧ ∀ᶠ y in 𝓝 x, G (y,g y) = G (x,s) := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℝ G (x,s) ∘L ContinuousLinearMap.inr ℝ ℂ ℝ).IsInvertible := by
    have e : fderiv ℝ G (x,s) ∘L ContinuousLinearMap.inr ℝ ℂ ℝ =
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 D h0) : ℝ →L[ℝ] ℝ) := by
      ext
      have h := (hG.differentiableAt hne).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
      have := h.unique hD
      simpa using this
    rw [e]; exact ContinuousLinearMap.isInvertible_equiv
  refine ⟨hG.implicitFunction hne hi,hG.contDiffAt_implicitFunction hne hi,
    hG.implicitFunction_apply_self hne hi,?_⟩
  exact hG.eventually_apply_implicitFunction hne hi

/-- The set on which the angle enters smoothly. -/
def good (half : Bool) (x : ℂ) : Prop := x ≠ 0 ∧ (half = true → 0 < x.re)

theorem arg_smooth {x : ℂ} (h : 0 < x.re) : ContDiffAt ℝ ∞ Complex.arg x := by
  have hs : x ∈ Complex.slitPlane := Or.inl h
  have l : ContDiffAt ℝ ∞ Complex.log x := ((Complex.contDiffAt_log hs).restrict_scalars ℝ)
  exact (Complex.imCLM.contDiff.contDiffAt.comp x l).congr_of_eventuallyEq
    (.of_forall fun y => by simp [Complex.log_im])

theorem harmonic_smooth {x : ℂ} (h : x ≠ 0) : ContDiffAt ℝ ∞ BridgeScale.harmonic x := by
  have re : ContDiffAt ℝ ∞ (fun y : ℂ => y.re) x := Complex.reCLM.contDiff.contDiffAt
  have im : ContDiffAt ℝ ∞ (fun y : ℂ => y.im) x := Complex.imCLM.contDiff.contDiffAt
  exact ((re.pow 2).sub (im.pow 2)).div ((contDiffAt_id.norm ℝ h).pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

theorem radius_smooth (half : Bool) (a k s : ℝ) {x : ℂ} (h : good half x) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => rawRadius half a k p.2 p.1.arg) (x,s) := by
  have hs : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.2) (x,s) := contDiffAt_snd
  cases half
  · have hh := (harmonic_smooth h.1).comp (x,s) contDiffAt_fst
    have cs := Real.contDiff_cosh.contDiffAt.comp (x,s) hs
    have ss := Real.contDiff_sinh.contDiffAt.comp (x,s) hs
    have c0 := (Real.cosh_pos s).ne'
    have := (contDiffAt_const (c := a)).mul cs |>.sub
      ((((contDiffAt_const (c := (1/4:ℝ)*k*a^2)).mul (ss.div cs c0)).mul hh).div cs c0)
    refine this.congr_of_eventuallyEq ?_
    have hn : ∀ᶠ p : ℂ × ℝ in 𝓝 (x,s), p.1 ≠ 0 :=
      continuousAt_fst.eventually_ne h.1
    filter_upwards [hn] with p hp
    simp only [rawRadius,Bool.false_eq_true,ite_false,articleFullBridgeRadialCoefficient,
      Real.tanh_eq_sinh_div_cosh,← harmonic_angle (norm_pos_iff.mpr hp)]
    rfl
  · have ar : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.arg) (x,s) :=
      ContDiffAt.comp (x,s) (arg_smooth (h.2 rfl)) contDiffAt_fst
    have pr : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => (p.2,p.1.arg)) (x,s) := hs.prodMk ar
    exact ContDiffAt.comp (x,s) (raw_radius_smooth true a k).contDiffAt pr

theorem height_smooth (half : Bool) (a k s : ℝ) {B : ℝ × ℝ → ℝ} {x : ℂ} (h : good half x)
    (hB : ContDiffAt ℝ ∞ B (a*Real.cosh s*Real.cos x.arg,a*Real.cosh s*Real.sin x.arg)) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => rawPoint half a k (fun u v => B (u,v)) p.2 p.1.arg 2)
      (x,s) := by
  have hs : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.2) (x,s) := contDiffAt_snd
  have cs := Real.contDiff_cosh.contDiffAt.comp (x,s) hs
  have ss := Real.contDiff_sinh.contDiffAt.comp (x,s) hs
  have c0 := (Real.cosh_pos s).ne'
  have ts := ss.div cs c0
  have hn : ∀ᶠ p : ℂ × ℝ in 𝓝 (x,s), p.1 ≠ 0 := continuousAt_fst.eventually_ne h.1
  have hh := (harmonic_smooth h.1).comp (x,s) contDiffAt_fst
  have re : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.re) (x,s) :=
    Complex.reCLM.contDiff.contDiffAt.comp (x,s) contDiffAt_fst
  have im : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.im) (x,s) :=
    Complex.imCLM.contDiff.contDiffAt.comp (x,s) contDiffAt_fst
  have nm : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖) (x,s) := contDiffAt_fst.norm ℝ h.1
  have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h.1
  have co : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => Real.cos p.1.arg) (x,s) :=
    (re.div nm n0).congr_of_eventuallyEq (hn.mono fun p hp => Complex.cos_arg hp)
  have si : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => Real.sin p.1.arg) (x,s) :=
    (im.div nm n0).congr_of_eventuallyEq (.of_forall fun p => Complex.sin_arg _)
  have b : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ =>
      B (a*Real.cosh p.2*Real.cos p.1.arg,a*Real.cosh p.2*Real.sin p.1.arg)) (x,s) :=
    ContDiffAt.comp (x,s) hB ((((contDiffAt_const (c := a)).mul cs).mul co).prodMk
      (((contDiffAt_const (c := a)).mul cs).mul si))
  cases half
  · have := (((contDiffAt_const (c := a)).mul hs).add b).add
      (((contDiffAt_const (c := (1/4:ℝ)*k*a^2)).mul ts).mul hh |>.mul ts)
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [hn] with p hp
    have e := harmonic_angle (norm_pos_iff.mpr hp)
    simp only [rawPoint,Bool.false_eq_true,ite_false,articleFullBridgeMap,← e,PiLp.add_apply,
      PiLp.smul_apply,articleBridgeCatenoid_coord0,articleBridgeCatenoid_coord1,
      articleBridgeCatenoid_coord2,articleBridgeNormal_coord2]
    simp [Real.tanh_eq_sinh_div_cosh]
  · have ar : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.1.arg) (x,s) :=
      ContDiffAt.comp (x,s) (arg_smooth (h.2 rfl)) contDiffAt_fst
    have hA : ContDiff ℝ ∞ articleBridgeHalfA := by unfold articleBridgeHalfA; fun_prop
    have hE : ContDiff ℝ ∞ articleBridgeHalfE := by unfold articleBridgeHalfE; fun_prop
    have hC : ContDiff ℝ ∞ fun φ : ℝ => Real.cos (2*φ) := by fun_prop
    have sp := ((hA.contDiffAt.comp (x,s) ar).mul cs).add ((hE.contDiffAt.comp (x,s) ar).div cs c0)
    have := (((contDiffAt_const (c := a)).mul hs).add b).add
      (((contDiffAt_const (c := a^2)).mul (sp.add
        (((contDiffAt_const (c := (1/4:ℝ)*k)).mul ts).mul (hC.contDiffAt.comp (x,s) ar)))).mul ts)
    refine this.congr_of_eventuallyEq (.of_forall fun p => ?_)
    simp only [rawPoint,ite_true]
    rw [articleHalfBridgeRaw_coord2]
    simp [articleBridgeSphereCorrection,Real.tanh_eq_sinh_div_cosh]

/-- A function which is the height of the tail over an open set is smooth there. -/
theorem tail_smooth (half : Bool) {a k sign : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hs : |sign| = 1) {B : ℝ × ℝ → ℝ} {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hg : ∀ x ∈ U, good half x)
    (h : ∀ x ∈ U, ∃ σ : ℝ, 1 < sign*σ ∧ rawRadius half a k σ x.arg = ‖x‖ ∧
      (∀ t, 0 ≤ sign*t → rawRadius half a k t x.arg = ‖x‖ → t = σ) ∧
      ContDiffAt ℝ ∞ B (a*Real.cosh σ*Real.cos x.arg,a*Real.cosh σ*Real.sin x.arg) ∧
      f x = rawPoint half a k (fun u v => B (u,v)) σ x.arg 2) :
    ContDiffOn ℝ ∞ f U := by
  intro x hx
  obtain ⟨σ,h₁,h₂,_,h₄,h₅⟩ := h x hx
  have hφ : half = true → |x.arg| ≤ Real.pi/2 := fun e =>
    Complex.abs_arg_le_pi_div_two_iff.mpr ((hg x hx).2 e).le
  let G : ℂ × ℝ → ℝ := fun p => rawRadius half a k p.2 p.1.arg-‖p.1‖
  have hG : ContDiffAt ℝ ∞ G (x,σ) :=
    (radius_smooth half a k σ (hg x hx)).sub (contDiffAt_fst.norm ℝ (hg x hx).1)
  have dr : DifferentiableAt ℝ (fun s => rawRadius half a k s x.arg) σ :=
    ((raw_radius_smooth half a k).comp
      (contDiff_id.prodMk (contDiff_const (c := x.arg)))).differentiable (by simp) σ
  have d0 : deriv (fun s => rawRadius half a k s x.arg) σ ≠ 0 := by
    intro e
    have b := raw_radius_deriv half a k σ x.arg hφ
    rw [e,zero_sub,abs_neg,abs_mul,abs_of_pos ha] at b
    have hσ : 1 < |σ| := by
      calc 1 < sign*σ := h₁
        _ ≤ |sign*σ| := le_abs_self _
        _ = |σ| := by rw [abs_mul,hs,one_mul]
    have l : 1 ≤ |Real.sinh σ| := by
      rw [Real.abs_sinh]
      exact hσ.le.trans (Real.self_le_sinh_iff.mpr (abs_nonneg _))
    have : a*1 ≤ a*|Real.sinh σ| := mul_le_mul_of_nonneg_left l ha.le
    nlinarith
  obtain ⟨g,cg,g0,eg⟩ := implicit_scalar hG (dr.hasDerivAt.sub_const ‖x‖) d0
  have G0 : G (x,σ) = 0 := by simp [G,h₂]
  have pos : ∀ᶠ y in 𝓝 x, 0 ≤ sign*g y := by
    have : ContinuousAt (fun y => sign*g y) x := continuousAt_const.mul cg.continuousAt
    exact (this.eventually_const_lt (by rw [g0]; linarith : (0:ℝ) < sign*g x)).mono fun _ h => h.le
  have ef : f =ᶠ[𝓝 x] fun y => rawPoint half a k (fun u v => B (u,v)) (g y) y.arg 2 := by
    filter_upwards [pos,eg,hU.mem_nhds hx] with y p e hy
    obtain ⟨τ,_,_,u,_,r⟩ := h y hy
    rw [G0] at e
    rw [u (g y) p (by simp only [G] at e; linarith)]
    exact r
  have c := height_smooth half a k σ (hg x hx) h₄
  rw [← g0] at c
  have := c.comp x (contDiffAt_id.prodMk cg)
  exact (this.congr_of_eventuallyEq ef).contDiffWithinAt

end SteklovLean.Realization.Finite.BridgeTail

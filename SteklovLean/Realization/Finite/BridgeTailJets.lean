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
public import SteklovLean.Realization.Finite.BridgeForceRing
public import SteklovLean.Realization.Finite.BridgeTailAlgebra
public import SteklovLean.Realization.Finite.ScaledHolderCompositionBound

@[expose] public section

/-!
# Jets on a scaled ring

The two-jets of functions with bounded `C^{4,α}` norm on the closed unit ring, and the explicit
jets of the two model functions: the unit catenoid tail and the angular correction `r𝔞(φ)`.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

/-- The value and the first two Cartesian derivatives. -/
def jetOf (f : ℂ → ℝ) (z : ℂ) : J :=
  ⟨f z,fderiv ℝ f z 1,fderiv ℝ f z Complex.I,fderiv ℝ (fderiv ℝ f) z 1 1,
    fderiv ℝ (fderiv ℝ f) z 1 Complex.I,fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I⟩

theorem jetOf_comb {f g : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (r t : ℝ) : jetOf (fun x => r*f x+t*g x) z = J.comb r (jetOf f z) t (jetOf g z) := by
  have d {h : ℂ → ℝ} (hh : ContDiffAt ℝ 2 h z) : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ h y :=
    (hh.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have e : fderiv ℝ (fun x => r*f x+t*g x) =ᶠ[𝓝 z]
      fun y => r • fderiv ℝ f y+t • fderiv ℝ g y := by
    filter_upwards [d hf,d hg] with y h₁ h₂
    exact ((h₁.hasFDerivAt.const_mul r).add (h₂.hasFDerivAt.const_mul t)).fderiv
  have f₂ := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have g₂ := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have e₂ : fderiv ℝ (fderiv ℝ fun x => r*f x+t*g x) z =
      r • fderiv ℝ (fderiv ℝ f) z+t • fderiv ℝ (fderiv ℝ g) z := by
    rw [e.fderiv_eq]
    exact ((f₂.const_smul r).add (g₂.const_smul t)).fderiv
  simp only [jetOf,e.eq_of_nhds,e₂]
  rfl

theorem jetOf_congr {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : jetOf f z = jetOf g z := by
  simp only [jetOf,h.eq_of_nhds,h.fderiv_eq,h.fderiv.fderiv_eq]

/-- The interior of the matching ring. -/
def ringT (half : Bool) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 4 ∧ (half = true → 0 < z.re)}

theorem ringT_open (half : Bool) : IsOpen (ringT half) := by
  have h : IsOpen {z : ℂ | half = true → 0 < z.re} := by
    cases half
    · simp
    · simpa using isOpen_lt continuous_const Complex.continuous_re
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_norm continuous_const).inter h)

theorem ringT_sub (half : Bool) : ringT half ⊆ matchingRing half 1 := by
  rintro z ⟨h₁,h₂,h₃⟩
  cases half
  · exact ⟨h₁.le,by linarith⟩
  · exact ⟨⟨h₁.le,by linarith⟩,(h₃ rfl).le⟩

theorem sup_control {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set ℂ}
    (hu : UniqueDiffOn ℝ X) {m : ℕ} (hm : 1 ≤ m) {α : ℝ} {g : ℂ → E}
    (hg : MemScaledHolder X m α 1 g) {x : ℂ} (hx : x ∈ X) :
    ‖g x‖ ≤ scaledHolderNorm X m α 1 g ∧
    ‖fderivWithin ℝ g X x‖ ≤ scaledHolderNorm X m α 1 g := by
  constructor
  · have i := (ofReal_norm_le_eSupNormOn X g x hx).trans (eSupNormOn_le_eScaledHolderNorm X m α 1 g)
    have j := ENNReal.toReal_mono hg.2.2.2.2.ne i
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at j
  · have t := hg.weighted_derivative_sup_le hu hm
    rw [one_mul] at t
    have t' := hg.jet_sup_lt_top hm
    rw [eSupNormOn_jet_one X hu] at t'
    have i := ofReal_norm_le_eSupNormOn X (fderivWithin ℝ g X) x hx
    have j := ENNReal.toReal_mono t'.ne i
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at j
    exact j.trans t

/-- Bounds and Hölder quotients on the ring for functions with a bounded norm of positive
order. -/
theorem ring_control {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (half : Bool)
    {k : ℕ} {α C : ℝ} {g : ℂ → E} (hg : MemScaledHolder (matchingRing half 1) (k+1) α 1 g)
    (hn : scaledHolderNorm (matchingRing half 1) (k+1) α 1 g ≤ C) :
    (∀ x ∈ matchingRing half 1, ‖g x‖ ≤ C) ∧
    (∀ x ∈ matchingRing half 1, ∀ y ∈ matchingRing half 1,
      ‖g x-g y‖ ≤ C*(1+Real.pi)*8*dist x y^α) ∧
    MemScaledHolder (matchingRing half 1) k α 1 (fderivWithin ℝ g (matchingRing half 1)) ∧
    scaledHolderNorm (matchingRing half 1) k α 1 (fderivWithin ℝ g (matchingRing half 1)) ≤ C := by
  have hu := matching_unique half one_pos
  have hd := hg.fderivWithin hu
  have hd' := (hg.scaled_derivative_le hu).trans hn
  rw [one_mul] at hd'
  have s₀ (x) (hx : x ∈ matchingRing half 1) : ‖g x‖ ≤ C :=
    (sup_control hu (by omega) hg hx).1.trans hn
  have s₁ (x) (hx : x ∈ matchingRing half 1) :
      ‖fderivWithin ℝ g (matchingRing half 1) x‖ ≤ C :=
    (sup_control hu (by omega) hg hx).2.trans hn
  refine ⟨s₀,fun x hx y hy => ?_,hd,hd'⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (s₀ x hx)
  have df : DifferentiableOn ℝ g (matchingRing half 1) := hg.2.2.2.1.differentiableOn (by simp)
  have lip : ‖g x-g y‖ ≤ C*(1+Real.pi)*dist x y := by
    cases half
    · exact closedAnnulus_norm_image_sub_le one_pos df hC s₁ hx hy
    · exact complexHalfAnnulus_norm_image_sub_le one_pos df hC s₁ hx hy
  have hdist : dist x y ≤ 8 := by
    rw [dist_eq_norm]
    linarith [norm_sub_le x y,(matching_norm hx).2,(matching_norm hy).2]
  have pw : dist x y ≤ 8*dist x y^α := by
    rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h | h
    · rw [← h]; positivity
    · have e : dist x y = dist x y^(1-α)*dist x y^α := by
        rw [← Real.rpow_add h]; simp
      have i : dist x y^(1-α) ≤ 8 := by
        refine (Real.rpow_le_rpow h.le hdist (by linarith [hg.2.1])).trans ?_
        calc (8:ℝ)^(1-α) ≤ 8^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (by linarith [hg.1])
          _ = 8 := Real.rpow_one 8
      calc _ = _ := e
        _ ≤ _ := mul_le_mul_of_nonneg_right i (by positivity)
  refine lip.trans ?_
  have := Real.pi_pos
  rw [mul_assoc _ (8:ℝ)]
  exact mul_le_mul_of_nonneg_left pw (by positivity)

/-- Bounds and Hölder quotients in order zero. -/
theorem zero_control {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set ℂ} {α C : ℝ}
    {g : ℂ → E} (hg : MemScaledHolder X 0 α 1 g) (hn : scaledHolderNorm X 0 α 1 g ≤ C) :
    (∀ x ∈ X, ‖g x‖ ≤ C) ∧ ∀ x ∈ X, ∀ y ∈ X, ‖g x-g y‖ ≤ C*dist x y^α := by
  have top := hg.2.2.2.2.ne
  unfold scaledHolderNorm at hn
  rw [eScaledHolderNorm_zero_order] at hn top
  rw [Real.one_rpow,ENNReal.ofReal_one,one_mul] at hn top
  have C0 : 0 ≤ C := ENNReal.toReal_nonneg.trans hn
  have H := (ENNReal.le_ofReal_iff_toReal_le top C0).mpr hn
  constructor
  · intro x hx
    exact (ENNReal.ofReal_le_ofReal_iff C0).mp ((ofReal_norm_le_eSupNormOn X g x hx).trans
      (le_self_add.trans H))
  · intro x hx y hy
    have h₁ : ENNReal.ofReal (‖g x-g y‖/dist x y^α) ≤ eHolderSeminormOn X α g :=
      le_iSup_of_le (⟨x,hx⟩ : X) (le_iSup_of_le (⟨y,hy⟩ : X) le_rfl)
    have h₂ := (ENNReal.ofReal_le_ofReal_iff C0).mp (h₁.trans (le_add_self.trans H))
    rcases eq_or_ne x y with rfl | hne
    · simp [Real.zero_rpow hg.1.ne']
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hne) _)).mp h₂

/-- Uniform norms on the closed ring give uniformly bounded jets in its interior; order two is
enough. -/
theorem ring_jets_order (k : ℕ) {ι : Type*} (half : Bool) {α C : ℝ} {g : ι → ℂ → ℝ}
    (hg : ∀ i, MemScaledHolder (matchingRing half 1) (k+2) α 1 (g i))
    (hn : ∀ i, scaledHolderNorm (matchingRing half 1) (k+2) α 1 (g i) ≤ C) :
    BdJ (fun _ : ι => ringT half) α (fun i z => jetOf (g i) z) ∧
    Bd (fun _ : ι => ringT half) α (fun i z => (jetOf (g i) z).o) ∧
    ∀ i, ∀ z ∈ ringT half, ContDiffAt ℝ (k+2) (g i) z := by
  let X := matchingRing half 1
  have nh (z) (hz : z ∈ ringT half) : X ∈ 𝓝 z :=
    mem_of_superset ((ringT_open half).mem_nhds hz) (ringT_sub half)
  have e₁ (i) (z) (hz : z ∈ ringT half) : fderivWithin ℝ (g i) X z = fderiv ℝ (g i) z :=
    fderivWithin_of_mem_nhds (nh z hz)
  have e₂ (i) (z) (hz : z ∈ ringT half) :
      fderivWithin ℝ (fderivWithin ℝ (g i) X) X z = fderiv ℝ (fderiv ℝ (g i)) z := by
    rw [fderivWithin_of_mem_nhds (nh z hz)]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(ringT_open half).mem_nhds hz] with y hy using e₁ i y hy
  have c₀ (i) := ring_control half (hg i) (hn i)
  have c₁ (i) := ring_control half (c₀ i).2.2.1 (c₀ i).2.2.2
  have c₂ (i) : (∀ x ∈ X, ‖fderivWithin ℝ (fderivWithin ℝ (g i) X) X x‖ ≤ C) ∧
      ∀ x ∈ X, ∀ y ∈ X, ‖fderivWithin ℝ (fderivWithin ℝ (g i) X) X x-
        fderivWithin ℝ (fderivWithin ℝ (g i) X) X y‖ ≤ C*(1+Real.pi)*8*dist x y^α := by
    rcases k with _|k
    · obtain ⟨u,v⟩ := zero_control (c₁ i).2.2.1 (c₁ i).2.2.2
      refine ⟨u,fun x hx y hy => (v x hx y hy).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
      have C0 := (norm_nonneg _).trans (u x hx)
      nlinarith [mul_nonneg C0 Real.pi_pos.le]
    · obtain ⟨u,v,_⟩ := ring_control half (c₁ i).2.2.1 (c₁ i).2.2.2
      exact ⟨u,v⟩
  have big {f : ι → ℂ → ℝ} (h₁ : ∀ i, ∀ x ∈ ringT half, |f i x| ≤ C)
      (h₂ : ∀ i, ∀ x ∈ ringT half, ∀ y ∈ ringT half,
        |f i x-f i y| ≤ C*(1+Real.pi)*8*dist x y^α) : Bd (fun _ : ι => ringT half) α f := by
    refine ⟨|C| *(1+Real.pi)*8,by have := Real.pi_pos; positivity,fun i x hx => ⟨?_,fun y hy => ?_⟩⟩
    · refine (h₁ i x hx).trans ((le_abs_self C).trans ?_)
      nlinarith [Real.pi_pos,abs_nonneg C,mul_nonneg (abs_nonneg C) Real.pi_pos.le]
    · refine (h₂ i x hx y hy).trans ?_
      have := Real.pi_pos
      gcongr
      exact le_abs_self C
  have one (v : ℂ) (hv : ‖v‖ = 1) (L : ℂ →L[ℝ] ℝ) : |L v| ≤ ‖L‖ := by
    simpa [hv] using L.le_opNorm v
  have two (v w : ℂ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) : |L v w| ≤ ‖L‖ := by
    simpa [hv,hw] using L.le_opNorm₂ v w
  have b₁ (v : ℂ) (hv : ‖v‖ = 1) :
      Bd (fun _ : ι => ringT half) α fun i z => fderiv ℝ (g i) z v := by
    refine big (fun i x hx => ?_) fun i x hx y hy => ?_
    · rw [← e₁ i x hx]
      exact (one v hv _).trans ((c₁ i).1 x (ringT_sub half hx))
    · rw [← e₁ i x hx,← e₁ i y hy,← sub_apply]
      exact (one v hv _).trans ((c₁ i).2.1 x (ringT_sub half hx) y (ringT_sub half hy))
  have b₂ (v w : ℂ) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      Bd (fun _ : ι => ringT half) α fun i z => fderiv ℝ (fderiv ℝ (g i)) z v w := by
    refine big (fun i x hx => ?_) fun i x hx y hy => ?_
    · rw [← e₂ i x hx]
      exact (two v w hv hw _).trans ((c₂ i).1 x (ringT_sub half hx))
    · rw [← e₂ i x hx,← e₂ i y hy,← sub_apply,← sub_apply]
      exact (two v w hv hw _).trans ((c₂ i).2 x (ringT_sub half hx) y (ringT_sub half hy))
  have n1 : ‖(1:ℂ)‖ = 1 := norm_one
  have nI := Complex.norm_I
  refine ⟨⟨b₁ 1 n1,b₁ _ nI,b₂ 1 1 n1 n1,b₂ 1 _ n1 nI,b₂ _ _ nI nI⟩,?_,fun i z hz => ?_⟩
  · exact big (fun i x hx => (c₀ i).1 x (ringT_sub half hx))
      fun i x hx y hy => (c₀ i).2.1 x (ringT_sub half hx) y (ringT_sub half hy)
  · exact_mod_cast (hg i).2.2.2.1.contDiffAt (nh z hz)

/-- The jets of functions with bounded `C^{4,α}` norm. -/
theorem ring_jets {ι : Type*} (half : Bool) {α C : ℝ} {g : ι → ℂ → ℝ}
    (hg : ∀ i, MemScaledHolder (matchingRing half 1) 4 α 1 (g i))
    (hn : ∀ i, scaledHolderNorm (matchingRing half 1) 4 α 1 (g i) ≤ C) :
    BdJ (fun _ : ι => ringT half) α (fun i z => jetOf (g i) z) ∧
    Bd (fun _ : ι => ringT half) α (fun i z => (jetOf (g i) z).o) ∧
    ∀ i, ∀ z ∈ ringT half, ContDiffAt ℝ 4 (g i) z := by
  obtain ⟨a,b,c⟩ := ring_jets_order 2 half hg hn
  exact ⟨a,b,fun i z hz => (c i z hz).of_le (by norm_num)⟩

/-- Reading the jet off explicit derivatives. -/
theorem jetOf_explicit {f p s : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ∀ z ∈ U, HasFDerivAt f (p z • Complex.reCLM+s z • Complex.imCLM) z)
    {z : ℂ} (hz : z ∈ U) {P S : ℂ →L[ℝ] ℝ} (hp : HasFDerivAt p P z) (hs : HasFDerivAt s S z) :
    jetOf f z = ⟨f z,p z,s z,P 1,S 1,S Complex.I⟩ := by
  have e : fderiv ℝ f =ᶠ[𝓝 z] fun y => p y • Complex.reCLM+s y • Complex.imCLM := by
    filter_upwards [hU.mem_nhds hz] with y hy using (hf y hy).fderiv
  have e₂ := ((hp.smul_const Complex.reCLM).add (hs.smul_const Complex.imCLM)).fderiv
  simp only [jetOf,e.eq_of_nhds,e.fderiv_eq]
  erw [e₂]
  simp

/-- The unit catenoid tail without its constant `log (1/q)`. -/
def catLog (q : ℝ) (z : ℂ) : ℝ := Real.log (‖z‖+Real.sqrt (‖z‖^2-q^2))

theorem arcosh_eq {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : q ≤ ‖z‖) :
    Real.arcosh (‖z‖/q) = Real.log q⁻¹+catLog q z := by
  have h₁ : 0 ≤ ‖z‖^2-q^2 := by nlinarith
  have e : Real.sqrt ((‖z‖/q)^2-1) = q⁻¹*Real.sqrt (‖z‖^2-q^2) := by
    rw [show (‖z‖/q)^2-1 = (q⁻¹)^2*(‖z‖^2-q^2) by field_simp,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (by positivity)]
  have hn : 0 < ‖z‖ := hq.trans_le hz
  unfold catLog
  rw [Real.arcosh,e,← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

section models
variable {q : ℝ} {z : ℂ}

theorem normSq_deriv (z : ℂ) : HasFDerivAt (fun y : ℂ => ‖y‖^2)
    ((2*z.re) • Complex.reCLM+(2*z.im) • Complex.imCLM) z := by
  have e : (fun y : ℂ => ‖y‖^2) = fun y : ℂ => y.re^2+y.im^2 := by
    funext y; rw [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [e]
  have h₁ : HasFDerivAt (fun y : ℂ => y.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have h₂ : HasFDerivAt (fun y : ℂ => y.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  convert (h₁.pow 2).add (h₂.pow 2) using 1
  ext <;> simp

/-- The common factor `1/(r√(r²-q²))` of the slope of the tail. -/
def psi (q : ℝ) (z : ℂ) : ℝ := (Real.sqrt (‖z‖^2)*Real.sqrt (‖z‖^2-q^2))⁻¹

theorem catLog_deriv (hq : 0 < q) (hz : q < ‖z‖) : HasFDerivAt (catLog q)
    ((z.re*psi q z) • Complex.reCLM+(z.im*psi q z) • Complex.imCLM) z := by
  have hn : 0 < ‖z‖ := hq.trans hz
  have h₀ : 0 < ‖z‖^2 := by positivity
  have h₁ : 0 < ‖z‖^2-q^2 := by nlinarith
  have e : catLog q = fun y => Real.log (Real.sqrt (‖y‖^2)+Real.sqrt (‖y‖^2-q^2)) := by
    funext y; rw [Real.sqrt_sq (norm_nonneg _)]; rfl
  have s₀ := Real.sqrt_pos.mpr h₀
  have s₁ := Real.sqrt_pos.mpr h₁
  have d := normSq_deriv z
  have := ((d.sqrt h₀.ne').add ((d.sub_const (q^2)).sqrt h₁.ne')).log (add_pos s₀ s₁).ne'
  rw [e]
  convert this using 1
  ext <;> simp [psi] <;> field_simp <;> ring

theorem psi_deriv (hq : 0 < q) (hz : q < ‖z‖) : HasFDerivAt (psi q)
    ((-(z.re*psi q z*(1/‖z‖^2+1/(‖z‖^2-q^2)))) • Complex.reCLM+
      (-(z.im*psi q z*(1/‖z‖^2+1/(‖z‖^2-q^2)))) • Complex.imCLM) z := by
  have hn : 0 < ‖z‖ := hq.trans hz
  have h₀ : 0 < ‖z‖^2 := by positivity
  have h₁ : 0 < ‖z‖^2-q^2 := by nlinarith
  have s₀ := Real.sqrt_pos.mpr h₀
  have s₁ := Real.sqrt_pos.mpr h₁
  have d := normSq_deriv z
  have := (hasDerivAt_inv (mul_pos s₀ s₁).ne').comp_hasFDerivAt z
    ((d.sqrt h₀.ne').mul ((d.sub_const (q^2)).sqrt h₁.ne'))
  refine HasFDerivAt.congr_fderiv this ?_
  have q₀ := Real.sq_sqrt h₀.le
  have q₁ := Real.sq_sqrt h₁.le
  unfold psi
  set a := Real.sqrt (‖z‖^2)
  set b := Real.sqrt (‖z‖^2-q^2)
  rw [← q₁,← q₀]
  ext <;> simp <;> field_simp <;> ring

theorem catLog_jet (hq : 0 < q) (hz : q < ‖z‖) :
    let κ := 1/‖z‖^2+1/(‖z‖^2-q^2)
    jetOf (catLog q) z = ⟨catLog q z,z.re*psi q z,z.im*psi q z,
      psi q z*(1-z.re^2*κ),-(z.re*z.im*psi q z*κ),psi q z*(1-z.im^2*κ)⟩ := by
  intro κ
  have hU : IsOpen {y : ℂ | q < ‖y‖} := isOpen_lt continuous_const continuous_norm
  have h₁ : HasFDerivAt (fun y : ℂ => y.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have h₂ : HasFDerivAt (fun y : ℂ => y.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  rw [jetOf_explicit hU (fun y hy => catLog_deriv hq hy) hz (h₁.mul (psi_deriv hq hz))
    (h₂.mul (psi_deriv hq hz))]
  simp only [J.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩ <;> simp [κ] <;> ring

theorem psi_sq (hq : 0 < q) (hz : q < ‖z‖) : psi q z^2*(‖z‖^2*(‖z‖^2-q^2)) = 1 := by
  have hn : 0 < ‖z‖ := hq.trans hz
  have h₁ : 0 < ‖z‖^2-q^2 := by nlinarith
  unfold psi
  rw [inv_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt h₁.le]
  field_simp

/-- Minimality of the catenoid tail. -/
theorem catLog_minimal (hq : 0 < q) (hz : q < ‖z‖) (σ : ℝ) (hσ : σ^2 = 1) :
    (J.sc q (J.sc σ (jetOf (catLog q) z))).E = 0 := by
  have hn : 0 < ‖z‖ := hq.trans hz
  have h₀ : 0 < ‖z‖^2 := by positivity
  have h₁ : 0 < ‖z‖^2-q^2 := by nlinarith
  have hp := psi_sq hq hz
  have hr : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [catLog_jet hq hz]
  have hD := J.D_ne (J.sc q (J.sc σ (⟨catLog q z,z.re*psi q z,z.im*psi q z,
      psi q z*(1-z.re^2*(1/‖z‖^2+1/(‖z‖^2-q^2))),-(z.re*z.im*psi q z*(1/‖z‖^2+1/(‖z‖^2-q^2))),
      psi q z*(1-z.im^2*(1/‖z‖^2+1/(‖z‖^2-q^2)))⟩ : J)))
  unfold J.E J.N
  rw [← div_eq_mul_inv,sub_eq_zero,eq_div_iff hD]
  simp only [J.lap,J.D,J.cub,J.sc,J.comb,J.zero]
  have hκ : (1/‖z‖^2+1/(‖z‖^2-q^2))*(‖z‖^2*(‖z‖^2-q^2)) = 2*‖z‖^2-q^2 := by field_simp; ring
  generalize 1/‖z‖^2+1/(‖z‖^2-q^2) = κ at *
  generalize psi q z = p at *
  generalize ‖z‖^2 = ρ at *
  have kk : (2-ρ*κ)*(ρ-q^2) = -q^2 := by linear_combination -hκ
  have main : 2-ρ*κ+q^2*p^2*ρ = 0 := by
    apply mul_left_cancel₀ h₁.ne'
    linear_combination kk+q^2*hp
  subst hr
  linear_combination q*σ*p*main+q^3*σ*p^3*(z.re^2+z.im^2)*hσ

theorem arg_deriv (hz : 0 < z.re) : HasFDerivAt Complex.arg
    ((-(z.im/‖z‖^2)) • Complex.reCLM+(z.re/‖z‖^2) • Complex.imCLM) z := by
  have h := (Complex.hasStrictDerivAt_log (show z ∈ Complex.slitPlane from Or.inl hz)).hasDerivAt
  have h' := Complex.imCLM.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)
  have e : (⇑Complex.imCLM ∘ Complex.log) = Complex.arg := by
    funext y; simp [Complex.log_im]
  rw [e] at h'
  convert h' using 1
  have hr : ‖z‖^2 = Complex.normSq z := Complex.sq_norm z
  ext <;> simp [hr,Complex.inv_re,Complex.inv_im] <;> ring

/-- The angular correction `r𝔞(φ)`. -/
def angular (z : ℂ) : ℝ := ‖z‖*articleBridgeHalfA z.arg

theorem angular_eq (z : ℂ) : angular z = -z.re-z.arg*z.im := by
  have h₁ := Complex.norm_mul_cos_arg z
  have h₂ := Complex.norm_mul_sin_arg z
  unfold angular articleBridgeHalfA
  linear_combination -h₁-z.arg*h₂

theorem angular_jet (hz : 0 < z.re) : jetOf angular z =
    ⟨angular z,-1+z.im^2/‖z‖^2,-z.arg-z.re*z.im/‖z‖^2,
      -(2*z.re*z.im^2/‖z‖^2^2),2*z.re^2*z.im/‖z‖^2^2,
      -(2*z.re/‖z‖^2)+2*z.re*z.im^2/‖z‖^2^2⟩ := by
  have hU : IsOpen {y : ℂ | 0 < y.re} := isOpen_lt continuous_const Complex.continuous_re
  have re (y : ℂ) : HasFDerivAt (fun y : ℂ => y.re) Complex.reCLM y := Complex.reCLM.hasFDerivAt
  have im (y : ℂ) : HasFDerivAt (fun y : ℂ => y.im) Complex.imCLM y := Complex.imCLM.hasFDerivAt
  have pos (y : ℂ) (hy : 0 < y.re) : ‖y‖^2 ≠ 0 := by
    have : y ≠ 0 := by rintro rfl; simp at hy
    positivity
  have hr (y : ℂ) : ‖y‖^2 = y.re^2+y.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have h₁ (y) (hy : y ∈ {y : ℂ | 0 < y.re}) : HasFDerivAt angular
      ((-1+y.im^2/‖y‖^2) • Complex.reCLM+(-y.arg-y.re*y.im/‖y‖^2) • Complex.imCLM) y := by
    have := ((re y).neg).sub ((arg_deriv hy).mul (im y))
    rw [show angular = fun y => -y.re-y.arg*y.im from funext angular_eq]
    convert this using 1
    ext <;> simp <;> ring
  have inv := (hasDerivAt_inv (pos z hz)).comp_hasFDerivAt z (normSq_deriv z)
  have p := (((im z).pow 2).mul inv).const_add (-1)
  have s := ((arg_deriv hz).neg).sub (((re z).mul (im z)).mul inv)
  have hp : HasFDerivAt (fun y : ℂ => -1+y.im^2/‖y‖^2) _ z := p
  have hs : HasFDerivAt (fun y : ℂ => -y.arg-y.re*y.im/‖y‖^2) _ z := s
  rw [jetOf_explicit hU h₁ hz hp hs]
  have h0 := pos z hz
  simp only [J.mk.injEq,true_and]
  refine ⟨?_,?_,?_⟩
  · simp; field_simp
  · simp; field_simp; ring
  · simp; field_simp; ring

/-- The cancellation `Δ𝔥₁+2∂ₓ𝔥₀ = O(a³/r³)`. -/
theorem angular_cancel (hq : 0 < q) (hz : 0 < z.re) (h : q < ‖z‖) :
    (jetOf angular z).lap+2*(jetOf (catLog q) z).p =
      q^2*(2*z.re*((‖z‖^2)⁻¹*(psi q z*(1+Real.sqrt (‖z‖^2-q^2)*‖z‖⁻¹)⁻¹))) := by
  have hn : 0 < ‖z‖ := hq.trans h
  have h₁ : 0 < ‖z‖^2-q^2 := by nlinarith
  have s₁ := Real.sqrt_pos.mpr h₁
  have sq := Real.sq_sqrt h₁.le
  rw [angular_jet hz,catLog_jet hq h]
  have hr : ‖z‖^2 = z.re^2+z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  simp only [J.lap]
  unfold psi
  rw [Real.sqrt_sq hn.le]
  generalize Real.sqrt (‖z‖^2-q^2) = t at *
  have : ‖z‖+t ≠ 0 := by positivity
  field_simp
  linear_combination -‖z‖^4*sq

end models

end SteklovLean.Realization.Finite.BridgeTail

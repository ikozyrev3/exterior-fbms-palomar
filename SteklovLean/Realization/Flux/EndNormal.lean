module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ExteriorTarget
public import SteklovLean.Realization.Flux.EndGraph

@[expose] public section

/-!
# The normal of an end and its normal graphs

An end is written as `Φ = (ρ e^{t+iθ}(1+q), μt + ζ + p)` with `q`, `p` decaying. `end_normal`: the unit normal is
`±(e^{iθ} n₁, 1 + n₂)` with decaying `n₁`, `n₂`. `normal_graph_end`: the normal graph of a height `w = w_∞ + O(e^{-δt})` has again
this form, with the same `ρ` and `μ`.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux.EndDecay
open SteklovLean.Realization.Finite
local notation "Plane" => ℝ × ℝ
local notation "E3" => ExteriorAmbient
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The horizontal part. -/
def hor (X : E3) : ℂ := ⟨X 0,X 1⟩

/-- The form of an end in the coordinates `(t,θ)`. -/
structure endForm (α δ : ℝ) (k : ℕ) (ρ μ ζ : ℝ) (Φ : Plane → E3) (T : ℝ) (q : Plane → ℂ) (p : Plane → ℝ) : Prop where
  horizontal : ∀ x : Plane, T ≤ x.1 → hor (Φ x) = ρ*polar x*(1+q x)
  height : ∀ x : Plane, T ≤ x.1 → Φ x 2 = μ*x.1+ζ+p x
  perq : ∀ s θ, T ≤ s → q (s,θ+2*Real.pi) = q (s,θ)
  perp : ∀ s θ, T ≤ s → p (s,θ+2*Real.pi) = p (s,θ)
  decq : dec α k δ q
  decp : dec α k δ p

theorem endForm.graph {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) {k : ℕ} {ρ μ ζ : ℝ} (hρ : 0 < ρ) {Φ : Plane → E3} {T₀ : ℝ}
    {q : Plane → ℂ} {p : Plane → ℝ} (h : endForm α δ (k+1) ρ μ ζ Φ T₀ q p) :
    ∃ (f : ℂ → ℝ) (T₁ : ℝ), logGraph α δ (k+1) μ (ζ-μ*Real.log ρ) f ∧ polarChart (k+1) (hor ∘ Φ) (fun x => Φ x 2) f ∧
      ∀ T, T₁ ≤ T → ∃ R, 0 < R ∧ graphOverExterior (hor ∘ Φ) (fun x => Φ x 2) T R f :=
  polar_graph hα hα1 hδ hρ h.horizontal h.height h.perq h.perp h.decq h.decp

/-! ### The normal -/

theorem inner_hor (X Y : E3) : ⟪X,Y⟫ = ((starRingEnd ℂ) (hor X)*hor Y).re+X 2*Y 2 := by
  simp [hor,PiLp.inner_apply,Fin.sum_univ_three]
  ring

/-- The point of space over `z` at the height `h`. -/
def lift (z : ℂ) (h : ℝ) : E3 := WithLp.toLp 2 ![z.re,z.im,h]

theorem hor_lift (z : ℂ) (h : ℝ) : hor (lift z h) = z := by simp [hor,lift]
theorem lift_two (z : ℂ) (h : ℝ) : lift z h 2 = h := by simp [lift]

theorem ext_hor {X Y : E3} (h : hor X = hor Y) (h₂ : X 2 = Y 2) : X = Y := by
  have r := congrArg Complex.re h
  have i := congrArg Complex.im h
  simp only [hor] at r i
  ext j
  fin_cases j
  · exact r
  · exact i
  · exact h₂

/-- The products with the class. -/
theorem dec.mul {α δ ε : ℝ} {k : ℕ} {f g : Plane → ℂ} (hf : dec α k δ f) (hg : dec α k ε g) : dec α k (δ+ε) fun x => f x*g x :=
  hf.bilin hg (ContinuousLinearMap.mul ℝ ℂ)

theorem dec_exp {α δ : ℝ} (hδ : 0 ≤ δ) (hα : 0 < α) (hα1 : α ≤ 1) (k : ℕ) : dec α k δ fun x : Plane => Real.exp (-(δ*x.1)) := by
  have L (δ : ℝ) (x : Plane) : HasFDerivAt (fun x : Plane => Real.exp (-(δ*x.1)))
      (Real.exp (-(δ*x.1)) • (-δ • ContinuousLinearMap.fst ℝ ℝ ℝ)) x := by
    have a : HasFDerivAt (fun x : Plane => -(δ*x.1)) (-δ • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
      refine ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul (-δ)).congr_of_eventuallyEq (.of_forall fun x => ?_)
      simp
    exact a.exp
  have b : dec₀ α δ fun x : Plane => Real.exp (-(δ*x.1)) := by
    refine dec₀_of_deriv hδ hα hα1 (C := 1+δ) (T := 0) (fun x _ => (L δ x).differentiableAt) (fun x _ => ?_) fun x _ => ?_
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [Real.exp_pos (-(δ*x.1))]
    · rw [(L δ x).fderiv,norm_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,norm_neg,Real.norm_of_nonneg hδ]
      have n := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left n hδ) (Real.exp_pos (-(δ*x.1))).le
      nlinarith [Real.exp_pos (-(δ*x.1))]
  induction k with
  | zero => exact b
  | succ k ih =>
    refine ⟨b,⟨0,fun x _ => (L δ x).differentiableAt⟩,?_⟩
    refine (ih.clm (ContinuousLinearMap.toSpanSingleton ℝ (-δ • ContinuousLinearMap.fst ℝ ℝ ℝ))).congr (T := 0) fun x _ => ?_
    rw [(L δ x).fderiv]
    rfl


theorem dec.ofReal {α δ : ℝ} {k : ℕ} {g : Plane → ℝ} (h : dec α k δ g) : dec α k δ fun x => (g x : ℂ) := h.clm Complex.ofRealCLM

/-- The two coefficients of the derivative of the horizontal part. -/
def coefA (q : Plane → ℂ) (x : Plane) : ℂ := 1+q x+fderiv ℝ q x (1,0)
def coefB (q : Plane → ℂ) (x : Plane) : ℂ := Complex.I*(1+q x)+fderiv ℝ q x (0,1)

/-- The horizontal and the vertical part of the normal before normalization. -/
def preH (ρ μ : ℝ) (q : Plane → ℂ) (p : Plane → ℝ) (x : Plane) : ℂ :=
  (ρ⁻¹*Real.exp (-(1*x.1)) : ℝ)*(Complex.I*((μ+fderiv ℝ p x (1,0) : ℝ)*coefB q x-(fderiv ℝ p x (0,1) : ℝ)*coefA q x))
def preV (q : Plane → ℂ) (x : Plane) : ℝ := ((starRingEnd ℂ) (coefA q x)*coefB q x).im

theorem hasFDerivAt_polar (x : Plane) : HasFDerivAt polar
    (polar x • (Complex.ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℝ+
      ContinuousLinearMap.toSpanSingleton ℝ Complex.I ∘L ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  have a : HasFDerivAt (fun x : Plane => (x.1:ℂ)+(x.2:ℂ)*Complex.I) (Complex.ofRealCLM ∘L ContinuousLinearMap.fst ℝ ℝ ℝ+
      ContinuousLinearMap.toSpanSingleton ℝ Complex.I ∘L ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
    refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp
  exact a.cexp

theorem polar_eq (x : Plane) : polar x = Real.exp x.1*Complex.exp (x.2*Complex.I) := by
  unfold polar
  rw [Complex.exp_add,Complex.ofReal_exp]

def liftL : ℂ × ℝ →L[ℝ] E3 := LinearMap.toContinuousLinearMap
  { toFun := fun y => lift y.1 y.2
    map_add' := fun a b => ext_hor (by simp [hor,lift]) (by simp [lift])
    map_smul' := fun a b => ext_hor (by simp [hor,lift]) (by simp [lift]) }

theorem lift_hor (X : E3) : lift (hor X) (X 2) = X := ext_hor (hor_lift _ _) (lift_two _ _)

/-- The derivative of the end. -/
theorem endForm.derivative {α δ : ℝ} {k : ℕ} {ρ μ ζ : ℝ} {Φ : Plane → E3} {T : ℝ} {q : Plane → ℂ} {p : Plane → ℝ}
    (h : endForm α δ (k+1) ρ μ ζ Φ T q p) : ∃ T', T < T' ∧ ∀ x : Plane, T' ≤ x.1 → DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ p x ∧
      ∃ L : Plane →L[ℝ] E3, HasFDerivAt Φ L x ∧ ∀ v : Plane, hor (L v) = ρ*polar x*(v.1*coefA q x+v.2*coefB q x) ∧
        L v 2 = v.1*(μ+fderiv ℝ p x (1,0))+v.2*fderiv ℝ p x (0,1) := by
  obtain ⟨-,⟨T₁,d₁⟩,-⟩ := h.decq
  obtain ⟨-,⟨T₂,d₂⟩,-⟩ := h.decp
  refine ⟨max (T+1) (max T₁ T₂),lt_of_lt_of_le (by linarith) (le_max_left _ _),fun x hx => ?_⟩
  have hx₀ : T+1 ≤ x.1 := (le_max_left _ _).trans hx
  have dq := d₁ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
  have dp := d₂ x (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  have z := ((hasFDerivAt_polar x).const_mul (ρ:ℂ)).mul (dq.hasFDerivAt.const_add 1)
  have w : HasFDerivAt (fun x : Plane => μ*x.1+ζ+p x) (μ • ContinuousLinearMap.fst ℝ ℝ ℝ+fderiv ℝ p x) x := by
    refine HasFDerivAt.add ?_ dp.hasFDerivAt
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul μ).add_const ζ
  refine ⟨dq,dp,_,(liftL.hasFDerivAt.comp x (z.prodMk w)).congr_of_eventuallyEq ?_,fun v => ?_⟩
  · filter_upwards [half_nhds hx₀] with y hy
    rw [← lift_hor (Φ y),h.horizontal y hy,h.height y hy]
    rfl
  · have sv (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (M : Plane →L[ℝ] F) : M v = v.1 • M (1,0)+v.2 • M (0,1) := by
      have : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
      conv_lhs => rw [this,map_add,map_smul,map_smul]
    constructor
    · change hor (lift _ _) = _
      rw [hor_lift]
      simp [coefA,coefB]
      rw [sv ℂ (fderiv ℝ q x)]
      simp
      ring
    · change lift _ _ 2 = _
      rw [lift_two]
      simp
      rw [sv ℝ (fderiv ℝ p x)]
      simp
      ring

theorem fderiv_per {g : Plane → E} {T : ℝ} (per : ∀ s θ, T ≤ s → g (s,θ+2*Real.pi) = g (s,θ)) (s θ : ℝ) (hs : T+1 ≤ s) :
    fderiv ℝ g (s,θ+2*Real.pi) = fderiv ℝ g (s,θ) := by
  have : g =ᶠ[𝓝 ((s,θ) : Plane)] fun x => g (x+(0,2*Real.pi)) := by
    filter_upwards [half_nhds (x := ((s,θ) : Plane)) hs] with x hx
    rw [show x+(0,2*Real.pi) = (x.1,x.2+2*Real.pi) by ext <;> simp]
    exact (per x.1 x.2 hx).symm
  rw [this.fderiv_eq,fderiv_comp_add_right,show ((s,θ):Plane)+(0,2*Real.pi) = (s,θ+2*Real.pi) by ext <;> simp]

/-- The normalization of `(v, 1+s)`. -/
def unitize (y : ℂ × ℝ) : ℂ × ℝ :=
  ((Real.sqrt (y.1.re^2+y.1.im^2+(1+y.2)^2))⁻¹ • y.1,(Real.sqrt (y.1.re^2+y.1.im^2+(1+y.2)^2))⁻¹*(1+y.2)-1)

theorem unitize_smooth : ContDiffAt ℝ ∞ unitize 0 := by
  have r : ContDiff ℝ ∞ fun y : ℂ × ℝ => y.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have i : ContDiff ℝ ∞ fun y : ℂ × ℝ => y.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have s : ContDiff ℝ ∞ fun y : ℂ × ℝ => 1+y.2 := contDiff_const.add contDiff_snd
  have m : ContDiffAt ℝ ∞ (fun y : ℂ × ℝ => (Real.sqrt (y.1.re^2+y.1.im^2+(1+y.2)^2))⁻¹) 0 :=
    ((((r.pow 2).add (i.pow 2)).add (s.pow 2)).contDiffAt.sqrt (by simp)).inv (by simp)
  exact (m.smul contDiff_fst.contDiffAt).prodMk ((m.mul s.contDiffAt).sub contDiffAt_const)

theorem unitize_zero : unitize 0 = 0 := by simp [unitize]

/-- The unit normal of the end: `(e^{iθ} n₁, 1 + n₂)`. -/
def endNormal (n : Plane → ℂ × ℝ) (x : Plane) : E3 := lift (Complex.exp (x.2*Complex.I)*(n x).1) (1+(n x).2)

/-- **The normal of an end.** -/
theorem endForm.normal {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ} {ρ μ ζ : ℝ} (hρ : 0 < ρ)
    {Φ : Plane → E3} {T : ℝ} {q : Plane → ℂ} {p : Plane → ℝ} (h : endForm α δ (k+1) ρ μ ζ Φ T q p) :
    ∃ (n : Plane → ℂ × ℝ) (T' : ℝ), T < T' ∧ dec α k δ n ∧ (∀ s θ, T' ≤ s → n (s,θ+2*Real.pi) = n (s,θ)) ∧
      ∀ x : Plane, T' ≤ x.1 → DifferentiableAt ℝ Φ x ∧ ‖endNormal n x‖ = 1 ∧ (∀ v, ⟪fderiv ℝ Φ x v,endNormal n x⟫ = 0) ∧
        ∀ N : E3, ‖N‖ = 1 → (∀ v, ⟪fderiv ℝ Φ x v,N⟫ = 0) → N = endNormal n x ∨ N = -endNormal n x := by
  obtain ⟨T₁,hT₁,der⟩ := h.derivative
  have ap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Plane → F} (hg : dec α (k+1) δ g) (e : Plane) :
      dec α k δ fun x => fderiv ℝ g x e := hg.2.2.clm (ContinuousLinearMap.apply ℝ F e)
  -- the coefficients
  have da : dec α k δ fun x => q x+fderiv ℝ q x (1,0) := h.decq.lower.add (ap h.decq _)
  have db : dec α k δ fun x => Complex.I*q x+fderiv ℝ q x (0,1) :=
    (h.decq.lower.clm (ContinuousLinearMap.mul ℝ ℂ Complex.I)).add (ap h.decq _)
  have bA : dec α k 0 (coefA q) := ((dec_const hα k (1:ℂ)).add (da.mono hδ.le)).congr (T := 0) fun x _ => by unfold coefA; ring
  have bB : dec α k 0 (coefB q) := ((dec_const hα k Complex.I).add (db.mono hδ.le)).congr (T := 0) fun x _ => by unfold coefB; ring
  have dV : dec α k δ fun x => preV q x-1 := by
    have c := da.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    have t := ((db.add (c.clm (ContinuousLinearMap.mul ℝ ℂ Complex.I))).add ((c.mul db).mono (by linarith))).clm Complex.imCLM
    refine t.congr (T := 0) fun x _ => ?_
    have e : (starRingEnd ℂ) (coefA q x)*coefB q x = (Complex.I*q x+fderiv ℝ q x (0,1)+Complex.I*(starRingEnd ℂ) (q x+fderiv ℝ q x (1,0))+
        (starRingEnd ℂ) (q x+fderiv ℝ q x (1,0))*(Complex.I*q x+fderiv ℝ q x (0,1)))+Complex.I := by
      unfold coefA coefB
      simp only [map_add,map_one]
      ring
    unfold preV
    rw [e,Complex.add_im,Complex.I_im,add_sub_cancel_right]
    rfl
  have dH : dec α k δ (preH ρ μ q p) := by
    have m₁ : dec α k 0 fun x => ((μ+fderiv ℝ p x (1,0) : ℝ) : ℂ) := ((dec_const hα k μ).add ((ap h.decp _).mono hδ.le)).ofReal
    have m₂ : dec α k 0 fun x => ((fderiv ℝ p x (0,1) : ℝ) : ℂ) := ((ap h.decp _).mono hδ.le).ofReal
    have m₃ := ((m₁.mul bB).sub (m₂.mul bA)).clm (ContinuousLinearMap.mul ℝ ℂ Complex.I)
    have m₄ := ((dec_exp zero_le_one hα hα1 k).clm (ρ⁻¹ • ContinuousLinearMap.id ℝ ℝ)).ofReal
    exact ((m₄.mul m₃).mono (by linarith)).congr (T := 0) fun x _ => rfl
  let n : Plane → ℂ × ℝ := fun x => unitize (preH ρ μ q p x,preV q x-1)
  have dn : dec α k δ n := by
    refine dec.smooth hα hδ (g := fun x => (preH ρ μ q p x,preV q x-1)) ?_ unitize_smooth unitize_zero
    exact ((dH.clm (ContinuousLinearMap.inl ℝ ℂ ℝ)).add (dV.clm (ContinuousLinearMap.inr ℝ ℂ ℝ))).congr (T := 0) fun x _ => by simp
  obtain ⟨T₂,-,small⟩ := dV.zero.small hδ one_pos
  refine ⟨n,max (T₁+1) T₂,lt_of_lt_of_le (by linarith) (le_max_left _ _),dn,fun s θ hs => ?_,fun x hx => ?_⟩
  · have hs' : T+1 ≤ s := by linarith [(le_max_left _ _).trans hs]
    have e₁ := fderiv_per h.perq s θ hs'
    have e₂ := fderiv_per h.perp s θ hs'
    have e₃ := h.perq s θ (by linarith)
    simp only [n,preH,preV,coefA,coefB,e₁,e₂,e₃]
  · obtain ⟨-,-,L,hL,form⟩ := der x (by linarith [(le_max_left _ _).trans hx])
    have V0 : 0 < preV q x := by linarith [(abs_lt.mp (small x ((le_max_right _ _).trans hx))).1]
    rw [hL.fderiv]
    set u := Complex.exp (x.2*Complex.I) with hu
    have uu : (starRingEnd ℂ) u*u = 1 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,Complex.norm_exp_ofReal_mul_I]
      norm_num
    let H := preH ρ μ q p x
    let m := Real.sqrt (H.re^2+H.im^2+preV q x^2)
    have sq : 0 < H.re^2+H.im^2+preV q x^2 := by positivity
    have m0 : 0 < m := Real.sqrt_pos.mpr sq
    have mm : m^2 = H.re^2+H.im^2+preV q x^2 := Real.sq_sqrt sq.le
    have nx : n x = (m⁻¹ • H,m⁻¹*preV q x-1) := by simp [n,unitize,m,H]
    have eN : endNormal n x = lift (u*(m⁻¹ • H)) (m⁻¹*preV q x) := by
      unfold endNormal
      rw [nx,add_sub_cancel]
    -- the scalar products
    have ip (v : Plane) (w : ℂ) (r : ℝ) : ⟪L v,lift (u*w) r⟫ =
        ρ*Real.exp x.1*(v.1*((starRingEnd ℂ) (coefA q x)*w).re+v.2*((starRingEnd ℂ) (coefB q x)*w).re)+
          (v.1*(μ+fderiv ℝ p x (1,0))+v.2*fderiv ℝ p x (0,1))*r := by
      rw [inner_hor,hor_lift,lift_two,(form v).1,(form v).2,polar_eq]
      congr 1
      have e : (starRingEnd ℂ) (ρ*(Real.exp x.1*u)*(v.1*coefA q x+v.2*coefB q x))*(u*w) =
          (ρ*Real.exp x.1 : ℝ)*((v.1:ℂ)*((starRingEnd ℂ) (coefA q x)*w)+(v.2:ℂ)*((starRingEnd ℂ) (coefB q x)*w)) := by
        simp only [map_mul,map_add,Complex.conj_ofReal]
        push_cast
        linear_combination (ρ:ℂ)*(Complex.exp x.1)*w*((v.1:ℂ)*(starRingEnd ℂ) (coefA q x)+(v.2:ℂ)*(starRingEnd ℂ) (coefB q x))*uu
      rw [← hu,e,Complex.re_ofReal_mul,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    have re : ρ*Real.exp x.1*(ρ⁻¹*Real.exp (-(1*x.1))) = 1 := by
      rw [one_mul,Real.exp_neg]
      field_simp
    have hA : ρ*Real.exp x.1*((starRingEnd ℂ) (coefA q x)*H).re = -(μ+fderiv ℝ p x (1,0))*preV q x := by
      have e : (starRingEnd ℂ) (coefA q x)*H = (ρ⁻¹*Real.exp (-(1*x.1)) : ℝ)*((starRingEnd ℂ) (coefA q x)*(Complex.I*((μ+fderiv ℝ p x (1,0) : ℝ)*coefB q x-
          (fderiv ℝ p x (0,1) : ℝ)*coefA q x))) := by simp only [H,preH]; ring
      rw [e,Complex.re_ofReal_mul,← mul_assoc,re,one_mul]
      simp [preV]
      ring
    have hB : ρ*Real.exp x.1*((starRingEnd ℂ) (coefB q x)*H).re = -(fderiv ℝ p x (0,1))*preV q x := by
      have e : (starRingEnd ℂ) (coefB q x)*H = (ρ⁻¹*Real.exp (-(1*x.1)) : ℝ)*((starRingEnd ℂ) (coefB q x)*(Complex.I*((μ+fderiv ℝ p x (1,0) : ℝ)*coefB q x-
          (fderiv ℝ p x (0,1) : ℝ)*coefA q x))) := by simp only [H,preH]; ring
      rw [e,Complex.re_ofReal_mul,← mul_assoc,re,one_mul]
      simp [preV]
      ring
    have ns (w : ℂ) (r : ℝ) : ‖lift (u*w) r‖^2 = w.re^2+w.im^2+r^2 := by
      rw [← real_inner_self_eq_norm_sq,inner_hor,hor_lift,lift_two,map_mul,
        show (starRingEnd ℂ) u*(starRingEnd ℂ) w*(u*w) = ((starRingEnd ℂ) u*u)*((starRingEnd ℂ) w*w) by ring,uu,one_mul]
      simp
      ring
    refine ⟨hL.differentiableAt,?_,fun v => ?_,fun N hN orth => ?_⟩
    · rw [eN]
      have := ns (m⁻¹ • H) (m⁻¹*preV q x)
      have e : (m⁻¹ • H).re^2+(m⁻¹ • H).im^2+(m⁻¹*preV q x)^2 = 1 := by
        simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul]
        rw [show (m⁻¹*H.re)^2+(m⁻¹*H.im)^2+(m⁻¹*preV q x)^2 = m⁻¹^2*m^2 by rw [mm]; ring]
        field_simp
      rw [e] at this
      nlinarith [norm_nonneg (lift (u*(m⁻¹ • H)) (m⁻¹*preV q x))]
    · rw [eN,ip]
      have e₁ : ((starRingEnd ℂ) (coefA q x)*(m⁻¹ • H)).re = m⁻¹*((starRingEnd ℂ) (coefA q x)*H).re := by
        rw [mul_smul_comm,Complex.smul_re,smul_eq_mul]
      have e₂ : ((starRingEnd ℂ) (coefB q x)*(m⁻¹ • H)).re = m⁻¹*((starRingEnd ℂ) (coefB q x)*H).re := by
        rw [mul_smul_comm,Complex.smul_re,smul_eq_mul]
      rw [e₁,e₂]
      linear_combination v.1*m⁻¹*hA+v.2*m⁻¹*hB
    · -- uniqueness
      let w := (starRingEnd ℂ) u*hor N
      have uw : u*w = hor N := by simp only [w]; rw [← mul_assoc,mul_comm u,uu,one_mul]
      have Nl : N = lift (u*w) (N 2) := by rw [uw,lift_hor]
      have o₁ := orth (1,0)
      have o₂ := orth (0,1)
      rw [Nl,ip] at o₁ o₂
      simp only [one_mul,zero_mul,add_zero,zero_add] at o₁ o₂
      let c := N 2/preV q x
      have Nc : N 2 = c*preV q x := by simp only [c]; field_simp
      let y := w-c • H
      have P0 : 0 < ρ*Real.exp x.1 := by positivity
      have y₁ : ((starRingEnd ℂ) (coefA q x)*y).re = 0 := by
        have : ρ*Real.exp x.1*((starRingEnd ℂ) (coefA q x)*y).re = 0 := by
          simp only [y,mul_sub,mul_smul_comm,Complex.sub_re,Complex.smul_re,smul_eq_mul]
          rw [Nc] at o₁
          linear_combination o₁-c*hA
        exact (mul_eq_zero.mp this).resolve_left P0.ne'
      have y₂ : ((starRingEnd ℂ) (coefB q x)*y).re = 0 := by
        have : ρ*Real.exp x.1*((starRingEnd ℂ) (coefB q x)*y).re = 0 := by
          simp only [y,mul_sub,mul_smul_comm,Complex.sub_re,Complex.smul_re,smul_eq_mul]
          rw [Nc] at o₂
          linear_combination o₂-c*hB
        exact (mul_eq_zero.mp this).resolve_left P0.ne'
      have y0 : y = 0 := by
        have V' : preV q x ≠ 0 := V0.ne'
        simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,preV,Complex.mul_im] at y₁ y₂ V'
        refine Complex.ext ?_ ?_
        · refine (mul_eq_zero.mp (show _*y.re = 0 from ?_)).resolve_left V'
          linear_combination (coefB q x).im*y₁-(coefA q x).im*y₂
        · refine (mul_eq_zero.mp (show _*y.im = 0 from ?_)).resolve_left V'
          linear_combination (coefA q x).re*y₂-(coefB q x).re*y₁
      have wc : w = c • H := sub_eq_zero.mp y0
      have nn := ns w (N 2)
      rw [← Nl,hN,wc,Nc] at nn
      simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul] at nn
      have cm : (c*m)^2 = 1 := by rw [mul_pow,mm]; linarith
      have N' (e : ℝ) (he : c = e*m⁻¹) : N = e • endNormal n x := by
        rw [Nl,eN,wc,Nc,he]
        refine ext_hor ?_ ?_
        · simp [hor,lift]
          constructor <;> ring
        · simp [lift]
          ring
      rcases mul_self_eq_one_iff.mp ((pow_two (c*m)).symm.trans cm) with e | e
      · exact .inl (by simpa using N' 1 (by field_simp; exact e))
      · exact .inr (by simpa using N' (-1) (by field_simp; exact e))

/-- **The normal graph over an end.** The height `w` is a constant plus a decaying function; the leading coefficients `ρ` and `μ` do
not change. -/
theorem endForm.normal_graph {α δ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ} {ρ μ ζ : ℝ} (hρ : 0 < ρ)
    {Φ N : Plane → E3} {T : ℝ} {q : Plane → ℂ} {p : Plane → ℝ} (h : endForm α δ (k+1) ρ μ ζ Φ T q p)
    (cN : ContinuousOn N {x : Plane | T ≤ x.1}) (hN : ∀ x : Plane, T ≤ x.1 → ‖N x‖ = 1 ∧ ∀ v, ⟪fderiv ℝ Φ x v,N x⟫ = 0)
    {w : Plane → ℝ} {w₀ : ℝ} (dw : dec α k δ fun x => w x-w₀) (pw : ∀ s θ, T ≤ s → w (s,θ+2*Real.pi) = w (s,θ)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ T' q' p', T ≤ T' ∧ endForm α δ k ρ μ (ζ+σ*w₀) (fun x => Φ x+w x • N x) T' q' p' := by
  obtain ⟨n,T₁,hT₁,dn,pn,nor⟩ := h.normal hα hα1 hδ hδ1 hρ
  obtain ⟨T₂,cn⟩ := dn.zero.continuousAt hα
  let T' := max T₁ T₂
  have t₁ : T₁ ≤ T' := le_max_left _ _
  let H : Set Plane := {x | T' ≤ x.1}
  have conv : Convex ℝ H := convex_halfSpace_ge (f := fun x : Plane => x.1) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ T'
  have cE : ContinuousOn (endNormal n) H := by
    intro x hx
    have c := cn x ((le_max_right _ _).trans hx)
    have c₁ : ContinuousAt (fun x : Plane => (Complex.exp (x.2*Complex.I)*(n x).1,1+(n x).2)) x := by
      have e : ContinuousAt (fun x : Plane => Complex.exp (x.2*Complex.I)) x := by fun_prop
      exact (e.mul (continuousAt_fst.comp c)).prodMk (continuousAt_const.add (continuousAt_snd.comp c))
    exact (liftL.continuous.continuousAt.comp c₁).continuousWithinAt
  -- the sign is constant
  let φ : Plane → ℝ := fun x => ⟪N x,endNormal n x⟫
  have cφ : ContinuousOn φ H := (cN.mono fun x hx => (hT₁.le.trans t₁).trans hx).inner cE
  have val (x : Plane) (hx : x ∈ H) : (φ x = 1 ∧ N x = endNormal n x) ∨ (φ x = -1 ∧ N x = -endNormal n x) := by
    have hx' : T₁ ≤ x.1 := t₁.trans hx
    obtain ⟨-,u,-,un⟩ := nor x hx'
    have i : ⟪endNormal n x,endNormal n x⟫ = (1:ℝ) := by rw [real_inner_self_eq_norm_sq,u]; norm_num
    obtain ⟨a,b⟩ := hN x (hT₁.le.trans hx')
    rcases un (N x) a b with e | e
    · exact .inl ⟨by simp only [φ,e,i],e⟩
    · exact .inr ⟨by simp only [φ,e,inner_neg_left,i],e⟩
  let x₀ : Plane := (T',0)
  have x₀H : x₀ ∈ H := show T' ≤ T' from le_rfl
  have sgn : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ H, N x = σ • endNormal n x := by
    have same (x : Plane) (hx : x ∈ H) : φ x = φ x₀ := by
      by_contra ne
      have pre := (conv.isPreconnected.image φ cφ).ordConnected
      have z : (0:ℝ) ∈ φ '' H := by
        rcases val x hx with a | a <;> rcases val x₀ x₀H with b | b
        · exact absurd (a.1.trans b.1.symm) ne
        · exact pre.out ⟨x₀,x₀H,b.1⟩ ⟨x,hx,a.1⟩ ⟨by norm_num,by norm_num⟩
        · exact pre.out ⟨x,hx,a.1⟩ ⟨x₀,x₀H,b.1⟩ ⟨by norm_num,by norm_num⟩
        · exact absurd (a.1.trans b.1.symm) ne
      obtain ⟨y,hy,e⟩ := z
      rcases val y hy with a | a <;> · rw [a.1] at e; norm_num at e
    rcases val x₀ x₀H with b | b
    · refine ⟨1,.inl rfl,fun x hx => ?_⟩
      rcases val x hx with a | a
      · rw [a.2,one_smul]
      · have := (same x hx).trans b.1
        rw [a.1] at this
        norm_num at this
    · refine ⟨-1,.inr rfl,fun x hx => ?_⟩
      rcases val x hx with a | a
      · have := (same x hx).trans b.1
        rw [a.1] at this
        norm_num at this
      · rw [a.2,neg_one_smul]
  obtain ⟨σ,hσ,Nσ⟩ := sgn
  have T0 : T ≤ T' := hT₁.le.trans t₁
  have dn₁ : dec α k δ fun x => (n x).1 := dn.clm (ContinuousLinearMap.fst ℝ ℂ ℝ)
  have dn₂ : dec α k δ fun x => (n x).2 := dn.clm (ContinuousLinearMap.snd ℝ ℂ ℝ)
  have dw' : dec α k 0 w := ((dw.mono hδ.le).add (dec_const hα k w₀)).congr (T := 0) fun x _ => by ring
  refine ⟨σ,hσ,T',fun x => q x+((σ*ρ⁻¹*Real.exp (-(1*x.1)) : ℝ) : ℂ)*((w x : ℂ)*(n x).1),
    fun x => p x+σ*(w x-w₀)+σ*(w x*(n x).2),T0,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    have a : hor (Φ x+w x • N x) = hor (Φ x)+((w x*σ : ℝ) : ℂ)*hor (endNormal n x) := by
      rw [Nσ x hx]
      refine Complex.ext ?_ ?_
      · simp [hor]; ring
      · simp [hor]; ring
    have re : (ρ:ℂ)*Real.exp x.1*(ρ⁻¹*Real.exp (-(1*x.1)) : ℝ) = 1 := by
      rw [← Complex.ofReal_mul,← Complex.ofReal_mul,one_mul,Real.exp_neg]
      field_simp
      simp
    rw [a,h.horizontal x (T0.trans hx),endNormal,hor_lift,polar_eq]
    push_cast at re ⊢
    linear_combination -(w x:ℂ)*σ*Complex.exp (x.2*Complex.I)*(n x).1*re
  · intro x hx
    have a : (Φ x+w x • N x) 2 = Φ x 2+w x*σ*(1+(n x).2) := by
      rw [Nσ x hx]
      simp [endNormal,lift]
      ring
    rw [a,h.height x (T0.trans hx)]
    ring
  · intro s θ hs
    simp only [h.perq s θ (T0.trans hs),pw s θ (T0.trans hs),pn s θ (t₁.trans hs)]
  · intro s θ hs
    simp only [h.perp s θ (T0.trans hs),pw s θ (T0.trans hs),pn s θ (t₁.trans hs)]
  · have e := ((dec_exp zero_le_one hα hα1 k).clm ((σ*ρ⁻¹) • ContinuousLinearMap.id ℝ ℝ)).ofReal
    exact h.decq.lower.add (((e.mul (dw'.ofReal.mul dn₁)).mono (by linarith)).congr (T := 0) fun x _ => by simp)
  · have a := (dw'.bilin dn₂ (ContinuousLinearMap.mul ℝ ℝ)).clm (σ • ContinuousLinearMap.id ℝ ℝ)
    exact ((h.decp.lower.add (dw.clm (σ • ContinuousLinearMap.id ℝ ℝ))).add (a.mono (by linarith))).congr (T := 0) fun x _ => by simp

end SteklovLean.Realization.Flux.EndDecay

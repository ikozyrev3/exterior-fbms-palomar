module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Algebra of the exact tail curvature

Item (3) of the bridge curvature lemma compares the normalized curvature of the tail
`B ± (𝔥₀+𝔥₁) + w` with that of `B`. At scale `R`, with `q = a/R`, the two-jet of the tail divided
by the scale is `R • (b + q • z) + q • y`, where `b` is the jet of the middle graph, `y` the jet of
the unit catenoid tail and `z` collects the angular correction and the error. This file contains
the exact factorization of the difference; all remaining factors belong to an algebra of
functions with uniform bounds and uniform Hölder quotients.
-/

noncomputable section
open Set
namespace SteklovLean.Realization.Finite.BridgeTail

/-- Uniformly bounded with uniform Hölder quotient, for a family of functions on sets. -/
def Bd {ι P : Type*} [PseudoMetricSpace P] (T : ι → Set P) (α : ℝ) (f : ι → P → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ T i, |f i x| ≤ C ∧ ∀ y ∈ T i, |f i x-f i y| ≤ C*dist x y^α

section
variable {ι P : Type*} [PseudoMetricSpace P] {T : ι → Set P} {α : ℝ} {f g : ι → P → ℝ}

theorem Bd.param {r : ι → ℝ} {C : ℝ} (h : ∀ i, |r i| ≤ C) : Bd T α (fun i _ => r i) := by
  refine ⟨|C|,abs_nonneg _,fun i x _ => ⟨(h i).trans (le_abs_self _),fun y _ => ?_⟩⟩
  rw [sub_self,abs_zero]; positivity

theorem Bd.const (c : ℝ) : Bd T α (fun _ _ => c) := Bd.param fun _ => le_rfl

theorem Bd.add (hf : Bd T α f) (hg : Bd T α g) : Bd T α (fun i x => f i x+g i x) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨C+D,by positivity,fun i x hx => ⟨?_,fun y hy => ?_⟩⟩
  · exact (abs_add_le _ _).trans (add_le_add (h i x hx).1 (k i x hx).1)
  · rw [show f i x+g i x-(f i y+g i y) = (f i x-f i y)+(g i x-g i y) by ring,add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((h i x hx).2 y hy) ((k i x hx).2 y hy))

theorem Bd.mul (hf : Bd T α f) (hg : Bd T α g) : Bd T α (fun i x => f i x*g i x) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨D,hD,k⟩ := hg
  refine ⟨2*(C*D),by positivity,fun i x hx => ⟨?_,fun y hy => ?_⟩⟩
  · rw [abs_mul]
    have := mul_le_mul (h i x hx).1 (k i x hx).1 (abs_nonneg _) hC
    nlinarith [mul_nonneg hC hD]
  · rw [show f i x*g i x-f i y*g i y = f i x*(g i x-g i y)+(f i x-f i y)*g i y by ring]
    have d : 0 ≤ dist x y^α := by positivity
    have h₁ := mul_le_mul (h i x hx).1 ((k i x hx).2 y hy) (abs_nonneg _) hC
    have h₂ := mul_le_mul ((h i x hx).2 y hy) (k i y hy).1 (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith

theorem Bd.neg (hf : Bd T α f) : Bd T α (fun i x => -f i x) := by
  simpa using (Bd.const (T := T) (α := α) (-1)).mul hf

theorem Bd.sub (hf : Bd T α f) (hg : Bd T α g) : Bd T α (fun i x => f i x-g i x) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem Bd.pow (hf : Bd T α f) (n : ℕ) : Bd T α (fun i x => f i x^n) := by
  induction n with
  | zero => simpa using Bd.const (T := T) (α := α) 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem Bd.inv (hf : Bd T α f) (h1 : ∀ i, ∀ x ∈ T i, 1 ≤ f i x) :
    Bd T α (fun i x => (f i x)⁻¹) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C+1,by positivity,fun i x hx => ⟨?_,fun y hy => ?_⟩⟩
  · have := h1 i x hx
    rw [abs_of_pos (by positivity)]
    exact (inv_le_one_of_one_le₀ this).trans (by linarith)
  · have a := h1 i x hx
    have b := h1 i y hy
    have ha : 0 < f i x := by linarith
    have hb : 0 < f i y := by linarith
    rw [show (f i x)⁻¹-(f i y)⁻¹ = -(f i x-f i y)/(f i x*f i y) by field_simp; ring,abs_div,abs_neg,
      abs_of_pos (mul_pos ha hb)]
    have d : 0 ≤ dist x y^α := by positivity
    exact (div_le_self (abs_nonneg _) (by nlinarith)).trans
      (((h i x hx).2 y hy).trans (by nlinarith))

theorem Bd.sqrt (hf : Bd T α f) (h1 : ∀ i, ∀ x ∈ T i, 1 ≤ f i x) :
    Bd T α (fun i x => Real.sqrt (f i x)) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,fun i x hx => ⟨?_,fun y hy => ?_⟩⟩
  · have := h1 i x hx
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩).trans ((le_abs_self _).trans (h i x hx).1)
  · have a := h1 i x hx
    have b := h1 i y hy
    have a' := Real.one_le_sqrt.mpr a
    have b' := Real.one_le_sqrt.mpr b
    have e : (Real.sqrt (f i x)-Real.sqrt (f i y))*(Real.sqrt (f i x)+Real.sqrt (f i y)) =
        f i x-f i y := by
      ring_nf; rw [Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
    refine le_trans ?_ ((h i x hx).2 y hy)
    rw [← e,abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_pos] <;> linarith)

end

/-- Closes boundedness goals for polynomial expressions. -/
macro "bd" : tactic => `(tactic| repeat' first
  | assumption | exact Bd.const _ | apply Bd.add | apply Bd.sub | apply Bd.mul | apply Bd.neg
  | apply Bd.pow)

/-- Value, gradient and Hessian `(f, f₁, f₂, f₁₁, f₁₂, f₂₂)`. -/
structure J where
  o : ℝ
  p : ℝ
  s : ℝ
  A : ℝ
  B : ℝ
  C : ℝ

namespace J
def D (x : J) : ℝ := 1+x.p^2+x.s^2
def lap (x : J) : ℝ := x.A+x.C
/-- The Hessian applied twice to the gradient. -/
def cub (x : J) : ℝ := x.A*x.p^2+2*x.B*x.p*x.s+x.C*x.s^2
def N (x : J) : ℝ := x.cub*x.D⁻¹
/-- The graph operator `E₀`. -/
def E (x : J) : ℝ := x.lap-x.N
/-- `r • x + t • y`. -/
def comb (r : ℝ) (x : J) (t : ℝ) (y : J) : J :=
  ⟨r*x.o+t*y.o,r*x.p+t*y.p,r*x.s+t*y.s,r*x.A+t*y.A,r*x.B+t*y.B,r*x.C+t*y.C⟩
def zero : J := ⟨0,0,0,0,0,0⟩
def sc (r : ℝ) (x : J) : J := comb r x 0 zero
def dot (x y : J) : ℝ := x.p*y.p+x.s*y.s
/-- The part of `cub (x+y)` which is quadratic in `x` and linear in `y`. -/
def mix (x y : J) : ℝ := y.A*x.p^2+2*x.A*x.p*y.p+2*(y.B*x.p*x.s+x.B*(y.p*x.s+x.p*y.s))+
  y.C*x.s^2+2*x.C*x.s*y.s

theorem D_one (x : J) : 1 ≤ x.D := by unfold D; nlinarith [sq_nonneg x.p,sq_nonneg x.s]
theorem D_ne (x : J) : x.D ≠ 0 := by linarith [x.D_one]

theorem lap_comb (r t : ℝ) (x y : J) : (comb r x t y).lap = r*x.lap+t*y.lap := by
  simp only [lap,comb]; ring

theorem N_split (r t : ℝ) (x y : J) :
    let v := comb r x t y
    v.N-(sc r x).N-(sc t y).N =
      r*t*(r*(mix x y*v.D⁻¹-r*x.cub*(2*r*dot x y+t*(y.p^2+y.s^2))*(v.D⁻¹*(sc r x).D⁻¹))+
        t*(mix y x*v.D⁻¹-t*y.cub*(2*t*dot x y+r*(x.p^2+x.s^2))*(v.D⁻¹*(sc t y).D⁻¹))) := by
  intro v
  have a := v.D_ne
  have b := (sc r x).D_ne
  have c := (sc t y).D_ne
  have i₁ : v.D⁻¹-(sc r x).D⁻¹ = -(t*(2*r*dot x y+t*(y.p^2+y.s^2)))*(v.D⁻¹*(sc r x).D⁻¹) := by
    field_simp
    simp only [v,D,sc,comb,zero,dot]; ring
  have i₂ : v.D⁻¹-(sc t y).D⁻¹ = -(r*(2*t*dot x y+r*(x.p^2+x.s^2)))*(v.D⁻¹*(sc t y).D⁻¹) := by
    field_simp
    simp only [v,D,sc,comb,zero,dot]; ring
  have k₁ : (sc r x).cub = r^3*x.cub := by simp only [cub,sc,comb,zero]; ring
  have k₂ : (sc t y).cub = t^3*y.cub := by simp only [cub,sc,comb,zero]; ring
  have k₃ : v.cub = r^3*x.cub+t^3*y.cub+r*t*(r*mix x y+t*mix y x) := by
    simp only [v,cub,comb,mix]; ring
  unfold N
  rw [k₁,k₂,k₃]
  linear_combination r^3*x.cub*i₁+t^3*y.cub*i₂

theorem N_shift (r q : ℝ) (x z : J) :
    let v := comb r x (r*q) z
    v.N-(sc r x).N = r*q*(r*(r*(mix x z+q*mix z x+q^2*z.cub)*v.D⁻¹-
      r^2*x.cub*(2*r*dot x z+r*q*(z.p^2+z.s^2))*(v.D⁻¹*(sc r x).D⁻¹))) := by
  intro v
  have a := v.D_ne
  have b := (sc r x).D_ne
  have i₁ : v.D⁻¹-(sc r x).D⁻¹ =
      -(r*q*(2*r*dot x z+r*q*(z.p^2+z.s^2)))*(v.D⁻¹*(sc r x).D⁻¹) := by
    field_simp
    simp only [v,D,sc,comb,zero,dot]; ring
  have k₁ : (sc r x).cub = r^3*x.cub := by simp only [cub,sc,comb,zero]; ring
  have k₃ : v.cub = r^3*x.cub+r^3*q*(mix x z+q*mix z x+q^2*z.cub) := by
    simp only [v,cub,comb,mix]; ring
  unfold N
  rw [k₁,k₃]
  linear_combination r^3*x.cub*i₁
end J

variable {ι P : Type*} [PseudoMetricSpace P] {T : ι → Set P} {α : ℝ}

/-- All jet components except the value are uniformly bounded. -/
structure BdJ (T : ι → Set P) (α : ℝ) (x : ι → P → J) : Prop where
  p : Bd T α fun i u => (x i u).p
  s : Bd T α fun i u => (x i u).s
  A : Bd T α fun i u => (x i u).A
  B : Bd T α fun i u => (x i u).B
  C : Bd T α fun i u => (x i u).C

namespace BdJ
variable {x y : ι → P → J}

theorem comb {r t : ι → ℝ} (hr : Bd T α fun i _ => r i) (ht : Bd T α fun i _ => t i)
    (hx : BdJ T α x) (hy : BdJ T α y) : BdJ T α fun i u => J.comb (r i) (x i u) (t i) (y i u) where
  p := (hr.mul hx.p).add (ht.mul hy.p)
  s := (hr.mul hx.s).add (ht.mul hy.s)
  A := (hr.mul hx.A).add (ht.mul hy.A)
  B := (hr.mul hx.B).add (ht.mul hy.B)
  C := (hr.mul hx.C).add (ht.mul hy.C)

theorem zero : BdJ T α fun _ _ => J.zero := ⟨.const 0,.const 0,.const 0,.const 0,.const 0⟩

theorem sc {r : ι → ℝ} (hr : Bd T α fun i _ => r i) (hx : BdJ T α x) :
    BdJ T α fun i u => J.sc (r i) (x i u) := comb hr (.const 0) hx zero

theorem D (hx : BdJ T α x) : Bd T α fun i u => (x i u).D :=
  ((Bd.const 1).add (hx.p.pow 2)).add (hx.s.pow 2)
theorem Dinv (hx : BdJ T α x) : Bd T α fun i u => (x i u).D⁻¹ :=
  hx.D.inv fun _ _ _ => J.D_one _
theorem lap (hx : BdJ T α x) : Bd T α fun i u => (x i u).lap := hx.A.add hx.C
theorem cub (hx : BdJ T α x) : Bd T α fun i u => (x i u).cub := by
  obtain ⟨_,_,_,_,_⟩ := hx
  unfold J.cub; bd
theorem E (hx : BdJ T α x) : Bd T α fun i u => (x i u).E := hx.lap.sub (hx.cub.mul hx.Dinv)
theorem dot (hx : BdJ T α x) (hy : BdJ T α y) : Bd T α fun i u => J.dot (x i u) (y i u) :=
  (hx.p.mul hy.p).add (hx.s.mul hy.s)
theorem mix (hx : BdJ T α x) (hy : BdJ T α y) : Bd T α fun i u => J.mix (x i u) (y i u) := by
  obtain ⟨_,_,_,_,_⟩ := hx
  obtain ⟨_,_,_,_,_⟩ := hy
  unfold J.mix; bd
end BdJ

/-- The tail jet divided by the scale. -/
def tail (R q : ℝ) (b z y : J) : J := J.comb R (J.comb 1 b q z) q y

/-- The graph operator of the tail minus that of the middle graph. The hypothesis on `y` is the
minimality of the catenoid tail. -/
theorem operator_difference {R q : ι → ℝ} {b z y : ι → P → J}
    (hR : Bd T α fun i _ => R i) (hq : Bd T α fun i _ => q i)
    (hb : BdJ T α b) (hz : BdJ T α z) (hy : BdJ T α y)
    (min : ∀ i, ∀ u ∈ T i, (J.sc (q i) (y i u)).E = 0) :
    ∃ G H : ι → P → ℝ, Bd T α G ∧ Bd T α H ∧ ∀ i, ∀ u ∈ T i,
      (tail (R i) (q i) (b i u) (z i u) (y i u)).E-(J.sc (R i) (b i u)).E =
        R i*q i*((z i u).lap+R i*G i u+q i*H i u) := by
  have one : Bd T α fun (_ : ι) _ => (1:ℝ) := .const 1
  have hx := BdJ.comb one hq hb hz
  have hv := BdJ.comb hR hq hx hy
  have hRq := hR.mul hq
  have hv' := BdJ.comb (r := R) (t := fun i => R i*q i) hR hRq hb hz
  have g₁ := hx.mix hy
  have g₂ := hy.mix hx
  have g₃ := hv.Dinv
  have g₄ := hx.cub
  have g₅ := hx.dot hy
  have g₆ := (BdJ.sc hR hx).Dinv
  have g₇ := (BdJ.sc hq hy).Dinv
  have g₈ := hy.cub
  have g₉ := hb.mix hz
  have g₁₀ := hz.mix hb
  have g₁₁ := hz.cub
  have g₁₂ := hv'.Dinv
  have g₁₃ := hb.cub
  have g₁₄ := hb.dot hz
  have g₁₅ := (BdJ.sc hR hb).Dinv
  have hyp := hy.p
  have hys := hy.s
  have hxp := hx.p
  have hxs := hx.s
  have hzp := hz.p
  have hzs := hz.s
  let x := fun i u => J.comb 1 (b i u) (q i) (z i u)
  let v := fun i u => J.comb (R i) (x i u) (q i) (y i u)
  let v' := fun i u => J.comb (R i) (b i u) (R i*q i) (z i u)
  refine ⟨fun i u => -(J.mix (x i u) (y i u)*(v i u).D⁻¹-R i*(x i u).cub*
      (2*R i*J.dot (x i u) (y i u)+q i*((y i u).p^2+(y i u).s^2))*
        ((v i u).D⁻¹*(J.sc (R i) (x i u)).D⁻¹))-
      (R i*(J.mix (b i u) (z i u)+q i*J.mix (z i u) (b i u)+q i^2*(z i u).cub)*(v' i u).D⁻¹-
      R i^2*(b i u).cub*(2*R i*J.dot (b i u) (z i u)+R i*q i*((z i u).p^2+(z i u).s^2))*
        ((v' i u).D⁻¹*(J.sc (R i) (b i u)).D⁻¹)),
    fun i u => -(J.mix (y i u) (x i u)*(v i u).D⁻¹-q i*(y i u).cub*
      (2*q i*J.dot (x i u) (y i u)+R i*((x i u).p^2+(x i u).s^2))*
        ((v i u).D⁻¹*(J.sc (q i) (y i u)).D⁻¹)),?_,?_,?_⟩
  · bd
  · bd
  · intro i u hu
    have e₁ := J.N_split (R i) (q i) (x i u) (y i u)
    have e₂ := J.N_shift (R i) (q i) (b i u) (z i u)
    have e₃ : J.sc (R i) (x i u) = v' i u := by
      simp only [x,v',J.sc,J.comb,J.zero,J.mk.injEq]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring
    have e₄ := min i u hu
    have l₁ : (J.sc (q i) (y i u)).lap = q i*(y i u).lap := by simp [J.sc,J.lap_comb]
    have l₂ : (J.sc (R i) (b i u)).lap = R i*(b i u).lap := by simp [J.sc,J.lap_comb]
    have l₃ : (v i u).lap = R i*((b i u).lap+q i*(z i u).lap)+q i*(y i u).lap := by
      simp only [v,x,J.lap_comb,one_mul]
    change (v i u).E-_ = _
    unfold J.E at e₄ ⊢
    rw [l₁] at e₄
    rw [l₂,l₃]
    dsimp only at e₁ e₂
    change (v i u).N-(J.sc (R i) (x i u)).N-_ = _ at e₁
    change (v' i u).N-_ = _ at e₂
    have e₅ : (J.sc (R i) (x i u)).N = (v' i u).N := by rw [e₃]
    dsimp only
    linear_combination -e₁-e₂+e₄-e₅

/-- The denominator of the sphere chart in scaled coordinates. -/
def chartDen (R u₁ u₂ : ℝ) (v : J) : ℝ := 1-R*u₁+R^2*(u₁^2+u₂^2+v.o^2)/4

/-- The half-centre graph operator in scaled coordinates, multiplied by the denominator. -/
def halfOp (R u₁ u₂ : ℝ) (v : J) : ℝ :=
  chartDen R u₁ u₂ v*v.E+R*(R*v.o+(2-R*u₁)*v.p-R*u₂*v.s)

/-- The half-centre version. The hypothesis on `z.lap+2*y.p` is the cancellation
`Δ𝔥₁+2∂ₓ𝔥₀ = O(a³/r³)`; `l` is the logarithmic factor. -/
theorem half_operator_difference {R q l : ι → ℝ} {b z y : ι → P → J} {u₁ u₂ e yo : ι → P → ℝ}
    (hR : Bd T α fun i _ => R i) (hq : Bd T α fun i _ => q i) (hl : ∀ i, 1 ≤ l i)
    (hm : Bd T α fun i _ => q i*l i) (hu₁ : Bd T α u₁) (hu₂ : Bd T α u₂)
    (hb : BdJ T α b) (hz : BdJ T α z) (hy : BdJ T α y)
    (hbo : Bd T α fun i u => (b i u).o) (hzo : Bd T α fun i u => (z i u).o)
    (hyo : Bd T α yo) (eyo : ∀ i, ∀ u ∈ T i, (y i u).o = l i*yo i u)
    (he : Bd T α e) (can : ∀ i, ∀ u ∈ T i, (z i u).lap+2*(y i u).p = q i*e i u)
    (min : ∀ i, ∀ u ∈ T i, (J.sc (q i) (y i u)).E = 0) :
    ∃ G H : ι → P → ℝ, Bd T α G ∧ Bd T α H ∧ ∀ i, ∀ u ∈ T i,
      halfOp (R i) (u₁ i u) (u₂ i u) (tail (R i) (q i) (b i u) (z i u) (y i u))-
          halfOp (R i) (u₁ i u) (u₂ i u) (J.sc (R i) (b i u)) =
        R i*q i*l i*(R i*G i u+q i*H i u) := by
  obtain ⟨G₀,H₀,hG,hH,h₀⟩ := operator_difference hR hq hb hz hy min
  have hμ : Bd T α fun i _ => (l i)⁻¹ := Bd.param (C := 1) fun i => by
    have := hl i
    rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ this
  have hE := (BdJ.comb hR hq (BdJ.comb (.const 1) hq hb hz) hy).E
  have hzl := hz.lap
  have hzp := hz.p
  have hzs := hz.s
  have hyp := hy.p
  have hys := hy.s
  let c := fun i u => -u₁ i u+R i*(u₁ i u^2+u₂ i u^2+(R i*(b i u).o)^2)*(1/4)
  have hc : Bd T α c := by unfold c; bd
  let h := fun i u => R i*(l i)⁻¹*(z i u).o+yo i u
  have hh : Bd T α h := by unfold h; bd
  refine ⟨fun i u => (l i)⁻¹*(c i u*(z i u).lap+G₀ i u*(1+R i*c i u)+2*(z i u).p-
      u₁ i u*(R i*(z i u).p+(y i u).p)-u₂ i u*(R i*(z i u).s+(y i u).s))+
      h i u*(2*(R i*(b i u).o)+q i*l i*h i u)*
        (tail (R i) (q i) (b i u) (z i u) (y i u)).E*(1/4)+h i u,
    fun i u => (l i)⁻¹*(e i u+H₀ i u*(1+R i*c i u)),?_,?_,?_⟩
  · bd
  · bd
  · intro i u hu
    have hl0 : l i*(l i)⁻¹ = 1 := mul_inv_cancel₀ (by linarith [hl i])
    have h₁ := h₀ i u hu
    have h₂ := can i u hu
    have h₃ := eyo i u hu
    have k₁ : (tail (R i) (q i) (b i u) (z i u) (y i u)).o = R i*(b i u).o+q i*l i*h i u := by
      simp only [tail,J.comb,h,h₃]
      linear_combination -(R i*q i*(z i u).o)*hl0
    have k₂ : (tail (R i) (q i) (b i u) (z i u) (y i u)).p =
        R i*(b i u).p+q i*(R i*(z i u).p+(y i u).p) := by simp only [tail,J.comb]; ring
    have k₃ : (tail (R i) (q i) (b i u) (z i u) (y i u)).s =
        R i*(b i u).s+q i*(R i*(z i u).s+(y i u).s) := by simp only [tail,J.comb]; ring
    have j₁ : (J.sc (R i) (b i u)).o = R i*(b i u).o := by simp [J.sc,J.comb]
    have j₂ : (J.sc (R i) (b i u)).p = R i*(b i u).p := by simp [J.sc,J.comb]
    have j₃ : (J.sc (R i) (b i u)).s = R i*(b i u).s := by simp [J.sc,J.comb]
    dsimp only
    unfold halfOp chartDen
    rw [k₁,k₂,k₃,j₁,j₂,j₃]
    generalize (tail (R i) (q i) (b i u) (z i u) (y i u)).E = Ev at h₁ ⊢
    generalize (J.sc (R i) (b i u)).E = Ex at h₁ ⊢
    generalize h i u = η
    simp only [c]
    linear_combination (1-R i*u₁ i u+R i^2*(u₁ i u^2+u₂ i u^2+(R i*(b i u).o)^2)/4)*h₁+
      R i*q i*h₂-R i*q i*(R i*((-u₁ i u+R i*(u₁ i u^2+u₂ i u^2+(R i*(b i u).o)^2)*(1/4))*(z i u).lap+
        G₀ i u*(1+R i*(-u₁ i u+R i*(u₁ i u^2+u₂ i u^2+(R i*(b i u).o)^2)*(1/4)))+2*(z i u).p-
        u₁ i u*(R i*(z i u).p+(y i u).p)-u₂ i u*(R i*(z i u).s+(y i u).s))+
        q i*(e i u+H₀ i u*(1+R i*(-u₁ i u+R i*(u₁ i u^2+u₂ i u^2+(R i*(b i u).o)^2)*(1/4)))))*hl0

/-- From the operator difference to the normalized curvature `R·S/√(1+|Df|²)`. The middle
defect enters with its own size `δ`. -/
theorem normalized_curvature {R q s : ι → ℝ} {X V : ι → P → J} {SX SV G H : ι → P → ℝ}
    (hR : ∀ i, 0 ≤ R i) (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 0 ≤ s i)
    (hX : BdJ T α X) (hV : BdJ T α V) (hG : Bd T α G) (hH : Bd T α H)
    (h : ∀ i, ∀ u ∈ T i, SV i u-SX i u = s i*(R i*G i u+q i*H i u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ δ : ℝ,
      (∀ u ∈ T i, |R i*SX i u/Real.sqrt (X i u).D| ≤ δ ∧ ∀ v ∈ T i,
        |R i*SX i u/Real.sqrt (X i u).D-R i*SX i v/Real.sqrt (X i v).D| ≤ δ*dist u v^α) →
      ∀ u ∈ T i, |R i*SV i u/Real.sqrt (V i u).D| ≤ C*(R i*s i*(R i+q i)+δ) ∧ ∀ v ∈ T i,
        |R i*SV i u/Real.sqrt (V i u).D-R i*SV i v/Real.sqrt (V i v).D| ≤
          C*(R i*s i*(R i+q i)+δ)*dist u v^α := by
  have w (Y : ι → P → J) (i) (u) : 1 ≤ Real.sqrt (Y i u).D := Real.one_le_sqrt.mpr (J.D_one _)
  have hw := (hV.D.sqrt fun _ _ _ => J.D_one _).inv fun i u _ => w V i u
  obtain ⟨A,hA,a⟩ := hG.mul hw
  obtain ⟨B,hB,b⟩ := hH.mul hw
  obtain ⟨M,hM,m⟩ := (hX.D.sqrt fun _ _ _ => J.D_one _).mul hw
  refine ⟨A+B+2*M,by positivity,fun i δ hδ u hu => ?_⟩
  let g := fun u => G i u*(Real.sqrt (V i u).D)⁻¹
  let k := fun u => H i u*(Real.sqrt (V i u).D)⁻¹
  let n := fun u => Real.sqrt (X i u).D*(Real.sqrt (V i u).D)⁻¹
  let F := fun u => R i*SX i u/Real.sqrt (X i u).D
  have key (u) (hu : u ∈ T i) : R i*SV i u/Real.sqrt (V i u).D =
      R i*s i*(R i*g u+q i*k u)+F u*n u := by
    have := h i u hu
    have e : SV i u = SX i u+s i*(R i*G i u+q i*H i u) := by linarith
    have p := w X i u
    have p' := w V i u
    simp only [g,k,n,F,e]
    field_simp
    ring
  have hRs := mul_nonneg (hR i) (hs i)
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ u hu).1
  have sz (x y z t : ℝ) (d : ℝ) (hd : 0 ≤ d) (hx : |x| ≤ A*d) (hy : |y| ≤ B*d)
      (hz : |z| ≤ 2*M*δ*d) :
      |R i*s i*(R i*x+q i*y)+z| ≤ (A+B+2*M)*(R i*s i*(R i+q i)+δ)*d := by
    have e₁ : |R i*x+q i*y| ≤ (R i+q i)*((A+B)*d) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (hR i),abs_of_nonneg (hq i),add_mul]
      have := mul_nonneg hA hd
      have := mul_nonneg hB hd
      exact add_le_add (mul_le_mul_of_nonneg_left (by nlinarith) (hR i))
        (mul_le_mul_of_nonneg_left (by nlinarith) (hq i))
    have e₂ : |R i*s i*(R i*x+q i*y)| ≤ R i*s i*((R i+q i)*((A+B)*d)) := by
      rw [abs_mul,abs_of_nonneg hRs]; exact mul_le_mul_of_nonneg_left e₁ hRs
    refine (abs_add_le _ _).trans ((add_le_add e₂ hz).trans ?_)
    have t₁ : 0 ≤ R i*s i*(R i+q i)*(2*M*d) := by have := hR i; have := hq i; positivity
    have t₂ : 0 ≤ (A+B)*δ*d := by positivity
    linarith
  constructor
  · rw [key u hu]
    have := sz (g u) (k u) (F u*n u) 0 1 zero_le_one (by rw [mul_one]; exact (a i u hu).1)
      (by rw [mul_one]; exact (b i u hu).1) (by
        rw [abs_mul]
        have := mul_le_mul (hδ u hu).1 (m i u hu).1 (abs_nonneg _) hδ0
        nlinarith [mul_nonneg hM hδ0])
    simpa using this
  · intro v hv
    have hd : 0 ≤ dist u v^α := by positivity
    rw [key u hu,key v hv,show R i*s i*(R i*g u+q i*k u)+F u*n u-
      (R i*s i*(R i*g v+q i*k v)+F v*n v) =
        R i*s i*(R i*(g u-g v)+q i*(k u-k v))+(F u*n u-F v*n v) by ring]
    refine sz _ _ _ 0 _ hd ((a i u hu).2 v hv) ((b i u hu).2 v hv) ?_
    rw [show F u*n u-F v*n v = F u*(n u-n v)+(F u-F v)*n v by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul (hδ u hu).1 ((m i u hu).2 v hv) (abs_nonneg _) hδ0
    have h₂ := mul_le_mul ((hδ u hu).2 v hv) (m i v hv).1 (abs_nonneg _) (by positivity)
    calc _ ≤ δ*(M*dist u v^α)+δ*dist u v^α*M := add_le_add h₁ h₂
      _ = _ := by ring

end SteklovLean.Realization.Finite.BridgeTail

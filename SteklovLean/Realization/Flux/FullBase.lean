module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import SteklovLean.Realization.Finite.InitialFullEndpoint
public import SteklovLean.Realization.Flux.CutTrace

@[expose] public section

/-!
# The base has zero flux through a full cut

At a full centre the base sheet is a piece of the exterior catenoid, written as a graph over its tangent plane. For a
translation the conormal form on a catenoid is exact, and the conjugate surface gives the primitive. We check this for the
graph directly: along the cut, the flux density of the graph is the derivative of `conjugate (g (x / L))`, where `g` is the
inverse of the projection to the tangent plane. Hence the flux through the closed cut is zero (`full_base_flux`).
-/

noncomputable section
open Set Filter Topology Metric MeasureTheory intervalIntegral Function
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ScaledHolder
open Steklov.Realization.Analytic (fullCentreVectorGraphFlux fullCentreGraphFluxDensity)
local notation "Plane" => ℝ × ℝ
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The scaled horizontal radius and its derivative. -/
def cosT (t u : ℝ) : ℝ := Real.cosh u+Real.tanh t*Real.sinh u
def sinT (t u : ℝ) : ℝ := Real.sinh u+Real.tanh t*Real.cosh u

/-- The height of the scaled catenoid over its tangent plane. -/
def catHeight (t : ℝ) (z : Plane) : ℝ := (Real.cosh t)⁻¹*(-(cosT t z.1*Real.cos z.2-1)+Real.tanh t*z.1)

/-- The two horizontal components of the conjugate surface. -/
def conjugate (t : ℝ) (k : E2) (z : Plane) : ℝ :=
  k.ofLp 0*(Real.tanh t*sinT t z.1*Real.sin z.2+(Real.cosh t)⁻¹^2*z.2)+k.ofLp 1*(-(sinT t z.1*Real.cos z.2))

theorem sech_sq (t : ℝ) : (Real.cosh t)⁻¹^2 = 1-Real.tanh t^2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos t).ne']
  linear_combination -Real.cosh_sq_sub_sinh_sq t

theorem cosT_sq (t u : ℝ) : cosT t u^2-sinT t u^2-(Real.cosh t)⁻¹^2 = 0 := by
  rw [sech_sq]
  unfold cosT sinT
  linear_combination (1-Real.tanh t^2)*Real.cosh_sq_sub_sinh_sq u

theorem cosT_deriv (t u : ℝ) : HasDerivAt (cosT t) (sinT t u) u :=
  (Real.hasDerivAt_cosh u).add ((Real.hasDerivAt_sinh u).const_mul _)

theorem sinT_deriv (t u : ℝ) : HasDerivAt (sinT t) (cosT t u) u :=
  (Real.hasDerivAt_sinh u).add ((Real.hasDerivAt_cosh u).const_mul _)

/-- The derivatives of the projection, of the height and of the conjugate surface along a curve. -/
theorem curve_derivs (t : ℝ) (k : E2) {z : ℝ → Plane} {w : Plane} {s : ℝ} (hz : HasDerivAt z w s) :
    let C := cosT t (z s).1
    let D := sinT t (z s).1
    let T := Real.tanh t
    let S := (Real.cosh t)⁻¹
    let c := Real.cos (z s).2
    let σ := Real.sin (z s).2
    HasDerivAt (fun r => physicalRadiusNormalizedCoordinates t (z r))
        ((T*D*c+S^2)*w.1-T*C*σ*w.2,D*σ*w.1+C*c*w.2) s ∧
      HasDerivAt (fun r => catHeight t (z r)) (S*(T-D*c)*w.1+S*C*σ*w.2) s ∧
      HasDerivAt (fun r => conjugate t k (z r))
        (k.ofLp 0*(T*C*σ*w.1+(T*D*c+S^2)*w.2)+k.ofLp 1*(-(C*c)*w.1+D*σ*w.2)) s := by
  intro C D T S c σ
  have h₁ : HasDerivAt (fun r => (z r).1) w.1 s := hz.fst
  have h₂ : HasDerivAt (fun r => (z r).2) w.2 s := hz.snd
  have a : HasDerivAt (fun r => cosT t (z r).1) (D*w.1) s := HasDerivAt.comp (h₂ := cosT t) s (cosT_deriv t (z s).1) h₁
  have b : HasDerivAt (fun r => sinT t (z r).1) (C*w.1) s := HasDerivAt.comp (h₂ := sinT t) s (sinT_deriv t (z s).1) h₁
  have d := h₂.cos
  have e := h₂.sin
  have S2 : (Real.cosh t^2)⁻¹ = S^2 := by simp [S]
  refine ⟨?_,?_,?_⟩
  · have p := (((((a.mul d).sub_const 1).const_mul T).add (h₁.div_const (Real.cosh t^2))).prodMk (a.mul e))
    refine p.congr_deriv ?_
    refine Prod.ext ?_ ?_
    · change T*(D*w.1*c+C*(-σ*w.2))+w.1/Real.cosh t^2 = _
      rw [div_eq_mul_inv,S2]
      ring
    · change D*w.1*σ+C*(c*w.2) = _
      ring
  · refine ((((a.mul d).sub_const 1).neg.add (h₁.const_mul T)).const_mul S).congr_deriv ?_
    change S*(-(D*w.1*c+C*(-σ*w.2))+T*w.1) = _
    ring
  · refine (((((b.const_mul T).mul e).add (h₂.const_mul (S^2))).const_mul (k.ofLp 0)).add
      (((b.mul d).neg).const_mul (k.ofLp 1))).congr_deriv ?_
    change k.ofLp 0*(T*(C*w.1)*σ+T*D*(c*w.2)+S^2*w.2)+k.ofLp 1*(-(C*w.1*c+D*(-σ*w.2))) = _
    ring

/-- The determinant of the projection is positive near the centre. -/
theorem projection_positive {t : ℝ} {z : Plane} (hz : ‖z‖ ≤ 1/2) :
    0 < cosT t z.1 ∧ 0 < Real.tanh t*sinT t z.1+(Real.cosh t)⁻¹^2*Real.cos z.2 := by
  obtain ⟨h₁,h₂⟩ := norm_prod_le_iff.mp hz
  rw [Real.norm_eq_abs] at h₁ h₂
  have T1 := Real.abs_tanh_lt_one t
  obtain ⟨T₁,T₂⟩ := abs_lt.mp T1
  have ch := Real.one_le_cosh z.1
  have cs := Real.cosh_sq_sub_sinh_sq z.1
  have cc : Real.cosh z.1 ≤ 5/4 := by
    have := Real.cosh_le_exp_half_sq z.1
    have q : z.1^2/2 ≤ 1/8 := by nlinarith [abs_nonneg z.1,sq_abs z.1]
    have e := Real.exp_bound_div_one_sub_of_interval (x := 1/8) (by norm_num) (by norm_num)
    have := this.trans (Real.exp_le_exp.mpr q)
    norm_num at e
    linarith
  have sh : |Real.sinh z.1| ≤ 3/4 := abs_le_of_sq_le_sq' (by nlinarith) (by norm_num) |> abs_le.mpr
  have co : 7/8 ≤ Real.cos z.2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := z.2)
    nlinarith [abs_nonneg z.2,sq_abs z.2]
  obtain ⟨s₁,s₂⟩ := abs_le.mp sh
  constructor
  · unfold cosT
    nlinarith
  · rw [sech_sq]
    unfold sinT
    have T3 : 0 ≤ 1-Real.tanh t^2 := by nlinarith
    have m := mul_le_mul_of_nonneg_left co T3
    have n : Real.tanh t^2 ≤ Real.tanh t^2*Real.cosh z.1 := le_mul_of_one_le_right (sq_nonneg _) ch
    have o : -(3/4*|Real.tanh t|) ≤ Real.tanh t*Real.sinh z.1 := by
      have : |Real.tanh t*Real.sinh z.1| ≤ 3/4*|Real.tanh t| := by
        rw [abs_mul]
        nlinarith [abs_nonneg (Real.tanh t)]
      linarith [(abs_le.mp this).1]
    have q := sq_abs (Real.tanh t)
    nlinarith [abs_nonneg (Real.tanh t)]

/-- **The exactness of the conormal form**, as an algebraic identity. `p` is the gradient of the graph, `(v₁,v₂)` the velocity
of the curve in the tangent plane, `(w₁,w₂)` the velocity in the parameters. -/
theorem exact_identity {T S C D c σ w₁ w₂ v₁ v₂ p₁ p₂ k₀ k₁ : ℝ} (r₁ : S^2 = 1-T^2) (r₂ : C^2-D^2-S^2 = 0)
    (r₃ : σ^2+c^2 = 1) (hC : 0 < C) (hE : 0 < T*D+S^2*c)
    (h₁ : (T*D*c+S^2)*w₁-T*C*σ*w₂ = v₁) (h₂ : D*σ*w₁+C*c*w₂ = v₂)
    (q₁ : (T*D*c+S^2)*p₁+D*σ*p₂ = S*(T-D*c)) (q₂ : -(T*C*σ)*p₁+C*c*p₂ = S*C*σ) :
    Real.sqrt (1+(p₁^2+p₂^2))*(k₀*v₂-k₁*v₁)-(p₁*k₀+p₂*k₁)*(p₁*v₂-p₂*v₁)/Real.sqrt (1+(p₁^2+p₂^2)) =
      k₀*(T*C*σ*w₁+(T*D*c+S^2)*w₂)+k₁*(-(C*c)*w₁+D*σ*w₂) := by
  set E := T*D+S^2*c with hEd
  have s₁ : S^2-(1-T^2) = 0 := by linarith
  have s₃ : σ^2+c^2-1 = 0 := by linarith
  have det : (T*D*c+S^2)*(C*c)-(-(T*C*σ))*(D*σ) = C*E := by linear_combination C*D*T*s₃
  have P₁ : p₁*E = S*(T*c-D) := by
    have : C*(p₁*E) = C*(S*(T*c-D)) := by
      linear_combination (-p₁)*det+C*c*q₁-D*σ*q₂-C*D*S*s₃
    exact mul_left_cancel₀ hC.ne' this
  have P₂ : p₂*E = S*σ := by
    have : C*(p₂*E) = C*(S*σ) := by
      linear_combination (-p₂)*det+T*C*σ*q₁+(T*D*c+S^2)*q₂+C*S*σ*s₁
    exact mul_left_cancel₀ hC.ne' this
  have W2 : (1+(p₁^2+p₂^2)) = (C/E)^2 := by
    have : (1+(p₁^2+p₂^2))*E^2 = C^2 := by
      linear_combination (p₁*E+S*(T*c-D))*P₁+(p₂*E+S*σ)*P₂+(D^2+S^2*c^2+c^2+σ^2)*s₁-(T-1)*(T+1)*s₃-(r₂+s₁)
    field_simp
    linarith
  have W : Real.sqrt (1+(p₁^2+p₂^2)) = C/E := by rw [W2,Real.sqrt_sq (by positivity)]
  have e₁ : p₁ = S*(T*c-D)/E := by rw [eq_div_iff hE.ne']; exact P₁
  have e₂ : p₂ = S*σ/E := by rw [eq_div_iff hE.ne']; exact P₂
  have main : C^2*(k₀*v₂-k₁*v₁)-S^2*((T*c-D)*k₀+σ*k₁)*((T*c-D)*v₂-σ*v₁) =
      E*C*(k₀*(T*C*σ*w₁+(T*D*c+S^2)*w₂)+k₁*(-(C*c)*w₁+D*σ*w₂)) := by
    have u₁ : C^2*(D*σ)-S^2*(T*c-D)*((T*c-D)*(D*σ)-σ*(T*D*c+S^2)) = E*C*(T*C*σ) := by
      linear_combination (-σ*(C^2*T*c+D^3-D^2*T*c+D*S^2-D*T^2+D-S^2*T*c+T^3*c-T*c))*s₁+
        σ*(-D+T*c)*(T-1)*(T+1)*(r₂+s₁)
    have u₂ : C^2*(C*c)-S^2*(T*c-D)*((T*c-D)*(C*c)-σ*(-(T*C*σ))) = E*C*(T*D*c+S^2) := by
      linear_combination (-C*(D^2*c-D*T*c^2-D*T*σ^2+D*T+S^2*c+T^2*c^3+T^2*c*σ^2-T^2*c+c))*s₁+
        C*T*(-D+T*c)*(T-1)*(T+1)*s₃+C*c*(r₂+s₁)
    have u₃ : -(C^2*(T*D*c+S^2))-S^2*σ*((T*c-D)*(D*σ)-σ*(T*D*c+S^2)) = E*C*(-(C*c)) := by
      linear_combination (C^2*c^2-C^2+D^2*σ^2+S^2*σ^2-T^2*σ^2+σ^2)*s₁-(T-1)*(T+1)*(D^2-T^2+1)*s₃-
        (T-1)*(T+1)*(c-1)*(c+1)*(r₂+s₁)
    have u₄ : -(C^2*(-(T*C*σ)))-S^2*σ*((T*c-D)*(C*c)-σ*(-(T*C*σ))) = E*C*(D*σ) := by
      linear_combination (-C*T*σ*(c^2+σ^2))*s₁+C*T*σ*(T-1)*(T+1)*s₃+C*T*σ*(r₂+s₁)
    rw [← h₁,← h₂]
    linear_combination k₀*w₁*u₁+k₀*w₂*u₂+k₁*w₁*u₃+k₁*w₂*u₄
  rw [W,e₁,e₂]
  field_simp
  linear_combination main

/-- **The base has zero flux through the cut**, for a graph `B = L h(g(x/L))` near the cut. -/
theorem full_base_flux {t L R : ℝ} {B : Plane → ℝ} {g : Plane → Plane} (k : E2) (hL : 0 < L) (hR : 0 < R)
    (h : ∀ θ ∈ fullAngles, let y := L⁻¹ • (R • cutNormal θ)
      ‖g y‖ ≤ 1/2 ∧ DifferentiableAt ℝ g y ∧ (∀ᶠ y' in 𝓝 y, physicalRadiusNormalizedCoordinates t (g y') = y') ∧
        ∀ᶠ x in 𝓝 (R • cutNormal θ), B x = L*catHeight t (g (L⁻¹ • x)))
    (hc : ContinuousOn (fun θ => planeGrad B univ (R • cutNormal θ)) fullAngles) :
    ∫ θ in -Real.pi..Real.pi, fullCentreVectorGraphFlux (planeGrad B univ (R • cutNormal θ)) k (circleNormal θ) = 0 := by
  let Ψ := fun θ : ℝ => L/R*conjugate t k (g (L⁻¹ • (R • cutNormal θ)))
  have key : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt Ψ
      (fullCentreVectorGraphFlux (planeGrad B univ (R • cutNormal θ)) k (circleNormal θ)) θ := by
    intro θ hθ
    rw [full_uIcc] at hθ
    obtain ⟨n,dg,inv,hB⟩ := h θ hθ
    set x := R • cutNormal θ with hx
    set y := L⁻¹ • x with hy
    obtain ⟨C0,E0⟩ := projection_positive (t := t) n
    have cn : HasDerivAt (fun θ => L⁻¹ • (R • cutNormal θ)) (L⁻¹ • (R • (-Real.sin θ,Real.cos θ))) θ :=
      (((Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)).const_smul R).const_smul L⁻¹
    -- the velocity in the parameters
    have line (w : Plane) : HasDerivAt (fun r : ℝ => y+r • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
    have zline (w : Plane) : HasDerivAt (fun r : ℝ => g (y+r • w)) (fderiv ℝ g y w) 0 := by
      have := dg.hasFDerivAt
      have h₀ : HasFDerivAt g (fderiv ℝ g y) (y+(0:ℝ) • w) := by simpa using this
      exact h₀.comp_hasDerivAt 0 (line w)
    have tend (w : Plane) : Tendsto (fun r : ℝ => y+r • w) (𝓝 0) (𝓝 y) := by
      have : Continuous fun r : ℝ => y+r • w := by fun_prop
      simpa using this.tendsto 0
    have proj (w : Plane) := (curve_derivs t k (zline w)).1.unique
      ((line w).congr_of_eventuallyEq ((tend w).eventually inv))
    have dB : HasFDerivAt (fun x => L*catHeight t (g (L⁻¹ • x))) (fderiv ℝ B x) x := by
      have a : DifferentiableAt ℝ (catHeight t) (g y) := by
        unfold catHeight cosT
        fun_prop
      have b : DifferentiableAt ℝ (fun x : Plane => L⁻¹ • x) x := by fun_prop
      have c : DifferentiableAt ℝ (fun x => L*catHeight t (g (L⁻¹ • x))) x :=
        ((a.comp x (f := fun x => g (L⁻¹ • x)) (dg.comp x (f := fun x => L⁻¹ • x) b)).const_mul L)
      rw [Filter.EventuallyEq.fderiv_eq hB]
      exact c.hasFDerivAt
    have grad (w : Plane) : HasDerivAt (fun r : ℝ => catHeight t (g (y+r • w))) (fderiv ℝ B x w) 0 := by
      have l : HasDerivAt (fun r : ℝ => x+r • (L • w)) (L • w) 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).smul_const (L • w)).const_add x
      have h₀ : HasFDerivAt (fun x => L*catHeight t (g (L⁻¹ • x))) (fderiv ℝ B x) (x+(0:ℝ) • (L • w)) := by simpa using dB
      have m := (h₀.comp_hasDerivAt 0 l).const_mul L⁻¹
      rw [map_smul,smul_eq_mul,inv_mul_cancel_left₀ hL.ne'] at m
      refine m.congr_of_eventuallyEq (.of_forall fun r => ?_)
      have : L⁻¹ • (x+r • L • w) = y+r • w := by
        rw [smul_add,smul_comm r L,inv_smul_smul₀ hL.ne']
      simp only [Function.comp_apply,this]
      field_simp
    have gr (w : Plane) := (curve_derivs t k (zline w)).2.1.unique (grad w)
    set z := g y with hz
    simp only [zero_smul,add_zero,← hz] at proj gr
    -- the gradient of the height in the parameters
    set p₁ := fderiv ℝ B x (1,0)
    set p₂ := fderiv ℝ B x (0,1)
    have split (w : Plane) : fderiv ℝ B x w = p₁*w.1+p₂*w.2 := by
      have : w = w.1 • ((1:ℝ),(0:ℝ))+w.2 • ((0:ℝ),(1:ℝ)) := by simp
      conv_lhs => rw [this,map_add,map_smul,map_smul]
      simp [p₁,p₂]
      ring
    set C := cosT t z.1
    set D := sinT t z.1
    set T := Real.tanh t
    set S := (Real.cosh t)⁻¹
    set c := Real.cos z.2
    set σ := Real.sin z.2
    have E0' : 0 < T*D+S^2*c := E0
    have r₃ : σ^2+c^2 = 1 := Real.sin_sq_add_cos_sq z.2
    have det : (T*D*c+S^2)*(C*c)-(-(T*C*σ))*(D*σ) = C*(T*D+S^2*c) := by linear_combination C*D*T*r₃
    have d0 := (mul_pos C0 E0').ne'
    -- the differential of `g` is onto
    have solve (u₁ u₂ : ℝ) : ∃ w : Plane, fderiv ℝ g y w = (u₁,u₂) := by
      refine ⟨((T*D*c+S^2)*u₁-T*C*σ*u₂,D*σ*u₁+C*c*u₂),?_⟩
      set v : Plane := ((T*D*c+S^2)*u₁-T*C*σ*u₂,D*σ*u₁+C*c*u₂)
      have a := congrArg Prod.fst (proj v)
      have b := congrArg Prod.snd (proj v)
      simp only [v] at a b
      refine Prod.ext ?_ ?_
      · refine mul_left_cancel₀ d0 ?_
        linear_combination (C*c)*a+(T*C*σ)*b-((fderiv ℝ g y v).1-u₁)*det
      · refine mul_left_cancel₀ d0 ?_
        linear_combination (-(D*σ))*a+(T*D*c+S^2)*b-((fderiv ℝ g y v).2-u₂)*det
    obtain ⟨a₁,ha₁⟩ := solve 1 0
    obtain ⟨a₂,ha₂⟩ := solve 0 1
    have q₁ : (T*D*c+S^2)*p₁+D*σ*p₂ = S*(T-D*c) := by
      have a := proj a₁
      have b := gr a₁
      rw [split,ha₁] at b
      rw [ha₁] at a
      rw [← a] at b
      simp at b
      linear_combination -b
    have q₂ : -(T*C*σ)*p₁+C*c*p₂ = S*C*σ := by
      have a := proj a₂
      have b := gr a₂
      rw [split,ha₂] at b
      rw [ha₂] at a
      rw [← a] at b
      simp at b
      linear_combination -b
    set v : Plane := L⁻¹ • (R • (-Real.sin θ,Real.cos θ)) with hv
    set w := fderiv ℝ g y v with hw
    have mv := proj v
    have zc : HasDerivAt (fun θ => g (L⁻¹ • (R • cutNormal θ))) w θ :=
      HasFDerivAt.comp_hasDerivAt (f := fun θ => L⁻¹ • (R • cutNormal θ)) θ dg.hasFDerivAt cn
    have dΨ := (curve_derivs t k zc).2.2.const_mul (L/R)
    refine dΨ.congr_deriv ?_
    have id := exact_identity (k₀ := k.ofLp 0) (k₁ := k.ofLp 1) (sech_sq t) (cosT_sq t z.1) r₃ C0 E0'
      (congrArg Prod.fst mv) (congrArg Prod.snd mv) q₁ q₂
    change L/R*(k.ofLp 0*(T*C*σ*w.1+(T*D*c+S^2)*w.2)+k.ofLp 1*(-(C*c)*w.1+D*σ*w.2)) = _
    rw [← id]
    have gB : planeGrad B univ x = !₂[p₁,p₂] := by
      unfold planeGrad heightJet
      rw [fderivWithin_univ]
    have nq : ‖(!₂[p₁,p₂] : E2)‖^2 = p₁^2+p₂^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp
    unfold fullCentreVectorGraphFlux fullCentreGraphFluxDensity
    rw [gB,nq,circle_inner,circle_inner,PiLp.inner_apply,Fin.sum_univ_two]
    have pos : 0 < Real.sqrt (1+(p₁^2+p₂^2)) := Real.sqrt_pos.mpr (by positivity)
    have v₁ : v.1 = L⁻¹*(R*(-Real.sin θ)) := rfl
    have v₂ : v.2 = L⁻¹*(R*Real.cos θ) := rfl
    rw [v₁,v₂]
    simp
    field_simp
  rw [integral_eq_sub_of_hasDerivAt key (full_integrable hc)]
  simp [Ψ,cutNormal]

open FraserSargentProperEmbedding (HalfCylinder)
open scoped Manifold in
/-- The height over the tangent plane at a full centre, in the scaled coordinates. -/
theorem height_scaled {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (p : HalfCylinder (Real.artanh c)) (z : Plane) :
    height c p (extChartAt (𝓡∂ 2) p p+increment z) = annulusRadius c p.1*catHeight p.1 z := by
  have h := congrArg (fun X : ExteriorAmbient => X.ofLp 2) (InitialError.frame_point hc hc1 p z)
  simp only [PiLp.toLp_apply,Matrix.cons_val] at h
  rw [← h]
  set θ := Real.Angle.toReal p.2 with hθ
  obtain ⟨-,-,h₂⟩ := fullAxes_components hc hc1 p.1 θ ((fullFrame hc hc1 p.1 θ).symm
    (annulusPosition c (p.1+z.1) (θ+z.2)-annulusCylinderPosition c p))
  have e : fullAxes c p.1 θ ((fullFrame hc hc1 p.1 θ).symm
      (annulusPosition c (p.1+z.1) (θ+z.2)-annulusCylinderPosition c p)) = _ :=
    (fullFrame hc hc1 p.1 θ).apply_symm_apply _
  rw [e] at h₂
  rw [← h₂,annulusCylinderPosition_eq_canonical_lift p p,cylinderPoleCoordinates_self]
  have ht := (Real.cosh_pos (p.1:ℝ)).ne'
  have q := Real.sin_sq_add_cos_sq θ
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp [annulusPosition,annulusCoordinates,annulusNormal,annulusRadius,annulusHeight,← hθ,Real.cos_add,Real.sin_add,
    Real.cosh_add,catHeight,cosT,Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination (neckScale c*(Real.cosh p.1-(Real.cosh p.1*Real.cosh z.1+Real.sinh p.1*Real.sinh z.1)*Real.cos z.2))*q

open scoped Manifold in
/-- **The base sheet at a full centre has zero flux** through every cut inside the matching radius, for both translations. -/
theorem matched_base_flux : ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℝ} (_ : 0 < c) (_ : c < 1) (p : HalfCylinder (Real.artanh c))
    {ρ R : ℝ} {B : Plane → ℝ}, 0 < R → R ≤ ρ → ρ/annulusRadius c p.1 ≤ δ →
    (∀ x ∈ closedBall (0:Plane) (2*ρ), B x = height c p (extChartAt (𝓡∂ 2) p p+
      increment (invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16*(ρ/annulusRadius c p.1)))
        ((annulusRadius c p.1)⁻¹ • x)))) →
    ContinuousOn (fun θ => planeGrad B univ (R • cutNormal θ)) fullAngles → ∀ k : E2,
      ∫ θ in -Real.pi..Real.pi, fullCentreVectorGraphFlux (planeGrad B univ (R • cutNormal θ)) k (circleNormal θ) = 0 := by
  obtain ⟨_,δ,_,hδ,H⟩ := physicalRadius_projection_smooth_scaled_inverse 0 (α := (1/2:ℝ)) (by norm_num) (by norm_num)
  refine ⟨min (δ/16) (1/32),by positivity,fun {c} hc hc1 p {ρ R B} hR hRρ hρ hB hC k => ?_⟩
  set L := annulusRadius c p.1
  have hL : 0 < L := annulusRadius_pos hc hc1 _
  have ρ0 : 0 < ρ := hR.trans_le hRρ
  have q0 : 0 < ρ/L := div_pos ρ0 hL
  have q₁ : 16*(ρ/L) ≤ δ := by linarith [hρ.trans (min_le_left _ _)]
  have q₂ : 16*(ρ/L) ≤ 1/2 := by linarith [hρ.trans (min_le_right _ _)]
  obtain ⟨I,-,-⟩ := H p.1 (16*(ρ/L)) (by positivity) q₁
  refine full_base_flux (t := p.1) (L := L) (g := invFunOn (physicalRadiusNormalizedCoordinates p.1) (ball 0 (16*(ρ/L))))
    k hL hR (fun θ _ => ?_) hC
  have nx : ‖R • cutNormal θ‖ ≤ ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
    nlinarith [cutNormal_norm θ,norm_nonneg (cutNormal θ)]
  have ny : L⁻¹ • (R • cutNormal θ) ∈ ball (0:Plane) (16*(ρ/L)/4) := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL)]
    have : L⁻¹*‖R • cutNormal θ‖ ≤ ρ/L := by
      rw [div_eq_inv_mul]
      gcongr
    linarith
  obtain ⟨i₁,i₂,i₃⟩ := I _ ny
  refine ⟨(mem_ball_zero_iff.mp i₁).le.trans q₂,i₃.differentiableAt (by simp),?_,?_⟩
  · filter_upwards [isOpen_ball.mem_nhds ny] with y hy
    exact (I y hy).2.1
  · have : R • cutNormal θ ∈ ball (0:Plane) (2*ρ) := by rw [mem_ball_zero_iff]; linarith
    filter_upwards [isOpen_ball.mem_nhds this] with x hx
    rw [hB x (ball_subset_closedBall hx),height_scaled hc hc1 p]

end SteklovLean.Realization.Flux

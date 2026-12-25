module

public import SteklovLean.Realization.Finite.AnnulusGraphTraceTransfer
public import SteklovLean.Realization.Finite.ConformalGraphTrace

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The mean curvature of a parametrized surface and of its graph

The trace of the second form does not depend on the parametrization. Consequently the mean
curvature of a graph, in Euclidean space or in the sphere chart, is the trace `jetTrace` of any
parametrization of the same surface at the corresponding parameter.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

namespace ConformalArith

/-- If the vectors `p`, `r` are orthonormal up to the factor `g` for the form `(E,F,G)`, then
`p pᵀ + r rᵀ` is `g` times the inverse form. -/
theorem gram {E F G p₁ p₂ r₁ r₂ g : ℝ} (hg : g ≠ 0)
    (a : E*p₁^2+2*F*(p₁*p₂)+G*p₂^2 = g) (b : E*r₁^2+2*F*(r₁*r₂)+G*r₂^2 = g)
    (m : E*(p₁*r₁)+F*(p₁*r₂+p₂*r₁)+G*(p₂*r₂) = 0) :
    (p₁^2+r₁^2)*(E*G-F^2) = g*G ∧ (p₂^2+r₂^2)*(E*G-F^2) = g*E ∧
      (p₁*p₂+r₁*r₂)*(E*G-F^2) = -(g*F) := by
  have d : (E*G-F^2)*(p₁*r₂-p₂*r₁)^2 = g^2 := by
    linear_combination (E*r₁^2+2*F*(r₁*r₂)+G*r₂^2)*a + g*b -
      (E*(p₁*r₁)+F*(p₁*r₂+p₂*r₁)+G*(p₂*r₂))*m
  have hD : p₁*r₂-p₂*r₁ ≠ 0 := by
    intro h
    rw [h] at d
    exact pow_ne_zero 2 hg (by linarith)
  have c1 : (p₁^2+r₁^2)*E+(p₁*p₂+r₁*r₂)*F = g := mul_left_cancel₀ hD <| by
    linear_combination r₂*(p₁*a+r₁*m)-p₂*(p₁*m+r₁*b)
  have c2 : (p₁^2+r₁^2)*F+(p₁*p₂+r₁*r₂)*G = 0 := mul_left_cancel₀ hD <| by
    linear_combination p₁*(p₁*m+r₁*b)-r₁*(p₁*a+r₁*m)
  have c3 : (p₁*p₂+r₁*r₂)*E+(p₂^2+r₂^2)*F = 0 := mul_left_cancel₀ hD <| by
    linear_combination r₂*(p₂*a+r₂*m)-p₂*(p₂*m+r₂*b)
  have c4 : (p₁*p₂+r₁*r₂)*F+(p₂^2+r₂^2)*G = g := mul_left_cancel₀ hD <| by
    linear_combination p₁*(p₂*m+r₂*b)-r₁*(p₂*a+r₂*m)
  exact ⟨by linear_combination G*c1-F*c2,by linear_combination E*c4-F*c3,
    by linear_combination G*c3-F*c4⟩

end ConformalArith

/-- The trace of the second form in an orthogonal frame of equal lengths, computed in another
parametrization. -/
theorem trace_reparam {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Plane → E} {q : V → Plane} {z a b : V} {N : E}
    {g : ℝ} (hP : ContDiffAt ℝ 2 P (q z)) (hq : ContDiffAt ℝ 2 q z) (hg : g ≠ 0)
    (hd : ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (1,0)⟫*⟪fderiv ℝ P (q z) (0,1),fderiv ℝ P (q z) (0,1)⟫-
      ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (0,1)⟫^2 ≠ 0)
    (hab : ⟪fderiv ℝ (P ∘ q) z a,fderiv ℝ (P ∘ q) z b⟫ = 0)
    (haa : ⟪fderiv ℝ (P ∘ q) z a,fderiv ℝ (P ∘ q) z a⟫ = g)
    (hbb : ⟪fderiv ℝ (P ∘ q) z b,fderiv ℝ (P ∘ q) z b⟫ = g)
    (hN : ∀ v, ⟪N,fderiv ℝ P (q z) v⟫ = 0) :
    ⟪N,fderiv ℝ (fderiv ℝ (P ∘ q)) z a a⟫ + ⟪N,fderiv ℝ (fderiv ℝ (P ∘ q)) z b b⟫ =
      g*traceForm ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (1,0)⟫
        ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (0,1)⟫
        ⟪fderiv ℝ P (q z) (0,1),fderiv ℝ P (q z) (0,1)⟫
        ⟪N,fderiv ℝ (fderiv ℝ P) (q z) (1,0) (1,0)⟫ ⟪N,fderiv ℝ (fderiv ℝ P) (q z) (0,1) (0,1)⟫
        ⟪N,fderiv ℝ (fderiv ℝ P) (q z) (1,0) (0,1)⟫ := by
  have ch (v : V) : fderiv ℝ (P ∘ q) z v = fderiv ℝ P (q z) (fderiv ℝ q z v) := by
    rw [fderiv_comp z (hP.differentiableAt (by simp)) (hq.differentiableAt (by simp))]
    rfl
  have sp (u : Plane) : u = u.1 • ((1,0) : Plane) + u.2 • ((0,1) : Plane) := by ext <;> simp
  have me (u v : Plane) : ⟪fderiv ℝ P (q z) u,fderiv ℝ P (q z) v⟫ =
      ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (1,0)⟫*(u.1*v.1)+
      ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (0,1)⟫*(u.1*v.2+u.2*v.1)+
      ⟪fderiv ℝ P (q z) (0,1),fderiv ℝ P (q z) (0,1)⟫*(u.2*v.2) := by
    conv_lhs => rw [sp u,sp v]
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm (fderiv ℝ P (q z) (1,0)) (fderiv ℝ P (q z) (0,1))]
    ring
  rw [ch a,ch b,me] at hab
  rw [ch a,me] at haa
  rw [ch b,me] at hbb
  rw [second_comp hP hq,second_comp hP hq,inner_add_right,inner_add_right,hN,hN]
  set p := fderiv ℝ q z a
  set r := fderiv ℝ q z b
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
  obtain ⟨g1,g2,g3⟩ := ConformalArith.gram
    (E := ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (1,0)⟫)
    (F := ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (0,1)⟫)
    (G := ⟪fderiv ℝ P (q z) (0,1),fderiv ℝ P (q z) (0,1)⟫)
    (p₁ := p.1) (p₂ := p.2) (r₁ := r.1) (r₂ := r.2) hg (by linear_combination haa)
    (by linear_combination hbb) (by linear_combination hab)
  rw [quad p,quad r]
  unfold traceForm
  rw [mul_div_assoc',eq_div_iff hd]
  linear_combination ⟪N,fderiv ℝ (fderiv ℝ P) (q z) (1,0) (1,0)⟫*g1 +
    ⟪N,fderiv ℝ (fderiv ℝ P) (q z) (0,1) (0,1)⟫*g2 +
    2*⟪N,fderiv ℝ (fderiv ℝ P) (q z) (1,0) (0,1)⟫*g3

/-- In space the unit normal is determined by its sign against the reference vector. -/
theorem oriented_unique {j : SurfaceJet} {N : ExteriorAmbient} (hn : ‖N‖ = 1)
    (hu : ⟪N,j.2.1⟫ = 0) (hv : ⟪N,j.2.2.1⟫ = 0) (hp : 0 < ⟪j.1,N⟫) (hd : 0 < detJet j) :
    oriented j = N := by
  obtain ⟨n,u,v,rest⟩ := j
  simp only at hu hv hp
  have hD : 0 < ⟪u,u⟫*⟪v,v⟫-⟪u,v⟫^2 := hd
  have uu : 0 < ⟪u,u⟫ := by
    rcases (real_inner_self_nonneg (x := u)).lt_or_eq with h | h
    · exact h
    · rw [← h] at hD
      nlinarith [sq_nonneg ⟪u,v⟫]
  have nn : ⟪N,N⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  let w := ⟪u,u⟫ • v-⟪u,v⟫ • u
  have wu : ⟪w,u⟫ = 0 := by
    simp only [w,inner_sub_left,real_inner_smul_left,real_inner_comm u v]
    ring
  have Nw : ⟪N,w⟫ = 0 := by
    simp only [w,inner_sub_right,real_inner_smul_right,hu,hv]
    ring
  have wN : ⟪w,N⟫ = 0 := by rw [real_inner_comm]; exact Nw
  have ww : ⟪w,w⟫ = ⟪u,u⟫*(⟪u,u⟫*⟪v,v⟫-⟪u,v⟫^2) := by
    simp only [w,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm u v]
    ring
  have wp : 0 < ⟪w,w⟫ := by rw [ww]; positivity
  have nu : ‖u‖ ≠ 0 := by
    intro h
    rw [real_inner_self_eq_norm_sq,h] at uu
    norm_num at uu
  have nw : ‖w‖ ≠ 0 := by
    intro h
    rw [real_inner_self_eq_norm_sq,h] at wp
    norm_num at wp
  let e : Fin 3 → ExteriorAmbient := ![‖u‖⁻¹ • u,‖w‖⁻¹ • w,N]
  have uw : ⟪u,w⟫ = 0 := by rw [real_inner_comm]; exact wu
  have uN : ⟪u,N⟫ = 0 := by rw [real_inner_comm]; exact hu
  have one {x : ExteriorAmbient} (h : ‖x‖ ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ h]
  have o1 := one nu
  have o2 := one nw
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e,real_inner_smul_left,real_inner_smul_right,wu,wN,uw,uN,hu,Nw,hn,o1,o2]
  let b := (basisOfOrthonormalOfCardEqFinrank he (by simp)).toOrthonormalBasis (by simpa using he)
  have hb (i) : b i = e i := by simp [b]
  let D := detJet (n,u,v,rest)
  have hD' : D = ⟪u,u⟫*⟪v,v⟫-⟪u,v⟫^2 := rfl
  have pr : projected (n,u,v,rest) = (D*⟪n,N⟫) • N := by
    let x := projected (n,u,v,rest)-(D*⟪n,N⟫) • N
    have xe : x = D • n-(⟪v,v⟫*⟪n,u⟫-⟪u,v⟫*⟪n,v⟫) • u-(⟪u,u⟫*⟪n,v⟫-⟪u,v⟫*⟪n,u⟫) • v-
        (D*⟪n,N⟫) • N := rfl
    have xu : ⟪x,u⟫ = 0 := by
      rw [xe]
      simp only [inner_sub_left,real_inner_smul_left,hu,real_inner_comm u v,hD']
      ring
    have xv : ⟪x,v⟫ = 0 := by
      rw [xe]
      simp only [inner_sub_left,real_inner_smul_left,hv,hD']
      ring
    have xN : ⟪x,N⟫ = 0 := by
      rw [xe]
      simp only [inner_sub_left,real_inner_smul_left,uN,nn,real_inner_comm N v,hv]
      ring
    have xw : ⟪x,w⟫ = 0 := by
      simp only [w,inner_sub_right,real_inner_smul_right,xu,xv]
      ring
    have h := b.sum_repr x
    have z : x = 0 := by
      rw [← h]
      apply Finset.sum_eq_zero
      intro i _
      rw [b.repr_apply_apply,hb,real_inner_comm]
      fin_cases i <;> simp [e,real_inner_smul_right,xu,xw,xN]
    exact sub_eq_zero.mp z
  have pos : 0 < D*⟪n,N⟫ := mul_pos hd hp
  unfold oriented
  rw [pr,norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos pos,smul_smul,inv_mul_cancel₀ pos.ne',
    one_smul]

/-- The trace `jetTrace` of a parametrization, computed in a frame of a reparametrization. -/
theorem jetTrace_reparam {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Plane → ExteriorAmbient} {q : V → Plane} {z a b : V} {n N : ExteriorAmbient}
    {g : ℝ} (hP : ContDiffAt ℝ 2 P (q z)) (hq : ContDiffAt ℝ 2 q z) (hg : 0 < g)
    (hd : 0 < detJet (jet n P (q z).1 (q z).2 1))
    (hab : ⟪fderiv ℝ (P ∘ q) z a,fderiv ℝ (P ∘ q) z b⟫ = 0)
    (haa : ⟪fderiv ℝ (P ∘ q) z a,fderiv ℝ (P ∘ q) z a⟫ = g)
    (hbb : ⟪fderiv ℝ (P ∘ q) z b,fderiv ℝ (P ∘ q) z b⟫ = g)
    (hn : ‖N‖ = 1) (hN : ∀ v, ⟪N,fderiv ℝ (P ∘ q) z v⟫ = 0) (hs : 0 < ⟪n,N⟫) :
    ⟪N,fderiv ℝ (fderiv ℝ (P ∘ q)) z a a⟫ + ⟪N,fderiv ℝ (fderiv ℝ (P ∘ q)) z b b⟫ =
      g*jetTrace (jet n P (q z).1 (q z).2 1) := by
  have ch (v : V) : fderiv ℝ (P ∘ q) z v = fderiv ℝ P (q z) (fderiv ℝ q z v) := by
    rw [fderiv_comp z (hP.differentiableAt (by simp)) (hq.differentiableAt (by simp))]
    rfl
  have je := jet_eq (t := (q z).1) (θ := (q z).2) hP n 1
  rw [je] at hd ⊢
  have hd' : 0 < ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (1,0)⟫*
      ⟪fderiv ℝ P (q z) (0,1),fderiv ℝ P (q z) (0,1)⟫-
      ⟪fderiv ℝ P (q z) (1,0),fderiv ℝ P (q z) (0,1)⟫^2 := hd
  -- the derivative of the parameter change is onto
  have sp (u : Plane) : u = u.1 • ((1,0) : Plane) + u.2 • ((0,1) : Plane) := by ext <;> simp
  have onto : ∀ w, ⟪N,fderiv ℝ P (q z) w⟫ = 0 := by
    set p := fderiv ℝ q z a with hp
    set r := fderiv ℝ q z b with hr
    have n1 := hN a
    have n2 := hN b
    rw [ch] at n1 n2
    rw [← hp] at n1
    rw [← hr] at n2
    have exp (u : Plane) : ⟪N,fderiv ℝ P (q z) u⟫ =
        u.1*⟪N,fderiv ℝ P (q z) (1,0)⟫+u.2*⟪N,fderiv ℝ P (q z) (0,1)⟫ := by
      conv_lhs => rw [sp u]
      simp only [map_add,map_smul,inner_add_right,real_inner_smul_right]
    rw [exp] at n1 n2
    have hD : p.1*r.2-p.2*r.1 ≠ 0 := by
      intro h
      have lin : r.2 • fderiv ℝ (P ∘ q) z a = p.2 • fderiv ℝ (P ∘ q) z b := by
        have e : r.2 • p = p.2 • r := by
          ext <;> simp <;> first | ring1 | linear_combination h | linear_combination -h
        rw [ch a,ch b]
        exact (map_smul _ _ _).symm.trans ((congrArg _ e).trans (map_smul _ _ _))
      have lin' : r.1 • fderiv ℝ (P ∘ q) z a = p.1 • fderiv ℝ (P ∘ q) z b := by
        have e : r.1 • p = p.1 • r := by
          ext <;> simp <;> first | ring1 | linear_combination h | linear_combination -h
        rw [ch a,ch b]
        exact (map_smul _ _ _).symm.trans ((congrArg _ e).trans (map_smul _ _ _))
      have t1 := congrArg (fun x => ⟪fderiv ℝ (P ∘ q) z b,x⟫) lin
      have t2 := congrArg (fun x => ⟪fderiv ℝ (P ∘ q) z b,x⟫) lin'
      have hba : ⟪fderiv ℝ (P ∘ q) z b,fderiv ℝ (P ∘ q) z a⟫ = 0 := by rw [real_inner_comm]; exact hab
      simp only [real_inner_smul_right,hba,hbb,mul_zero] at t1 t2
      have p0 : p = 0 := Prod.ext ((mul_eq_zero.mp t2.symm).resolve_right hg.ne')
        ((mul_eq_zero.mp t1.symm).resolve_right hg.ne')
      rw [ch a,← hp,p0,map_zero,inner_zero_left] at haa
      exact hg.ne haa
    have x0 : ⟪N,fderiv ℝ P (q z) (1,0)⟫ = 0 :=
      mul_left_cancel₀ hD (by linear_combination r.2*n1-p.2*n2)
    have y0 : ⟪N,fderiv ℝ P (q z) (0,1)⟫ = 0 :=
      mul_left_cancel₀ hD (by linear_combination p.1*n2-r.1*n1)
    intro w
    rw [exp,x0,y0]
    ring
  have or : oriented (linearJet n 1 (fderiv ℝ P (q z)) (fderiv ℝ (fderiv ℝ P) (q z))) = N :=
    oriented_unique hn (onto _) (onto _) hs hd
  rw [trace_reparam hP hq hg.ne' hd'.ne' hab haa hbb onto]
  unfold jetTrace
  simp only [or]
  simp [linearJet]

/-- **Euclidean graphs.** The mean curvature of a graph is the trace of any parametrization `P` of
the same surface, oriented by a vector `n` on the upper side. -/
theorem graph_trace_euclidean {P : Plane → ExteriorAmbient} {f : ℂ → ℝ} {q : ℂ → Plane} {s : Set ℂ}
    {z : ℂ} {n : ExteriorAmbient} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hz : z ∈ s)
    (hP : ContDiffAt ℝ 2 P (q z)) (hq : ContDiffAt ℝ 2 q z)
    (eq : horizontalEndGraphPoint f =ᶠ[𝓝 z] P ∘ q)
    (hd : 0 < detJet (jet n P (q z).1 (q z).2 1))
    (hn : 0 < ⟪n,heightGraphUnitNormal (fderiv ℝ f z)⟫) :
    heightGraphMeanCurvatureTrace f z = jetTrace (jet n P (q z).1 (q z).2 1) := by
  rw [← horizontalEndGraphPoint_normalized_trace hs hf hz]
  set D := fderiv ℝ f z with hD
  have hfd : DifferentiableAt ℝ f z := (hf.contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
  have dX : fderiv ℝ (P ∘ q) z = heightGraphDifferential D := by
    rw [← eq.fderiv_eq]
    exact (horizontalEndGraphPoint_hasFDerivAt hfd).fderiv
  have ortho := graphMetricNormalizingEquiv_orthonormal D
  have aa := orthonormal_iff_ite.mp ortho 0 0
  have bb := orthonormal_iff_ite.mp ortho 1 1
  have ab := orthonormal_iff_ite.mp ortho 0 1
  simp only [if_true,Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero,Matrix.cons_val_one] at aa bb ab
  rw [(eq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ),← one_mul (jetTrace _)]
  refine jetTrace_reparam hP hq one_pos hd ?_ ?_ ?_ (heightGraphUnitNormal_unit D) (fun v => ?_) hn
  · rw [dX]
    simpa using ab
  · rw [dX]
    exact aa
  · rw [dX]
    exact bb
  · rw [dX]
    have h := heightGraphUnitNormal_orthogonal_actual_derivative hfd v
    rwa [(horizontalEndGraphPoint_hasFDerivAt hfd).fderiv] at h

/-- **Graphs in the sphere chart.** The Euclidean mean curvature of the image of a graph under the
sphere chart is the trace of any parametrization `P` of this image, oriented by a vector `n` on the
side of the image of the upper normal. -/
theorem graph_trace_sphere {P : Plane → ExteriorAmbient} {f : ℂ → ℝ} {q : ℂ → Plane}
    {z : ℂ} {n : ExteriorAmbient} (hf : ContDiffAt ℝ 2 f z)
    (hP : ContDiffAt ℝ 2 P (q z)) (hq : ContDiffAt ℝ 2 q z)
    (hd : 0 < sphereChartDenom (horizontalEndGraphPoint f z))
    (eq : sphereChart ∘ horizontalEndGraphPoint f =ᶠ[𝓝 z] P ∘ q)
    (hg : 0 < detJet (jet n P (q z).1 (q z).2 1))
    (hn : 0 < ⟪n,fderiv ℝ sphereChart (horizontalEndGraphPoint f z)
      (heightGraphUnitNormal (fderiv ℝ f z))⟫) :
    articleSphereChartGraphEuclideanTrace f z = jetTrace (jet n P (q z).1 (q z).2 1) := by
  set Y := horizontalEndGraphPoint f z with hY
  set D := fderiv ℝ f z with hD
  set d := sphereChartDenom Y with hdd
  let a := graphMetricNormalizingEquiv D 1
  let b := graphMetricNormalizingEquiv D Complex.I
  let N := d • fderiv ℝ sphereChart Y (heightGraphUnitNormal D)
  have hfd := hf.differentiableAt (by simp)
  have dY := horizontalEndGraphPoint_hasFDerivAt hfd
  have dX : fderiv ℝ (P ∘ q) z = (fderiv ℝ sphereChart Y).comp (heightGraphDifferential D) := by
    rw [← eq.fderiv_eq]
    exact (((sphereChart_contDiffAt_of_denom_ne Y hd.ne').differentiableAt (by simp)).hasFDerivAt.comp z
      dY).fderiv
  have ortho := graphMetricNormalizingEquiv_orthonormal D
  have g (u v : ℂ) : ⟪fderiv ℝ (P ∘ q) z u,fderiv ℝ (P ∘ q) z v⟫ =
      ⟪heightGraphDifferential D u,heightGraphDifferential D v⟫/d^2 := by
    rw [dX]
    exact sphereChart_fderiv_inner Y _ _ hd.ne'
  have aa : ⟪heightGraphDifferential D a,heightGraphDifferential D a⟫ = 1 := by
    simpa [a] using (orthonormal_iff_ite.mp ortho 0 0)
  have bb : ⟪heightGraphDifferential D b,heightGraphDifferential D b⟫ = 1 := by
    simpa [b] using (orthonormal_iff_ite.mp ortho 1 1)
  have ab : ⟪heightGraphDifferential D a,heightGraphDifferential D b⟫ = 0 := by
    simpa [a,b] using (orthonormal_iff_ite.mp ortho 0 1)
  have hN : ‖N‖ = 1 := by
    have h := sphereChart_fderiv_inner Y (heightGraphUnitNormal D) (heightGraphUnitNormal D) hd.ne'
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,heightGraphUnitNormal_unit,one_pow] at h
    have k : ‖N‖^2 = 1 := by
      unfold N
      rw [norm_smul,mul_pow,h,Real.norm_eq_abs,sq_abs]
      exact mul_one_div_cancel (pow_ne_zero 2 hd.ne')
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp k
  have main := jetTrace_reparam (P := P) (q := q) (z := z) (a := a) (b := b) (n := n) (N := N)
    (g := 1/d^2) hP hq (by positivity) hg (by rw [g,ab,zero_div]) (by rw [g,aa]) (by rw [g,bb]) hN
    (fun v => by
      rw [dX]
      change ⟪d • fderiv ℝ sphereChart Y _,fderiv ℝ sphereChart Y _⟫ = 0
      rw [real_inner_smul_left]
      refine mul_eq_zero_of_right _ ((sphereChart_fderiv_inner Y _ _ hd.ne').trans ?_)
      have h : ⟪heightGraphUnitNormal D,heightGraphDifferential D v⟫ = 0 := by
        have k := heightGraphUnitNormal_orthogonal_actual_derivative hfd v
        rwa [dY.fderiv] at k
      exact (congrArg (· / d^2) h).trans (zero_div _))
    (by unfold N; rw [real_inner_smul_right]; exact mul_pos hd hn)
  have e2 := (eq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  unfold articleSphereChartGraphEuclideanTrace
  simp only [← hY,← hD,← hdd]
  rw [e2]
  change ⟪N,d^2 • _⟫+⟪N,d^2 • _⟫ = _
  rw [real_inner_smul_right,real_inner_smul_right,← mul_add,main,← mul_assoc,
    mul_one_div_cancel (pow_ne_zero 2 hd.ne'),one_mul]

end SteklovLean.Realization.Finite.InitialError

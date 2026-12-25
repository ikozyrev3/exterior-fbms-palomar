module

public import SteklovLean.Realization.Finite.AnnulusGraphJacobiHolder
public import SteklovLean.Realization.Finite.MeanTraceInvariance

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# First variation of the mean curvature of the annulus

For every smooth deformation of the annulus whose normal speed is a Jacobi field, the trace of the
second form is stationary. The deformation is arbitrary: normal graphs, exponential graphs and
vertical graphs in the sphere chart are all covered.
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

/-- The derivative in the parameter commutes with the derivative in the plane. -/
theorem fderiv_family {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ × Plane → G}
    {p : Plane} (hF : ContDiffAt ℝ 2 F (0,p)) :
    HasDerivAt (fun s => fderiv ℝ (fun y => F (s,y)) p)
      (fderiv ℝ (fun y => fderiv ℝ F (0,y) (1,0)) p) 0 := by
  let i : Plane →L[ℝ] ℝ × Plane := ContinuousLinearMap.inr ℝ ℝ Plane
  have dF : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (0,p)) (0,p) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have line : HasDerivAt (fun s : ℝ => ((s,p) : ℝ × Plane)) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have ev : (fun s => fderiv ℝ (fun y => F (s,y)) p) =ᶠ[𝓝 0] fun s => (fderiv ℝ F (s,p)).comp i := by
    filter_upwards [line.continuousAt.eventually (hF.eventually (by simp))] with s hs
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp p
      ((hasFDerivAt_const s p).prodMk (hasFDerivAt_id p))).fderiv
  have h1 := ((dF.comp_hasDerivAt (0:ℝ) line).clm_comp (hasDerivAt_const (0:ℝ) i)).congr_of_eventuallyEq ev
  have slice : HasFDerivAt (fun y : Plane => ((0,y) : ℝ × Plane)) i p :=
    (hasFDerivAt_const (0:ℝ) p).prodMk (hasFDerivAt_id p)
  have h2 := ((dF.comp p slice).clm_apply (hasFDerivAt_const ((1,0) : ℝ × Plane) p)).fderiv
  refine h1.congr_deriv ?_
  change _ = fderiv ℝ (fun y => fderiv ℝ F (0,y) (1,0)) p
  refine Eq.trans ?_ h2.symm
  ext v
  · simpa [i] using (hF.isSymmSndFDerivAt (by simp)) (1,0) (0,(1,0))
  · simpa [i] using (hF.isSymmSndFDerivAt (by simp)) (1,0) (0,(0,1))

/-- The jet of a family of surfaces is differentiable in the parameter, and its derivative is the
jet of the velocity. -/
theorem jet_family {Y : ℝ × Plane → ExteriorAmbient} {p : Plane} (hY : ContDiffAt ℝ 3 Y (0,p))
    (n : ExteriorAmbient) :
    HasDerivAt (fun s => jet n (fun y => Y (s,y)) p.1 p.2 1)
      (jet 0 (fun y => fderiv ℝ Y (0,y) (1,0)) p.1 p.2 1) 0 := by
  let i : Plane →L[ℝ] ℝ × Plane := ContinuousLinearMap.inr ℝ ℝ Plane
  let Z : ℝ × Plane → Plane →L[ℝ] ExteriorAmbient := fun z => (fderiv ℝ Y z).comp i
  have hD : ContDiffAt ℝ 2 (fderiv ℝ Y) (0,p) := hY.fderiv_right (by norm_num)
  have hZ : ContDiffAt ℝ 2 Z (0,p) := hD.clm_comp contDiffAt_const
  have slice (s : ℝ) (y : Plane) : HasFDerivAt (fun y : Plane => ((s,y) : ℝ × Plane)) i y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  have near := hY.eventually (by simp)
  have eZ {z : ℝ × Plane} (hz : ContDiffAt ℝ 3 Y z) : fderiv ℝ (fun y => Y (z.1,y)) z.2 = Z z :=
    ((hz.differentiableAt (by simp)).hasFDerivAt.comp z.2 (slice z.1 z.2)).fderiv
  have line : ContinuousAt (fun s : ℝ => ((s,p) : ℝ × Plane)) 0 := by fun_prop
  have cs (s : ℝ) (y : Plane) : ContinuousAt (fun y : Plane => ((s,y) : ℝ × Plane)) y := by fun_prop
  have h1 : HasDerivAt (fun s => fderiv ℝ (fun y => Y (s,y)) p) _ 0 := fderiv_family (hY.of_le (by norm_num))
  have h2 := fderiv_family hZ
  have e2 : (fun s => fderiv ℝ (fderiv ℝ (fun y => Y (s,y))) p) =ᶠ[𝓝 0]
      fun s => fderiv ℝ (fun y => Z (s,y)) p := by
    filter_upwards [line.eventually near.eventually_nhds] with s hs
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(cs s p).eventually hs] with y hy using eZ hy
  let V : Plane → ExteriorAmbient := fun y => fderiv ℝ Y (0,y) (1,0)
  have e3 : (fun y => fderiv ℝ Z (0,y) (1,0)) =ᶠ[𝓝 p] fderiv ℝ V := by
    filter_upwards [(cs 0 p).eventually near.eventually_nhds] with y hy
    have a := fderiv_family (hy.self_of_nhds.of_le (by norm_num) : ContDiffAt ℝ 2 Y (0,y))
    have ly : ContinuousAt (fun s : ℝ => ((s,y) : ℝ × Plane)) 0 := by fun_prop
    have b : HasDerivAt (fun s => Z (s,y)) (fderiv ℝ Z (0,y) (1,0)) 0 := by
      have dZ : DifferentiableAt ℝ Z (0,y) :=
        ((hy.self_of_nhds.fderiv_right (m := 2) (by norm_num)).clm_comp contDiffAt_const).differentiableAt
          (by simp)
      have l2 : HasDerivAt (fun s : ℝ => ((s,y) : ℝ × Plane)) (1,0) 0 :=
        (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
      exact dZ.hasFDerivAt.comp_hasDerivAt (0:ℝ) l2
    refine b.unique (a.congr_of_eventuallyEq ?_)
    filter_upwards [ly.eventually hy] with s hs using (eZ hs).symm
  rw [e3.fderiv_eq] at h2
  replace h2 := h2.congr_of_eventuallyEq e2
  have sY (s : ℝ) (hs : ContDiffAt ℝ 3 Y (s,p)) : ContDiffAt ℝ 2 (fun y => Y (s,y)) (p.1,p.2) :=
    (ContDiffAt.comp (g := Y) (f := fun y : Plane => ((s,y) : ℝ × Plane)) p hs (by fun_prop)).of_le
      (by norm_num)
  have sV : ContDiffAt ℝ 2 V (p.1,p.2) :=
    (ContDiffAt.comp (g := fderiv ℝ Y) (f := fun y : Plane => ((0,y) : ℝ × Plane)) p hD
      (by fun_prop)).clm_apply contDiffAt_const
  rw [jet_eq sV]
  have ev : (fun s => jet n (fun y => Y (s,y)) p.1 p.2 1) =ᶠ[𝓝 0] fun s => linearJet n 1
      (fderiv ℝ (fun y => Y (s,y)) p) (fderiv ℝ (fderiv ℝ (fun y => Y (s,y))) p) := by
    filter_upwards [line.eventually near] with s hs
    exact jet_eq (sY s hs) n 1
  refine HasDerivAt.congr_of_eventuallyEq ?_ ev
  have a (v : Plane) := h1.clm_apply (hasDerivAt_const (0:ℝ) v)
  have b (v w : Plane) := (h2.clm_apply (hasDerivAt_const (0:ℝ) v)).clm_apply (hasDerivAt_const (0:ℝ) w)
  simp only [map_zero,add_zero] at a b
  unfold linearJet
  simp only [one_smul]
  exact (hasDerivAt_const _ _).prodMk ((a _).prodMk ((a _).prodMk ((b _ _).prodMk ((b _ _).prodMk (b _ _)))))

/-- A reparametrized conformal harmonic surface has zero trace in its own coordinates. -/
theorem trace_comp_zero {P : Plane → ExteriorAmbient} {q : Plane → Plane} {p : Plane}
    {n : ExteriorAmbient} {l : ℝ} (hP : ContDiffAt ℝ 2 P (q p)) (hq : ContDiffAt ℝ 2 q p)
    (harm : fderiv ℝ (fderiv ℝ P) (q p) (1,0) (1,0) + fderiv ℝ (fderiv ℝ P) (q p) (0,1) (0,1) = 0)
    (conf : ∀ u v : Plane, ⟪fderiv ℝ P (q p) u,fderiv ℝ P (q p) v⟫ = l*(u.1*v.1+u.2*v.2))
    (hd : 0 < detJet (jet n (P ∘ q) p.1 p.2 1)) (hn : projected (jet n (P ∘ q) p.1 p.2 1) ≠ 0) :
    jetTrace (jet n (P ∘ q) p.1 p.2 1) = 0 := by
  have hX : ContDiffAt ℝ 2 (P ∘ q) p := hP.comp p hq
  have je := jet_eq (t := p.1) (θ := p.2) hX n 1
  obtain ⟨_,n1,n2⟩ := oriented_normal hn
  rw [je] at hd n1 n2 ⊢
  set A := fderiv ℝ (P ∘ q) p with hA
  set N := oriented (linearJet n 1 A (fderiv ℝ (fderiv ℝ (P ∘ q)) p)) with hNdef
  set E := ⟪A (1,0),A (1,0)⟫ with hE
  set H := ⟪A (1,0),A (0,1)⟫ with hH
  set G := ⟪A (0,1),A (0,1)⟫ with hG
  have hD : 0 < E*G-H^2 := hd
  have E0 : 0 < E := by
    rcases (real_inner_self_nonneg (x := A (1,0))).lt_or_eq with h | h
    · exact h
    · have : E = 0 := h.symm
      rw [this] at hD
      nlinarith [sq_nonneg H]
  have sp (u : Plane) : u = u.1 • ((1,0) : Plane) + u.2 • ((0,1) : Plane) := by ext <;> simp
  have me (u v : Plane) : ⟪A u,A v⟫ = E*(u.1*v.1)+H*(u.1*v.2+u.2*v.1)+G*(u.2*v.2) := by
    conv_lhs => rw [sp u,sp v]
    simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm (A (1,0)) (A (0,1)),hE,hH,hG]
    ring
  have NN (v : Plane) : ⟪N,A v⟫ = 0 := by
    conv_lhs => rw [sp v]
    rw [map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    have h1 : ⟪N,A (1,0)⟫ = 0 := n1
    have h2 : ⟪N,A (0,1)⟫ = 0 := n2
    rw [h1,h2]
    ring
  let w := (Real.sqrt (E*G-H^2))⁻¹
  have hw : w^2*(E*G-H^2) = 1 := by
    unfold w
    rw [inv_pow,Real.sq_sqrt hD.le,inv_mul_cancel₀ hD.ne']
  let a : Plane := (1,0)
  let b : Plane := (-(w*H),w*E)
  have aa : ⟪A a,A a⟫ = E := by rw [me]; simp [a]
  have ab : ⟪A a,A b⟫ = 0 := by rw [me]; simp only [a,b]; ring
  have bb : ⟪A b,A b⟫ = E := by rw [me]; simp only [b]; linear_combination E*hw
  have z := conformal_trace (P := P) (q := q) (z := p) (a := a) (b := b) (N := N) hP hq harm conf
    ab (aa.trans bb.symm) (aa.trans_ne E0.ne') NN
  have id' : (P ∘ q) ∘ (id : Plane → Plane) = P ∘ q := rfl
  have t := trace_reparam (P := P ∘ q) (q := (id : Plane → Plane)) (z := p) (a := a) (b := b) (N := N)
    (g := E) hX contDiffAt_id E0.ne' hD.ne' ab aa bb NN
  rw [id',z] at t
  have t' := (mul_eq_zero.mp t.symm).resolve_left E0.ne'
  unfold jetTrace
  rw [← hNdef]
  simpa [linearJet] using t'

/-- Expansion of a vector in an orthogonal frame of a surface. -/
theorem frame_expand {T A N : ExteriorAmbient} {g : ℝ} (hg : 0 < g) (tt : ⟪T,T⟫ = g)
    (aa : ⟪A,A⟫ = g) (ta : ⟪T,A⟫ = 0) (nt : ⟪N,T⟫ = 0) (na : ⟪N,A⟫ = 0) (nn : ⟪N,N⟫ = 1)
    (V : ExteriorAmbient) : V = ⟪V,N⟫ • N+((⟪V,T⟫/g) • T+(⟪V,A⟫/g) • A) := by
  let w := (Real.sqrt g)⁻¹
  have hw : w*w*g = 1 := by
    unfold w
    rw [← mul_inv,Real.mul_self_sqrt hg.le,inv_mul_cancel₀ hg.ne']
  let e : Fin 3 → ExteriorAmbient := ![w • T,w • A,N]
  have tn : ⟪T,N⟫ = 0 := by rw [real_inner_comm]; exact nt
  have an : ⟪A,N⟫ = 0 := by rw [real_inner_comm]; exact na
  have at' : ⟪A,T⟫ = 0 := by rw [real_inner_comm]; exact ta
  have one {x : ExteriorAmbient} (h : ⟪x,x⟫ = 1) : ‖x‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have o1 : ‖w • T‖ = 1 := one (by
    rw [real_inner_smul_left,real_inner_smul_right,tt]; linear_combination hw)
  have o2 : ‖w • A‖ = 1 := one (by
    rw [real_inner_smul_left,real_inner_smul_right,aa]; linear_combination hw)
  have o3 : ‖N‖ = 1 := one nn
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e,real_inner_smul_left,real_inner_smul_right,ta,nt,na,tn,an,at',o1,o2,o3]
  let b := (basisOfOrthonormalOfCardEqFinrank he (by simp)).toOrthonormalBasis (by simpa using he)
  have hb (i) : b i = e i := by simp [b]
  have h := b.sum_repr V
  simp only [b.repr_apply_apply,hb,Fin.sum_univ_three] at h
  have k (x : ExteriorAmbient) : ⟪w • x,V⟫ • w • x = (⟪V,x⟫/g) • x := by
    rw [real_inner_smul_left,smul_smul,real_inner_comm]
    congr 1
    rw [eq_div_iff hg.ne']
    linear_combination ⟪V,x⟫*hw
  conv_lhs => rw [← h]
  change ⟪w • T,V⟫ • w • T+⟪w • A,V⟫ • w • A+⟪N,V⟫ • N = _
  rw [k,k,real_inner_comm V N]
  abel

/-- **First variation.** A smooth deformation of the annulus whose normal speed is a Jacobi field
at a point keeps the trace of the second form at this point stationary. -/
theorem first_variation {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {Y : ℝ × Plane → ExteriorAmbient}
    {p : Plane} (hl : 1/2 ≤ annulusRadius c p.1) (hY : ContDiffAt ℝ 4 Y (0,p))
    (base : ∀ᶠ y in 𝓝 p, Y (0,y) = annulusPosition c y.1 y.2)
    (hj : let u := fun y : Plane => ⟪fderiv ℝ Y (0,y) (1,0),annulusNormal y.1 y.2⟫
      deriv (deriv (fun t => u (t,p.2))) p.1 + deriv (deriv (fun θ => u (p.1,θ))) p.2 +
        2*u p*(Real.cosh p.1)⁻¹^2 = 0) :
    jetTrace (jet (annulusNormal p.1 p.2) (fun y => Y (0,y)) p.1 p.2 1) = 0 ∧
    HasDerivAt (fun s => jetTrace (jet (annulusNormal p.1 p.2) (fun y => Y (s,y)) p.1 p.2 1)) 0 0 := by
  let I := ContinuousLinearMap.id ℝ ExteriorAmbient
  let P := place I 0 c
  have hP (y : Plane) : P y = annulusPosition c y.1 y.2 := by simp [P,place,I]
  have sP : ContDiff ℝ ∞ P := place_smooth I 0 c
  let n := annulusNormal p.1 p.2
  let V : Plane → ExteriorAmbient := fun y => fderiv ℝ Y (0,y) (1,0)
  let ν : Plane → ExteriorAmbient := fun y => annulusNormal y.1 y.2
  let u : Plane → ℝ := fun y => ⟪V y,ν y⟫
  let r : Plane → ℝ := fun y => annulusRadius c y.1^2
  have hr (y : Plane) : 0 < r y := pow_pos (annulusRadius_pos hc hc1 _) 2
  let ξ : Plane → Plane := fun y =>
    (⟪V y,fderiv ℝ P y (1,0)⟫/r y,⟪V y,fderiv ℝ P y (0,1)⟫/r y)
  have sν : ContDiffAt ℝ 3 ν p := contDiffAt_infty.mp (global_phase_smooth c p).snd 3
  have sV : ContDiffAt ℝ 3 V p :=
    (ContDiffAt.comp (g := fderiv ℝ Y) (f := fun y : Plane => ((0,y) : ℝ × Plane)) p
      (hY.fderiv_right (m := 3) (by norm_num)) (by fun_prop)).clm_apply contDiffAt_const
  have su : ContDiffAt ℝ 3 u p := sV.inner ℝ sν
  have sr : ContDiffAt ℝ 3 r p := by unfold r annulusRadius; fun_prop
  have dP (v : Plane) : ContDiffAt ℝ 3 (fun y => fderiv ℝ P y v) p :=
    contDiffAt_infty.mp ((sP.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).contDiffAt 3
  have sξ : ContDiffAt ℝ 3 ξ p := ((sV.inner ℝ (dP _)).div sr (hr p).ne').prodMk
    ((sV.inner ℝ (dP _)).div sr (hr p).ne')
  have time (y : Plane) : fderiv ℝ P y (1,0) = annulusTimeVector c y.1 y.2 := place_time I 0 c y
  have angle (y : Plane) : fderiv ℝ P y (0,1) = annulusAngleVector c y.1 y.2 := place_angle I 0 c y
  have split (y : Plane) : V y = u y • ν y+fderiv ℝ P y (ξ y) := by
    have h := frame_expand (hr y) (annulus_time_metric hc hc1 y.1 y.2) (annulus_angle_metric hc hc1 y.1 y.2)
      (annulus_metric_orthogonal hc hc1 y.1 y.2) (annulusNormal_inner_time hc hc1 y.1 y.2)
      (annulusNormal_inner_angle hc hc1 y.1 y.2) (annulusNormal_unit y.1 y.2) (V y)
    have sp : ξ y = (ξ y).1 • ((1,0) : Plane) + (ξ y).2 • ((0,1) : Plane) := by ext <;> simp
    rw [sp,map_add,map_smul,map_smul]
    simp only [ξ,time,angle]
    exact h
  -- the tangential part comes from a change of parameters
  let φ : ℝ × Plane → Plane := fun z => z.2+z.1 • ξ z.2
  let Z : ℝ × Plane → ExteriorAmbient := fun z => P (φ z)
  have sφ : ContDiffAt ℝ 3 φ (0,p) := contDiffAt_snd.add
    (contDiffAt_fst.smul (ContDiffAt.comp (g := ξ) (f := Prod.snd) ((0,p) : ℝ × Plane) sξ contDiffAt_snd))
  have sZ : ContDiffAt ℝ 3 Z (0,p) := (contDiffAt_infty.mp sP.contDiffAt 3).comp (0,p) sφ
  have velZ : (fun y => fderiv ℝ Z (0,y) (1,0)) =ᶠ[𝓝 p] fun y => fderiv ℝ P y (ξ y) := by
    have cs : ContinuousAt (fun y : Plane => ((0,y) : ℝ × Plane)) p := by fun_prop
    filter_upwards [cs.eventually (sZ.eventually (by simp))]
      with y hy
    have l2 : HasDerivAt (fun s : ℝ => ((s,y) : ℝ × Plane)) (1,0) 0 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have a := (hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0:ℝ) l2
    have b : HasDerivAt (fun s : ℝ => y+s • ξ y) (ξ y) 0 := by
      have h := ((hasDerivAt_id' (0:ℝ)).smul_const (ξ y)).const_add y
      rwa [one_smul] at h
    have d : HasDerivAt (fun s : ℝ => P (y+s • ξ y)) (fderiv ℝ P y (ξ y)) 0 := by
      have k := ((sP.differentiable (by simp)) (y+(0:ℝ) • ξ y)).hasFDerivAt.comp_hasDerivAt (0:ℝ) b
      rwa [zero_smul,add_zero] at k
    exact a.unique d
  have baseP : (fun y => Y (0,y)) =ᶠ[𝓝 p] P := by
    filter_upwards [base] with y hy using hy.trans (hP y).symm
  have jetc {f g : Plane → ExteriorAmbient} (m : ExteriorAmbient) (h : f =ᶠ[𝓝 p] g)
      (hf : ContDiffAt ℝ 2 f p) : jet m f p.1 p.2 1 = jet m g p.1 p.2 1 := by
    rw [jet_eq (t := p.1) (θ := p.2) hf m 1,
      jet_eq (t := p.1) (θ := p.2) (hf.congr_of_eventuallyEq h.symm) m 1]
    change linearJet m 1 (fderiv ℝ f p) (fderiv ℝ (fderiv ℝ f) p) =
      linearJet m 1 (fderiv ℝ g p) (fderiv ℝ (fderiv ℝ g) p)
    rw [h.fderiv_eq,(h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
  have bJ : baseJet c p = jet n P p.1 p.2 1 := by
    unfold baseJet
    rw [show (fun z : Plane => annulusPosition c z.1 z.2) = P from funext fun y => (hP y).symm]
  obtain ⟨reg,dp⟩ := base_regular (x := p) hc hc1 hl
  have dp0 : 0 < detJet (baseJet c p) := lt_of_lt_of_le (by norm_num) dp
  have pr0 : projected (baseJet c p) ≠ 0 := by
    have h := oriented_eq reg dp0
    intro k
    have hh := congrArg norm h
    simp [oriented,k,reg.1] at hh
  have dT : HasFDerivAt jetTrace (fderiv ℝ jetTrace (baseJet c p)) (baseJet c p) :=
    ((trace_smooth dp0 pr0).differentiableAt (by simp)).hasFDerivAt
  set Λ := fderiv ℝ jetTrace (baseJet c p)
  have slice {W : ℝ × Plane → ExteriorAmbient} (hW : ContDiffAt ℝ 3 W (0,p)) :
      ContDiffAt ℝ 2 (fun y => W (0,y)) p :=
    (ContDiffAt.comp (g := W) (f := fun y : Plane => ((0,y) : ℝ × Plane)) p hW (by fun_prop)).of_le (by norm_num)
  have hY3 : ContDiffAt ℝ 3 Y (0,p) := hY.of_le (by norm_num)
  -- the derivative of the trace of a family through the base
  have fam {W : ℝ × Plane → ExteriorAmbient} (hW : ContDiffAt ℝ 3 W (0,p))
      (h0 : (fun y => W (0,y)) =ᶠ[𝓝 p] P) : HasDerivAt (fun s => jetTrace (jet n (fun y => W (s,y)) p.1 p.2 1))
        (Λ (jet 0 (fun y => fderiv ℝ W (0,y) (1,0)) p.1 p.2 1)) 0 := by
    have h := jet_family hW n
    have k : HasFDerivAt jetTrace Λ (jet n (fun y => W (0,y)) p.1 p.2 1) := by
      rw [jetc n h0 (slice hW),← bJ]
      exact dT
    exact k.comp_hasDerivAt (0:ℝ) h
  obtain ⟨z0,zd⟩ := stationary_jet (c := c) (t := p.1) (θ := p.2) (u := u) hc hc1 hl
    (su.of_le (by norm_num)) hj
  have l1 : Λ (variationJet u p) = 0 := by
    have h : HasDerivAt (fun a : ℝ => baseJet c p+a • variationJet u p) (variationJet u p) 0 := by
      have k := ((hasDerivAt_id' (0:ℝ)).smul_const (variationJet u p)).const_add (baseJet c p)
      rwa [one_smul] at k
    have k : HasFDerivAt jetTrace Λ (baseJet c p+(0:ℝ) • variationJet u p) := by
      rwa [zero_smul,add_zero]
    have m : HasDerivAt (fun a : ℝ => jetTrace (baseJet c p+a • variationJet u p))
        (Λ (variationJet u p)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => baseJet c p+a • variationJet u p) (0:ℝ) k h
    exact m.unique zd
  have Z0 : (fun y => Z (0,y)) =ᶠ[𝓝 p] P := Eventually.of_forall fun y => by simp [Z,φ]
  have l2 : Λ (jet 0 (fun y => fderiv ℝ Z (0,y) (1,0)) p.1 p.2 1) = 0 := by
    refine (fam sZ Z0).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
    have cj := (jet_family sZ n).continuousAt
    have v0 : jet n (fun y => Z (0,y)) p.1 p.2 1 = baseJet c p := by rw [jetc n Z0 (slice sZ),bJ]
    have o1 : ∀ᶠ s in 𝓝 (0:ℝ), 0 < detJet (jet n (fun y => Z (s,y)) p.1 p.2 1) :=
      (det_smooth.continuous.continuousAt.comp cj).eventually_const_lt (by
        change 0 < detJet (jet n (fun y => Z (0,y)) p.1 p.2 1)
        rwa [v0])
    have o2 : ∀ᶠ s in 𝓝 (0:ℝ), projected (jet n (fun y => Z (s,y)) p.1 p.2 1) ≠ 0 :=
      (projected_smooth.continuous.continuousAt.comp cj).eventually_ne (by
        change projected (jet n (fun y => Z (0,y)) p.1 p.2 1) ≠ 0
        rwa [v0])
    filter_upwards [o1,o2] with s h1 h2
    have sq : ContDiffAt ℝ 2 (fun y : Plane => y+s • ξ y) p :=
      contDiffAt_id.add ((sξ.of_le (by norm_num)).const_smul s)
    exact trace_comp_zero (P := P) (q := fun y => y+s • ξ y) (p := p) (n := n)
      (sP.contDiffAt.of_le (by simp)) sq (place_harmonic I 0 c _)
      (place_conformal 0 (L := I) (fun _ _ => rfl) hc hc1 _) h1 h2
  constructor
  · rw [jetc _ baseP (slice hY3)]
    change jetTrace (jet n P p.1 p.2 1) = 0
    rw [← bJ]
    exact z0
  · refine (fam hY3 baseP).congr_deriv ?_
    have eV : (fun y => fderiv ℝ Y (0,y) (1,0)) = (fun y => u y • ν y)+fun y => fderiv ℝ P y (ξ y) :=
      funext split
    have sT : ContDiffAt ℝ 2 (fun y => fderiv ℝ P y (ξ y)) p :=
      ((contDiffAt_infty.mp (sP.fderiv_right (m := ∞) (by simp)).contDiffAt 3).clm_apply sξ).of_le
        (by norm_num)
    have sN : ContDiffAt ℝ 2 (fun y => u y • ν y) p := (su.smul sν).of_le (by norm_num)
    have add := affine_jet (t := p.1) (θ := p.2) sN sT 0 1
    rw [one_smul,one_smul] at add
    rw [eV,add,map_add]
    change Λ (variationJet u p)+_ = 0
    rw [l1,zero_add,← jetc 0 velZ (by
      exact (ContDiffAt.comp (g := fderiv ℝ Z) (f := fun y : Plane => ((0,y) : ℝ × Plane)) p
        (sZ.fderiv_right (m := 2) (by norm_num)) (by fun_prop)).clm_apply contDiffAt_const)]
    exact l2

end SteklovLean.Realization.Finite.InitialError

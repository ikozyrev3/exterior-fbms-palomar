module

public import SteklovLean.Realization.Finite.AnnulusGraphStationary

@[expose] public section

/-! The normalized mean curvature near a minimal isothermal jet.

`first_variation` is the linearization of the actual trace `jetTrace` at a
minimal isothermal jet in an arbitrary ambient direction, tangential parts
included.  `split_trace_pair` expands the trace at `x + a u + c v`, where `u`
is a direction in which the trace is stationary, with error `a² + |c|` both in
size and in differences. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
local notation "E" => ExteriorAmbient

/-- The linearized trace at a minimal isothermal jet with conformal factor `e`
and second form `k` in the first direction. -/
theorem first_variation {n u v p q r u' v' p' q' r' : E} {e k : ℝ} (he : 0 < e)
    (hn : ‖n‖ = 1) (nu : inner ℝ n u = 0) (nv : inner ℝ n v = 0)
    (uu : inner ℝ u u = e) (vv : inner ℝ v v = e) (uv : inner ℝ u v = 0)
    (pq : p + q = 0) (np : inner ℝ n p = k) (nr : inner ℝ n r = 0) :
    let x : SurfaceJet := (n,u,v,p,q,r)
    let w : SurfaceJet := (0,u',v',p',q',r')
    jetTrace x = 0 ∧ HasDerivAt (fun t : ℝ => jetTrace (x+t • w))
      (e⁻¹*(inner ℝ n (p'+q') - 2*k*e⁻¹*(inner ℝ u u' - inner ℝ v v'))) 0 := by
  intro x w
  have hr : regularJet x := ⟨hn,nu,nv⟩
  have hd : detJet x = e^2 := by simp only [detJet,x,uu,vv,uv]; ring
  have hd0 : 0 < detJet x := by rw [hd]; positivity
  have ho : oriented x = n := oriented_eq hr hd0
  have hp : projected x ≠ 0 := by
    intro h
    have hh := congrArg norm ho
    simp [oriented,h,hn] at hh
  have nq : inner ℝ n q = -k := by
    have h := congrArg (inner ℝ n) pq
    rw [inner_add_right,inner_zero_right,np] at h
    linarith
  have path : HasDerivAt (fun t : ℝ => x+t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have path0 : x+(0:ℝ) • w = x := by simp
  have od : DifferentiableAt ℝ oriented x := by
    have h : ContDiffAt ℝ 1 oriented x :=
      (((projected_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.norm ℝ hp).inv
        (norm_ne_zero_iff.mpr hp)).smul (projected_smooth.of_le (by simp)).contDiffAt
    exact h.differentiableAt (by norm_num)
  let m := fderiv ℝ oriented x w
  have od' : HasFDerivAt oriented (fderiv ℝ oriented x) (x+(0:ℝ) • w) := by
    rw [path0]; exact od.hasFDerivAt
  have dn : HasDerivAt (fun t : ℝ => oriented (x+t • w)) m 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => x+t • w) 0 od' path
  have line (a b : E) : HasDerivAt (fun t : ℝ => a+t • b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  have dE := (line u u').inner ℝ (line u u')
  have dG := (line v v').inner ℝ (line v v')
  have dF := (line u u').inner ℝ (line v v')
  have d1 := dn.inner ℝ (line p p')
  have d2 := dn.inner ℝ (line q q')
  have d3 := dn.inner ℝ (line r r')
  have num := ((dG.mul d1).add (dE.mul d2)).sub ((dF.const_mul 2).mul d3)
  have den := (dE.mul dG).sub (dF.pow 2)
  have hden : (inner ℝ (u+(0:ℝ) • u') (u+(0:ℝ) • u') * inner ℝ (v+(0:ℝ) • v') (v+(0:ℝ) • v') -
      inner ℝ (u+(0:ℝ) • u') (v+(0:ℝ) • v')^2 : ℝ) ≠ 0 := by
    simp only [zero_smul,add_zero,uu,vv,uv]
    have : 0 < e*e-0^2 := by nlinarith
    exact this.ne'
  constructor
  · simp only [jetTrace,ho]
    simp only [x,traceForm,uu,vv,uv,np,nq,nr]
    ring
  have h := num.div den hden
  refine (h.congr_deriv ?_)
  have hm : inner ℝ m q = -inner ℝ m p := by
    rw [eq_neg_iff_add_eq_zero,← inner_add_right,add_comm q p,pq,inner_zero_right]
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.pow_apply,path0,ho,zero_smul,add_zero,
    uu,vv,uv,np,nq,nr,hm,inner_add_right,inner_zero_right,real_inner_comm u u',real_inner_comm v v']
  field_simp
  ring

attribute [local irreducible] jetTrace regularJet detJet

/-- Second-order expansion around minimal regular jets, uniform on bounded sets
and together with its differences. -/
theorem split_trace_pair (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {a c : ℝ}, |a| ≤ δ → |c| ≤ δ →
    let S := {p : SurfaceJet × SurfaceJet × SurfaceJet | ‖p.1‖ ≤ R ∧ regularJet p.1 ∧
      b ≤ detJet p.1 ∧ ‖p.2.1‖ ≤ 1 ∧ ‖p.2.2‖ ≤ 1 ∧ jetTrace p.1 = 0 ∧
      HasDerivAt (fun t : ℝ => jetTrace (p.1+t • p.2.1)) 0 0}
    let G := fun p : SurfaceJet × SurfaceJet × SurfaceJet => jetTrace (p.1+a • p.2.1+c • p.2.2)
    (∀ p ∈ S, |G p| ≤ L*(a^2+|c|)) ∧
    ∀ p ∈ S, ∀ q ∈ S, |G p-G q| ≤ L*(a^2+|c|)*dist p q := by
  obtain ⟨δ₁,L₁,h₁,l₁,st⟩ := stationary_trace_pair R hb
  obtain ⟨δ₂,L₂,h₂,l₂,hd,hl⟩ := trace_derivative_bounds R hb
  let δ := min δ₁ (δ₂/2)
  have dp : 0 < δ := by unfold δ; positivity
  let L := L₁*(2+δ₁)+L₂*(2+2*δ₂)
  refine ⟨δ,L,dp,by unfold L; positivity,?_⟩
  intro a c ha hc S G
  have a1 : |a| ≤ δ₁ := ha.trans (min_le_left _ _)
  have a2 : |a| ≤ δ₂/2 := ha.trans (min_le_right _ _)
  have c2 : |c| ≤ δ₂/2 := hc.trans (min_le_right _ _)
  obtain ⟨sb,sp⟩ := st a1
  let y := fun p : SurfaceJet × SurfaceJet × SurfaceJet => p.1+a • p.2.1
  let z := fun (p : SurfaceJet × SurfaceJet × SurfaceJet) (t : ℝ) => y p+t • c • p.2.2
  have smem (p) (hp : p ∈ S) : (p.1,p.2.1) ∈ {p : SurfaceJet × SurfaceJet | ‖p.1‖ ≤ R ∧
      regularJet p.1 ∧ b ≤ detJet p.1 ∧ ‖p.2‖ ≤ 1 ∧ jetTrace p.1 = 0 ∧
      HasDerivAt (fun t : ℝ => jetTrace (p.1+t • a • p.2)) 0 0} := by
    obtain ⟨h1,h2,h3,h4,_,h6,h7⟩ := hp
    refine ⟨h1,h2,h3,h4,h6,?_⟩
    have h7' : HasDerivAt (fun t : ℝ => jetTrace (p.1+t • p.2.1)) 0 (0*a) := by rwa [zero_mul]
    simpa [Function.comp_def,smul_smul] using h7'.comp 0 ((hasDerivAt_id' (0:ℝ)).mul_const a)
  have small (s : ℝ) {k : ℝ} (hs : |s| ≤ k) (w : SurfaceJet) (hw : ‖w‖ ≤ 1) : ‖s • w‖ ≤ k := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans hs
  have zmem (p) (hp : p ∈ S) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ∃ x, ‖x‖ ≤ R ∧ regularJet x ∧ b ≤ detJet x ∧ dist (z p t) x ≤ δ₂ := by
    refine ⟨p.1,hp.1,hp.2.1,hp.2.2.1,?_⟩
    rw [dist_eq_norm,show z p t-p.1 = a • p.2.1+t • c • p.2.2 by unfold z y; abel]
    have h2 : ‖t • c • p.2.2‖ ≤ δ₂/2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (small c c2 _ hp.2.2.2.2.1)
    linarith [norm_add_le (a • p.2.1) (t • c • p.2.2),small a a2 _ hp.2.2.2.1]
  have deriv' (p) (hp : p ∈ S) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => jetTrace (z p s)) (fderiv ℝ jetTrace (z p t) (c • p.2.2)) t := by
    have h : HasDerivAt (z p) ((1:ℝ) • c • p.2.2) t :=
      ((hasDerivAt_id' t).smul_const (c • p.2.2)).const_add (y p)
    rw [one_smul] at h
    exact (hd _ (zmem p hp t ht)).1.hasFDerivAt.comp_hasDerivAt t h
  have dbound (p) (hp : p ∈ S) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖fderiv ℝ jetTrace (z p t) (c • p.2.2)‖ ≤ L₂*|c| := by
    have i1 := (fderiv ℝ jetTrace (z p t)).le_opNorm (c • p.2.2)
    have i2 : ‖fderiv ℝ jetTrace (z p t)‖ ≤ L₂ := (hd _ (zmem p hp t ht)).2
    have i3 := small c le_rfl _ hp.2.2.2.2.1
    exact i1.trans (mul_le_mul i2 i3 (norm_nonneg _) l₂)
  have z0 (p) : z p 0 = y p := by simp [z]
  have z1 (p) : z p 1 = p.1+a • p.2.1+c • p.2.2 := by simp [z,y]
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have cs := abs_nonneg c
  have as := sq_nonneg a
  constructor
  · intro p hp
    have first : |jetTrace (y p)| ≤ a^2*L₁ := sb _ (smem p hp)
    have second := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L₂*|c|)
      (fun t ht => (deriv' p hp t ht).hasDerivWithinAt) (dbound p hp) (convex_Icc _ _) h01 h11
    rw [z0,z1,Real.norm_eq_abs,sub_zero,norm_one,mul_one] at second
    have tri := abs_add_le (G p-jetTrace (y p)) (jetTrace (y p))
    rw [sub_add_cancel] at tri
    refine (tri.trans (add_le_add second first)).trans ?_
    unfold L
    nlinarith [mul_nonneg l₁ cs,mul_nonneg l₂ as,mul_nonneg (mul_nonneg l₁ h₁.le) cs,
      mul_nonneg (mul_nonneg l₁ h₁.le) as,mul_nonneg (mul_nonneg l₂ h₂.le) cs,
      mul_nonneg (mul_nonneg l₂ h₂.le) as]
  intro p hp q hq
  let d := dist p q
  have d0 : 0 ≤ d := dist_nonneg
  have dx : dist p.1 q.1 ≤ d := le_max_left _ _
  have du : dist p.2.1 q.2.1 ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have dv : dist p.2.2 q.2.2 ≤ d := (le_max_right _ _).trans (le_max_right _ _)
  have first : |jetTrace (y p)-jetTrace (y q)| ≤ a^2*L₁*((2+δ₁)*d) := by
    refine (sp _ (smem p hp) _ (smem q hq)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    dsimp only
    nlinarith [mul_le_mul_of_nonneg_left du (by positivity : 0 ≤ 1+δ₁)]
  have sm (s : ℝ) {k : ℝ} (hs : |s| ≤ k) (w w' : SurfaceJet) : ‖s • w-s • w'‖ ≤ k*dist w w' := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hs dist_nonneg
  have dz (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖z p t-z q t‖ ≤ (1+δ₂)*d := by
    rw [show z p t-z q t = (p.1-q.1)+(a • p.2.1-a • q.2.1)+t • (c • p.2.2-c • q.2.2) by
      unfold z y; module]
    have h3 : ‖t • (c • p.2.2-c • q.2.2)‖ ≤ δ₂/2*d := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
        ((sm c c2 _ _).trans (mul_le_mul_of_nonneg_left dv (by positivity)))
    have h2 := (sm a a2 p.2.1 q.2.1).trans (mul_le_mul_of_nonneg_left du (by positivity))
    rw [dist_eq_norm] at dx
    linarith [norm_add₃_le (a := p.1-q.1) (b := a • p.2.1-a • q.2.1)
      (c := t • (c • p.2.2-c • q.2.2))]
  have dbound2 (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖fderiv ℝ jetTrace (z p t) (c • p.2.2)-fderiv ℝ jetTrace (z q t) (c • q.2.2)‖ ≤
        L₂*|c| *((2+δ₂)*d) := by
    generalize hP : fderiv ℝ jetTrace (z p t) = P
    generalize hQ : fderiv ℝ jetTrace (z q t) = Q
    have e : P (c • p.2.2)-Q (c • q.2.2) = (P-Q) (c • p.2.2)+Q (c • p.2.2-c • q.2.2) := by
      rw [map_sub,sub_apply]; abel
    have i1 : ‖P-Q‖ ≤ L₂*((1+δ₂)*d) := by
      rw [← hP,← hQ]
      exact (hl _ (zmem p hp t ht) _ (zmem q hq t ht)).trans
        (mul_le_mul_of_nonneg_left (dz t ht) l₂)
    have i2 : ‖Q‖ ≤ L₂ := by rw [← hQ]; exact (hd _ (zmem q hq t ht)).2
    have i3 : ‖c • p.2.2‖ ≤ |c| := small c le_rfl _ hp.2.2.2.2.1
    have i4 : ‖c • p.2.2-c • q.2.2‖ ≤ |c| *d :=
      (sm c le_rfl _ _).trans (mul_le_mul_of_nonneg_left dv cs)
    have t1 := ((P-Q).le_opNorm (c • p.2.2)).trans
      (mul_le_mul i1 i3 (norm_nonneg _) (by positivity))
    have t2 := (Q.le_opNorm (c • p.2.2-c • q.2.2)).trans
      (mul_le_mul i2 i4 (norm_nonneg _) l₂)
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq ?_))
    ring
  have second := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := L₂*|c| *((2+δ₂)*d))
    (f := fun t => jetTrace (z p t)-jetTrace (z q t))
    (fun t ht => ((deriv' p hp t ht).sub (deriv' q hq t ht)).hasDerivWithinAt)
    dbound2 (convex_Icc _ _) h01 h11
  rw [z0,z0,z1,z1,Real.norm_eq_abs,sub_zero,norm_one,mul_one] at second
  have tri := abs_add_le ((G p-G q)-(jetTrace (y p)-jetTrace (y q)))
    (jetTrace (y p)-jetTrace (y q))
  rw [sub_add_cancel] at tri
  refine (tri.trans (add_le_add second first)).trans ?_
  change _ ≤ L*(a^2+|c|)*d
  have k₁ := mul_nonneg l₁ d0
  have k₂ := mul_nonneg l₂ d0
  have hL : L*(a^2+|c|)*d = L₂*|c| *((2+δ₂)*d)+a^2*L₁*((2+δ₁)*d) +
      (L₁*(2+δ₁)*|c| *d+L₂*(2+2*δ₂)*a^2*d+L₂*δ₂*|c| *d) := by unfold L; ring
  rw [hL]
  exact le_add_of_nonneg_right (by positivity)

end SteklovLean.Realization.Finite.AnnulusGraph

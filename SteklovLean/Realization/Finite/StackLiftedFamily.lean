module

public import SteklovLean.Realization.Finite.ArticleStackingMiddleField
public import SteklovLean.Realization.Finite.FirstVariation
public import SteklovLean.Realization.Finite.StripJacobiField
public import SteklovLean.Realization.Finite.VerticalSpeed

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The vertical lift of the midpoint field as a family of surfaces

The surface `lifted W (z,q)` is the middle surface before recentring, in the parameters of the
annulus. Its mean curvature vanishes at `z = (0,0,ψ)`, together with its derivative in the radial
coefficient and the weights.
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

/-- `jetTrace` is smooth of class `C³` at regular jets. -/
theorem trace_smooth_three {z : SurfaceJet} (hd : 0 < detJet z) (hp : AnnulusGraph.projected z ≠ 0) :
    ContDiffAt ℝ 3 jetTrace z := by
  have sp : ContDiffAt ℝ 3 AnnulusGraph.projected z :=
    contDiffAt_infty.mp AnnulusGraph.projected_smooth.contDiffAt 3
  have hn : ContDiffAt ℝ 3 oriented z := ((sp.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul sp
  have hu : ContDiffAt ℝ 3 (fun x : SurfaceJet => x.2.1) z := by fun_prop
  have hv : ContDiffAt ℝ 3 (fun x : SurfaceJet => x.2.2.1) z := by fun_prop
  have hh (f : SurfaceJet → ExteriorAmbient) (hf : ContDiffAt ℝ 3 f z) := hn.inner ℝ hf
  exact ((((hv.inner ℝ hv).mul (hh (fun x => x.2.2.2.1) (by fun_prop))).add
    ((hu.inner ℝ hu).mul (hh (fun x => x.2.2.2.2.1) (by fun_prop)))).sub
    ((contDiffAt_const.mul (hu.inner ℝ hv)).mul (hh (fun x => x.2.2.2.2.2) (by fun_prop)))).div
      (contDiffAt_infty.mp det_smooth.contDiffAt 3) hd.ne'

/-- The jet of a family of surfaces depends smoothly on the parameter and the point. -/
theorem jet_smooth {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {L : Q × Plane → ExteriorAmbient}
    {n : Plane → ExteriorAmbient} {x : Q × Plane} (hL : ContDiffAt ℝ 5 L x) (hn : ContDiffAt ℝ 3 n x.2) :
    ContDiffAt ℝ 3 (fun y : Q × Plane => jet (n y.2) (fun q => L (y.1,q)) y.2.1 y.2.2 1) x := by
  let i : Plane →L[ℝ] Q × Plane := ContinuousLinearMap.inr ℝ Q Plane
  let M : Q × Plane → Plane →L[ℝ] ExteriorAmbient := fun y => (fderiv ℝ L y).comp i
  let N : Q × Plane → Plane →L[ℝ] Plane →L[ℝ] ExteriorAmbient := fun y => (fderiv ℝ M y).comp i
  have sM : ContDiffAt ℝ 4 M x := (hL.fderiv_right (m := 4) (by norm_num)).clm_comp contDiffAt_const
  have sN : ContDiffAt ℝ 3 N x := (sM.fderiv_right (m := 3) (by norm_num)).clm_comp contDiffAt_const
  have slice (y : Q × Plane) : HasFDerivAt (fun q : Plane => ((y.1,q) : Q × Plane)) i y.2 :=
    (hasFDerivAt_const y.1 y.2).prodMk (hasFDerivAt_id y.2)
  have eM {y : Q × Plane} (hy : ContDiffAt ℝ 5 L y) : fderiv ℝ (fun q => L (y.1,q)) y.2 = M y :=
    ((hy.differentiableAt (by simp)).hasFDerivAt.comp y.2 (slice y)).fderiv
  have ev : (fun y : Q × Plane => jet (n y.2) (fun q => L (y.1,q)) y.2.1 y.2.2 1) =ᶠ[𝓝 x]
      fun y => linearJet (n y.2) 1 (M y) (N y) := by
    filter_upwards [(hL.eventually (by simp)).eventually_nhds] with y hy
    have s : ContDiffAt ℝ 2 (fun q => L (y.1,q)) y.2 :=
      (ContDiffAt.comp (g := L) (f := fun q : Plane => ((y.1,q) : Q × Plane)) y.2 hy.self_of_nhds
        (by fun_prop)).of_le (by norm_num)
    have e1 : fderiv ℝ (fun q => L (y.1,q)) =ᶠ[𝓝 y.2] fun q => M (y.1,q) := by
      have c : ContinuousAt (fun q : Plane => ((y.1,q) : Q × Plane)) y.2 := by fun_prop
      filter_upwards [c.eventually hy] with q hq using eM hq
    have dM : DifferentiableAt ℝ M y :=
      ((hy.self_of_nhds.fderiv_right (m := 4) (by norm_num)).clm_comp contDiffAt_const).differentiableAt
        (by simp)
    have e2 : fderiv ℝ (fderiv ℝ (fun q => L (y.1,q))) y.2 = N y := by
      rw [e1.fderiv_eq]
      exact (dM.hasFDerivAt.comp y.2 (slice y)).fderiv
    have j := jet_eq (t := y.2.1) (θ := y.2.2) s (n y.2) 1
    rw [j]
    change linearJet _ _ (fderiv ℝ (fun q => L (y.1,q)) y.2) (fderiv ℝ (fderiv ℝ (fun q => L (y.1,q))) y.2) = _
    rw [eM hy.self_of_nhds,e2]
  refine ContDiffAt.congr_of_eventuallyEq ?_ ev
  have a (v : Plane) : ContDiffAt ℝ 3 (fun y => M y v) x :=
    (sM.of_le (by norm_num)).clm_apply contDiffAt_const
  have b (v w : Plane) : ContDiffAt ℝ 3 (fun y => N y v w) x :=
    (sN.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  unfold linearJet
  simp only [one_smul]
  exact (ContDiffAt.comp (g := n) (f := Prod.snd) x hn contDiffAt_snd).prodMk ((a _).prodMk ((a _).prodMk
    ((b _ _).prodMk ((b _ _).prodMk (b _ _)))))

/-- The first variation in a moved frame. -/
theorem first_variation_frame {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (U : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {Y : ℝ × Plane → ExteriorAmbient}
    {p : Plane} (hl : 1/2 ≤ annulusRadius c p.1) (hY : ContDiffAt ℝ 4 Y (0,p))
    (base : ∀ᶠ y in 𝓝 p, Y (0,y) = U (annulusPosition c y.1 y.2))
    (hj : let u := fun y : Plane => ⟪fderiv ℝ Y (0,y) (1,0),U (annulusNormal y.1 y.2)⟫
      deriv (deriv (fun t => u (t,p.2))) p.1 + deriv (deriv (fun θ => u (p.1,θ))) p.2 +
        2*u p*(Real.cosh p.1)⁻¹^2 = 0) :
    jetTrace (jet (U (annulusNormal p.1 p.2)) (fun y => Y (0,y)) p.1 p.2 1) = 0 ∧
    HasDerivAt (fun s => jetTrace (jet (U (annulusNormal p.1 p.2)) (fun y => Y (s,y)) p.1 p.2 1)) 0 0 := by
  let L : ExteriorAmbient →L[ℝ] ExteriorAmbient := U.symm.toContinuousLinearEquiv
  let X : ℝ × Plane → ExteriorAmbient := fun z => L (Y z)
  have hX : ContDiffAt ℝ 4 X (0,p) := L.contDiff.contDiffAt.comp (0,p) hY
  have UX (z) : U (X z) = Y z := U.apply_symm_apply _
  have cs : ContinuousAt (fun y : Plane => ((0,y) : ℝ × Plane)) p := by fun_prop
  have eu : (fun y : Plane => ⟪fderiv ℝ X (0,y) (1,0),annulusNormal y.1 y.2⟫) =ᶠ[𝓝 p]
      fun y => ⟪fderiv ℝ Y (0,y) (1,0),U (annulusNormal y.1 y.2)⟫ := by
    filter_upwards [cs.eventually (hY.eventually (by simp))] with y hy
    have h : fderiv ℝ X (0,y) = L.comp (fderiv ℝ Y (0,y)) :=
      (L.hasFDerivAt.comp ((0:ℝ),y) (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h,← U.inner_map_map]
    congr 1
    exact U.apply_symm_apply _
  have line (s : ℝ) (hs : ContDiffAt ℝ 4 X (s,p)) : ContDiffAt ℝ 2 (fun y => X (s,y)) p :=
    (ContDiffAt.comp (g := X) (f := fun y : Plane => ((s,y) : ℝ × Plane)) p hs (by fun_prop)).of_le
      (by norm_num)
  have iso (s : ℝ) (hs : ContDiffAt ℝ 4 X (s,p)) :
      jetTrace (jet (U (annulusNormal p.1 p.2)) (fun y => Y (s,y)) p.1 p.2 1) =
        jetTrace (jet (annulusNormal p.1 p.2) (fun y => X (s,y)) p.1 p.2 1) := by
    have k := (jet_isometry U.toLinearIsometry (line s hs) (annulusNormal p.1 p.2)).1
    rw [← k]
    have e : (fun y => Y (s,y)) = fun y => U.toLinearIsometry (X (s,y)) := funext fun y => (UX _).symm
    rw [e]
    rfl
  have rr {f g : Plane → ℝ} (h : f =ᶠ[𝓝 p] g) :
      deriv (deriv (fun t => f (t,p.2))) p.1 + deriv (deriv (fun θ => f (p.1,θ))) p.2 =
      deriv (deriv (fun t => g (t,p.2))) p.1 + deriv (deriv (fun θ => g (p.1,θ))) p.2 := by
    have h1 : (fun t => f (t,p.2)) =ᶠ[𝓝 p.1] fun t => g (t,p.2) :=
      (show ContinuousAt (fun t : ℝ => ((t,p.2) : Plane)) p.1 by fun_prop).eventually h
    have h2 : (fun t => f (p.1,t)) =ᶠ[𝓝 p.2] fun t => g (p.1,t) :=
      (show ContinuousAt (fun t : ℝ => ((p.1,t) : Plane)) p.2 by fun_prop).eventually h
    rw [h1.deriv.deriv_eq,h2.deriv.deriv_eq]
  obtain ⟨a,b⟩ := first_variation hc hc1 hl hX (base.mono fun y hy => by
    change U.symm (Y (0,y)) = _
    rw [hy,U.symm_apply_apply]) (by
      intro u
      change _+2*⟪fderiv ℝ X (0,p) (1,0),annulusNormal p.1 p.2⟫*_ = 0
      have e0 := eu.self_of_nhds
      dsimp only at e0
      rw [rr eu,e0]
      exact hj)
  refine ⟨(iso 0 hX).trans a,b.congr_of_eventuallyEq ?_⟩
  have cp : ContinuousAt (fun s : ℝ => ((s,p) : ℝ × Plane)) 0 := by fun_prop
  filter_upwards [cp.eventually (hX.eventually (by simp))] with s hs using iso s hs

/-- The midpoint field solves the Jacobi equation off the rim. -/
theorem middleField_jacobi {J : Type} [Fintype J] (β : ℝ) (w ψ : J → ℝ) {p : Plane}
    (hp : stackTime < p.1) :
    let u := fun y : Plane => middleField ((β,(w,ψ)),y-(stackTime,0))
    ContDiffAt ℝ ∞ u p ∧ deriv (deriv (fun t => u (t,p.2))) p.1 + deriv (deriv (fun θ => u (p.1,θ))) p.2 +
      2*u p*(Real.cosh p.1)⁻¹^2 = 0 := by
  intro u
  have hc : (0:ℝ) < 4/5 := by norm_num
  have hc1 : (4/5:ℝ) < 1 := by norm_num
  let H : Plane → ℝ := fun q => β*upsilon (4/5) q.1 +
    ∑ j, w j * boundaryCylinderPolePullback (4/5) 0 q.1 (q.2-(-ψ j))
  have hh : StripJacobi.Solution p.1 p.2 H := by
    refine StripJacobi.add ?_ (StripJacobi.sum _ ?_)
    · apply StripJacobi.weighted_shift (f := fun q => upsilon (4/5) q.1) β 0
      refine ⟨by fun_prop, ?_⟩
      simpa [cylinderJacobi,radialJacobi] using upsilon_equation (4/5) p.1
    · intro j
      have hj : StripJacobi.Solution p.1 (-(-ψ j)+p.2)
          (fun q => boundaryCylinderPolePullback (4/5) 0 q.1 q.2) :=
        ⟨StripJacobi.boundary_smooth hc hc1 0 hp,
          StripJacobi.boundary_pointwise hc hc1 (by norm_num [criticality]) 0 hp _⟩
      simpa only [sub_eq_add_neg,add_comm] using StripJacobi.weighted_shift (w j) (-(-ψ j)) hj
  have e : u =ᶠ[𝓝 p] H := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
    have hq' : Real.artanh (4/5) < q.1 := hq
    have t : stackTime+(q.1-stackTime) = q.1 := by ring
    simp only [u,H,middleField,Prod.fst_sub,Prod.snd_sub,t,sub_zero,sub_neg_eq_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [BoundaryCollar.field_eq hc hc1 hq' 0,add_comm]
  refine ⟨hh.1.congr_of_eventuallyEq e,?_⟩
  have h1 : (fun t => u (t,p.2)) =ᶠ[𝓝 p.1] fun t => H (t,p.2) :=
    (show ContinuousAt (fun t : ℝ => ((t,p.2) : Plane)) p.1 by fun_prop).eventually e
  have h2 : (fun t => u (p.1,t)) =ᶠ[𝓝 p.2] fun t => H (p.1,t) :=
    (show ContinuousAt (fun t : ℝ => ((p.1,t) : Plane)) p.2 by fun_prop).eventually e
  rw [h1.deriv.deriv_eq,h2.deriv.deriv_eq,e.self_of_nhds]
  have k := hh.2
  simp only [cylinderJacobi] at k
  rw [← k]
  ring

end SteklovLean.Realization.Finite.InitialError

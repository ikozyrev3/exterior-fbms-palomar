module

public import SteklovLean.Realization.Finite.StackCollarSource

@[expose] public section

/-!
# Vertical graphs over full annuli in the surface

The full bridges end in graphs over whole annuli in Euclidean coordinates, without the chart of the sphere and without a
boundary line. `flat_graph_curvature` identifies the mean curvature of the surface along such a graph with the trace of
the graph, up to one sign, and `full_ring_values` transfers a ring estimate to the closed annulus.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- The graph of `f` over the horizontal plane. -/
def flatMap (f : ℂ → ℝ) (y : Plane) : ExteriorAmbient := horizontalEndGraphPoint f (planeC y)

/-- Its upward unit normal. -/
def flatNormal (f : ℂ → ℝ) (y : Plane) : ExteriorAmbient := heightGraphUnitNormal (fderiv ℝ f (planeC y))

theorem flatMap_regular {f : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {y : Plane}
    (hy : planeC y ∈ s) :
    ContDiffAt ℝ 2 (flatMap f) y ∧
      0 < detJet (jet (flatNormal f y) (flatMap f) y.1 y.2 1) ∧
      0 < inner ℝ (oriented (jet (flatNormal f y) (flatMap f) y.1 y.2 1)) (flatNormal f y) ∧
      jetTrace (jet (flatNormal f y) (flatMap f) y.1 y.2 1) = BridgeTail.graphCurv false f (planeC y) := by
  set z := planeC y with hz
  set D := fderiv ℝ f z with hD
  have hf' : ContDiffAt ℝ 2 f z := (hf.contDiffAt (hs.mem_nhds hy)).of_le (by simp)
  have hfd := hf'.differentiableAt (by simp)
  have dY := horizontalEndGraphPoint_hasFDerivAt hfd
  have sG : ContDiffAt ℝ 2 (horizontalEndGraphPoint f) z := by
    refine contDiffAt_euclidean.mpr fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff.contDiffAt
    · exact Complex.imCLM.contDiff.contDiffAt
    · exact hf'
  have sP : ContDiffAt ℝ 2 (flatMap f) y :=
    sG.comp y (f := fun y => planeC y) planeC.contDiff.contDiffAt
  have dP : HasFDerivAt (flatMap f) ((heightGraphDifferential D).comp (planeC : Plane →L[ℝ] ℂ)) y :=
    HasFDerivAt.comp y (g := horizontalEndGraphPoint f) (f := fun y => planeC y) dY planeC.hasFDerivAt
  let N := flatNormal f y
  have fr (v : Plane) : fderiv ℝ (flatMap f) y v = heightGraphDifferential D (planeC v) := by
    rw [dP.fderiv]; rfl
  have g (u v : Plane) : inner ℝ (fderiv ℝ (flatMap f) y u) (fderiv ℝ (flatMap f) y v) =
      inner ℝ (planeC u) (planeC v)+D (planeC u)*D (planeC v) := by
    rw [fr,fr,heightGraphDifferential_inner]
  have nN : ‖N‖ = 1 := heightGraphUnitNormal_unit D
  have NN : inner ℝ N N = (1:ℝ) := by rw [real_inner_self_eq_norm_sq,nN,one_pow]
  have Nv (v : Plane) : inner ℝ N (fderiv ℝ (flatMap f) y v) = 0 := by
    rw [fr]
    have k := heightGraphUnitNormal_orthogonal_actual_derivative hfd (planeC v)
    rwa [dY.fderiv] at k
  have je := jet_eq (t := y.1) (θ := y.2) sP N 1
  have e₁ : planeC (1,0) = 1 := by rw [planeC_apply]; rfl
  have e₂ : planeC (0,1) = Complex.I := by rw [planeC_apply]; rfl
  have det : 0 < detJet (jet N (flatMap f) y.1 y.2 1) := by
    rw [je]
    change 0 < inner ℝ (fderiv ℝ (flatMap f) y (1,0)) (fderiv ℝ (flatMap f) y (1,0))*
      inner ℝ (fderiv ℝ (flatMap f) y (0,1)) (fderiv ℝ (flatMap f) y (0,1))-
        inner ℝ (fderiv ℝ (flatMap f) y (1,0)) (fderiv ℝ (flatMap f) y (0,1))^2
    rw [g,g,g,e₁,e₂]
    have i₁ : inner ℝ (1:ℂ) (1:ℂ) = (1:ℝ) := by simp
    have i₂ : inner ℝ Complex.I Complex.I = (1:ℝ) := by simp
    have i₃ : inner ℝ (1:ℂ) Complex.I = (0:ℝ) := by simp [Complex.inner]
    rw [i₁,i₂,i₃]
    have e : (1+D 1*D 1)*(1+D Complex.I*D Complex.I)-(0+D 1*D Complex.I)^2 = 1+D 1^2+D Complex.I^2 := by ring
    rw [e]
    positivity
  have or : oriented (jet N (flatMap f) y.1 y.2 1) = N := by
    refine oriented_unique nN ?_ ?_ ?_ det
    · rw [je]; exact Nv _
    · rw [je]; exact Nv _
    · change 0 < inner ℝ N N
      rw [NN]; norm_num
  refine ⟨sP,det,?_,?_⟩
  · change 0 < inner ℝ (oriented (jet N (flatMap f) y.1 y.2 1)) N
    rw [or,NN]; norm_num
  · have hq : planeC.symm z = y := planeC.symm_apply_apply y
    have t := graph_trace_euclidean (P := flatMap f) (f := f) (q := fun w => planeC.symm w) (z := z) (n := N) hs hf hy
      (by rw [hq]; exact sP) planeC.symm.contDiff.contDiffAt
      (Eventually.of_forall fun w => by
        change horizontalEndGraphPoint f w = horizontalEndGraphPoint f (planeC (planeC.symm w))
        rw [planeC.apply_symm_apply])
      (by rw [hq]; exact det)
      (by
        change 0 < inner ℝ N N
        rw [NN]; norm_num)
    rw [hq] at t
    exact t.symm

/-- **The mean curvature of a vertical graph in the surface**, up to one sign on a connected set of parameters. -/
theorem flat_graph_curvature {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ X ∈ M, curvatureAt M (ν X) X (H X))
    (p : ExteriorAmbient) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {f : ℂ → ℝ} {s : Set ℂ} {T : Set Plane}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (hT : IsPreconnected T) (hTs : ∀ y ∈ T, planeC y ∈ s)
    (nh : ∀ y ∈ T, map (fun y => p+L (flatMap f y)) (𝓝 y) = 𝓝[M] (p+L (flatMap f y))) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ y ∈ T, H (p+L (flatMap f y)) = σ*BridgeTail.graphCurv false f (planeC y) := by
  have jets (y : Plane) : jet (L (flatNormal f y)) (fun y => p+L (flatMap f y)) y.1 y.2 1 =
      jet (L (flatNormal f y)) (fun y => L (flatMap f y)) y.1 y.2 1 := by
    simp only [jet,surfaceJet,deriv_const_add,deriv_const_add']
  have side₁ : ContinuousOn (fun y => L (flatNormal f y)) T := by
    intro y hy
    have cD : ContinuousAt (fun y => fderiv ℝ f (planeC y)) y :=
      ((hf.contDiffAt (hs.mem_nhds (hTs y hy))).fderiv_right (m := 1) (by simp)).continuousAt.comp
        (f := fun y => planeC y) planeC.continuous.continuousAt
    have cN : ContinuousAt heightGraphUnitNormal (fderiv ℝ f (planeC y)) :=
      (((continuous_heightGraphNormal.norm).continuousAt).inv₀
        (norm_ne_zero_iff.mpr (heightGraphNormal_ne_zero _))).smul continuous_heightGraphNormal.continuousAt
    exact (L.continuous.continuousAt.comp (cN.comp (f := fun y => fderiv ℝ f (planeC y)) cD)).continuousWithinAt
  obtain ⟨σ,hσ,h⟩ := curvature_in_chart hν hH (Φ := fun y => p+L (flatMap f y))
    (n := fun y => L (flatNormal f y)) (D := univ) (T := T) convex_univ (by simp) hT (subset_univ T) side₁
    (fun y hy => by
      obtain ⟨r₁,r₂,r₃,_⟩ := flatMap_regular hs hf (hTs y hy)
      obtain ⟨j₁,j₂,_⟩ := jet_isometry L (flatNormal f y) (flatMap f) y
      have s : ContDiffAt ℝ 2 (fun y => p+L (flatMap f y)) y :=
        contDiffAt_const.add (L.toContinuousLinearEquiv.contDiff.contDiffAt.comp y r₁)
      have dp := r₂
      rw [← j₁,← jets] at dp
      refine ⟨s,injective_of_detJet s dp,dp,?_⟩
      rw [jets,j₂,L.inner_map_map]
      exact r₃)
    (fun y hy => by rw [nhdsWithin_univ]; exact nh y hy)
  refine ⟨σ,hσ,fun y hy => ?_⟩
  rw [h y hy,jets,(jet_isometry L (flatNormal f y) (flatMap f) y).2.2,(flatMap_regular hs hf (hTs y hy)).2.2.2]

/-- The closed annulus. -/
def fullRing (r₁ r₂ : ℝ) : Set Plane := {y | r₁ ≤ flatRadius y ∧ flatRadius y ≤ r₂}

/-- The open annulus. -/
def openFullRing (r₁ r₂ : ℝ) : Set Plane := {y | r₁ < flatRadius y ∧ flatRadius y < r₂}

theorem full_ring_ray {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h : r₁ < r₂) :
    IsPreconnected (openFullRing r₁ r₂) ∧ fullRing r₁ r₂ ⊆ closure (openFullRing r₁ r₂) := by
  let g : Plane → Plane := fun p => ray p.1 p.2
  have gc : Continuous g := by unfold g ray; fun_prop
  have polar (y : Plane) : ∃ φ : ℝ, y = g (φ,flatRadius y) := by
    refine ⟨(fullAngle y).toReal,?_⟩
    have e := fullRay_angle y
    unfold fullRay at e
    rw [← Real.Angle.coe_toReal (fullAngle y),Real.Angle.cos_coe,Real.Angle.sin_coe] at e
    exact e.symm
  have e : openFullRing r₁ r₂ = g '' ((univ : Set ℝ) ×ˢ Ioo r₁ r₂) := by
    ext y
    constructor
    · rintro hy
      obtain ⟨φ,hφ⟩ := polar y
      exact ⟨(φ,flatRadius y),⟨mem_univ _,hy⟩,hφ.symm⟩
    · rintro ⟨⟨φ,s⟩,⟨_,hs⟩,rfl⟩
      have s0 : 0 < s := h₁.trans hs.1
      exact ⟨by rw [flatRadius_ray s0.le]; exact hs.1,by rw [flatRadius_ray s0.le]; exact hs.2⟩
  rw [e]
  refine ⟨(convex_univ.prod (convex_Ioo _ _)).isPreconnected.image _ gc.continuousOn,?_⟩
  intro y hy
  obtain ⟨φ,hφ⟩ := polar y
  refine image_closure_subset_closure_image gc ⟨(φ,flatRadius y),?_,hφ.symm⟩
  rw [closure_prod_eq,closure_univ,closure_Ioo h.ne]
  exact ⟨mem_univ _,hy⟩

theorem ringP_false_open (R : ℝ) : IsOpen (BridgeTail.ringP false R) := by
  have e : BridgeTail.ringP false R = {x : ℂ | R < ‖x‖ ∧ ‖x‖ < 4*R} := by
    ext x; simp [BridgeTail.ringP]
  rw [e]
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- **A ring estimate read on the surface**, on the closed annulus. -/
theorem full_ring_values {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ X ∈ M, curvatureAt M (ν X) X (H X))
    (p : ExteriorAmbient) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {h : Plane → ℝ} {f : ℂ → ℝ}
    {R E α r₁ r₂ : ℝ} (hα : 0 < α) (hR : 0 < R) (h₁ : R ≤ r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ 4*R)
    (sf : ContDiffOn ℝ ∞ f (BridgeTail.ringP false R))
    (bf : BridgeTail.RingBound false α R E (fun x => R^2*BridgeTail.graphCurv false f x))
    (ef : ∀ y ∈ openFullRing r₁ r₂, h y = f (planeC y))
    (cont : ContinuousOn (fun y => p+L (flatGraph h y)) (fullRing r₁ r₂))
    (mem : ∀ y ∈ fullRing r₁ r₂, p+L (flatGraph h y) ∈ M)
    (nh : ∀ y ∈ openFullRing r₁ r₂, map (fun y => p+L (flatGraph h y)) (𝓝 y) = 𝓝[M] (p+L (flatGraph h y))) :
    ∀ x ∈ fullRing r₁ r₂, |R^2*H (p+L (flatGraph h x))| ≤ E ∧ ∀ y ∈ fullRing r₁ r₂,
      |R^2*H (p+L (flatGraph h x))-R^2*H (p+L (flatGraph h y))| ≤ E*(2/R*dist x y)^α := by
  have r0 : 0 < r₁ := hR.trans_le h₁
  obtain ⟨pre,clo⟩ := full_ring_ray r0 h₁₂
  have op : IsOpen (openFullRing r₁ r₂) := (isOpen_lt continuous_const flatRadius_continuous).inter
    (isOpen_lt flatRadius_continuous continuous_const)
  have sub : openFullRing r₁ r₂ ⊆ fullRing r₁ r₂ := fun y hy => ⟨hy.1.le,hy.2.le⟩
  have ring (y : Plane) (hy : y ∈ openFullRing r₁ r₂) : planeC y ∈ BridgeTail.ringP false R := by
    refine ⟨?_,?_,fun h => by simp at h⟩
    · rw [planeC_norm]; exact h₁.trans_lt hy.1
    · rw [planeC_norm]; exact hy.2.trans_le h₂
  have eg (y : Plane) (hy : y ∈ openFullRing r₁ r₂) : flatMap f y = flatGraph h y := by
    unfold flatMap flatGraph
    refine (graphPoint_ext ?_ ?_ ?_).symm
    · simp [horizontalEndGraphPoint,planeC_apply]
    · simp [horizontalEndGraphPoint,planeC_apply]
    · rw [ef y hy]; simp [horizontalEndGraphPoint]
  have egn (y : Plane) (hy : y ∈ openFullRing r₁ r₂) :
      (fun y => p+L (flatMap f y)) =ᶠ[𝓝 y] fun y => p+L (flatGraph h y) := by
    filter_upwards [op.mem_nhds hy] with z hz
    rw [eg z hz]
  obtain ⟨σ,hσ,val⟩ := flat_graph_curvature hν hH p L (ringP_false_open R) sf pre ring
    (fun y hy => by rw [map_congr (egn y hy),nh y hy,eg y hy])
  have cu : ContinuousOn (fun y => R^2*H (p+L (flatGraph h y))) (fullRing r₁ r₂) :=
    continuousOn_const.mul ((curvature_continuous hν hH).comp cont mem)
  refine pair_closure hα sub clo cu fun x hx => ?_
  have v (y : Plane) (hy : y ∈ openFullRing r₁ r₂) :
      R^2*H (p+L (flatGraph h y)) = σ*(R^2*BridgeTail.graphCurv false f (planeC y)) := by
    have := val y hy
    rw [eg y hy] at this
    rw [this]; ring
  obtain ⟨b₁,b₂⟩ := bf _ (ring x hx)
  have E0 : 0 ≤ E := (abs_nonneg _).trans b₁
  refine ⟨by rw [v x hx,abs_mul,hσ,one_mul]; exact b₁,fun y hy => ?_⟩
  rw [v x hx,v y hy,← mul_sub,abs_mul,hσ,one_mul]
  refine (b₂ _ (ring y hy)).trans (mul_le_mul_of_nonneg_left ?_ E0)
  refine Real.rpow_le_rpow (by positivity) ?_ hα.le
  calc dist (planeC x) (planeC y)/R ≤ 2*dist x y/R := by gcongr; exact planeC_dist x y
    _ = 2/R*dist x y := by ring

/-- The horizontal distance is at most the chord of a vertical graph. -/
theorem flat_chord (h : Plane → ℝ) (x y : Plane) : dist x y ≤ ‖flatGraph h x-flatGraph h y‖ := by
  have c (i : Fin 3) := PiLp.norm_apply_le (flatGraph h x-flatGraph h y) i
  refine max_le ?_ ?_
  · have := c 0
    rw [PiLp.sub_apply] at this
    unfold flatGraph at this ⊢
    rwa [articlePregluingVerticalGraphPoint_coord0,articlePregluingVerticalGraphPoint_coord0,← dist_eq_norm] at this
  · have := c 1
    rw [PiLp.sub_apply] at this
    unfold flatGraph at this ⊢
    rwa [articlePregluingVerticalGraphPoint_coord1,articlePregluingVerticalGraphPoint_coord1,← dist_eq_norm] at this

end SteklovLean.Realization.Finite.StackOuter

module

public import SteklovLean.Realization.Finite.ArticleHalfRecenteringCoordinateBounds
public import SteklovLean.Realization.Finite.ArticleStackingBoundaryCurves

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Strict monotonicity of the edge coordinate along the stacking sheets.

Near a half centre the boundary curve of an adjacent sheet, read in the chart
of the cut frame with its small offset and slope, has a strictly increasing
tangential coordinate on the retained part of the base. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph (normalPhase endpoint endpoint_germ)

private abbrev Plane := ℝ × ℝ
private abbrev Frame := ℝ × (ℝ × ℝ)

/-- Uniform linearization in which the parameter may also move near the
compact set. -/
theorem uniform_nearby_linearization {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace P] [ProperSpace E]
    (H : P × E → E) (c : ℝ) (K : Set (P × E)) (hK : IsCompact K) {m : ℝ} (hm : 0 < m)
    (hH : ∀ z ∈ K, ContDiffAt ℝ ∞ H z)
    (hder : ∀ z ∈ K, horizontalPartialDerivative H z = c • ContinuousLinearMap.id ℝ E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ w : P, dist w z.1 < ε →
      ∀ x ∈ ball z.2 ε, ∀ y ∈ ball z.2 ε,
      ‖H (w,y) - H (w,x) - c • (y-x)‖ ≤ m*‖y-x‖ := by
  let D := fun z : P × E => horizontalPartialDerivative H z - c • ContinuousLinearMap.id ℝ E
  let S : Set (P × E) := {z | ContDiffAt ℝ 1 H z ∧ ‖D z‖ < m}
  have hsub : K ⊆ interior S := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    have hd : ContinuousAt D z :=
      (horizontalPartialDerivative_continuousAt (hH z hz)).sub continuousAt_const
    have hd0 : D z = 0 := by dsimp [D]; rw [hder z hz,sub_self]
    have hnear : ∀ᶠ w in 𝓝 z, ‖D w‖ < m := by
      apply hd.norm.eventually_lt_const
      change ‖D z‖ < m
      rw [hd0,norm_zero]
      exact hm
    have hsm : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 H w :=
      ((hH z hz).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
    exact hsm.and hnear
  obtain ⟨ε,hε,hεsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hsub
  refine ⟨ε,hε,?_⟩
  intro z hz w hw x hx y hy
  have hmem (u : E) (hu : u ∈ ball z.2 ε) : (w,u) ∈ S := by
    apply interior_subset (hεsub ?_)
    apply mem_cthickening_of_dist_le (w,u) z ε K hz
    rw [Prod.dist_eq]
    exact max_le hw.le (le_of_lt hu)
  have hdif (u : E) (hu : u ∈ ball z.2 ε) : DifferentiableAt ℝ (fun q => H (w,q)) u :=
    ((hmem u hu).1.differentiableAt (by norm_num)).comp u
      ((differentiableAt_const w).prodMk differentiableAt_id)
  have hbd (u : E) (hu : u ∈ ball z.2 ε) :
      ‖fderiv ℝ (fun q => H (w,q)) u - c • ContinuousLinearMap.id ℝ E‖ ≤ m := (hmem u hu).2.le
  exact (convex_ball _ _).norm_image_sub_le_of_norm_fderiv_le' hdif hbd hx hy

/-- The boundary point at phase `z.2` in the frame `z.1 = (θ,(b,p))`. -/
def cutFramePoint (c : ℝ) (z : Frame × Plane) : ExteriorAmbient :=
  articleHalfRecenteringQTranspose z.1.2.1 z.1.2.2
    (articleAnnulusInverseFrameLinear c z.1.1 0
      (endpoint (edgePhase (edgeMark c z.1.1,z.2),z.2.2)))

/-- Edge coordinate in the cut frame with parameters `(θ,(b,p))`. -/
def cutEdgeChart (c : ℝ) (z : Frame × Plane) : Plane :=
  ((sphereChartInverse (cutFramePoint c z)).ofLp 1,c*z.2.2)

theorem cutEdgeChart_zero (c θ : ℝ) (w : Plane) :
    cutEdgeChart c ((θ,(0,0)),w) = edgeChart (edgeMark c θ,w) := by
  unfold cutEdgeChart edgeChart cutFramePoint
  dsimp only
  rw [articleHalfRecenteringQTranspose_zero_parameters]
  rfl

private theorem axis_ne : sphereChartXAxis + sphereChartXAxis ≠ 0 := by
  intro e
  have h := congrArg (fun X : ExteriorAmbient => X.ofLp 0) e
  norm_num [sphereChartXAxis] at h

theorem cutPhase_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : Frame × Plane => edgePhase (edgeMark c z.1.1,z.2))
      ((θ,(0,0)),0) := by
  have h : ContDiffAt ℝ ∞ edgePhase
      ((fun z : Frame × Plane => (edgeMark c z.1.1,z.2)) ((θ,(0,0)),0)) :=
    edgePhase_smooth hc hc1 θ
  have hm : ContDiffAt ℝ ∞ (fun z : Frame × Plane => (edgeMark c z.1.1,z.2))
      ((θ,(0,0)),0) := by
    unfold edgeMark
    fun_prop
  exact ContDiffAt.comp (g := edgePhase) (f := fun z : Frame × Plane => (edgeMark c z.1.1,z.2))
    _ h hm

theorem cutPhase_centre (c θ : ℝ) :
    edgePhase (edgeMark c θ,0) = normalPhase c (Real.artanh c,θ) := by
  simp [edgePhase,edgeMark]

theorem cutEndpoint_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : Frame × Plane =>
      endpoint (edgePhase (edgeMark c z.1.1,z.2),z.2.2)) ((θ,(0,0)),0) := by
  have h : ContDiffAt ℝ ∞ endpoint
      ((fun z : Frame × Plane => (edgePhase (edgeMark c z.1.1,z.2),z.2.2))
        ((θ,(0,0)),0)) := by
    change ContDiffAt ℝ ∞ endpoint (edgePhase (edgeMark c θ,0),0)
    rw [cutPhase_centre]
    exact (boundary_endpoint hc hc1 θ).1
  have hs : ContDiffAt ℝ ∞ (fun z : Frame × Plane => z.2.2) ((θ,(0,0)),0) := by fun_prop
  exact ContDiffAt.comp (g := endpoint)
    (f := fun z : Frame × Plane => (edgePhase (edgeMark c z.1.1,z.2),z.2.2))
    _ h ((cutPhase_smooth hc hc1 θ).prodMk hs)

theorem cutFrameZero_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (fun z : Frame × Plane => articleAnnulusInverseFrameLinear c z.1.1 0
      (endpoint (edgePhase (edgeMark c z.1.1,z.2),z.2.2))) ((θ,(0,0)),0) := by
  let x : Frame × Plane := ((θ,(0,0)),0)
  have hR := articleAnnulusAzimuthRotation_joint_contDiff.contDiffAt.comp x
    ((show ContDiffAt ℝ ∞ (fun z : Frame × Plane => -z.1.1) x by fun_prop).prodMk
      (cutEndpoint_smooth hc hc1 θ))
  have hQ := articleHalfRecenteringQTranspose_joint_contDiff.contDiffAt.comp x
    ((show ContDiffAt ℝ ∞ (fun _ : Frame × Plane =>
      ((articleAnnulusBoundaryChartDisplacement c,0) : ℝ × ℝ)) x by fun_prop).prodMk hR)
  simp only [articleAnnulusInverseFrameLinear_apply,articleAnnulusHalfCenterFrame_inverse_apply]
  exact hQ

theorem recentering_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {W : F → ExteriorAmbient} {g : F → ℝ × ℝ} {x : F} (hg : ContDiffAt ℝ ∞ g x)
    (hW : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (fun z => articleHalfRecenteringQTranspose (g z).1 (g z).2 (W z)) x := by
  have h := articleHalfRecenteringQTranspose_joint_contDiff.contDiffAt (x := (g x,W x))
  exact ContDiffAt.comp (f := fun z => (g z,W z)) x h (hg.prodMk hW)

theorem cutFramePoint_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (cutFramePoint c) ((θ,(0,0)),0) :=
  recentering_contDiffAt (g := fun z : Frame × Plane => z.1.2) contDiffAt_fst.snd
    (cutFrameZero_smooth hc hc1 θ)

theorem cutFramePoint_centre {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    cutFramePoint c ((θ,(0,0)),0) = sphereChartXAxis := by
  change articleHalfRecenteringQTranspose 0 0 (articleAnnulusInverseFrameLinear c θ 0
    (endpoint (edgePhase (edgeMark c θ,0),(0:ℝ)))) = _
  rw [articleHalfRecenteringQTranspose_zero_parameters,cutPhase_centre,
    (boundary_endpoint hc hc1 θ).2.1,articleAnnulusInverseFrameLinear_apply]
  exact articleAnnulusHalfCenterFrame_symm_center hc hc1 θ 0

theorem cutEdgeChart_smooth {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    ContDiffAt ℝ ∞ (cutEdgeChart c) ((θ,(0,0)),0) := by
  have hV := cutFramePoint_smooth hc hc1 θ
  have he := cutFramePoint_centre hc hc1 θ
  let x : Frame × Plane := ((θ,(0,0)),0)
  have hi : ContDiffAt ℝ ∞ sphereChartInverse (cutFramePoint c x) := by
    rw [he]
    exact (sphereChartInverse_contDiffAt_of_not_southPole _ axis_ne).of_le (by simp)
  have hh := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp x
    (hi.comp x hV)
  have hs : ContDiffAt ℝ ∞ (fun z : Frame × Plane => c*z.2.2) x := by fun_prop
  exact hh.prodMk hs

theorem cutEdgeChart_linear {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (θ : ℝ) :
    horizontalPartialDerivative (cutEdgeChart c) ((θ,(0,0)),0) =
      c • ContinuousLinearMap.id ℝ Plane := by
  rw [← edgeChart_linear hc hc1 θ]
  unfold horizontalPartialDerivative
  congr 1
  funext w
  exact cutEdgeChart_zero c θ w

/-- The chart at the stacking parameter `c = 4/5`. -/
def stackEdgeChart : Frame × Plane → Plane := cutEdgeChart (4/5)

theorem stackEdgeChart_smooth (θ : ℝ) : ContDiffAt ℝ ∞ stackEdgeChart ((θ,(0,0)),0) :=
  cutEdgeChart_smooth (by norm_num) (by norm_num) θ

theorem stackEdgeChart_linear (θ : ℝ) :
    horizontalPartialDerivative stackEdgeChart ((θ,(0,0)),0) =
      (4/5:ℝ) • ContinuousLinearMap.id ℝ Plane :=
  cutEdgeChart_linear (by norm_num) (by norm_num) θ

/-- The first coordinate increases at speed at least one half along graphs of
slope at most one, uniformly for small offset and slope of the frame. -/
theorem stackEdgeChart_increasing :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (θ : Real.Angle) (b p : ℝ) (x y : Plane), |b| < ε → |p| < ε →
      ‖x‖ < ε → ‖y‖ < ε → x.1 ≤ y.1 → |y.2-x.2| ≤ y.1-x.1 →
      (y.1-x.1)/2 ≤ (stackEdgeChart ((θ.toReal,(b,p)),y)).1 -
        (stackEdgeChart ((θ.toReal,(b,p)),x)).1 := by
  let K : Set (Frame × Plane) := (fun t : ℝ => ((t,(0,0)),0)) '' Icc (-Real.pi) Real.pi
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  obtain ⟨ε,hε,H⟩ := uniform_nearby_linearization stackEdgeChart (4/5) K hK
    (m := 3/10) (by norm_num)
    (by rintro _ ⟨t,_,rfl⟩; exact stackEdgeChart_smooth t)
    (by rintro _ ⟨t,_,rfl⟩; exact stackEdgeChart_linear t)
  refine ⟨ε,hε,?_⟩
  intro θ b p x y hb hp hx hy hxy hs
  have h := H ((θ.toReal,(0,0)),0) ⟨_,abs_le.mp (Real.Angle.abs_toReal_le_pi θ),rfl⟩
    (θ.toReal,(b,p)) (by simp [Prod.dist_eq,hb,hp])
    x (by simpa [mem_ball] using hx) y (by simpa [mem_ball] using hy)
  have hh := (norm_fst_le _).trans h
  change ‖(stackEdgeChart ((θ.toReal,(b,p)),y)).1 - (stackEdgeChart ((θ.toReal,(b,p)),x)).1 -
    4/5*(y.1-x.1)‖ ≤ 3/10*‖y-x‖ at hh
  have hn : ‖y-x‖ = y.1-x.1 := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    rw [abs_of_nonneg (sub_nonneg.mpr hxy),max_eq_left hs]
  rw [hn,Real.norm_eq_abs] at hh
  linarith [(abs_le.mp hh).1]

/-- Tangential coordinate of an ambient point in the cut frame. -/
def stackEdgeCoord (θ : Real.Angle) (b p : ℝ) (Z : ExteriorAmbient) : ℝ :=
  (sphereChartInverse (stackCutFrame θ b p Z)).ofLp 1

theorem stackEdgeChart_graph (θ : Real.Angle) (b p s : ℝ) (f : stackCylinder → ℝ) :
    (stackEdgeChart ((θ.toReal,(b,p)),(s,f (boundaryCylinderPoint (4/5) (edgeShift θ s))))).1 =
      stackEdgeCoord θ b p (stackBoundaryCurve f (edgeShift θ s)) := by
  let q := boundaryCylinderPoint (4/5) (edgeShift θ s)
  have eq : q = (q.1,((θ.toReal+s : ℝ) : AddCircle (2*Real.pi))) := by
    rw [AddCircle.coe_add,show (θ.toReal : AddCircle (2*Real.pi)) = θ from Real.Angle.coe_toReal _]
    rfl
  have h : (annulusCylinderPosition (4/5) q,articleAnnulusCylinderNormal (4/5) q) =
      normalPhase (4/5) (Real.artanh (4/5),θ.toReal+s) := by
    rw [eq,annulusCylinderPosition_coe,articleAnnulusCylinderNormal_coe]
    rfl
  change _ = stackEdgeCoord θ b p (endpoint ((annulusCylinderPosition (4/5) q,
    articleAnnulusCylinderNormal (4/5) q),f q))
  rw [h]
  rfl

theorem stackBase_chord {ell k : ℕ} {n : ℕ → ℕ} {a : (i : ℕ) → Fin (n i) → Real.Angle}
    {ρ : ℝ} {θ : Real.Angle} (h : θ ∈ retainedAngles (stackBase a ell ρ k))
    (j : stackMarks ell n k) : ρ ≤ angleChord (θ - a j.1.val.val j.2) := by
  refine (h j).trans ?_
  have ha : 0 ≤ angleChord (θ - a j.1.val.val j.2) := norm_nonneg _
  apply (sq_le_sq₀ dist_nonneg ha).mp
  rw [ambient_chord_identity]
  change (annulusRadius (4/5) (Real.artanh (4/5))-annulusRadius (4/5) (Real.artanh (4/5)))^2 +
    annulusRadius (4/5) (Real.artanh (4/5))*annulusRadius (4/5) (Real.artanh (4/5))*
      angleChord (θ - a j.1.val.val j.2)^2 +
      (neckScale (4/5) * (Real.artanh (4/5)-Real.artanh (4/5)))^2 ≤ _
  rw [annulusRadius_boundary (by norm_num) (by norm_num)]
  nlinarith [sq_nonneg (angleChord (θ - a j.1.val.val j.2))]

/-- Two-point bound of one interface between two boundary angles which avoid
its centres. The arc between them may contain centres. -/
theorem stack_interface_difference :
    ∃ C : ℝ, 0 < C ∧ ∀ {ell i : ℕ} {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
      {w : (i : ℕ) → Fin (N i) → ℝ} {ρ L t : ℝ} {θ : Real.Angle}, 0 < ρ → 0 ≤ L →
      stackMass ell N w L → |t| ≤ 1/2 →
      (0 < i ∧ i < ell → ∀ j, ρ ≤ angleChord (θ - a i j) ∧
        ρ ≤ angleChord (edgeShift θ t - a i j)) →
      |stackingInterfaceField ell N a w i (boundaryCylinderPoint (4/5) (edgeShift θ t)) -
        stackingInterfaceField ell N a w i (boundaryCylinderPoint (4/5) θ)| ≤
          L*((ρ⁻¹+C)*|t|) := by
  obtain ⟨C,hC,H⟩ := boundary_trace_difference
  refine ⟨C,hC,?_⟩
  intro ell i N a w ρ L t θ hρ hL hm ht away
  unfold stackingInterfaceField
  by_cases hi : 0 < i ∧ i < ell
  · simp only [ite_eq_left hi]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine weighted_abs_bound (w i) _ (hm i hi) (by positivity) fun j => ?_
    let v := a i j
    let x := (θ-v).toReal
    have hx : |x| ≤ Real.pi := Real.Angle.abs_toReal_le_pi _
    have hu : |x+t| ≤ 2*Real.pi := by linarith [abs_add_le x t,Real.pi_gt_three]
    have he : (x : Real.Angle) = θ-v := Real.Angle.coe_toReal _
    have he' : ((x+t : ℝ) : Real.Angle) = edgeShift θ t - v := by
      rw [Real.Angle.coe_add,he]
      unfold edgeShift
      abel
    have h := H (c := 4/5) (by norm_num) (by norm_num) hρ hu
      (show |x| ≤ 2*Real.pi by linarith [Real.pi_pos])
      (by rw [he']; exact (away hi j).2) (by rw [he]; exact (away hi j).1) v
    have h0 := boundary_trace_lift (4/5) v θ 0
    rw [show edgeShift θ 0 = θ by simp [edgeShift],add_zero] at h0
    rw [boundary_trace_lift (4/5) v θ t,h0]
    rwa [add_sub_cancel_left] at h
  simp only [ite_eq_right hi,sub_self,abs_zero]
  positivity

/-- For small `τ` every physical sheet has slope at most one between any two
retained boundary angles at distance at most one half. -/
theorem stack_sheet_lipschitz (n : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ k, ∀ θ ∈ retainedAngles (stackBase a (m+2) (Real.sqrt τ) k), ∀ t : ℝ, |t| ≤ 1/2 →
        edgeShift θ t ∈ retainedAngles (stackBase a (m+2) (Real.sqrt τ) k) →
        |u k (boundaryCylinderPoint (4/5) (edgeShift θ t)) -
          u k (boundaryCylinderPoint (4/5) θ)| ≤ |t| := by
  obtain ⟨C,hC,H⟩ := stack_interface_difference
  have hN := stackSize_pos n m
  let B := 2 * (stackSize n m * Real.exp 1)
  have hB : 0 < B := by unfold B; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    hr.eventually_lt_const (by positivity : 0 < 1/(B*(1+C)))] with τ ht ht1 small
  change 0 < τ at ht
  intro v q z hq hq1 hs data α a u k θ hθ t ht' hθ'
  obtain ⟨mass,_⟩ := stack_physical_bounds hq hq1 ht hs (stacking_exp_neg_abs_log τ ht ht1) data
  have hρ := Real.sqrt_pos.mpr ht
  have away (i : ℕ) (hik : i = k-1 ∨ i = k) (hi : 0 < i ∧ i < m+2) (j) :
      Real.sqrt τ ≤ angleChord (θ - a i j) ∧
        Real.sqrt τ ≤ angleChord (edgeShift θ t - a i j) := by
    let J : stackMarks (m+2) (stackingHeightSourceCount n) k := ⟨⟨⟨i,hi.2⟩,hi.1,hik⟩,j⟩
    exact ⟨stackBase_chord hθ J,stackBase_chord hθ' J⟩
  have h₁ := H hρ (by positivity) mass ht' (away (k-1) (Or.inl rfl))
  have h₂ := H hρ (by positivity) mass ht' (away k (Or.inr rfl))
  have hle : B*τ*((Real.sqrt τ)⁻¹+C) ≤ 1 := by
    have hs' : Real.sqrt τ * (B*(1+C)) ≤ 1 := by
      have := (lt_div_iff₀ (by positivity)).mp small
      linarith
    have hr1 : Real.sqrt τ ≤ 1 := Real.sqrt_le_one.mpr ht1.le
    have e : τ * (Real.sqrt τ)⁻¹ = Real.sqrt τ := by
      nth_rewrite 1 [← Real.mul_self_sqrt ht.le]
      field_simp
    have e' : τ ≤ Real.sqrt τ := by nlinarith [Real.mul_self_sqrt ht.le]
    calc
      B*τ*((Real.sqrt τ)⁻¹+C) = B*(τ*(Real.sqrt τ)⁻¹)+B*C*τ := by ring
      _ ≤ B*Real.sqrt τ + B*C*Real.sqrt τ := by
        rw [e]
        linarith [mul_le_mul_of_nonneg_left e' (show 0 ≤ B*C by positivity)]
      _ ≤ 1 := by linarith
  have key := mul_le_mul_of_nonneg_right hle (abs_nonneg t)
  have eu : u k (boundaryCylinderPoint (4/5) (edgeShift θ t)) -
      u k (boundaryCylinderPoint (4/5) θ) =
      (stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
          (stackingPhysicalWaist n m v q τ z) (k-1) (boundaryCylinderPoint (4/5) (edgeShift θ t)) -
        stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
          (stackingPhysicalWaist n m v q τ z) (k-1) (boundaryCylinderPoint (4/5) θ)) -
      (stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
          (stackingPhysicalWaist n m v q τ z) k (boundaryCylinderPoint (4/5) (edgeShift θ t)) -
        stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
          (stackingPhysicalWaist n m v q τ z) k (boundaryCylinderPoint (4/5) θ)) := by
    unfold u stackingSheetField
    simp only [boundaryCylinderPoint]
    ring
  rw [eu]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  unfold B at key
  linarith

/-- Strict monotonicity of the edge coordinate on the retained base angles of
an adjacent sheet, uniformly for offsets and slopes `O(√τ)`. -/
theorem stack_edgeCoord_strictMonoOn (n : ℕ → ℕ) (m : ℕ) {κ M : ℝ} (hκ : 0 < κ) (hM : 0 < M) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ (θ : Real.Angle) (b p : ℝ),
        |b| ≤ κ*Real.sqrt τ → |p| ≤ κ*Real.sqrt τ →
        StrictMonoOn (fun s : ℝ => stackEdgeCoord θ b p (stackBoundaryCurve (u k) (edgeShift θ s)))
          {s | |s| ≤ M*Real.sqrt τ ∧
            edgeShift θ s ∈ retainedAngles (stackBase a (m+2) (Real.sqrt τ) k)} := by
  obtain ⟨ε,hε,mono⟩ := stackEdgeChart_increasing
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stack_sheet_lipschitz n m,stack_physical_small n m (half_pos hε),
    self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    h.eventually_lt_const (Real.exp_pos (-12)),
    hr.eventually_lt_const (by positivity : 0 < ε/κ),
    hr.eventually_lt_const (by positivity : 0 < ε/M),
    hr.eventually_lt_const (by positivity : 0 < 1/(4*M))] with τ lip small ht ht1 hlog h₁ h₂ h₃
  change 0 < τ at ht
  intro v q z hq hq1 hs data α a u k hk θ b p hb hp
  rw [lt_div_iff₀ (by positivity)] at h₁ h₂ h₃
  have et := stacking_exp_neg_abs_log τ ht ht1
  have hl : 12 < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hlog,neg_le_abs (Real.log τ)]
  have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
    et.symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs et data
  have hN := stackSize_pos n m
  have height (φ : Real.Angle) (hφ : φ ∈ retainedAngles (stackBase a (m+2) (Real.sqrt τ) k)) :
      |u k (boundaryCylinderPoint (4/5) φ)| < ε := by
    have sub := stackBase_retained a ht ht1 hl hφ
    have keep : boundaryCylinderPoint (4/5) φ ∈
        stackRetained (m+2) (stackingHeightSourceCount n) a τ k :=
      ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
    have bd := (stack_relative ht ht1.le (by positivity) bm k (ba k hk) _ keep).2
    rw [stack_centre_unit,mul_one] at bd
    linarith [bd.trans small]
  rintro s ⟨hs',hsb⟩ t ⟨ht',htb⟩ hst
  have hd : |t-s| ≤ 1/2 := by linarith [abs_sub t s]
  have e : edgeShift (edgeShift θ s) (t-s) = edgeShift θ t := by
    unfold edgeShift
    rw [Real.Angle.coe_sub]
    abel
  have hlip := lip v q z hq hq1 hs data k _ hsb (t-s) hd (by rw [e]; exact htb)
  rw [e,abs_of_pos (sub_pos.mpr hst)] at hlip
  have H := mono θ b p (s,u k (boundaryCylinderPoint (4/5) (edgeShift θ s)))
    (t,u k (boundaryCylinderPoint (4/5) (edgeShift θ t))) (by linarith) (by linarith)
    (by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_lt (by dsimp only; linarith) (height _ hsb))
    (by
      rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      exact max_lt (by dsimp only; linarith) (height _ htb)) hst.le hlip
  rw [stackEdgeChart_graph,stackEdgeChart_graph] at H
  dsimp only at H ⊢
  linarith

end SteklovLean.Realization.Finite.BridgeScale

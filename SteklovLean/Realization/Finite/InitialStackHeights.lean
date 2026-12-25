module

public import SteklovLean.Realization.Finite.ArticleStackingCollarGraph
public import SteklovLean.Realization.Finite.InitialOuterHeight
public import SteklovLean.Realization.Finite.InitialStackCompare

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The outer graphs of the half bridges of the stacking

The outer graph of a half bridge is the vertical graph of an adjacent sheet in the moved cut frame. A
normal endpoint over the annulus with the value of the field of this sheet lies on that graph.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

/-- **Identification of the outer height of the stacking.** -/
theorem stack_outer_height (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let ρ := Real.sqrt τ
      ∀ k ∈ Finset.Icc 1 (M+2), ∀ j : stackMarks (M+2) (stackingHeightSourceCount N) k,
      ∀ b p : ℝ, |b| ≤ κ*ρ → |p| ≤ κ*ρ →
      let θ := a j.1.val.val j.2
      ∀ (g : Plane → stackCylinder) (h : Plane → ℝ),
        stackSheetGraph θ b p ρ (u k) (stackBase a (M+2) ρ k) g h →
      ∀ y : EPlane, ((y 0,y 1) : Plane) ∈ halfAnnulus ρ →
      ∀ v : Plane, 0 ≤ v.1 → (4/5:ℝ) • v ∈ halfBox (y 0,y 1) (ρ/2) →
      ∀ H : ℝ, |H| ≤ 1/2 →
        AnnulusGraph.ExpEndpoint (annulusPosition (4/5) (Real.artanh (4/5)+v.1) (θ.toReal+v.2))
          (annulusNormal (Real.artanh (4/5)+v.1) (θ.toReal+v.2))
          (u k (collarSource (4/5) θ ((4/5:ℝ) • v)))
          (stackFrame θ b p (sphereChart (AuxGraph.emb y H))) →
        h (y 0,y 1) = H := by
  obtain ⟨κ,r,hκ,hr,atlas⟩ := stack_collar_atlas N M hd
  obtain ⟨δ,hδ,src⟩ := collarSource_bounds
  obtain ⟨ε,hε,proper⟩ := outerSheet_proper
  refine ⟨κ,hκ,?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [atlas,stack_collar_height N M one_pos,self_mem_nhdsWithin,
    hrt.eventually_lt_const hδ,hrt.eventually_lt_const hε,
    hrt.eventually_lt_const (by positivity : 0 < r/20),
    hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/40),
    hrt.eventually_lt_const (by positivity : 0 < d/100)]
    with τ atl height ht hδ' hε' hr' hρ1 hρd
  change 0 < τ at ht
  intro w q z hq hq1 hs sep data α a u ρ k hk j b p hb hp θ g h G y hy v hv hbox H hH hE
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < δ at hδ'
  change ρ < ε at hε'
  change ρ < r/20 at hr'
  change ρ < 1/40 at hρ1
  change ρ < d/100 at hρd
  obtain ⟨A,_⟩ := atl w q z hq hq1 hs sep data k hk j b p hb hp
  let x := collarSource (4/5) θ ((4/5:ℝ) • v)
  obtain ⟨n₁,n₂⟩ := halfAnnulus_norm hy
  have size : 3*ρ/2 ≤ ‖(4/5:ℝ) • v‖ ∧ ‖(4/5:ℝ) • v‖ ≤ 5*ρ := by
    have h1 := norm_sub_norm_le ((y 0,y 1) : Plane) ((4/5:ℝ) • v)
    rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le ((4/5:ℝ) • v) ((y 0,y 1) : Plane)
    constructor <;> linarith [hbox.2]
  obtain ⟨s1,s2,s3,s4⟩ := src (by norm_num : (1/2:ℝ) ≤ 4/5) (by norm_num) pos hδ'.le θ _ hbox.1
    size.1 size.2
  have hx : x ∈ stackCollarPatch a (M+2) ρ k r θ :=
    ⟨⟨stack_near_mark_base sep hρd j s3 s4,s2⟩,s1.trans_lt (by linarith),by linarith [s4]⟩
  obtain ⟨b1,b2⟩ := G.base _ hy
  have bl := G.base_lift _ hy
  have hg : g (y 0,y 1) ∈ stackCollarPatch a (M+2) ρ k r θ := by
    refine ⟨⟨b1,?_⟩,bl.trans_lt (by linarith),by linarith⟩
    have h1 := (le_abs_self _).trans ((norm_fst_le _).trans bl)
    change ((g (y 0,y 1)).1 : ℝ)-Real.artanh (4/5) ≤ _ at h1
    linarith
  have hf := height w q z hq hq1 hs data k hk x hx.1.1 θ hx.2.2
  rw [one_mul] at hf
  have ext : 1 ≤ ‖annulusCylinderPosition (4/5) x‖ :=
    annulusCylinderPosition_exterior (by norm_num) (by norm_num) x
  obtain ⟨_,_,_,uniq⟩ := proper (c := 4/5) (by norm_num) (by norm_num) {x} (u k) isClosed_singleton
    (continuousOn_singleton _ _) (fun p hp => by
      rw [mem_singleton_iff] at hp
      rw [hp]
      exact (hf.trans hε'.le).trans (le_mul_of_one_le_right hε.le ext))
  obtain ⟨e₁,e₂,_⟩ := collarSource_position (c := 4/5) (by norm_num) θ hv
  have eZ : outerSheet (4/5) (u k) x = stackFrame θ b p (sphereChart (AuxGraph.emb y H)) :=
    (uniq x rfl _).mp (by rw [e₁,e₂]; exact hE)
  -- the chart coordinates of this point
  have ny : ‖y‖ ≤ 2*‖((y 0,y 1) : Plane)‖ := by
    have h := planeLift_norm (planeCoords y)
    rwa [planeLift_coords] at h
  have small : ‖AuxGraph.emb y H‖ < 1 := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]
    linarith
  have den : 0 < sphereChartDenom (AuxGraph.emb y H) := sphereChartDenom_pos_of_norm_lt_one _ small
  have back : sphereChartInverse (stackCutFrame θ b p (outerSheet (4/5) (u k) x)) =
      AuxGraph.emb y H := by
    rw [eZ,stackCutFrame_frame]
    exact sphereChartInverse_leftInverse_of_denom_pos _ den
  have coords : stackCollarCoord θ b p (outerSheet (4/5) (u k) x) = (y 0,y 1) := by
    change ((sphereChartInverse (stackCutFrame θ b p (outerSheet (4/5) (u k) x))).ofLp 0,
      (sphereChartInverse (stackCutFrame θ b p (outerSheet (4/5) (u k) x))).ofLp 1) = _
    rw [back]
    simp [AuxGraph.emb,sphereChartHorizontalInclusion,sphereChartVertical]
  have same : g (y 0,y 1) = x := by
    have h1 : collarMetric x (g (y 0,y 1)) ≤
        4*‖stackCollarCoord θ b p (outerSheet (4/5) (u k) (g (y 0,y 1)))-
          stackCollarCoord θ b p (outerSheet (4/5) (u k) x)‖ := (A _ hx _ hg).1
    rw [G.horizontal _ hy,coords,sub_self,norm_zero,mul_zero] at h1
    have a1 : |((x.1 : ℝ))-(g (y 0,y 1)).1| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      have := abs_nonneg (Real.Angle.toReal ((g (y 0,y 1)).2-x.2))
      rw [abs_sub_comm]
      unfold collarMetric at h1
      linarith
    have a2 : Real.Angle.toReal ((g (y 0,y 1)).2-x.2) = 0 := by
      refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
      have := abs_nonneg (((g (y 0,y 1)).1 : ℝ)-x.1)
      unfold collarMetric at h1
      linarith
    refine Prod.ext (Subtype.ext ?_) ?_
    · linarith [abs_eq_zero.mp a1]
    · exact sub_eq_zero.mp (Real.Angle.toReal_eq_zero_iff.mp a2)
  have gr := G.graph _ hy
  rw [same,eZ] at gr
  have e3 := congrArg (stackCutFrame θ b p) gr
  rw [stackCutFrame_frame,stackCutFrame_frame] at e3
  have pt : articlePregluingVerticalGraphPoint h (y 0,y 1) = AuxGraph.emb y (h (y 0,y 1)) := by
    ext i
    fin_cases i <;> simp [articlePregluingVerticalGraphPoint,AuxGraph.emb,
      sphereChartHorizontalInclusion,sphereChartVertical]
  rw [pt] at e3
  have hh := G.height_le _ hy
  have small' : ‖AuxGraph.emb y (h (y 0,y 1))‖ < 1 := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]
    linarith
  have e4 := congrArg sphereChartInverse e3
  rw [sphereChartInverse_leftInverse_of_denom_pos _ (sphereChartDenom_pos_of_norm_lt_one _ small'),
    sphereChartInverse_leftInverse_of_denom_pos _ den] at e4
  have e5 := congrArg (fun X : ExteriorAmbient => X.ofLp 2) e4
  simpa [AuxGraph.emb,sphereChartHorizontalInclusion,sphereChartVertical] using e5

end SteklovLean.Realization.Finite.InitialError

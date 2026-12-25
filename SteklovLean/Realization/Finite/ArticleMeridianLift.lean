module

public import SteklovLean.Realization.Finite.ArticleMeridianCoordinate
public import SteklovLean.Realization.Finite.ArticleMixedSource

@[expose] public section

/-! Real lifts of the difference from the prescribed angle on a full seam. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem angular_correction {X : Type} [TopologicalSpace X] {u v : X → ℂ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ x, ‖u x - v x‖ < ‖v x‖) :
    ∃ f : C(X,ℝ), ∀ x, (f x : Real.Angle) =
      (Complex.arg (u x) : Real.Angle) - (Complex.arg (v x) : Real.Angle) := by
  have nv (x) := norm_pos_iff.mp ((norm_nonneg _).trans_lt (h x))
  have nu (x) : u x ≠ 0 := by
    intro e
    simpa [e] using h x
  have hp (x) : u x / v x ∈ Complex.slitPlane := by
    left
    have b : ‖u x / v x - 1‖ < 1 := by
      rw [div_sub_one (nv x),norm_div]
      exact (div_lt_one (norm_pos_iff.mpr (nv x))).mpr (h x)
    have m := (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt b)).1
    simp only [Complex.sub_re,Complex.one_re] at m
    linarith
  exact ⟨⟨fun x => Complex.arg (u x / v x),continuous_iff_continuousAt.mpr fun x =>
    (Complex.continuousAt_arg (hp x)).comp (f := fun z => u z / v z) (hu.div hv nv).continuousAt⟩,
    fun x => Complex.arg_div_coe_angle (nu x) (nv x)⟩

variable {U V : Type} [Fintype U] [Fintype V] {c τ d κ : ℝ}
variable {A : FiniteDoublingData c U V}

theorem fullGraphs.seam_source_disk (h : fullGraphs A τ d)
    (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c) (ht : 0 < τ)
    (hs : fullShellControl A τ d κ) (i : Fin 2) (j : U) (φ : Real.Angle) :
    let p := (A.fullPole j).val
    let ρ := Real.sqrt τ
    (h.sourceEdge hc hc1 ht i j φ).2.val ∈ fullSourceDisk p (400*ρ) (fullRay (4*ρ) φ) (ρ/8) := by
  intro p ρ
  let q := (h.sourceEdge hc hc1 ht i j φ).2.val
  let y := fullRay (4*ρ) φ
  have hy : y ∈ fullAnnulus ρ := by
    apply fullCircle_subset (Real.sqrt_pos.mpr ht)
    rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
    exact mem_range_self _
  have m : q ∈ fullShell p ρ := (h hc hc1 i j).choose_spec.choose_spec.2.2.1 hy
  have hu := m.2
  have hx : ‖cylinderPoleCoordinates p q‖ < 400*ρ := by
    have h' := cylinderPoleChordSeparation_ge_flatRadius_div_three p q
    change physicalRadiusFlatDisplacement (cylinderPoleCoordinates p q) / 3 ≤ _ at h'
    have hl := ambient_chord_lower hn p q
    change centreDistance p q ≤ 15*ρ at hu
    unfold centreDistance at hu
    linarith [(physicalRadiusFlatDisplacement_norm_bounds (cylinderPoleCoordinates p q)).1,
      show 0 < ρ from Real.sqrt_pos.mpr ht]
  obtain ⟨_,_,flat,small,_⟩ := hs i j
  have e : fullSheetPlane hc hc1 p (doublingSheets τ d A i) q = y := by
    unfold fullSheetPlane
    have a := (h hc hc1 i j).choose_spec.choose_spec.2.2.2.1 y hy
    change articlePregluingVerticalGraphProjection ((fullPlace hc hc1 p).symm
      (outerSheet c (doublingSheets τ d A i) ((h hc hc1 i j).choose y))) = y
    rw [← a]
    simp [p,articlePregluingVerticalGraphProjection,articlePregluingVerticalGraphPoint]
  refine ⟨hx,?_⟩
  change physicalProjectedCoordinates p q ∈ Metric.closedBall y (ρ/8)
  rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev,← e]
  apply (fullSheetPlane_error hc hc1 p q _ (flat q m)).trans
  linarith [mul_le_mul_of_nonneg_right (small q m) (norm_nonneg (cylinderPoleCoordinates p q))]

theorem fullGraphs.seam_lift :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c τ d κ : ℝ} {A : FiniteDoublingData c U V}
      (h : fullGraphs A τ d) (hc : 0 < c) (hc1 : c < 1) (_hn : 1/4 ≤ neckScale c)
      (ht : 0 < τ), Real.sqrt τ < ε → fullShellControl A τ d κ →
      ∀ (i : Fin 2) (j : U), ∃ f : C(Real.Angle,ℝ), ∀ φ : Real.Angle,
        (f φ : Real.Angle) = (Complex.arg (poleDisk (A.fullPole j).val
          (ofOriginal (h.sourceEdge hc hc1 ht i j φ).2.val)) : Real.Angle) - φ := by
  obtain ⟨ε,hε,H⟩ := poleDisk_seam_estimate
  refine ⟨ε,hε,?_⟩
  intro c τ d κ A h hc hc1 hn ht he hs i j
  let p := (A.fullPole j).val
  let a := annulusRadius c p.1
  let r := 4*Real.sqrt τ
  let q := fun φ => (h.sourceEdge hc hc1 ht i j φ).2.val
  let u := fun φ => (a : ℂ) * poleDisk p (ofOriginal (q φ))
  let v := fun φ => planeNumber (fullRay r φ)
  have hr : Continuous (fullRay r) :=
    (continuous_const.mul Real.Angle.continuous_cos).prodMk
      (continuous_const.mul Real.Angle.continuous_sin)
  have hq : Continuous q := by
    apply (h hc hc1 i j).choose_spec.choose_spec.1.comp_continuous hr
    intro φ
    apply fullCircle_subset (Real.sqrt_pos.mpr ht)
    rw [← fullCircle_range (Real.sqrt_pos.mpr ht)]
    exact mem_range_self _
  let _ := cylinderFilledTopology (Real.artanh c)
  have ho := isOpenEmbedding_ofOriginal (cylinderSingleEndCharts (Real.artanh c))
    (cylinderSingleEndRadii _) (cylinderSingleEndGeometry _).radius_pos
    (cylinderSingleEndGeometry _).target_eq
  have hu : Continuous u := continuous_const.mul
    ((poleDisk_continuous p).comp (ho.continuous.comp hq))
  have hv : Continuous v := Complex.continuous_ofReal.comp hr.fst |>.add
    ((Complex.continuous_ofReal.comp hr.snd).mul (continuous_const (y := Complex.I))) |>.congr
      (by intro φ; apply Complex.ext <;> simp [v,planeNumber])
  obtain ⟨f,hf⟩ := angular_correction hu hv fun φ =>
    H hc hc1 (Real.sqrt_pos.mpr ht) he p (q φ) φ (h.seam_source_disk hc hc1 hn ht hs i j φ)
  refine ⟨f,fun φ => ?_⟩
  rw [hf,show (Complex.arg (v φ) : Real.Angle) = φ from
    fullAngle_ray (by unfold r; positivity) φ]
  unfold u
  rw [Complex.arg_real_mul _ (annulusRadius_pos hc hc1 _)]

end SteklovLean.Realization.Finite.BridgeScale

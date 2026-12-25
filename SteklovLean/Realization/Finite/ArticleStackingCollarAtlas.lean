module

public import SteklovLean.Realization.Finite.ArticleStackingCollarBound
public import SteklovLean.Realization.Finite.ArticleStackingCollarChart
public import SteklovLean.Realization.Finite.ArticleStackingWindows

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The stacking sheets as graphs over the interpolation half annulus of each
adjacent mark, in the moved cut frame of the bridge. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

private abbrev Plane := ℝ × ℝ

/-- Height bound for the sheets close to a mark. -/
theorem stack_collar_height (n : ℕ → ℕ) (m : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackBase a (m+2) (Real.sqrt τ) k,
      ∀ θ : Real.Angle, centreDistance (boundaryCylinderPoint (4/5) θ) x ≤ 16 * Real.sqrt τ →
        |u k x| ≤ κ * Real.sqrt τ := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stackFactor_small n m (half_pos hκ),self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-12)),
    hr.eventually_lt_const (by norm_num : (0:ℝ)<1/20)]
    with τ small ht ht1 hlog hρ
  change 0 < τ at ht
  intro v q z hq hq1 hs data α a u k hmem x hx θ near
  have et := stacking_exp_neg_abs_log τ ht ht1
  have hl : 12 < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hlog,neg_le_abs (Real.log τ)]
  have sub := stackBase_retained a ht ht1 hl hx
  have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
    et.symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have keep : x ∈ stackRetained (m+2) (stackingHeightSourceCount n) a τ k :=
    ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs et data
  have := stackSize_pos n m
  have bd : |u k x| ≤ stackFactor n m τ * ‖annulusCylinderPosition (4/5) x‖ :=
    (stack_relative ht ht1.le (by positivity) bm k (ba k hmem) x keep).2
  let P := annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) θ)
  let X := annulusCylinderPosition (4/5) x
  have hP : ‖P‖ = 1 := stack_centre_unit θ
  change dist P X ≤ _ at near
  rw [dist_comm,dist_eq_norm] at near
  have hX : ‖X‖ ≤ 2 := by linarith [norm_sub_norm_le X P]
  apply bd.trans
  change stackFactor n m τ * ‖X‖ ≤ _
  linarith [mul_le_mul small hX (norm_nonneg X) (by positivity)]

/-- The mark has small horizontal coordinates in the moved frame. -/
theorem cutCollarChart_mark :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {ρ b p : ℝ}, 0 < ρ → ρ ≤ 1 → |b| ≤ κ*ρ → |p| ≤ κ*ρ → ∀ θ : ℝ,
      ‖(cutCollarChart (4/5) ((θ,(b,p)),0)).1‖ ≤ ρ/20 ∧
        |(sphereChartInverse (cutCollarPoint (4/5) ((θ,(b,p)),0))).ofLp 2| ≤ ρ/20 := by
  obtain ⟨κ,hκ,shift⟩ := stack_frame_shift
  refine ⟨κ,hκ,fun {ρ b p} hr hr1 hb hp θ => ?_⟩
  let X := articleHalfRecenteringQTranspose b p sphereChartXAxis
  have hx : ‖sphereChartXAxis‖ = 1 := by simp [sphereChartXAxis]
  have e : cutCollarPoint (4/5) ((θ,(b,p)),0) = X := by
    change articleHalfRecenteringQTranspose b p (articleAnnulusInverseFrameLinear (4/5) θ 0
      (AnnulusGraph.endpoint (collarPhase (edgeMark (4/5) θ,0),(0:ℝ)))) = _
    rw [collarPhase_centre,(boundary_endpoint (by norm_num) (by norm_num) θ).2.1,
      articleAnnulusInverseFrameLinear_apply]
    exact congrArg (articleHalfRecenteringQTranspose b p)
      (articleAnnulusHalfCenterFrame_symm_center (by norm_num) (by norm_num) θ 0)
  have hs : ‖X - sphereChartXAxis‖ ≤ ρ/64 := shift hr hr1 hb hp _ (by rw [hx]; norm_num)
  have hn : ‖X‖ = 1 := (articleHalfRecenteringQTranspose_norm b p _).trans hx
  have h1 : |X.ofLp 1| ≤ ρ/64 := by
    have := (PiLp.norm_apply_le (X - sphereChartXAxis) (1 : Fin 3)).trans hs
    simpa [sphereChartXAxis,Real.norm_eq_abs] using this
  have h2 : |X.ofLp 2| ≤ ρ/64 := by
    have := (PiLp.norm_apply_le (X - sphereChartXAxis) (2 : Fin 3)).trans hs
    simpa [sphereChartXAxis,Real.norm_eq_abs] using this
  have hden : 39/10 ≤ ‖X + sphereChartXAxis‖^2 := by
    have h1 : ‖(2:ℝ) • sphereChartXAxis‖ = 2 := by rw [norm_smul,hx]; simp
    have h2 := norm_sub_norm_le ((2:ℝ) • sphereChartXAxis) (sphereChartXAxis - X)
    rw [show (2:ℝ) • sphereChartXAxis - (sphereChartXAxis - X) = X + sphereChartXAxis by
      rw [two_smul]; abel,h1,norm_sub_rev] at h2
    nlinarith
  constructor
  swap
  · rw [e,sphereChartInverse_second_transverse_coord,abs_mul,abs_mul,
      abs_of_pos (by positivity : 0 < 2/‖X + sphereChartXAxis‖^2),abs_two,div_mul_eq_mul_div,
      div_le_iff₀ (by linarith)]
    nlinarith
  change ‖((sphereChartInverse (cutCollarPoint (4/5) ((θ,(b,p)),0))).ofLp 0,
    (sphereChartInverse (cutCollarPoint (4/5) ((θ,(b,p)),0))).ofLp 1)‖ ≤ _
  rw [e,sphereChartInverse_axis_coord,sphereChartInverse_first_transverse_coord,hn,Prod.norm_def]
  refine max_le (by simp; positivity) ?_
  rw [Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos (by positivity : 0 < 2/‖X + sphereChartXAxis‖^2),abs_two,div_mul_eq_mul_div,
    div_le_iff₀ (by linarith)]
  nlinarith

/-- Collar points of sheet `k` close to the mark `θ`. -/
def stackCollarPatch {n : ℕ → ℕ} (a : (i : ℕ) → Fin (n i) → Real.Angle) (ell : ℕ) (ρ : ℝ)
    (k : ℕ) (r : ℝ) (θ : Real.Angle) : Set stackCylinder :=
  {x ∈ stackCollar a ell ρ k | ‖collarLift θ x‖ < r ∧
    centreDistance (boundaryCylinderPoint (4/5) θ) x ≤ 16*ρ}


/-- The horizontal coordinates of the moved cut frame have a Lipschitz inverse
on the collar patch of an adjacent mark, and the image contains the half annulus
`2ρ ≤ |y| ≤ 9ρ/2`, `y₁ ≥ 0`, with its straight edge attained on the rim. -/
theorem stack_collar_atlas (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ κ r : ℝ, 0 < κ ∧ 0 < r ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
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
      let S := stackCollarPatch a (M+2) ρ k r θ
      let P := fun x => stackCollarCoord θ b p (outerSheet (4/5) (u k) x)
      (∀ x ∈ S, ∀ y ∈ S, collarMetric x y ≤ 4*‖P y - P x‖ ∧
        ‖P y - P x - (4/5:ℝ) • (collarLift θ y - collarLift θ x)‖ ≤
          1/40*‖collarLift θ y - collarLift θ x‖) ∧ ∀ y ∈ wideHalfAnnulus ρ, ∃ x ∈ S,
        centreDistance (boundaryCylinderPoint (4/5) θ) x ≤ 15*ρ ∧ ‖collarLift θ x‖ ≤ 10*ρ ∧
        P x = y ∧ (y.1 = 0 → x = boundaryCylinderPoint (4/5) x.2) := by
  obtain ⟨κ,hκ,mark⟩ := cutCollarChart_mark
  obtain ⟨ε,hε,H⟩ := stackCollarChart_error (m := 1/40) (by norm_num)
  obtain ⟨δ,hδ,src⟩ := collarSource_bounds
  refine ⟨κ,min ε 1,hκ,by positivity,?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stack_collar_height N M one_pos,stack_collar_lipschitz N M (half_pos one_pos),
    stackBoundaryCurve_sphere N M,self_mem_nhdsWithin,hr.eventually_lt_const hδ,
    hr.eventually_lt_const (by positivity : 0 < ε/20),
    hr.eventually_lt_const (by positivity : 0 < ε/κ),
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/40),
    hr.eventually_lt_const (by positivity : 0 < d/100)]
    with τ height lip sph ht hδ' hε' hεκ hρ1 hρd
  change 0 < τ at ht
  intro w q z hq hq1 hs sep data α a u ρ k hk j b p hb hp θ S P
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < δ at hδ'
  change ρ < ε/20 at hε'
  change ρ < ε/κ at hεκ
  change ρ < 1/40 at hρ1
  change ρ < d/100 at hρd
  have hκρ : κ*ρ < ε := by rw [mul_comm]; exact (lt_div_iff₀ hκ).mp hεκ
  let f := u k
  let W := fun x : stackCylinder => (collarLift θ x,f x)
  have hP (x) : (cutCollarChart (4/5) ((θ.toReal,(b,p)),W x)).1 = P x :=
    stackCollarChart_graph θ b p x f
  have hf (x) (hx : x ∈ stackCollar a (M+2) ρ k)
      (hn : centreDistance (boundaryCylinderPoint (4/5) θ) x ≤ 16*ρ) : |f x| ≤ ρ :=
    (height w q z hq hq1 hs data k hk x hx.1 θ hn).trans_eq (one_mul _)
  -- the sheet height varies less than the base point
  have hdf (x) (hx : x ∈ stackCollar a (M+2) ρ k) (y) (hy : y ∈ stackCollar a (M+2) ρ k)
      (hx1 : ‖collarLift θ x‖ < 1) (hy1 : ‖collarLift θ y‖ < 1) :
      ‖W y - W x‖ = ‖collarLift θ y - collarLift θ x‖ := by
    have h1 := lip w q z hq hq1 hs data k hk x hx y hy
    have h2 := collarLift_difference θ x y hx1 hy1
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
    exact max_eq_left (by
      change |u k y - u k x| ≤ _
      linarith)
  constructor
  · intro x hx y hy
    have hsmall (x) (hx : x ∈ S) : ‖W x‖ < ε := by
      rw [Prod.norm_def,Real.norm_eq_abs]
      exact max_lt (lt_min_iff.mp hx.2.1).1 ((hf x hx.1 hx.2.2).trans_lt (by linarith))
    have h1 := H θ b p (W x) (W y) (hb.trans_lt hκρ) (hp.trans_lt hκρ) (hsmall x hx) (hsmall y hy)
    rw [hP,hP,hdf x hx.1 y hy.1 (lt_min_iff.mp hx.2.1).2 (lt_min_iff.mp hy.2.1).2] at h1
    have h2 := collarLift_difference θ x y (lt_min_iff.mp hx.2.1).2 (lt_min_iff.mp hy.2.1).2
    have h3 := norm_sub_norm_le ((4/5:ℝ) • ((W y).1 - (W x).1)) (P y - P x)
    have h4 : ‖(4/5:ℝ) • ((W y).1 - (W x).1)‖ = 4/5 * ‖collarLift θ y - collarLift θ x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4/5)]
    rw [norm_sub_rev ((4/5:ℝ) • ((W y).1 - (W x).1)),h4] at h3
    exact ⟨by linarith [norm_nonneg (collarLift θ y - collarLift θ x)],h1⟩
  intro y hy
  obtain ⟨hy0,hl,hu⟩ := hy
  let B := halfBox y (ρ/2)
  let g := collarSource (4/5) θ
  have size (x) (hx : x ∈ B) : 3*ρ/2 ≤ ‖x‖ ∧ ‖x‖ ≤ 5*ρ := by
    have h1 := norm_sub_norm_le y x
    rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le x y
    constructor <;> linarith [hx.2]
  have hg (x) (hx : x ∈ B) : g x ∈ stackCollar a (M+2) ρ k ∧ ‖collarLift θ (g x)‖ ≤ 10*ρ ∧
      collarLift θ (g x) = (4/5:ℝ)⁻¹ • x ∧
      centreDistance (boundaryCylinderPoint (4/5) θ) (g x) ≤ 15*ρ := by
    obtain ⟨h1,h2,h3,h4⟩ := src (by norm_num : (1/2:ℝ) ≤ 4/5) (by norm_num) pos hδ'.le θ x hx.1
      (size x hx).1 (size x hx).2
    refine ⟨⟨?_,h2⟩,h1,
      collarSource_lift (by norm_num) θ x hx.1 (by linarith [(size x hx).2]),h4⟩
    intro l
    by_cases hjl : l = j
    · subst l
      exact h3
    have h5 := stack_marks_separated sep l j hjl
    have h6 := dist_triangle (annulusCylinderPosition (4/5) (stackCentre a l))
      (annulusCylinderPosition (4/5) (g x)) (annulusCylinderPosition (4/5) (stackCentre a j))
    change 4/15*d ≤ dist _ _ at h5
    change dist _ _ ≤ 15*ρ at h4
    rw [dist_comm] at h4
    change dist (annulusCylinderPosition (4/5) (g x))
      (annulusCylinderPosition (4/5) (stackCentre a j)) ≤ 15*ρ at h4
    change ρ ≤ dist _ _
    linarith
  have hWn (x) (hx : x ∈ B) : ‖W (g x)‖ ≤ 10*ρ := by
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact max_le (hg x hx).2.1 ((hf _ (hg x hx).1 (by linarith [(hg x hx).2.2.2])).trans
      (by linarith))
  have hbase (x) (hx : x ∈ B) : (4/5:ℝ) • (W (g x)).1 = x := by
    change (4/5:ℝ) • collarLift θ (g x) = x
    rw [(hg x hx).2.2.1,smul_inv_smul₀ (by norm_num)]
  have hdisp (x) (hx : x ∈ B) : ‖P (g x)-x‖ ≤ ρ/2 := by
    have h1 := H θ b p 0 (W (g x)) (hb.trans_lt hκρ) (hp.trans_lt hκρ) (by simpa using hε)
      ((hWn x hx).trans_lt (by linarith))
    rw [hP,sub_zero,smul_sub,hbase x hx] at h1
    simp only [Prod.fst_zero,smul_zero,sub_zero] at h1
    have h2 := (mark pos (by linarith) hb hp θ.toReal).1
    have h3 := norm_add_le (P (g x) - (cutCollarChart (4/5) ((θ.toReal,(b,p)),0)).1 - x)
      (cutCollarChart (4/5) ((θ.toReal,(b,p)),0)).1
    rw [show P (g x) - (cutCollarChart (4/5) ((θ.toReal,(b,p)),0)).1 - x +
      (cutCollarChart (4/5) ((θ.toReal,(b,p)),0)).1 = P (g x) - x by abel] at h3
    linarith [hWn x hx]
  have hlip (x) (hx : x ∈ B) (y) (hy : y ∈ B) :
      ‖P (g y)-P (g x)-(y-x)‖ ≤ 1/2*‖y-x‖ := by
    have h1 := H θ b p (W (g x)) (W (g y)) (hb.trans_lt hκρ) (hp.trans_lt hκρ)
      ((hWn x hx).trans_lt (by linarith)) ((hWn y hy).trans_lt (by linarith))
    rw [hP,hP,smul_sub,hbase x hx,hbase y hy,
      hdf _ (hg x hx).1 _ (hg y hy).1 ((hg x hx).2.1.trans_lt (by linarith))
        ((hg y hy).2.1.trans_lt (by linarith)),(hg x hx).2.2.1,(hg y hy).2.2.1,← smul_sub,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < (4/5)⁻¹)] at h1
    exact h1.trans (by nlinarith [norm_nonneg (y-x)])
  have hrim (x : Plane) (h0 : x.1 = 0) : g x = boundaryCylinderPoint (4/5) (g x).2 := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    simp [g,collarSource,h0,boundaryCylinderPoint]
  have hedge (x) (hx : x ∈ B) (h0 : x.1 = 0) : (P (g x)).1 = 0 := by
    have eq := hrim x h0
    have hu' : ‖outerSheet (4/5) f (g x)‖ = 1 := by
      have hm := (hg x hx).1.1
      rw [eq] at hm ⊢
      exact sph w q z hq hq1 hs data k hk (g x).2 hm
    change (sphereChartInverse (stackCutFrame θ b p (outerSheet (4/5) f (g x)))).ofLp 0 = 0
    rw [sphereChartInverse_axis_coord,stackCutFrame_norm,hu']
    ring
  obtain ⟨x,hx,hpx⟩ := halfBox_preimage (P ∘ g) hy0 (half_pos pos).le hdisp hlip hedge
  refine ⟨g x,⟨(hg x hx).1,(hg x hx).2.1.trans_lt (lt_min (by linarith) (by linarith)),?_⟩,
    (hg x hx).2.2.2,(hg x hx).2.1,hpx,fun hy1 => hrim x ?_⟩
  · linarith [(hg x hx).2.2.2]
  -- the horizontal chart is increasing in the inward direction
  have hx' : ((0,x.2) : Plane) ∈ B := by
    refine ⟨le_rfl,le_trans ?_ hx.2⟩
    rw [Prod.norm_def,Prod.norm_def]
    refine max_le_max ?_ le_rfl
    simp [hy1]
  have h1 := (norm_fst_le _).trans (hlip _ hx' x hx)
  have h2 : (P (g x)).1 = 0 := (congrArg Prod.fst hpx).trans hy1
  have h3 : ‖x - (0,x.2)‖ = |x.1| := by simp [Prod.norm_def]
  rw [h3,Prod.fst_sub,Prod.fst_sub,h2,hedge _ hx' rfl] at h1
  simp only [sub_self,Prod.fst_sub,sub_zero,zero_sub,norm_neg,Real.norm_eq_abs] at h1
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

end SteklovLean.Realization.Finite.BridgeScale

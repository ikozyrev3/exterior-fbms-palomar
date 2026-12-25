module

public import SteklovLean.Realization.Finite.ArticleStackingCuts

@[expose] public section

/-! Chart validity on the retained stacking collar. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem stackCutFrame_regular (θ : Real.Angle) {b : ℝ} (p : ℝ) (hb : |b| ≤ 1)
    (Z : ExteriorAmbient)
    (hz : ‖Z - annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) θ)‖ ≤ 1) :
    stackCutFrame θ b p Z + sphereChartXAxis ≠ 0 := by
  let L := articleHalfRecenteringQTransposeLinearIsometry b p
  let X := articleAnnulusInverseFrameLinear (4/5) θ.toReal 0 Z
  have hX : ‖L X - L sphereChartXAxis‖ ≤ 1 := by
    rw [← map_sub,L.norm_map]
    exact (boundary_frame_band (by norm_num : (0:ℝ)<4/5) (by norm_num) θ Z).1.trans_le hz
  have h := (PiLp.norm_apply_le (L X - L sphereChartXAxis) (0 : Fin 3)).trans hX
  have e : L sphereChartXAxis = articleHalfRecenteringCandidateAxis b p :=
    articleHalfRecenteringQTranspose_chartAxis b p
  intro bad
  have hz' : L X = -sphereChartXAxis := eq_neg_of_add_eq_zero_left bad
  rw [hz',e] at h
  simp [Real.norm_eq_abs,articleHalfRecenteringCandidateAxis,sphereChartXAxis,
    EuclideanSpace.single] at h
  have hp : 0 < articleHalfRecenteringCandidateFirst b := by
    unfold articleHalfRecenteringCandidateFirst
    apply div_pos _ (by positivity)
    nlinarith [abs_le.mp hb]
  linarith [(abs_le.mp h).1]

theorem stack_centre_unit (θ : Real.Angle) :
    ‖annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) θ)‖ = 1 := by
  have h := (boundary_frame_band (by norm_num : (0:ℝ)<4/5) (by norm_num) θ 0).1
  simpa [sphereChartXAxis] using h.symm

def stackFactor (n : ℕ → ℕ) (m : ℕ) (τ : ℝ) :=
  11 * (4 * ((m+2 : ℕ) : ℝ) * (τ * (2*|Real.log τ|))) +
    2 * (stackSize n m * (τ * Real.exp 1)) * stackPoleBound τ

theorem stackFactor_small (n : ℕ → ℕ) (m : ℕ) {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, stackFactor n m τ ≤ κ * Real.sqrt τ := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using h.sqrt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ ht using Real.sqrt_pos.mpr ht
  filter_upwards [hr.eventually (stack_physical_small n m (half_pos hk)),self_mem_nhdsWithin]
    with τ small ht
  change 0 < τ at ht
  have hρ := (Real.sqrt_pos.mpr ht)
  have hb := mul_le_mul_of_nonneg_right small (show 0 ≤ 2 * Real.sqrt τ by positivity)
  unfold stackFactor stackPoleBound
  unfold stackPoleBound at hb
  rw [Real.log_sqrt ht.le,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  ring_nf at hb
  simp only [Real.sq_sqrt ht.le] at hb
  have hM := modeConstant_nonneg
  have hN := stackSize_pos n m
  have H : 0 ≤ stackSize n m * τ * Real.exp 1 * (1/|2*criticality (4/5)| + modeConstant) := by
    positivity
  ring_nf at H ⊢
  linarith only [hb,H]

theorem stack_shell_regular (n : ℕ → ℕ) (m : ℕ) :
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
      let Z := outerSheet (4/5) (u k) x
      ‖Z - annulusCylinderPosition (4/5) x‖ ≤ Real.sqrt τ / 4 ∧
      ∀ b p : ℝ, |b| ≤ 1 → stackCutFrame θ b p Z + sphereChartXAxis ≠ 0 := by
  obtain ⟨δ,κ,hd,hk,shift⟩ := outer_sheet_shift
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stackFactor_small n m (half_pos hk),self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-12)),
    hr.eventually_lt_const hd,hr.eventually_lt_const (by norm_num : (0:ℝ)<1/20)]
    with τ small ht ht1 hlog hδ hρ
  change 0 < τ at ht
  intro v q z hq hq1 hs data α a u k hmem x hx θ near Z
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
  have bnd : |u k x| ≤ κ * Real.sqrt τ := by
    apply bd.trans
    change stackFactor n m τ * ‖X‖ ≤ _
    linarith [mul_le_mul small hX (norm_nonneg X) (by positivity)]
  have sh : ‖Z-X‖ ≤ Real.sqrt τ / 4 :=
    shift (by norm_num : (0:ℝ)<4/5) (by norm_num) (Real.sqrt_pos.mpr ht) hδ.le (u k) x bnd
  refine ⟨sh,fun b p hb => stackCutFrame_regular θ p hb Z ?_⟩
  change ‖Z-P‖ ≤ _
  linarith [norm_sub_le_norm_sub_add_norm_sub Z X P]


end SteklovLean.Realization.Finite.BridgeScale

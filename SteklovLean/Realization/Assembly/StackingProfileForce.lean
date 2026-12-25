module

public import SteklovLean.Realization.Analytic.HalfCollarUnique
public import SteklovLean.Realization.Analytic.StackingCollar
public import SteklovLean.Realization.Analytic.StackingMiddleClose
public import SteklovLean.Realization.Assembly.StackingGraphForce
public import SteklovLean.Realization.Assembly.StackingPlateauForce
public import SteklovLean.Realization.Assembly.StackingSheetForce
public import SteklovLean.Realization.Assembly.StackingTubeCollar

@[expose] public section

/-! # The profiles of the stackings in the collars are locally one function of continuous data

Near a mark the surface is the graph of a function in the recentred chart: the plateau, the interpolation of the construction and the graph of
the outer sheet. `stack_profile_local`: this function is locally one function of the data of the plateau, the data of the sheet and the point,
with six derivatives across the circles and across the straight edge. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.InitialError
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ → ℕ} {m : ℕ}

local notation "V" => ℂ × ℝ
local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- A point of a graph on an auxiliary normal, read in the recentred chart. -/
theorem tube_of_space {r : ℝ} (hr : TubeRadius r) {θ : Real.Angle} {p : Pl} (hp : ‖p‖ < r) {f : Pl → ℝ} {y w : ℂ} {t : ℝ} (hy : ‖((y, t) : V)‖ < r) (y0 : y ≠ 0) (hw : w.re < 1)
    (h : stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (w.re, w.im))) = endpoint (halfPhase (4 / 5) θ.toReal y, t)) : stackTube p (y, t) = (w, pull f w) := by
  have e := recentred_tube h
  refine hr.read θ.toReal hy ⟨?_, fun h0 => ?_⟩ e
  · change 0 < sphereChartDenom (chartVec ((w, pull f w) : V))
    unfold sphereChartDenom
    rw [(chartVec_coord ((w, pull f w) : V)).1]
    change 0 < 1 - w.re + _
    linarith [sq_nonneg ‖chartVec ((w, pull f w) : V)‖]
  · change recentreFrame p (sphereChart (chartVec ((w, pull f w) : V))) + sphereChartXAxis = 0 at h0
    have z : recentre p (w, pull f w) = 0 := by
      have : sphereChartInverse (recentreFrame p (sphereChart (chartVec ((w, pull f w) : V)))) = 0 := by simp [sphereChartInverse, h0]
      unfold recentre
      rw [this, map_zero]
    obtain ⟨_, _, _, -, b⟩ := tube_bounds_half stackBox_compact stackBox_range
    have T0 : halfTube (4 / 5) 0 0 = 0 := (b (4 / 5, 0) ⟨rfl, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩).zero
    have l := (hr.tube p hp).2 (y, t) 0 hy (by rw [norm_zero]; exact hr.pos)
    have e1 : stackTube p (y, t) = stackTube p 0 := by
      unfold stackTube
      rw [T0, ← (hr.ends θ.toReal _ hy).2.2, e, z]
    rw [e1, sub_self, norm_zero, mul_zero, sub_zero] at l
    exact y0 (congrArg Prod.fst (norm_le_zero_iff.mp l))

/-- A function with small jets at the scale `s` is `1`-Lipschitz on the convex parts of the ring. -/
theorem ring_lipschitz {h : ℂ → ℝ} {μ s : ℝ} (hs : 0 < s) (hμ : μ ≤ s) (j : RingJets true 3 μ fun w => h (s • w)) {D : Set ℂ} (cD : Convex ℝ D) (hD : ∀ y ∈ D, y ∈ side true ∧ s / 2 < ‖y‖ ∧ ‖y‖ < 2 * s) :
    (∀ y ∈ D, |h y| ≤ μ) ∧ ∀ y ∈ D, ∀ y' ∈ D, |h y - h y'| ≤ ‖y - y'‖ := by
  have sc (y : ℂ) : s • (s⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have mem (y : ℂ) (hy : y ∈ D) : s⁻¹ • y ∈ unitRing true := by
    obtain ⟨h1, h2, h3⟩ := hD y hy
    refine ⟨?_, ?_⟩
    · change 0 ≤ (s⁻¹ • y).re
      rw [Complex.smul_re, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hs.le) h1
    · change 1 / 2 < ‖s⁻¹ • y‖ ∧ ‖s⁻¹ • y‖ < 2
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div, lt_div_iff₀ hs, div_lt_iff₀ hs]
      constructor <;> linarith
  refine ⟨fun y hy => ?_, fun y hy y' hy' => ?_⟩
  · have := j.2 0 (by norm_num) _ (mem y hy)
    rw [norm_iteratedFDerivWithin_zero, sc] at this
    exact this
  · let E := (fun y : ℂ => s⁻¹ • y) '' D
    have cE : Convex ℝ E := cD.smul s⁻¹
    have sub : E ⊆ unitRing true := by rintro _ ⟨y, hy, rfl⟩; exact mem y hy
    have k := cE.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := fun w => h (s • w)) (f' := fderivWithin ℝ (fun w => h (s • w)) (unitRing true)) (C := μ)
      (fun x hx => ((j.1.differentiableOn (by norm_num)) x (sub hx)).hasFDerivWithinAt.mono sub)
      (fun x hx => by
        have := j.2 1 (by norm_num) x (sub hx)
        rwa [norm_iteratedFDerivWithin_one _ (unitRing_unique true x (sub hx))] at this) ⟨y', hy', rfl⟩ ⟨y, hy, rfl⟩
    dsimp only at k
    rw [sc, sc, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hs.le] at k
    refine k.trans ?_
    rw [← mul_assoc]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [← div_eq_mul_inv]
    exact (div_le_one hs).mpr hμ

theorem LocalProfile.comp {X P Q E : Type} [TopologicalSpace X] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set X}
    {L : X → P} (Λ : P →L[ℝ] Q) {f : X → ℂ → E} {x₀ : X} {w₀ : ℂ} (h : LocalProfile s (fun x => Λ (L x)) f x₀ w₀) : LocalProfile s L f x₀ w₀ := by
  obtain ⟨T, cT, ev⟩ := h
  exact ⟨fun y => T (Λ y.1, y.2), ContDiffAt.comp (L x₀, w₀) (g := T) (f := fun y : P × ℂ => (Λ y.1, y.2)) cT ((Λ.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd), ev⟩

/-- `f` is the profile of the stacking at the bridge `(i, j)` on the side `sign`: the plateau, the interpolation of the construction, and beyond `4√τ` a graph lying in the outer sheet. -/
def IsStackProfile (W : Pl → Pl) (κ' d r₀ A β : ℝ) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (i : ℕ) (j : Fin (stackingHeightSourceCount n i)) (sign : ℝ) (f : Pl → ℝ) : Prop :=
  let θ := stackingPhysicalAngle n m v z i j
  let p := heightCentre v q τ z i j
  let u := heightSheets v q τ z (stackSide i sign)
  ∃ (B : ℝ → ℝ → ℝ) (outer : ℝ → Pl → ℝ) (g₀ : Pl → stackCylinder), bridgeGraph W κ' d r₀ A β v q τ z i j B ∧
    stackSheetGraph θ p.1 p.2 (Real.sqrt τ) u (stackBase (stackingPhysicalAngle n m v z) (m + 2) (Real.sqrt τ) (stackSide i sign)) g₀ (outer sign) ∧
    (∀ x ∈ side true, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane (heightGap W v q τ z i j)) (x.re, x.im) = f (x.re, x.im)) ∧
    (∀ x ∈ side true, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ), interpolant χ a k c' (Real.sqrt τ) B (gapPlane (heightGap W v q τ z i j)) outer sign (x.re, x.im) = f (x.re, x.im)) ∧
    ∀ x ∈ side true, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y ∈ side true, ‖y - x‖ ≤ 5 / 2 * Real.sqrt τ / 10 ∧
      stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im))) = endpoint (normalPhase (4 / 5) (markPoint (4 / 5) θ.toReal y), u (StackOuter.cylinderPoint T₀ (markPoint (4 / 5) θ.toReal y)))

/-- The outer sheets over the normals at the marks, for one member. -/
theorem stack_sheet_relations (n : ℕ → ℕ) (m : ℕ) {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) {d r : ℝ} (hd : 0 < d) (hr : TubeRadius r) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ)
    (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 → goodHeights v q τ d z → ∀ i, 0 < i ∧ i < m + 2 → ∀ (j : Fin (stackingHeightSourceCount n i)) (sign : ℝ),
      let θ := stackingPhysicalAngle n m v z i j
      let p := heightCentre v q τ z i j
      let u := heightSheets v q τ z (stackSide i sign)
      ‖p‖ < r ∧ (∀ s : ℝ, Real.sqrt τ / 4 ≤ s → s ≤ 8 * Real.sqrt τ → RingJets true 3 (Real.sqrt τ / 4) fun w => tubeHeight u θ (s • w)) ∧
      ∀ (κ' r₀ A β : ℝ) (f : Pl → ℝ), IsStackProfile W κ' d r₀ A β v q τ z i j sign f →
        (∀ (B : ℝ → ℝ → ℝ) (outer : ℝ → Pl → ℝ) (g₀ : Pl → stackCylinder),
          stackSheetGraph θ p.1 p.2 (Real.sqrt τ) u (stackBase (stackingPhysicalAngle n m v z) (m + 2) (Real.sqrt τ) (stackSide i sign)) g₀ (outer sign) →
          ∀ w ∈ side true, 3 * Real.sqrt τ ≤ ‖w‖ → ‖w‖ ≤ 4 * Real.sqrt τ → ∃ y ∈ side true, ‖y - w‖ ≤ Real.sqrt τ / 4 ∧ stackTube p (y, tubeHeight u θ y) = (w, outer sign (w.re, w.im))) ∧
        ∀ w ∈ side true, 4 * Real.sqrt τ ≤ ‖w‖ → ‖w‖ < 5 * Real.sqrt τ → ∃ y ∈ side true, ‖y - w‖ ≤ Real.sqrt τ / 4 ∧ stackTube p (y, tubeHeight u θ y) = (w, pull f w) := by
  obtain ⟨_, C₁, _, hC₁, middle⟩ := stacking_middle_close hW n m hd
  obtain ⟨C₂, hC₂, sheet⟩ := stacking_height_ring n m hd
  obtain ⟨δ₂, hδ₂, sheetnear⟩ := stack_sheet_near (show (0 : ℝ) < 1 / 4 by norm_num)
  have hr0 := hr.pos
  filter_upwards [middle, sheet, stack_collar_height n m one_pos, root_log_small (show 0 < min (min (min (r / 8) (1 / 8)) δ₂) (min (1 / (4 * C₂)) (min 1 δ₂ / (C₁ + 1))) by positivity), self_mem_nhdsWithin]
    with τ middle sheet collar sml ht v q z hq hq1 good i hi j sign θ p u
  change 0 < τ at ht
  obtain ⟨g1, g2, g3⟩ := good
  have s0 := Real.sqrt_pos.mpr ht
  have sq : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  obtain ⟨a1, a2, -⟩ := sml
  simp only [le_min_iff] at a1
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, -⟩ := a1
  obtain ⟨l1, l2⟩ := le_min_iff.mp (a2.trans (min_le_right _ _))
  have P0 : 0 ≤ Real.sqrt τ * |Real.log τ| := by positivity
  have T1 : τ * |Real.log τ| = Real.sqrt τ * |Real.log τ| * Real.sqrt τ := by linear_combination (-|Real.log τ|) * sq
  have l1' : C₂ * (τ * |Real.log τ|) ≤ Real.sqrt τ / 4 := by
    rw [le_div_iff₀ (by positivity)] at l1
    rw [T1]
    have := mul_le_mul_of_nonneg_right l1 s0.le
    linarith
  have l2' : C₁ * (τ * |Real.log τ|) ≤ min 1 δ₂ * Real.sqrt τ := by
    rw [le_div_iff₀ (by positivity)] at l2
    rw [T1]
    have := mul_le_mul_of_nonneg_right (show C₁ * (Real.sqrt τ * |Real.log τ|) ≤ min 1 δ₂ by linarith) s0.le
    linarith
  have pb : ‖p‖ ≤ min 1 δ₂ * Real.sqrt τ := by
    obtain ⟨⟨c1, c2⟩, -⟩ := middle v q z hq hq1 g1 g2 g3 i hi j
    exact (max_le c1 c2).trans l2'
  have pr : ‖p‖ < r := by
    have := mul_le_mul_of_nonneg_right (min_le_left 1 δ₂) s0.le
    linarith
  have sd : stackSide i sign = i ∨ stackSide i sign = i + 1 := by unfold stackSide; split_ifs <;> simp
  have jets (s : ℝ) (s1 : Real.sqrt τ / 4 ≤ s) (s2 : s ≤ 8 * Real.sqrt τ) : RingJets true 3 (Real.sqrt τ / 4) fun w => tubeHeight u θ (s • w) :=
    (sheet v q z hq hq1 g1 g2 g3 i hi j _ sd s s1 s2).2.mono l1'
  have ne0 {y w : ℂ} (h1 : ‖y - w‖ ≤ Real.sqrt τ / 4) (h2 : 3 * Real.sqrt τ ≤ ‖w‖) (h3 : ‖w‖ < 5 * Real.sqrt τ) : 2 * Real.sqrt τ < ‖y‖ ∧ ‖y‖ < 6 * Real.sqrt τ := by
    have a := norm_sub_norm_le y w
    have b := norm_sub_norm_le w y
    rw [norm_sub_rev] at b
    constructor <;> linarith
  have hb (y : ℂ) (y0 : y ∈ side true) (h1 : 2 * Real.sqrt τ < ‖y‖) (h2 : ‖y‖ < 6 * Real.sqrt τ) : |tubeHeight u θ y| ≤ Real.sqrt τ / 4 :=
    (ring_lipschitz (by positivity) (by linarith) (jets (3 * Real.sqrt τ) (by linarith) (by linarith)) (convex_singleton y) (by rintro _ rfl; exact ⟨y0, by linarith, by linarith⟩)).1 y rfl
  refine ⟨pr, jets, fun κ' r₀ A β f hf => ⟨fun _ outer g₀ G₀ w w0 w1 w2 => ?_, fun w w0 w1 w2 => ?_⟩⟩
  · obtain ⟨x, x1, x2⟩ := sheetnear _ _ _ (Real.sqrt τ) _ _ g₀ (outer sign) G₀ s0 e3 (pb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) s0.le))
      (fun y hy => by
        have h1 := G₀.base y hy
        have := collar v q z hq hq1 g1 g3 (stackSide i sign) (Finset.mem_Icc.mpr (by omega)) _ h1.1 θ (h1.2.trans (by linarith))
        rwa [one_mul] at this) w ⟨w0, by
          have flat : physicalRadiusFlatDisplacement (w.re, w.im) = ‖w‖ := by
            unfold physicalRadiusFlatDisplacement
            change Real.sqrt (articlePregluingRadiusSq (w.re, w.im)) = _
            rw [radiusSq_complex, Real.sqrt_sq (norm_nonneg _)]
          rw [flat]; exact ⟨w1, w2⟩⟩
    obtain ⟨-, m2, m3⟩ := halfMark_point (c := 4 / 5) (by norm_num) θ x
    have x1 : ‖halfMark (4 / 5) θ x - w‖ ≤ Real.sqrt τ / 4 := x1.trans (by linarith)
    refine ⟨_, m3, x1, ?_⟩
    have eF : tubeHeight u θ (halfMark (4 / 5) θ x) = u x / Collar.halfLength (4 / 5) θ.toReal (halfMark (4 / 5) θ x) := by unfold tubeHeight; rw [m2]
    rw [← eF] at x2
    obtain ⟨n1, n2⟩ := ne0 x1 w1 (by linarith)
    have hb := hb _ m3 n1 n2
    have := (hr.ends θ.toReal (halfMark (4 / 5) θ x, tubeHeight u θ (halfMark (4 / 5) θ x)) ((max_le (by change ‖halfMark (4 / 5) θ x‖ ≤ 6 * Real.sqrt τ; linarith) (hb.trans (by linarith))).trans_lt (by linarith : 6 * Real.sqrt τ < r))).2.2
    unfold stackTube
    rw [← this]
    exact x2
  · obtain ⟨_, _, _, -, -, -, -, h5⟩ := hf
    obtain ⟨y, y0, y1, y2⟩ := h5 w w0 w1 w2
    have y1 : ‖y - w‖ ≤ Real.sqrt τ / 4 := y1.trans (by linarith)
    obtain ⟨n1, n2⟩ := ne0 y1 (by linarith) w2
    have hb := hb y y0 n1 n2
    refine ⟨y, y0, y1, tube_of_space hr (θ := θ) pr ((max_le (by change ‖y‖ ≤ 6 * Real.sqrt τ; linarith) (hb.trans (by linarith))).trans_lt (by linarith : 6 * Real.sqrt τ < r)) (norm_pos_iff.mp (by linarith))
      ((Complex.re_le_norm w).trans_lt (by linarith)) (y2.trans ?_)⟩
    exact (halfPhase_sheet (by norm_num) (by norm_num) θ.toReal y0 _).symm

/-- The data of the surface in the collar of the bridge `(i, j)` in the sheet `k`. -/
abbrev CollarVector (n : ℕ → ℕ) (m i k : ℕ) : Type := PlateauVector n i × LiftedData Empty (stackMarks (m + 2) (stackingHeightSourceCount n) k)

/-- The data of the plateau and of the sheet. -/
def collarVector (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (i k : ℕ) (j : Fin (stackingHeightSourceCount n i)) (z : StackingNormalizedHeightInput n m) : CollarVector n m i k :=
  (plateauVector v q τ i j z, heightData v q τ k z)

/-- The middle height and slope as a linear function of the data. -/
def vectorCentre (n : ℕ → ℕ) (m i k : ℕ) : CollarVector n m i k →L[ℝ] Pl :=
  (ContinuousLinearMap.fst ℝ Pl _).comp ((ContinuousLinearMap.fst ℝ (MiddleFrame (middlePoles (stackingHeightSourceCount n) i)) _).comp (ContinuousLinearMap.fst ℝ (PlateauVector n i) _))

/-- The outer graph near a point of the ring `3√τ ≤ |w| < 19/4 √τ`. -/
theorem outer_graph_local {X : Type} [TopologicalSpace X] {s : Set X} {z : X → StackingNormalizedHeightInput n m} {x₀ : X} {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} {q τ d r : ℝ} (hr : TubeRadius r) (ht : 0 < τ)
    (sr : 7 * Real.sqrt τ < r) (sd : 6 * Real.sqrt τ < min d 3 / 2) {i : ℕ} (hi : 0 < i ∧ i < m + 2) (j : Fin (stackingHeightSourceCount n i)) (sign : ℝ) (hz : ContinuousOn z s) (hx₀ : x₀ ∈ s)
    (sep : stackingPhaseMetricSeparated n m v (z x₀).2.1 d) (cL : ContinuousOn (fun x => collarVector v q τ i (stackSide i sign) j (z x)) s) (pr : ∀ x ∈ s, ‖heightCentre v q τ (z x) i j‖ < r)
    (jets : ∀ x ∈ s, ∀ l : ℝ, Real.sqrt τ / 4 ≤ l → l ≤ 8 * Real.sqrt τ → RingJets true 3 (Real.sqrt τ / 4) fun w => tubeHeight (heightSheets v q τ (z x) (stackSide i sign)) (stackingPhysicalAngle n m v (z x) i j) (l • w))
    {w₀ : ℂ} (h0 : w₀ ∈ side true) (w1 : 3 * Real.sqrt τ ≤ ‖w₀‖) (w2 : ‖w₀‖ < 19 / 4 * Real.sqrt τ)
    (base : ∃ a₀ : ℝ, ∃ y ∈ side true, ‖y - w₀‖ ≤ Real.sqrt τ / 4 ∧ stackTube (heightCentre v q τ (z x₀) i j) (y, tubeHeight (heightSheets v q τ (z x₀) (stackSide i sign)) (stackingPhysicalAngle n m v (z x₀) i j) y) = (w₀, a₀)) :
    ∃ T : CollarVector n m i (stackSide i sign) × ℂ → ℝ, ContDiffAt ℝ 6 T (collarVector v q τ i (stackSide i sign) j (z x₀), w₀) ∧ ∀ᶠ y : X × ℂ in 𝓝[s ×ˢ side true] (x₀, w₀),
      ∀ w ∈ side true, ‖w - y.2‖ ≤ Real.sqrt τ / 4 → ∀ a : ℝ, stackTube (heightCentre v q τ (z y.1) i j) (w, tubeHeight (heightSheets v q τ (z y.1) (stackSide i sign)) (stackingPhysicalAngle n m v (z y.1) i j) w) = (y.2, a) →
        a = T (collarVector v q τ i (stackSide i sign) j (z y.1), y.2) := by
  have s0 := Real.sqrt_pos.mpr ht
  let k := stackSide i sign
  have hk : i = k - 1 ∨ i = k := by change i = stackSide i sign - 1 ∨ i = stackSide i sign; unfold stackSide; split_ifs <;> simp
  let J : stackMarks (m + 2) (stackingHeightSourceCount n) k := ⟨⟨⟨i, hi.2⟩, hi.1, hk⟩, j⟩
  let D : Set ℂ := side true ∩ ball w₀ (Real.sqrt τ / 2)
  have cD : Convex ℝ D := (side_convex true).inter (convex_ball _ _)
  have rD (y : ℂ) (hy : y ∈ D) : 5 / 2 * Real.sqrt τ < ‖y‖ ∧ ‖y‖ < 21 / 4 * Real.sqrt τ ∧ ‖w₀‖ - Real.sqrt τ / 2 < ‖y‖ ∧ ‖y‖ < ‖w₀‖ + Real.sqrt τ / 2 := by
    have h := mem_ball_iff_norm.mp hy.2
    have a := norm_sub_norm_le y w₀
    have b := norm_sub_norm_le w₀ y
    rw [norm_sub_rev] at b
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have lip (x : X) (hx : x ∈ s) := ring_lipschitz (by linarith) (by linarith) (jets x hx ‖w₀‖ (by linarith) (by linarith)) cD fun y hy => ⟨hy.1, by linarith [(rD y hy).2.2.1], by linarith [(rD y hy).2.2.2]⟩
  obtain ⟨a₀, y, y0, y1, y2⟩ := base
  have cP : ContDiff ℝ 6 (vectorCentre n m i k) := (vectorCentre n m i k).contDiff
  obtain ⟨T, cT, ev⟩ := graph_local (𝒯 := fun u : CollarVector n m i k × V => stackTube (vectorCentre n m i k u.1) u.2) (r := r) (D := D) (w₀ := w₀) (a₀ := a₀)
    (h := fun x => tubeHeight (heightSheets v q τ (z x) k) (stackingPhysicalAngle n m v (z x) i j)) (L := fun x => collarVector v q τ i k j (z x)) hx₀ (cL x₀ hx₀)
    (fun u hu => by
      obtain ⟨t1, -, t2⟩ := (hr.tube _ (pr x₀ hx₀)).1 u hu
      exact ⟨ContDiffAt.comp (collarVector v q τ i k j (z x₀), u) (g := fun y : Pl × V => stackTube y.1 y.2) (f := fun y : CollarVector n m i k × V => (vectorCentre n m i k y.1, y.2)) t1
        ((cP.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd), t2⟩)
    (eventually_mem_nhdsWithin.mono fun x hx u w hu hw => hr.near (pr x hx) hu hw)
    (fun y hy => ⟨hy.1, eventually_mem_nhdsWithin.and (Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ball.eventually_mem hy.2))⟩)
    (fun x hx y hy => (max_le (by change ‖y‖ ≤ 7 * Real.sqrt τ; linarith [(rD y hy).2.1]) (((lip x hx).1 y hy).trans (by linarith)) : ‖((y, _) : V)‖ ≤ 7 * Real.sqrt τ).trans_lt sr)
    (fun x hx => (lip x hx).2)
    (fun y hy => LocalProfile.comp (ContinuousLinearMap.snd ℝ (PlateauVector n i) (LiftedData Empty (stackMarks (m + 2) (stackingHeightSourceCount n) k)))
      (tubeHeight_local (hz x₀ hx₀) v q τ sep J hy.1 (norm_pos_iff.mp (by linarith [(rD y hy).1])) (by linarith [(rD y hy).2.1])))
    ⟨y, ⟨y0, mem_ball_iff_norm.mpr (by linarith)⟩, y2⟩
  refine ⟨T, cT, ?_⟩
  have c : ContinuousAt (fun y : X × ℂ => ‖y.2 - w₀‖) (x₀, w₀) := by fun_prop
  filter_upwards [ev, (c.eventually (gt_mem_nhds (by rw [sub_self, norm_zero]; positivity : ‖w₀ - w₀‖ < Real.sqrt τ / 4))).filter_mono nhdsWithin_le_nhds] with y h1 h2 w w0 w3 a ha
  refine h1 w ⟨w0, mem_ball_iff_norm.mpr ?_⟩ a ha
  have := norm_add_le (w - y.2) (y.2 - w₀)
  rw [sub_add_sub_cancel] at this
  linarith

/-- **The profiles of the stackings are locally one function** of the data of the plateau and of the sheet, and of the point. -/
theorem stack_profile_local {W : Pl → Pl} {δ : ℝ} (hW : marksInverse W δ) (n : ℕ → ℕ) (m : ℕ) {d r : ℝ} (hd : 0 < d) (hr : TubeRadius r) (i : ℕ) (hi : 0 < i ∧ i < m + 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (κ' A r₀ β q : ℝ), κ' ≤ κ → 0 < r₀ → 0 < q → q ≤ 1 → ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {X : Type} [TopologicalSpace X] (s : Set X) (z : X → StackingNormalizedHeightInput n m) (j) (sign : ℝ), ContinuousOn z s → (∀ x ∈ s, goodHeights v q τ d (z x)) →
        ContinuousOn (fun x => collarVector v q τ i (stackSide i sign) j (z x)) s ∧ (∀ x ∈ s, ‖heightCentre v q τ (z x) i j‖ < r) ∧
        ∀ f : X → Pl → ℝ, (∀ x ∈ s, IsStackProfile W κ' d r₀ A β v q τ (z x) i j sign (f x)) → ∀ x₀ ∈ s, ∀ w₀ ∈ side true, 5 / 4 * Real.sqrt τ < ‖w₀‖ → ‖w₀‖ < 19 / 4 * Real.sqrt τ →
          LocalProfile s (fun x => collarVector v q τ i (stackSide i sign) j (z x)) (fun x => pull (f x)) x₀ w₀ := by
  obtain ⟨κ, hκ, plat⟩ := stacking_plateau_local hW n m hd i hi
  refine ⟨κ, hκ, fun κ' A r₀ β q hκ' hr₀ hq hq1 => ?_⟩
  have hr0 := hr.pos
  filter_upwards [plat κ' A r₀ β q hκ' hr₀ hq hq1, stack_sheet_relations n m hW hd hr, root_log_small (show 0 < min (r / 8) (min d 3 / 13) by positivity), self_mem_nhdsWithin] with τ plat rels sml ht v X _ s z j sign hz adm
  change 0 < τ at ht
  have s0 := Real.sqrt_pos.mpr ht
  obtain ⟨a1, -, -⟩ := sml
  obtain ⟨e1, e2⟩ := le_min_iff.mp a1
  obtain ⟨cP, plat⟩ := plat v s z j hz adm
  have rels (x : X) (hx : x ∈ s) := rels v q (z x) hq hq1 (adm x hx) i hi j sign
  have cL : ContinuousOn (fun x => collarVector v q τ i (stackSide i sign) j (z x)) s := cP.prodMk ((heightData_continuous v q τ _).comp_continuousOn hz)
  refine ⟨cL, fun x hx => (rels x hx).1, fun f hf x₀ hx₀ w₀ h0 l0 l1 => ?_⟩
  let N : Filter (X × ℂ) := 𝓝[s ×ˢ side true] (x₀, w₀)
  let P := CollarVector n m i (stackSide i sign)
  let L : X → P := fun x => collarVector v q τ i (stackSide i sign) j (z x)
  have t : Tendsto (fun y : X × ℂ => (L y.1, y.2)) N (𝓝 (L x₀, w₀)) := by
    have t1 : Tendsto (fun y : X × ℂ => y.1) N (𝓝[s] x₀) := tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => hy.1⟩
    exact ((cL x₀ hx₀).tendsto.comp t1).prodMk_nhds (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds)
  have up {a : ℝ} (h : ‖w₀‖ < a) : ∀ᶠ y in N, ‖y.2‖ < a := ((continuousAt_snd (p := (x₀, w₀))).norm.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have dn {a : ℝ} (h : a < ‖w₀‖) : ∀ᶠ y in N, a < ‖y.2‖ := ((continuousAt_snd (p := (x₀, w₀))).norm.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have hN : ∀ᶠ y in N, y ∈ s ×ˢ side true := eventually_mem_nhdsWithin
  -- the plateau as functions of `L x` and the point of the plane
  have plateau (h5 : ‖w₀‖ < 5 * Real.sqrt τ) : ∃ 𝔅 𝔊 : P × ℝ × ℝ → ℝ, ContDiffAt ℝ 6 𝔅 (L x₀, (w₀.re, w₀.im)) ∧ ContDiffAt ℝ 6 𝔊 (L x₀, (w₀.re, w₀.im)) ∧
      ∀ᶠ y in N, (∀ B, bridgeGraph W κ' d r₀ A β v q τ (z y.1) i j B → uncurry B (y.2.re, y.2.im) = 𝔅 (L y.1, (y.2.re, y.2.im))) ∧ gapPlane (heightGap W v q τ (z y.1) i j) (y.2.re, y.2.im) = 𝔊 (L y.1, (y.2.re, y.2.im)) := by
    obtain ⟨𝔅, 𝔊, c1, c2, ev⟩ := plat x₀ hx₀ w₀ h0 (norm_pos_iff.mp (by linarith)) h5
    exact ⟨fun y => 𝔅 (y.1.1, y.2), fun y => 𝔊 (y.1.1, y.2), slot_first c1, slot_first c2, ev⟩
  have cxy : ContDiffAt ℝ 6 (fun y : P × ℂ => (y.1, (y.2.re, y.2.im))) (L x₀, w₀) :=
    contDiffAt_fst.prodMk ((Complex.reCLM.contDiff.contDiffAt.comp (L x₀, w₀) contDiffAt_snd).prodMk (Complex.imCLM.contDiff.contDiffAt.comp (L x₀, w₀) contDiffAt_snd))
  rcases lt_or_ge ‖w₀‖ (3 * Real.sqrt τ) with l3 | l3
  · -- on the plateau
    obtain ⟨𝔅, 𝔊, c1, c2, ev⟩ := plateau (by linarith)
    refine ⟨fun y => 𝔅 (y.1, (y.2.re, y.2.im)) + sign * 𝔊 (y.1, (y.2.re, y.2.im)), (ContDiffAt.comp (L x₀, w₀) (g := 𝔅) (f := fun y : P × ℂ => (y.1, (y.2.re, y.2.im))) c1 cxy).add
      (contDiffAt_const.mul (ContDiffAt.comp (L x₀, w₀) (g := 𝔊) (f := fun y : P × ℂ => (y.1, (y.2.re, y.2.im))) c2 cxy)), ?_⟩
    change ∀ᶠ y in N, _
    filter_upwards [ev, up l3, dn l0, hN] with y h1 h2 h3 hy
    obtain ⟨B, outer, g₀, hB, -, pl, -⟩ := hf y.1 hy.1
    change f y.1 (y.2.re, y.2.im) = _
    rw [← pl y.2 hy.2 h3 h2.le, ← h1.1 B hB, ← h1.2]
    rfl
  obtain ⟨B₀, outer₀, g₀, -, G₀, -⟩ := id (hf x₀ hx₀)
  obtain ⟨-, -, rel₀⟩ := rels x₀ hx₀
  obtain ⟨rel1, rel2⟩ := rel₀ κ' r₀ A β (f x₀) (hf x₀ hx₀)
  obtain ⟨Z, cZ, evZ⟩ := outer_graph_local (d := d) hr ht (by linarith) (by linarith) hi j sign hz hx₀ (adm x₀ hx₀).2.1 cL (fun x hx => (rels x hx).1) (fun x hx => (rels x hx).2.1) h0 l3 l1 (by
    rcases le_total ‖w₀‖ (4 * Real.sqrt τ) with l4 | l4
    · exact ⟨_, rel1 B₀ outer₀ g₀ G₀ w₀ h0 l3 l4⟩
    · exact ⟨_, rel2 w₀ h0 l4 (by linarith)⟩)
  change ∀ᶠ y in N, _ at evZ
  -- beyond the circle `|w| = 4 √τ`
  have beyond : ∀ᶠ y in N, 4 * Real.sqrt τ ≤ ‖y.2‖ → pull (f y.1) y.2 = Z (L y.1, y.2) := by
    filter_upwards [evZ, up l1, hN] with y h1 h2 hy h4
    obtain ⟨w, w0, w1, w2⟩ := ((rels y.1 hy.1).2.2 κ' r₀ A β (f y.1) (hf y.1 hy.1)).2 y.2 hy.2 h4 (by linarith)
    exact h1 w w0 w1 _ w2
  rcases le_or_gt ‖w₀‖ (4 * Real.sqrt τ) with l4 | l4
  · obtain ⟨𝔅, 𝔊, c1, c2, ev⟩ := plateau (by linarith)
    have cC : ContDiffAt ℝ 6 (fun y : P × ℝ × ℝ => (y.1, Complex.equivRealProdCLM.symm y.2)) (L x₀, (w₀.re, w₀.im)) :=
      contDiffAt_fst.prodMk (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _ contDiffAt_snd)
    have eC (x : ℂ) : Complex.equivRealProdCLM.symm (x.re, x.im) = x := Complex.equivRealProdCLM.symm_apply_apply x
    obtain ⟨T, cT, eT⟩ := exists_outer_blend (Q := P) (m := 6) (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤)) sign s0 (by linarith : 2 * Real.sqrt τ < ‖w₀‖) c1 (contDiffWithinAt_univ.mpr c2)
      (Z := fun y => Z (y.1, Complex.equivRealProdCLM.symm y.2)) (ContDiffAt.comp (L x₀, (w₀.re, w₀.im)) (g := Z) (f := fun y : P × ℝ × ℝ => (y.1, Complex.equivRealProdCLM.symm y.2)) (by rw [eC]; exact cZ) cC)
    refine ⟨T, contDiffWithinAt_univ.mp cT, ?_⟩
    change ∀ᶠ y in N, _
    filter_upwards [t.eventually eT, ev, evZ, beyond, dn (by linarith : 2 * Real.sqrt τ < ‖w₀‖), up (by linarith : ‖w₀‖ < 19 / 4 * Real.sqrt τ), hN] with y h1 h2 h3 h4 h5 h6 hy
    rcases lt_or_ge ‖y.2‖ (4 * Real.sqrt τ) with h7 | h7
    · obtain ⟨B, outer, g, hB, G, -, bl, -⟩ := id (hf y.1 hy.1)
      change f y.1 (y.2.re, y.2.im) = _
      rw [← bl y.2 hy.2 h5.le h7 0 0 0 0]
      refine h1 _ (uncurry B) (gapPlane (heightGap W v q τ (z y.1) i j)) (outer sign) (h2.1 B hB) h2.2 fun h8 => ?_
      obtain ⟨w, w0, w1, w2⟩ := ((rels y.1 hy.1).2.2 κ' r₀ A β (f y.1) (hf y.1 hy.1)).1 B outer g G y.2 hy.2 h8.le h7.le
      rw [eC]
      exact h3 w w0 w1 _ w2
    · rw [h4 h7, ← h1 (fun _ => 0) (fun u => 𝔅 (L y.1, u)) (fun u => 𝔊 (L y.1, u)) (fun u => Z (L y.1, Complex.equivRealProdCLM.symm u)) rfl rfl fun _ => rfl]
      symm
      unfold articlePregluingThreeStageInterpolation
      rw [articlePregluingGraphBlend_eq_outer s0.le (by linarith) _ _ _ (by rw [radiusSq_complex]; exact pow_le_pow_left₀ (by positivity) h5.le 2)]
      refine (articlePregluingGraphBlend_eq_outer (by positivity) (by linarith) _ _ _ (by rw [radiusSq_complex]; exact pow_le_pow_left₀ (by positivity) h7 2)).trans ?_
      rw [eC]
  · exact ⟨Z, cZ, by
      change ∀ᶠ y in N, _
      filter_upwards [beyond, dn l4] with y h1 h2 using h1 h2.le⟩


end SteklovLean.Realization.Assembly

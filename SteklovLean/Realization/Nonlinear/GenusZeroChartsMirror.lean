module

public import SteklovLean.Realization.Analytic.GenusZeroSheetPerturbation
public import SteklovLean.Realization.Nonlinear.CutSides
public import SteklovLean.Realization.Nonlinear.GenusZeroMirror
public import SteklovLean.Realization.Nonlinear.MatchedEdgeCharts
public import SteklovLean.Realization.Nonlinear.MirrorSheet
public import SteklovLean.Realization.Nonlinear.MirrorSolution

@[expose] public section

/-! **The charts of the members of the family of genus zero are symmetric.** For every mark `k` of the polygon the charts of a member are mapped to each other by the mirror through the mark (`genusZero_member_mirror`), and they are immersions into the exterior of the
ball (`AreEdgeCharts.isExterior`). -/
noncomputable section
open scoped ContDiff NNReal Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.Realization.Finite.ForceBallField hiding wrap
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_fdcc5a6b_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Circ" => AddCircle (2 * Real.pi)

theorem EdgeChart.interior {M : Set ExteriorAmbient} {D : Set Pl} {w : Pl} {r : ℝ} {Y : Pl → ExteriorAmbient} {x : Pl} (h : EdgeChart M D w r Y x) (hD : D ∈ 𝓝 x) (hr : 0 < r) : Y x ∈ M ∧ Injective (fderiv ℝ Y x) := by
  obtain ⟨E, hE⟩ := h.extends_
  have e : Y =ᶠ[𝓝 x] E := by have := hE.eq; rwa [nhdsWithin_eq_nhds.mpr hD] at this
  refine ⟨h.into.self_of_nhdsWithin h.mem, (injective_iff_map_eq_zero _).mpr fun v hv => ?_⟩
  have k := hE.lower v
  rw [← e.fderiv_eq, hv, norm_zero] at k
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k hr)

/-- Charts with edge of a surface in the exterior of the ball are immersions into the exterior. -/
theorem _root_.Steklov.Realization.Analytic.SurfaceCharts.AreEdgeCharts.isExterior {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R m : ℝ} {M : Set ExteriorAmbient}
    (h : G.AreEdgeCharts SF SH R m M) (hm : 0 < m) (ha : ∀ e, 0 < G.aH e) (hs : ∀ i t, 0 < filledDoublingScale (T i).d t) (out : ∀ X ∈ M, 1 ≤ ‖X‖) : G.IsImmersedExterior SH R := by
  refine ⟨fun e p h1 h2 => ?_, fun i p h1 h2 => ?_⟩
  · have o1 : ∀ᶠ q : Pl in 𝓝 p, |q.1| < SH e := (continuous_fst.abs.continuousAt (x := p)).eventually (gt_mem_nhds h1)
    have o2 : ∀ᶠ q : Pl in 𝓝 p, |q.2| < Real.pi / 2 := (continuous_snd.abs.continuousAt (x := p)).eventually (gt_mem_nhds h2)
    have z0 : (fun q => 0 + G.qH e (G.YH e q)) = fun q => G.qH e (G.YH e q) := funext fun _ => zero_add _
    rw [z0]
    filter_upwards [(o1.and o2).eventually_nhds] with q hq
    have hD : halfBox (SH e) ∈ 𝓝 q := hq.mono fun y hy => ⟨hy.1.le, hy.2.le⟩
    obtain ⟨k1, k2⟩ := (h.neckH e q (mem_of_mem_nhds hD)).interior hD (mul_pos hm (mul_pos (ha e) (Real.cosh_pos _)))
    rw [zero_add]
    exact ⟨out _ k1, k2⟩
  · filter_upwards [outside_open (T i) R h1 h2] with q hq
    have hD : {q : Pl | filledDoublingA (T i).d ≤ q.1} ∈ 𝓝 q := (continuousAt_fst.eventually (lt_mem_nhds hq.1)).mono fun y hy => le_of_lt hy
    obtain ⟨k1, k2⟩ := (h.sheet i q hq.1.le fun j => (hq.2.2 j).le).interior hD (mul_pos hm (hs i _))
    exact ⟨out _ k1, k2⟩

/-- The length of the half necks: `τ cosh S = (5/2) √τ`. -/
theorem genusZero_neck_cosh {b : ℕ} (hb : 1 ≤ b) [NeZero b] {d : ℝ} (s1 : Real.sqrt (genusZeroWaist b d) ≤ 1) (j : Fin b) :
    genusZeroWaist b d * Real.cosh (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) = 5 / 2 * Real.sqrt (genusZeroWaist b d) := by
  have ht : 0 < genusZeroWaist b d := genusZeroWaist_pos b d
  have hρ : 0 < Real.sqrt (genusZeroWaist b d) := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  rw [articleDoublingReferenceNeckLength_eq_source (genusZeroOffsets hb) (genusZeroWaists b) (.inr j) ht]
  change genusZeroWaist b d * Real.cosh (Real.arcosh (5 / 2 * Real.sqrt (genusZeroWaist b d) / (genusZeroWaist b d * 1))) = _
  rw [mul_one, Real.cosh_arcosh, mul_div_cancel₀ _ ht.ne']
  rw [le_div_iff₀ ht]
  nlinarith only [sq, s1, hρ]

theorem cosh_pred {S : ℝ} (h0 : 0 ≤ S) (h : 11 ≤ Real.cosh S) : 2 ≤ Real.cosh (S - 1) := by
  have h1 : Real.cosh S ≤ Real.exp S := by
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.mpr (show -S ≤ S by linarith)
    linarith
  have h2 : Real.exp (S - 1) ≤ 2 * Real.cosh (S - 1) := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-(S - 1))]
  have h3 : Real.exp S = Real.exp (S - 1) * Real.exp 1 := by rw [← Real.exp_add]; congr 1; ring
  have h4 := Real.exp_one_lt_d9
  have h5 := Real.exp_pos (S - 1)
  nlinarith

theorem polarPoint_conj (R : ℝ) (x : Pl) : (starRingEnd ℂ) (polarPoint R x) = polarPoint R (sheetReflect 0 x) := by
  have e : (starRingEnd ℂ) (Jets.planeC x) = Jets.planeC (sheetReflect 0 x) := by
    rw [Jets.planeC_apply, Jets.planeC_apply]
    exact Complex.ext rfl (zero_sub _).symm
  rw [polarPoint, polarPoint, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, e]

/-- **The charts of the members are symmetric with respect to the mirrors through the marks.** -/
theorem genusZero_charts_isMirror {b : ℕ} (hb : 1 ≤ b) [NeZero b] {χ ψ : ℝ → ℝ} (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {r₃ α K₀ : ℝ} (hK : 0 < K₀) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2)
    (_ : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e))
    (a : collarAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r₃) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ), polygonFields d B v → polygonMarks d B → (∀ i, forcedHalfData (genusZeroNativeData b d) (genusZeroWaist b d) d α K₀ i (B i) (v i)) →
    ∀ (Z : Bool → Fin b → ℂ → ExteriorAmbient) {ε : ℝ},
      (∀ r, CollarPieces ε (realizationCriticalParameter d) (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
        (doublingOuter d (genusZeroWaist b d) (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) →
      (∀ r j, IsCanonicalCollar a (residue b j) (B (residue b j)) (v (residue b j)) (endSign r) (Z r j)) → ∀ κ G (k : Fin b),
      (genusZeroCharts hb hd hd1 a χ ψ B v Z κ G).IsMirror (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (articleDoublingCutRadius (genusZeroOffsets hb) d)
        (planeMirror ((polygonAngles b d k + polygonAngles b d k : ℝ) : Circ)) (polygonReflect k) (fun _ => polygonAngles b d k + polygonAngles b d k) fun _ => polygonReflect k := by
  have gp := genusZeroGamma_pos b
  obtain ⟨ε₀, hε₀, seam⟩ := (genusZero_doublingFamily b).seam
  filter_upwards [genusZero_charts_mirror b hψ (χ := χ) (r := r₃) (α := α) hK, doubling_sheet_unique (genusZero_doublingFamily b), seam, waist_eventually_small gp (show 0 < min (1 / 1000) (ε₀ / 15) by positivity)]
    with d mirror unique seam sm hd hd1 lH a B v hf hk hD Z ε pieces canon κ G k
  have sm := sm _ le_rfl
  change Real.sqrt (genusZeroWaist b d) ≤ _ at sm
  obtain ⟨s1, s2⟩ := le_min_iff.mp sm
  have ht : 0 < genusZeroWaist b d := genusZeroWaist_pos b d
  have hρ : 0 < Real.sqrt (genusZeroWaist b d) := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have c2 := realizationCriticalParameter_ge_half hd1
  set c : ℝ := polygonAngles b d k + polygonAngles b d k with ec
  have hc : (c : Circ) = articleRegularPolygonAngle b k + articleRegularPolygonAngle b k := by rw [ec, AddCircle.coe_add, polygonAngles_coe]
  have el : annulusRadius (realizationCriticalParameter d) (Real.artanh (realizationCriticalParameter d)) = realizationCriticalParameter d := annulusRadius_boundary hcc.1 hcc.2
  have inv := polygonReflect_invol k
  -- the collars
  have col (r : Bool) (j : Fin b) (y : ℂ) (h1 : 0 ≤ y.re) (h2 : 3 / 4 * (5 / 2 * Real.sqrt (genusZeroWaist b d)) < ‖y‖) (h3 : ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt (genusZeroWaist b d))) :
      Z r (polygonReflect k j) ((starRingEnd ℂ) y) = planeMirror (c : Circ) (Z r j y) :=
    (mirror a B v hf hk hD k j hc).2 (canon r j) (canon r (polygonReflect k j)) y h1 h2 h3
  refine ⟨fun _ => rfl, fun e p h1 h2 => ?_, fun r p h1 h2 => ?_, fun r j φ hφ => ?_⟩
  · -- the half necks
    have ch := genusZero_neck_cosh hb (s1.trans (by norm_num)) e
    set S := articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e) with eS
    have S1 : 1 < S := neckDN_one_lt (lH e)
    have c11 : 11 ≤ Real.cosh S := by
      by_contra! h
      have := mul_lt_mul_of_pos_left h ht
      nlinarith
    have t1 : genusZeroWaist b d * Real.cosh p.1 < 3 * Real.sqrt (genusZeroWaist b d) := by
      have : Real.cosh p.1 ≤ Real.cosh S := Real.cosh_le_cosh.mpr (by rwa [abs_of_pos (show 0 < S by linarith)])
      have := mul_le_mul_of_nonneg_left this ht.le
      linarith
    have o1 : ∀ᶠ q : Pl in 𝓝 p, genusZeroWaist b d * Real.cosh q.1 < 3 * Real.sqrt (genusZeroWaist b d) := (show Continuous fun q : Pl => genusZeroWaist b d * Real.cosh q.1 by fun_prop).continuousAt.eventually (gt_mem_nhds t1)
    have o2 : ∀ᶠ q : Pl in 𝓝 p, |q.2| < Real.pi / 2 := (continuous_snd.abs.continuousAt (x := p)).eventually (gt_mem_nhds h2)
    filter_upwards [o1, o2] with q q1 q2
    have m := (mirror a B v hf hk hD k (polygonReflect k e) hc).1 (S := S) (σ := q.1) (φ := 0 - q.2) (by linarith) (cosh_pred (by linarith) c11) q1.le (by rw [zero_sub, abs_neg]; exact q2.le)
    rw [zero_sub, neg_neg] at m
    have m' := (congrArg (fun j : Fin b => halfFrame (realizationCriticalParameter d) ((genusZeroNativeData b d).boundaryAngle (residue b j)) (doublingHalfNeck a χ ψ S (residue b j) (B (residue b j)) (v (residue b j)) (q.1, q.2))) (inv e)).symm.trans m
    rw [zero_add, zero_add]
    have e0 : sheetReflect 0 q = (q.1, -q.2) := Prod.ext rfl (zero_sub _)
    rw [e0]
    exact m'
  · -- the sheets
    have mk := genusZero_marks (d := d) (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles_coe b d)
    have gap := seam (genusZeroNativeData b d) _ ⟨rfl, rfl⟩
    have low (j : Fin 0 ⊕ Fin b) : annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) = realizationCriticalParameter d := by
      rcases j with j | j
      · exact j.elim0
      · exact el
    have apart := mk.apart gap (fun j => c2.trans_eq (low j).symm) (show 0 < 5 / 2 * Real.sqrt (genusZeroWaist b d) by positivity) (by linarith)
    let ς : Fin 0 ⊕ Fin b → Fin 0 ⊕ Fin b := Sum.map id (polygonReflect k)
    have R0 : 0 < 5 / 2 * Real.sqrt (genusZeroWaist b d) := by positivity
    have hu (q : Pl) (hq : filledDoublingA d < q.1 ∧ ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).outside (articleDoublingCutRadius (genusZeroOffsets hb) d) q) :
        (genusZeroCharts hb hd hd1 a χ ψ B v Z κ G).X r (sheetReflect c q) = planeMirror (c : Circ) ((genusZeroCharts hb hd hd1 a χ ψ B v Z κ G).X r q) := by
      obtain ⟨q1, -, q2⟩ := hq
      change Real.artanh (realizationCriticalParameter d) < q.1 at q1
      have q2 (j : Fin 0 ⊕ Fin b) : 5 / 2 * Real.sqrt (genusZeroWaist b d) / annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) <
          holeDist (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d) j) q := q2 j
      refine gluedChart_mirror (a := Real.artanh (realizationCriticalParameter d)) (ς := ς) apart (fun j => by rw [low]; exact hcc.1) R0 (fun j => ?_) (doublingOuter_periodic _ _) (fun j => (pieces r j).1) (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j y y0 y1 y2 => ?_) q1.le
        (fun j => ?_) ?_
      · rw [low]; nlinarith [Real.pi_gt_three]
      · rcases j with j | j
        · exact j.elim0
        · rfl
      · rcases j with j | j
        · exact j.elim0
        · exact reflect_angle (polygonAngles_coe b d) k j
      · rw [low, low]
      · rcases j with j | j
        · exact j.elim0
        · exact col r j y y0 (by linarith) y2
      · rw [norm_centreCoord (by rw [low]; exact hcc.1)]
        exact (div_lt_iff₀' (by rw [low]; exact hcc.1)).mp (q2 j)
      · refine doublingOuter_mirror (genusZero_mirror d k hc) _ _ (unique (genusZeroNativeData b d) _ ⟨rfl, rfl⟩ _ _ ⟨fun i => Fin.elim0 i, fun w => ?_⟩)
        obtain ⟨j, rfl⟩ := (residueEquiv b).surjective w
        have k1 := holeDist_le_chord (seamPole (genusZeroNativeData b d) (.inr (residue b j))) (mk.height (.inr j)) (mk.angle (.inr j)) q1.le
        have k2 := q2 (.inr j)
        rw [low, div_lt_iff₀ hcc.1] at k2
        have k3 : 5 / 2 * Real.sqrt (genusZeroWaist b d) < holeDist (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) (.inr j)) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d) (.inr j)) q :=
          k2.trans_le (mul_le_of_le_one_right (Real.sqrt_nonneg _) hcc.2.le)
        change genusZeroWaist b d ≤ cylinderPoleChordSeparation (seamPole (genusZeroNativeData b d) (.inr (residue b j))) _
        nlinarith
    have h2' := ((genusZero_isBrokenReflection hb hd hd1 _ _ (polygonAngles b d) (polygonAngles_coe b d) _ κ G k).sheet r).outside_reflect h2
    filter_upwards [(contDiff_sheetReflect c (n := 0)).continuous.continuousAt.eventually (outside_open ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)) (articleDoublingCutRadius (genusZeroOffsets hb) d) (p := sheetReflect c p) h1 h2')] with q hq'
    have h := hu _ hq'
    rw [sheetReflect_reflect] at h
    exact h
  · -- the cuts
    have R0 : 0 < 5 / 2 * Real.sqrt (genusZeroWaist b d) := by positivity
    have o1 : ∀ᶠ q : Pl in 𝓝 ((0, φ) : Pl), 3 / 4 < Real.exp q.1 := (show Continuous fun q : Pl => Real.exp q.1 by fun_prop).continuousAt.eventually (lt_mem_nhds (by change _ < Real.exp 0; rw [Real.exp_zero]; norm_num))
    have o2 : ∀ᶠ q : Pl in 𝓝 ((0, φ) : Pl), Real.exp q.1 < 7 / 4 := (show Continuous fun q : Pl => Real.exp q.1 by fun_prop).continuousAt.eventually (gt_mem_nhds (by change Real.exp 0 < _; rw [Real.exp_zero]; norm_num))
    have o3 : ∀ᶠ q : Pl in 𝓝 ((0, φ) : Pl), |q.2| < Real.pi / 2 := (continuous_snd.abs.continuousAt (x := ((0, φ) : Pl))).eventually (gt_mem_nhds hφ)
    filter_upwards [o1, o2, o3] with q q1 q2 q3
    have n1 : ‖polarPoint (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetReflect 0 q)‖ = 5 / 2 * Real.sqrt (genusZeroWaist b d) * Real.exp q.1 := norm_polarPoint R0 _
    have n2 : 0 ≤ (polarPoint (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetReflect 0 q)).re := by
      rw [polarPoint_re]
      have a := abs_lt.mp q3
      exact mul_nonneg R0.le (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by rw [sheetReflect_snd]; linarith [a.2], by rw [sheetReflect_snd]; linarith [a.1]⟩))
    have m := col r (polygonReflect k j) _ n2 (by rw [n1]; nlinarith) (by rw [n1]; nlinarith)
    rw [polarPoint_conj, sheetReflect_reflect] at m
    exact (congrArg (fun i : Fin b => Z r i (polarPoint (5 / 2 * Real.sqrt (genusZeroWaist b d)) q)) (inv j)).symm.trans m

/-- The cuts of the sheets of the reference surface are far from each other. -/
theorem genusZero_centresApart {b : ℕ} (hb : 1 ≤ b) [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (κ : Bool → Fin 0 ⊕ Fin b → ℝ) (G : Bool → (Fin 0 ⊕ Fin b → ℝ) ≃L[ℝ] (Fin 0 ⊕ Fin b → ℝ)), let T : Bool → ReferenceSheet := fun r => (genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)
    ∀ r, 37 / 20 * articleDoublingCutRadius (genusZeroOffsets hb) d ≤ filledDoublingC (T r).d * Real.pi ∧
      CentresApart (articleDoublingCutRadius (genusZeroOffsets hb) d) (sheetTau (T r).tF) (mixAngle (T r).θF (T r).θH) fun j => filledDoublingScale (T r).d (sheetTau (T r).tF j) := by
  obtain ⟨ε₀, hε₀, seam⟩ := (genusZero_doublingFamily b).seam
  filter_upwards [seam, waist_eventually_small (genusZeroGamma_pos b) (show 0 < min (1 / 1000) (ε₀ / 15) by positivity)] with d seam sm hd hd1 κ G T r
  have sm := sm _ le_rfl
  change Real.sqrt (genusZeroWaist b d) ≤ _ at sm
  obtain ⟨s1, s2⟩ := le_min_iff.mp sm
  have hρ : 0 < Real.sqrt (genusZeroWaist b d) := Real.sqrt_pos.mpr (genusZeroWaist_pos b d)
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have c2 := realizationCriticalParameter_ge_half hd1
  have mk := genusZero_marks (d := d) (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles_coe b d)
  constructor
  · change 37 / 20 * (5 / 2 * Real.sqrt (genusZeroWaist b d)) ≤ realizationCriticalParameter d * Real.pi
    nlinarith [Real.pi_gt_three]
  · change CentresApart (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d)) fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j)
    refine mk.apart (seam (genusZeroNativeData b d) _ ⟨rfl, rfl⟩) (fun j => ?_) (show 0 < 5 / 2 * Real.sqrt (genusZeroWaist b d) by positivity) (by linarith)
    rcases j with j | j
    · exact j.elim0
    · exact c2.trans_eq (annulusRadius_boundary hcc.1 hcc.2).symm


end Steklov.Realization.Nonlinear

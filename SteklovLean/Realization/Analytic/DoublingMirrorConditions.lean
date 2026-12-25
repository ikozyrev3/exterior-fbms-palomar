module

public import SteklovLean.Realization.Analytic.DoublingOfCharts
public import SteklovLean.Realization.Analytic.DoublingPair
public import SteklovLean.Realization.Assembly.DoublingGlobal

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **The conditions for the reflection of the equation hold for the doublings**, `γ, b ≥ 1`. `ChartedDoubling.exists_immersed`: the charts are immersions into the exterior of the ball near all interior points, on the full necks for all angles by periodicity.
`doubling_cutsApart`: the cuts are small and far from each other, the full cuts are far from the boundary of the sheet. `matched_centre_norm`: the centres `i` and `-i` have the same distance from the origin. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Metric Function Jets Interface Collar Nonlinear
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeTail hiding jetOf
open SteklovLean.Realization.Assembly SteklovLean.Realization.Finite.FreeBoundary
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_fc6db7d1_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- The charts of the necks and of the sheets are immersions into the exterior of the ball, near all interior points. -/
structure SurfaceCharts.AreImmersedOutside {EF EH I : Type} {T : I → ReferenceSheet} (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R : ℝ) : Prop where
  full : ∀ e (p : Pl), |p.1| < SF e → ∀ᶠ q in 𝓝 p, 1 ≤ ‖G.pF e + G.qF e (G.YF e q)‖ ∧ Injective (fderiv ℝ (fun q => G.pF e + G.qF e (G.YF e q)) q)
  half : ∀ e (p : Pl), |p.1| < SH e → |p.2| < Real.pi / 2 → ∀ᶠ q in 𝓝 p, 1 ≤ ‖0 + G.qH e (G.YH e q)‖ ∧ Injective (fderiv ℝ (fun q => 0 + G.qH e (G.YH e q)) q)
  sheet : ∀ i (p : Pl), filledDoublingA (T i).d < p.1 → (T i).outside R p → ∀ᶠ q in 𝓝 p, 1 ≤ ‖G.X i q‖ ∧ Injective (fderiv ℝ (G.X i) q)

/-- The cuts of the sheets are small and far from each other, and the full cuts are far from the boundary of the sheet. -/
structure CutsApart {I : Type} (T : I → ReferenceSheet) (R : ℝ) : Prop where
  half : ∀ i, 37 / 20 * R ≤ filledDoublingC (T i).d * Real.pi
  full : ∀ i j, 37 / 20 * R ≤ filledDoublingScale (T i).d ((T i).tF j).val * Real.pi
  low : ∀ i j, 37 / 20 * R ≤ filledDoublingScale (T i).d ((T i).tF j).val * (((T i).tF j).val - filledDoublingA (T i).d)
  apart : ∀ i, CentresApart R (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) fun j => filledDoublingScale (T i).d (sheetTau (T i).tF j)

theorem edgeChart_at_interior {M : Set ExteriorAmbient} {D : Set Pl} {w : Pl} {r : ℝ} {Y : Pl → ExteriorAmbient} {x : Pl} (h : EdgeChart M D w r Y x) (hD : D ∈ 𝓝 x) (hr : 0 < r) : Y x ∈ M ∧ Injective (fderiv ℝ Y x) := by
  obtain ⟨E, hE⟩ := h.extends_
  have e : Y =ᶠ[𝓝 x] E := by have := hE.eq; rwa [nhdsWithin_eq_nhds.mpr hD] at this
  refine ⟨h.into.self_of_nhdsWithin h.mem, (injective_iff_map_eq_zero _).mpr fun v hv => ?_⟩
  have k := hE.lower v
  rw [← e.fderiv_eq, hv, norm_zero] at k
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right k hr)

/-- A periodic chart is an immersion outside the ball at `q` if it is at the point with the angle in `[-π, π]`. -/
theorem periodic_immersed {Y : Pl → ExteriorAmbient} (per : ∀ q : Pl, Y (q + (0, 2 * Real.pi)) = Y q) (q : Pl) (h : 1 ≤ ‖Y (q.1, wrap q.2)‖ ∧ Injective (fderiv ℝ Y (q.1, wrap q.2))) : 1 ≤ ‖Y q‖ ∧ Injective (fderiv ℝ Y q) := by
  have pi (n : ℤ) (x : Pl) : Y (x + (0, 2 * Real.pi * n)) = Y x := by
    have f : Function.Periodic (fun s : ℝ => Y (x.1, s)) (2 * Real.pi) := fun s => by
      have := per (x.1, s)
      rwa [Prod.mk_add_mk, add_zero] at this
    have := (f.int_mul n) x.2
    rw [show x + (0, 2 * Real.pi * n) = (x.1, x.2 + n * (2 * Real.pi)) from Prod.ext (add_zero _) (by change x.2 + 2 * Real.pi * n = _; ring)]
    exact this
  have e : q = (q.1, wrap q.2) + (0, 2 * Real.pi * (round (q.2 / (2 * Real.pi)) : ℤ)) := Prod.ext (add_zero _).symm (by change q.2 = wrap q.2 + _; unfold wrap; ring)
  have d : fderiv ℝ Y q = fderiv ℝ Y (q.1, wrap q.2) := by
    conv_lhs => rw [e]
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f => fderiv ℝ f (q.1, wrap q.2)) (funext fun x => pi _ x)
  have v : Y q = Y (q.1, wrap q.2) := by
    conv_lhs => rw [e]
    exact pi _ _
  rw [d, v]
  exact h

/-- Charts with edge of a surface in the exterior of the ball are immersions into the exterior, also on the full necks. -/
theorem SurfaceCharts.AreEdgeCharts.areImmersedOutside {EF EH I : Type} {T : I → ReferenceSheet} {G : SurfaceCharts EF EH I T} {SF : EF → ℝ} {SH : EH → ℝ} {R m : ℝ} {M : Set ExteriorAmbient}
    (h : G.AreEdgeCharts SF SH R m M) (hm : 0 < m) (aF : ∀ e, 0 < G.aF e) (aH : ∀ e, 0 < G.aH e) (per : ∀ e (q : Pl), G.YF e (q + (0, 2 * Real.pi)) = G.YF e q) (out : ∀ X ∈ M, 1 ≤ ‖X‖) : G.AreImmersedOutside SF SH R := by
  refine ⟨fun e p h1 => ?_, fun e p h1 h2 => ?_, fun i p h1 h2 => ?_⟩
  · have o1 : ∀ᶠ q : Pl in 𝓝 p, |q.1| < SF e := (continuous_fst.abs.continuousAt (x := p)).eventually (gt_mem_nhds h1)
    filter_upwards [o1] with q hq
    refine periodic_immersed (Y := fun q => G.pF e + G.qF e (G.YF e q)) (fun x => by simp only [per]) q ?_
    have w4 : |wrap q.2| < 4 := (abs_wrap_le_pi _).trans_lt Real.pi_lt_four
    have hD : fullBox (SF e) ∈ 𝓝 ((q.1, wrap q.2) : Pl) := by
      have a1 : ∀ᶠ x : Pl in 𝓝 ((q.1, wrap q.2) : Pl), |x.1| < SF e := (continuous_fst.abs.continuousAt (x := ((q.1, wrap q.2) : Pl))).eventually (gt_mem_nhds hq)
      have a2 : ∀ᶠ x : Pl in 𝓝 ((q.1, wrap q.2) : Pl), |x.2| < 4 := (continuous_snd.abs.continuousAt (x := ((q.1, wrap q.2) : Pl))).eventually (gt_mem_nhds w4)
      exact (a1.and a2).mono fun x hx => ⟨hx.1.le, hx.2.le⟩
    have k := edgeChart_at_interior (h.neckF e (q.1, wrap q.2) ⟨hq.le, w4.le⟩) hD (mul_pos hm (mul_pos (aF e) (Real.cosh_pos _)))
    exact ⟨out _ k.1, k.2⟩
  · have o1 : ∀ᶠ q : Pl in 𝓝 p, |q.1| < SH e := (continuous_fst.abs.continuousAt (x := p)).eventually (gt_mem_nhds h1)
    have o2 : ∀ᶠ q : Pl in 𝓝 p, |q.2| < Real.pi / 2 := (continuous_snd.abs.continuousAt (x := p)).eventually (gt_mem_nhds h2)
    have z0 : (fun q => 0 + G.qH e (G.YH e q)) = fun q => G.qH e (G.YH e q) := funext fun _ => zero_add _
    rw [z0]
    filter_upwards [(o1.and o2).eventually_nhds] with q hq
    have hD : halfBox (SH e) ∈ 𝓝 q := hq.mono fun y hy => ⟨hy.1.le, hy.2.le⟩
    have k := edgeChart_at_interior (h.neckH e q (mem_of_mem_nhds hD)) hD (mul_pos hm (mul_pos (aH e) (Real.cosh_pos _)))
    rw [zero_add]
    exact ⟨out _ k.1, k.2⟩
  · have o1 : ∀ᶠ q : Pl in 𝓝 p, filledDoublingA (T i).d < q.1 := continuousAt_fst.eventually (lt_mem_nhds h1)
    have o2 : ∀ᶠ q : Pl in 𝓝 p, ∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q :=
      eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (h2.2 j))
    filter_upwards [o1.eventually_nhds, o2] with q hq hq2
    have hD : {x : Pl | filledDoublingA (T i).d ≤ x.1} ∈ 𝓝 q := hq.mono fun y hy => le_of_lt hy
    have k := edgeChart_at_interior (h.sheet i q hq.self_of_nhds.le fun j => (hq2 j).le) hD (mul_pos hm (filledDoublingScale_pos_all (T i).pole.le (T i).le_half _))
    exact ⟨out _ k.1, k.2⟩

/-- **The charts of the doublings of the family are immersions into the exterior of the ball.** -/
theorem ChartedDoubling.exists_immersed (γ b : ℕ) [NeZero γ] [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) (flow : Phase × ℝ → Phase) {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {P : DoublingParameters} (hP : P.Admissible) {C₂ C₅ : ℝ} (hC₂ : 0 < C₂) (ρh Qh ρf Qf : ℝ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 →
      ∀ (S : ChartedDoubling γ b P hc hc1 flow χ.χ α C₂ ρh Qh C₅ ρf Qf F) (k : ℕ) (κ : Bool → Fin γ ⊕ Fin b → ℝ) (G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) (rad : RadiiFor γ b S.X.z k κ),
        (∀ e, neckDNThreshold ≤ neckLen γ b hd F (.inl e)) → (∀ e, neckDNThreshold ≤ neckLen γ b hd F (.inr e)) → ∀ δ : ℝ,
          ((S.glued hd hd1 S.member.2.1.2.2.1 S.member.2.1.2.2.2.1 κ G rad).charts χ.χ ψ α δ).AreImmersedOutside (fun e => neckLen γ b hd F (.inl e)) (fun e => neckLen γ b hd F (.inr e)) (doublingSheetBase γ b hd hd1 α δ).R := by
  have gp := half_pos (doublingSourceGamma_pos γ b)
  obtain ⟨hr, hKf, hKh, -, _⟩ := hP
  obtain ⟨m, hm, edges⟩ := matched_edgeCharts γ b χ hψ h0 h1 hM (α := α) hα hα1 (CZ := max C₂ C₅) hKf hKh hr
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have large : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ |Real.log t| := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop 1
  filter_upwards [edges, win, waist_eventually gp large, reference_weights γ b] with d edges win lg wts
  intro hd hd1 hc hc1 F hF S k κ G rad hNF hNH δ
  have mem := S.member
  obtain ⟨-, ⟨hz, ho, dataF, dataH, hD', hg', hq, hatt, sF, sH, hRs, apart⟩, hEnds, top⟩ := mem
  have ext : ∀ Y ∈ S.X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.2.2.2.1.2.2.1 hY
  have ht : 0 < referenceWaist γ b d := referenceWaist_pos (γ := γ) (b := b) d
  have hv := (win F hF S.X.z hz).1
  have hs1 : 1 ≤ |Real.log (referenceWaist γ b d)| := lg _ hv
  have di1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have z1 := fun r j => (S.goodF r j).2.2.1.mono ht.le (le_max_right C₂ C₅)
  have z2 := fun r j => (S.goodH r j).2.1.mono ht.le (le_max_left C₂ C₅)
  have z3 := collarPieces_of_both hC₂ ht.le hs1 di1 ((win F hF S.X.z hz).2.2.2.2.1) S.goodF S.goodH
  obtain ⟨wF, wH⟩ := wts F hF S.X.z hz
  have e := edges hd hd1 hc hc1 F hF S.X.z hz hNF hNH S.X.h S.X.a S.X.B S.X.gap S.X.V S.X.v ho dataF dataH hD' hg' hq hatt ext S.ZF S.ZH z1 z2 z3 κ G
  exact e.areImmersedOutside hm (fun j => mul_pos ht (by linarith [(wF (residue γ j)).1])) (fun j => mul_pos ht (by linarith [(wH (residue b j)).1])) (fun j q => doublingFullNeck_periodic hc hc1 S.X.h χ.χ ψ _ _ _ _ q) ext

/-- **The cuts of the doublings are apart**, for all radii `κ` and matrices `G`. -/
theorem doubling_cutsApart (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F → ∀ (κ : Bool → Fin γ ⊕ Fin b → ℝ) (G : Bool → (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) (α : ℝ≥0) (δ : ℝ),
      CutsApart (fun r => ((doublingSheetBase γ b hd hd1 α δ).sheet (doublingSheetMarks z (κ r) (G r))).T) (doublingSheetBase γ b hd hd1 α δ).R := by
  obtain ⟨ε', hε', seam⟩ := (matched_doublingFamily γ b).seam
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  filter_upwards [seam, win, eventually_normalized_geometry γ b le_rfl 0, eventually_matched_centres γ b, waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) (show 0 < min (1 / 100) (ε' / 20) by positivity)]
    with d seam win geo cen small hd hd1 F hF z hz κ G α δ
  obtain ⟨_, geo⟩ := geo
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have c2 := realizationCriticalParameter_ge_half hd1
  have sm : Real.sqrt (referenceWaist γ b d) ≤ min (1 / 100) (ε' / 20) := small _ (win F hF z hz).1
  obtain ⟨s1, s2⟩ := le_min_iff.mp sm
  have s0 := Real.sqrt_pos.mpr (referenceWaist_pos (γ := γ) (b := b) d)
  have mk := matched_marks (referenceData γ b d z)
  have lh (j) : 1 / 2 ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j) :=
    Jets.radius_half c2 hc.2 ((mk.height j).symm ▸ (seamPole _ _).1.2)
  have pi3 := Real.pi_gt_three
  refine ⟨fun r => ?_, fun r j => ?_, fun r j => ?_, fun r => ?_⟩
  · change 37 / 20 * (5 / 2 * Real.sqrt (referenceWaist γ b d)) ≤ realizationCriticalParameter d * Real.pi
    nlinarith
  · have := lh (.inl j)
    change 37 / 20 * (5 / 2 * Real.sqrt (referenceWaist γ b d)) ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) (.inl j)) * Real.pi
    nlinarith
  · have := lh (.inl j)
    have ht1 : filledDoublingA d + 1 ≤ sheetTau (β := b) (matchedHeights (referenceData γ b d z)) (.inl j) := ((geo F hF).1 j).trans_eq ((cen hd F hF z hz).1 j).symm
    change 37 / 20 * (5 / 2 * Real.sqrt (referenceWaist γ b d)) ≤ annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) (.inl j)) * (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) (.inl j) - filledDoublingA d)
    nlinarith
  · exact mk.apart (seam _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩) lh (show 0 < 5 / 2 * Real.sqrt (referenceWaist γ b d) by positivity) (show 5 / 2 * Real.sqrt (referenceWaist γ b d) ≤ ε' / 3 by linarith)


end Steklov.Realization.Analytic

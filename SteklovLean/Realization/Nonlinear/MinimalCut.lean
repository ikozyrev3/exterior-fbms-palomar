module

public import SteklovLean.Realization.Nonlinear.CurvatureGlue
public import SteklovLean.Realization.Nonlinear.CutAssembly
public import SteklovLean.Realization.Nonlinear.CutConormal
public import SteklovLean.Realization.Nonlinear.CutSheet
public import SteklovLean.Realization.Nonlinear.HeightGradient

@[expose] public section

/-! **prop:projected, the solution is `C²` at the interior points of a half cut.** `glued_minimal_cut`: if the jumps vanish and the graphs over the neck and over the sheet have mean curvature zero near the cut, then the glued height is `C²` there. The height
of the neck must be at most `c R`, where `c` depends on the bounds of the geometry only. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_2335b0dc_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The jet of order one of an extension of a neck height at the end of the neck. -/
theorem extension_bound {S : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) {s : ℝ} (hs : |s| = 1) {φ : ℝ} {E : Pl → ℝ} (hE : ContDiffAt ℝ 2 E (s * S, φ)) (EU : ∀ᶠ q in 𝓝 ((s * S, φ) : Pl), s * q.1 ≤ S → E q = heightJet hS.le U 0 q) :
    |E (s * S, φ)| ≤ ‖U‖ ∧ ∀ v, |fderiv ℝ E (s * S, φ) v| ≤ 2 * ‖U‖ * ‖v‖ := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have ct : Tendsto (fun t : ℝ => ((s * (S - t), φ) : Pl)) (𝓝[>] 0) (𝓝 (s * S, φ)) := by
    have : ContinuousAt (fun t : ℝ => ((s * (S - t), φ) : Pl)) 0 := by fun_prop
    have h := this.tendsto
    rw [sub_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, |E (s * (S - t), φ)| ≤ ‖U‖ ∧ ∀ v, |fderiv ℝ E (s * (S - t), φ) v| ≤ 2 * ‖U‖ * ‖v‖ := by
    filter_upwards [ct.eventually (eventually_eventually_nhds.mpr EU), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hS)] with t h1 (h2 : 0 < t) (h3 : t < S)
    have a : |(s * (S - t), φ).1| < S := by
      change |s * (S - t)| < S
      rw [abs_mul, hs, one_mul, abs_of_pos (by linarith)]; linarith
    have b : s * (s * (S - t)) < S := by rw [← mul_assoc, ss, one_mul]; linarith
    obtain ⟨g1, g2⟩ := heightJet_gradient hS.le U a
    have e : E =ᶠ[𝓝 (s * (S - t), φ)] heightJet hS.le U 0 := by
      filter_upwards [h1, (by fun_prop : ContinuousAt (fun q : Pl => s * q.1) (s * (S - t), φ)).eventually (gt_mem_nhds b)] with q q1 q2 using q1 (le_of_lt q2)
    refine ⟨by rw [e.self_of_nhds]; exact g2 0, fun v => ?_⟩
    rw [e.fderiv_eq, g1.fderiv]
    exact differential_le (g2 1) (g2 2) v
  refine ⟨le_of_tendsto ((hE.continuousAt.tendsto.comp ct).abs) (ev.mono fun t h => h.1), fun v => ?_⟩
  have cd : ContinuousAt (fun q => fderiv ℝ E q v) (s * S, φ) := (hE.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  exact le_of_tendsto ((cd.tendsto.comp ct).abs) (ev.mono fun t h => h.2 v)

/-- The mean curvature of a graph over the sheet, read in the chart of the cut. -/
theorem mean_zero_pull {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) {X Zc : Pl → ExteriorAmbient} {m : Pl → Pl} {z : Pl} (e : ∀ᶠ y in 𝓝 z, X (m y) = Zc y)
    (hX : ContDiffAt ℝ 3 X (m z)) (inj : Injective (fderiv ℝ X (m z))) (hm : ContDiffAt ℝ 3 m z) (hJ : 0 < planeJac m z) (hV : (Zc z, (Ω (Zc z))⁻¹ • chartNormal Zc z) ∈ V) {u : Pl → ℝ} (hu : ContDiffAt ℝ 2 u (m z)) (hη : |u (m z)| < η)
    (iG : Injective (fderiv ℝ (auxiliaryChartGraph β Zc (chartNormal Zc) fun y => u (m y)) z)) (h : mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) u) (m z)) = 0) :
    mean (surfaceEntries (auxiliaryChartGraph β Zc (chartNormal Zc) fun y => u (m y)) z) = 0 := by
  have dX := hX.differentiableAt (by norm_num)
  have dm := hm.differentiableAt (by norm_num)
  have nor : ∀ᶠ y in 𝓝 z, chartNormal (fun y => X (m y)) y = chartNormal Zc y := (eventually_eventually_nhds.mpr e).mono fun y hy => by rw [chartNormal, chartNormal, Filter.EventuallyEq.fderiv_eq hy]
  have nz : chartNormal X (m z) = chartNormal Zc z := (chartNormal_comp dX dm hJ).symm.trans nor.self_of_nhds
  have hV' : (X (m z), (Ω (X (m z)))⁻¹ • chartNormal X (m z)) ∈ V := by rw [nz, e.self_of_nhds]; exact hV
  have eg : auxiliaryChartGraph β (fun y => X (m y)) (chartNormal fun y => X (m y)) (fun y => u (m y)) =ᶠ[𝓝 z] auxiliaryChartGraph β Zc (chartNormal Zc) fun y => u (m y) := by
    filter_upwards [e, nor] with y h1 h2
    simp only [auxiliaryChartGraph, h1, h2]
  have cG : ContDiffAt ℝ 2 (auxiliaryChartGraph β X (chartNormal X) u) (m z) := by
    have k := SteklovLean.Realization.Flux.graph_regular fl hβ (s := 1) (W := univ) hX inj hu.contDiffWithinAt (by rw [one_smul]; exact hV') hη
    simp only [one_smul] at k
    exact contDiffWithinAt_univ.mp k
  have cJ : ∀ᶠ y in 𝓝 z, 0 < planeJac m y := by
    have c := (hm.fderiv_right (m := 2) (by norm_num)).continuousAt
    have c1 (w : Pl) : ContinuousAt (fun q => fderiv ℝ m q w) z := c.clm_apply continuousAt_const
    exact (((c1 _).fst.mul (c1 _).snd).sub ((c1 _).snd.mul (c1 _).fst)).eventually (lt_mem_nhds hJ)
  have ec : auxiliaryChartGraph β Zc (chartNormal Zc) (fun y => u (m y)) =ᶠ[𝓝 z] fun y => auxiliaryChartGraph β X (chartNormal X) u (m y) := by
    filter_upwards [eg, cJ, hm.eventually (by simp), hm.continuousAt.eventually (hX.eventually (by simp))] with y h1 h2 h3 h4
    rw [← h1]
    simp only [auxiliaryChartGraph, chartNormal_comp (h4.differentiableAt (by norm_num)) (h3.differentiableAt (by norm_num)) h2]
  have iX : Injective (fderiv ℝ (auxiliaryChartGraph β X (chartNormal X) u) (m z)) := by
    refine injective_of_cross fun c => crossOf_ne_zero iG ?_
    rw [Filter.EventuallyEq.fderiv_eq ec, crossOf_comp (cG.differentiableAt (by norm_num)) dm, c, smul_zero]
  rw [← surfaceEntries_congr eg, mean_graph_comp fl hβ hX inj hm hJ hV' hu (by simpa using hη) (gdet_chart_pos iX), h]

theorem cutPoint_jacobian_pos {c R : ℝ} (hc : c ≠ 0) (hR : 0 < R) (θ : ℝ) (x : Pl) : 0 < planeJac (cutPoint c θ R) x := by
  have h := polarPoint_hasFDerivAt R x
  have h1 := ((Complex.reCLM.hasFDerivAt.comp x h).const_smul c⁻¹).const_add (Real.artanh c)
  have h2 := ((Complex.imCLM.hasFDerivAt.comp x h).const_smul c⁻¹).const_add θ
  have d := ((h1.prodMk h2).congr_of_eventuallyEq (f₁ := cutPoint c θ R) (Eventually.of_forall fun z => Prod.ext (by simp [cutPoint, Analytic.Collar.markPoint, div_eq_inv_mul]) (by simp [cutPoint, Analytic.Collar.markPoint, div_eq_inv_mul]))).fderiv
  have e : planeJac (cutPoint c θ R) x = c⁻¹ ^ 2 * Complex.normSq (polarPoint R x) := by
    rw [planeJac, d, Complex.normSq_apply]
    simp [Jets.planeC_apply]
    ring
  rw [e]
  have n : 0 < ‖polarPoint R x‖ := by rw [norm_polarPoint hR]; positivity
  have ci : c⁻¹ ≠ 0 := inv_ne_zero hc
  exact mul_pos (by positivity) (Complex.normSq_pos.mpr (norm_pos_iff.mp n))

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- **The bounds of the geometry at the point `(0, φ)` of a half cut**: the normal turns by at most `K₀/R`, and the derivative of the neck is at least `m R`. -/
structure CutBounds (N Zc : Pl → ExteriorAmbient) (R s S K₀ m φ : ℝ) : Prop where
  normal : DifferentiableAt ℝ (chartNormal Zc) (0, φ)
  turn : ∀ v, ‖fderiv ℝ (chartNormal Zc) (0, φ) v‖ ≤ K₀ / R * ‖fderiv ℝ Zc (0, φ) v‖
  lower : ∀ v, m * R * ‖v‖ ≤ ‖fderiv ℝ N (s * S, φ) v‖

/-- `c₁` is small enough for graphs of height at most `c₁ R` over charts with the bounds `K₀`, `m`: at the cut they are immersed and transversal to the velocity. `M` bounds the height and its first derivatives. -/
def CutSmall (K₀ m c₁ : ℝ) : Prop :=
  ∀ {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase}, auxiliaryFlow η V β → ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η) →
    (∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) → ∀ {N Zc : Pl → ExteriorAmbient} {g : Pl → Pl} {s S R φ M : ℝ} {E : Pl → ℝ}, |s| = 1 → 0 < R → R ≤ 1 → DifferentiableAt ℝ g (0, φ) → g (0, φ) = (s * S, φ) →
      (∀ᶠ z in 𝓝 ((0, φ) : Pl), N (g z) = Zc z) → DifferentiableAt ℝ N (s * S, φ) → 1 ≤ ‖Zc (0, φ)‖ → Injective (fderiv ℝ Zc (0, φ)) → CutBounds N Zc R s S K₀ m φ → DifferentiableAt ℝ E (s * S, φ) → |E (s * S, φ)| ≤ M →
      (∀ v, |fderiv ℝ E (s * S, φ) v| ≤ 2 * M * ‖v‖) → M < η → M ≤ c₁ * R →
      Injective (fderiv ℝ (auxiliaryChartGraph β Zc (chartNormal Zc) fun z => s * E (g z)) (0, φ)) ∧
        ∀ v, fderiv ℝ (auxiliaryChartGraph β Zc (chartNormal Zc) fun z => s * E (g z)) (0, φ) v ≠ (β ((Zc (0, φ), (Ω (Zc (0, φ)))⁻¹ • chartNormal Zc (0, φ)), s * E (g (0, φ)))).2

/-- **Such a `c₁` exists**, and it depends on the bounds only. -/
theorem cut_transverse {K₀ m : ℝ} (hK₀ : 0 ≤ K₀) (hm : 0 < m) : ∃ c₁ : ℝ, 0 < c₁ ∧ CutSmall K₀ m c₁ := by
  obtain ⟨c, hc0, trans⟩ := graph_transverse
  refine ⟨c / (1 + K₀ + 2 / m), by positivity, ?_⟩
  intro η V β fl hβ hV N Zc g s S R φ M E hs hR R1 dg hg eqv dN h1 inj B dE b0 b1 hη hle
  have M0 : 0 ≤ M := (abs_nonneg _).trans b0
  have dE' : HasFDerivAt E (fderiv ℝ E (s * S, φ)) (g (0, φ)) := by rw [hg]; exact dE.hasFDerivAt
  have dF : HasFDerivAt (fun z => s * E (g z)) (s • (fderiv ℝ E (s * S, φ)).comp (fderiv ℝ g (0, φ))) (0, φ) := (dE'.comp (0, φ) dg.hasFDerivAt).const_mul s
  have dN' : HasFDerivAt N (fderiv ℝ N (s * S, φ)) (g (0, φ)) := by rw [hg]; exact dN.hasFDerivAt
  have dZ : HasFDerivAt Zc ((fderiv ℝ N (s * S, φ)).comp (fderiv ℝ g (0, φ))) (0, φ) := (dN'.comp (0, φ) dg.hasFDerivAt).congr_of_eventuallyEq (eqv.mono fun z hz => hz.symm)
  have F0 : |s * E (g (0, φ))| ≤ M := by rw [abs_mul, hs, one_mul, hg]; exact b0
  have mR : 0 < m * R := mul_pos hm hR
  have nZ : ‖chartNormal Zc (0, φ)‖ = 1 := unitCross_norm inj
  refine trans fl hβ (Φ := Zc) (n := chartNormal Zc) (u := fun z => s * E (g z)) (K := K₀ / R) (δ := 2 * M / (m * R)) dZ.differentiableAt.hasFDerivAt B.normal.hasFDerivAt dF inj h1 nZ
    (fun v => by rw [real_inner_comm]; exact unitCross_orthogonal _ v) (hV _ _ h1 nZ) (by positivity) (by positivity) B.turn (fun w => ?_) (F0.trans_lt hη) ?_
  · have a := B.lower (fderiv ℝ g (0, φ) w)
    have b := b1 (fderiv ℝ g (0, φ) w)
    change |s * fderiv ℝ E (s * S, φ) (fderiv ℝ g (0, φ) w)| ≤ _
    rw [abs_mul, hs, one_mul, dZ.fderiv]
    change _ ≤ 2 * M / (m * R) * ‖fderiv ℝ N (s * S, φ) (fderiv ℝ g (0, φ) w)‖
    refine b.trans ?_
    calc 2 * M * ‖fderiv ℝ g (0, φ) w‖ = 2 * M / (m * R) * (m * R * ‖fderiv ℝ g (0, φ) w‖) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)
  · have a : M * (1 + K₀ + 2 / m) ≤ c * R := by
      have := mul_le_mul_of_nonneg_right hle (show 0 ≤ 1 + K₀ + 2 / m by positivity)
      refine this.trans_eq ?_
      field_simp
    have e : M * (1 + K₀ / R) + 2 * M / (m * R) = M * (R + K₀ + 2 / m) / R := by field_simp
    calc |s * E (g (0, φ))| * (1 + K₀ / R) + 2 * M / (m * R) ≤ M * (1 + K₀ / R) + 2 * M / (m * R) := by gcongr
      _ = M * (R + K₀ + 2 / m) / R := e
      _ ≤ M * (1 + K₀ + 2 / m) / R := by gcongr
      _ ≤ c := by rw [div_le_iff₀ hR]; exact a

omit [Fintype I] in
/-- **The glued height of a surface with mean curvature zero is `C²` at the interior points of a half cut.** -/
theorem glued_minimal_cut {K₀ m c₁ : ℝ} (small : CutSmall K₀ m c₁) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) (R1 : R ≤ 1) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : D.IsGluedImage eF eH χ hα1 x y) (p : EH × Bool) (v0 : halfValueAt p y.2.2.1 = 0) (t0 : halfDerivativeAt p y.2.2.2 = 0) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    (cut : G.aH p.1 * Real.cosh (SH p.1) = R) (hκ : sheetHole R (T (eH p).1).tF (.inr (eH p).2) < (T (eH p).1).κ (.inr (eH p).2)) (hY : ∀ᶠ z in 𝓝 φ, DifferentiableAt ℝ (G.YH p.1) (endSign p.2 * SH p.1, z))
    (hc : filledDoublingC (T (eH p).1).d ≠ 0) {g : Pl → Pl}
    (C : RegularCut (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) (G.ZH (eH p).1 (eH p).2) g (cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R) (endSign p.2) (SH p.1) φ
      {q | filledDoublingA (T (eH p).1).d < q.1 ∧ (T (eH p).1).outside R q})
    (B : CutBounds (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.ZH (eH p).1 (eH p).2) R (endSign p.2) (SH p.1) K₀ m φ)
    {v : Pl → ℝ} (hv : v = chartHeight (filledDoublingC (T (eH p).1).d) R ((T (eH p).1).θH (eH p).2) ((SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1))) {U : NeckC2HolderJet (neckDN_pos (hH p.1)).le α} (hU : U = (x.1.2.2.1 p.1).val)
    (hη : ‖U‖ < η) (hle : ‖U‖ ≤ c₁ * R)
    (mN : ∀ᶠ z in 𝓝 ((0, φ) : Pl), z.1 < 0 → mean (surfaceEntries (auxiliaryChartGraph β (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (chartNormal fun q => 0 + G.qH p.1 (G.YH p.1 q)) (heightJet (neckDN_pos (hH p.1)).le U 0)) (g z)) = 0)
    (mS : ∀ q, filledDoublingA (T (eH p).1).d < q.1 → (T (eH p).1).outside R q →
      mean (surfaceEntries (auxiliaryChartGraph β (G.X (eH p).1) (chartNormal (G.X (eH p).1)) ((SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1))) q) = 0) :
    ContDiffAt ℝ 2 (fun z => if z.1 ≤ 0 then endSign p.2 * heightJet (neckDN_pos (hH p.1)).le U 0 (g z) else v z) (0, φ) := by
  have hS := neckDN_pos (hH p.1)
  have hs : |endSign p.2| = 1 := by cases p.2 <;> simp [endSign]
  have ss : endSign p.2 * endSign p.2 = 1 := endSign_mul_self p.2
  have hg : g (0, φ) = (endSign p.2 * SH p.1, φ) := C.coord.cut.self_of_nhds rfl
  obtain ⟨E, sE, EU⟩ := heightJet_extension hS U hs φ
  obtain ⟨b0, b1⟩ := extension_bound hS U hs sE EU
  obtain ⟨Gv, sG, eG⟩ : ∃ E : Pl → ℝ, ContDiffAt ℝ 2 E (0, φ) ∧ ∀ x ∈ cutStrip, E x = v x := by
    rw [hv]; exact sheetHeight_extension (SheetHeightData.mk (T (eH p).1) R hR α δ) hα (eH p).2 hκ (x.2 (eH p).1) hφ.le
  have imm := C.immersion hg
  have near : ∀ᶠ z in 𝓝 ((0, φ) : Pl), |z.2| < Real.pi / 2 := (isOpen_lt (by fun_prop : Continuous fun z : Pl => |z.2|) continuous_const).mem_nhds hφ
  have hv0 : ∀ ψ : ℝ, |ψ| ≤ Real.pi / 2 → v (0, ψ) = endSign p.2 * heightJet hS.le U 0 (endSign p.2 * SH p.1, ψ) := fun ψ hψ => by
    exact (glued_cut_relations hD h p v0 t0 hψ hv hU rfl).1
  have iZ : ∀ᶠ z in 𝓝 ((0, φ) : Pl), Injective (fderiv ℝ (G.ZH (eH p).1 (eH p).2) z) := imm.mono fun z h => injective_of_cross h.2
  have cg := C.coord.smooth.continuousAt
  rw [ContinuousAt, hg] at cg
  have snd : Tendsto (fun z : Pl => z.2) (𝓝 ((0, φ) : Pl)) (𝓝 φ) := continuous_snd.tendsto _
  have tr := small fl hβ hV hs hR R1 (C.coord.smooth.differentiableAt (by norm_num)) hg C.neck (C.neckSmooth.differentiableAt (by norm_num)) C.exterior.self_of_nhds iZ.self_of_nhds B (sE.differentiableAt (by norm_num)) b0 b1 hη hle
  have i1 := tr.1
  have i2 := tr.2
  -- the conormal derivatives
  have con : ∀ᶠ z in 𝓝 ((0, φ) : Pl), z.1 = 0 → conormal (surfaceEntries (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (g z)) (vjet E (g z)) = conormal (surfaceEntries (G.ZH (eH p).1 (eH p).2) z) (vjet Gv z) := by
    filter_upwards [near, C.coord.cut, C.neck, snd.eventually hY, cg.eventually (sE.eventually (by simp)), sG.eventually (by simp), cg.eventually (eventually_eventually_nhds.mpr EU)] with z h1 h2 h3 h4 h5 h6 h7 z0
    have ez : z = (0, z.2) := Prod.ext z0 rfl
    rw [h2 z0] at h3 h5 h7 ⊢
    rw [ez] at h3 h6 ⊢
    have k := (glued_cut_relations hD h p v0 t0 h1.le (v := v) hv (U := U) hU rfl).2 h1
    exact conormal_match hS U hs hR cut (G.qH p.1) h4 h3 h1 (h5.differentiableAt (by norm_num)) h7 (h6.differentiableAt (by norm_num)) eG k
  refine curvature_glue fl hβ hV (N := fun q => 0 + G.qH p.1 (G.YH p.1 q)) (Zc := G.ZH (eH p).1 (eH p).2) (g := g) (s := endSign p.2) (S := SH p.1) (U := heightJet hS.le U 0) (E := E) (v := v) (G := Gv) rfl hs C.coord C.neck
    (by rw [hg]; exact C.neckSmooth) (by rw [hg]; exact C.neckInj) C.exterior (by rw [hg]; exact sE) (by rw [hg]; exact EU) sG ?_ con (by rw [hg]; exact b0.trans_lt hη) i1 i2 mN ?_ ?_ ?_
  · filter_upwards [near] with z h1 h2 using eG z ⟨h2, h1.le⟩
  · -- the sheet
    filter_upwards [C.inside, C.sheetSmooth, eventually_eventually_nhds.mpr C.sheet, imm, C.exterior] with z h1 h2 h3 h5 h6 z0 hz iG
    obtain ⟨o1, o2⟩ := h1 z0
    have inj : Function.Injective (fderiv ℝ (G.X (eH p).1) (cutPoint (filledDoublingC (T (eH p).1).d) ((T (eH p).1).θH (eH p).2) R z)) :=
      immersion_of_comp h3 (h2.differentiableAt (by norm_num)) ((cutPoint_contDiff (n := 1) _ _ _).contDiffAt.differentiableAt (by norm_num)) h5.2
    have hu := (((SheetHeightData.mk (T (eH p).1) R hR α δ).isHeight (x.2 (eH p).1)).regular _ o2).interior o1
    rw [hv] at hz iG ⊢
    exact mean_zero_pull fl hβ h3 h2 inj (cutPoint_contDiff _ _ _).contDiffAt (cutPoint_jacobian_pos hc hR _ z) (hV _ _ h6 (unitCross_norm (injective_of_cross h5.2))) hu hz iG (mS _ o1 o2)
  · exact Eventually.of_forall fun z hz => ite_eq_left hz
  · filter_upwards [near, C.coord.cut] with z h1 h2 h3
    rcases h3.lt_or_eq with h | h
    · exact ite_eq_right (not_le.mpr h)
    · have ez : z = (0, z.2) := Prod.ext h.symm rfl
      rw [ite_eq_left h.symm.le, h2 h.symm]
      exact (hv0 z.2 h1.le).symm.trans (congrArg v ez.symm)


end Steklov.Realization.Nonlinear

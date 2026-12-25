module

public import SteklovLean.Realization.Assembly.FullCutJumps
public import SteklovLean.Realization.Assembly.FullCutSheet
public import SteklovLean.Realization.Nonlinear.MinimalCut

@[expose] public section

/-! **The solution is `C²` at every point of a full cut.** `glued_minimal_full`: if the jumps vanish and the graphs over the neck and over the sheet have mean curvature zero near the cut, then the glued height is `C²` there. This is `glued_minimal_cut`
for the ends of the full necks; the circle has no end points, so no condition on the angle appears. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.BridgeCurvature SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_c7ded67c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- **A sheet height is `C²` in the chart of a full cut**, on the side of the sheet. -/
theorem fullCut_contDiffWithinAt {ι : Type*} {α : ℝ≥0} (hα : 0 < (α : ℝ)) {δ S M a t θ l R : ℝ} {τ b Sh κ : ι → ℝ} {u : Pl → ℝ} (h : SheetHeightBound α δ a τ b Sh κ S u M) (hl : 0 < l) (hR : 0 < R)
    (i : ι) (h1 : τ i = t) (h2 : b i = θ) (h3 : Sh i = R / l) (h4 : Sh i < κ i) (far : a + κ i ≤ t) (φ : ℝ) : ContDiffWithinAt ℝ 2 (centreHeight t θ l R u) {x | 0 ≤ x.1} (0, φ) := by
  have hq : 0 < R / l := div_pos hR hl
  have hk : 0 < κ i := by rw [h3] at h4; exact hq.trans h4
  have ll : Real.log (R / l) < Real.log (κ i) := Real.log_lt_log hq (h3 ▸ h4)
  let D : Set Pl := Icc (-Real.log (κ i)) (-Real.log (R / l)) ×ˢ Icc (φ - 1) (φ + 1)
  have cD : Convex ℝ D := (convex_Icc _ _).prod (convex_Icc _ _)
  have ne : (interior D).Nonempty := by
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact (nonempty_Ioo.mpr (by linarith)).prod (nonempty_Ioo.mpr (by linarith))
  have cd := contDiffOn_of_patch hα cD ne ((h.1 i).restrict (D' := D) fun z hz => by
    obtain ⟨⟨a1, a2⟩, -⟩ := hz
    have e : Real.exp (-z.1) ≤ κ i := by rw [← Real.le_log_iff_exp_le hk]; linarith
    refine ⟨?_, ?_, e⟩
    · change _ ≤ τ i + Real.exp (-z.1) * Real.cos z.2
      rw [h1]
      nlinarith [Real.neg_one_le_cos z.2, Real.exp_pos (-z.1)]
    · rw [h3, ← Real.log_le_iff_le_exp hq]; linarith)
  let m : Pl → Pl := fun x => (-(x.1 + Real.log (R / l)), x.2)
  have e : centreHeight t θ l R u = (fun z => u (centrePolar (τ i) (b i) z)) ∘ m := by
    funext x
    have ex : (R : ℂ) * Complex.exp (Jets.planeC x) = ⟨R * (Real.exp x.1 * Real.cos x.2), R * (Real.exp x.1 * Real.sin x.2)⟩ := by
      apply Complex.ext <;> simp [Jets.planeC_apply, Complex.exp_re, Complex.exp_im]
    change u (centreMark t θ l _) = u (τ i + Real.exp (-(-(x.1 + Real.log (R / l)))) * Real.cos x.2, b i + Real.exp (-(-(x.1 + Real.log (R / l)))) * Real.sin x.2)
    rw [neg_neg, Real.exp_add, Real.exp_log hq, h1, h2, ex, centreMark]
    congr 1
    apply Prod.ext
    · change _ + R * (Real.exp x.1 * Real.cos x.2) / l = _; ring
    · change _ + R * (Real.exp x.1 * Real.sin x.2) / l = _; ring
  have hp : m (0, φ) ∈ D := ⟨⟨by change _ ≤ -(0 + _); linarith, by change -(0 + _) ≤ _; linarith⟩, by change φ - 1 ≤ φ; linarith, by change φ ≤ φ + 1; linarith⟩
  rw [e]
  have b := ContDiffWithinAt.comp (g := fun z => u (centrePolar (τ i) (b i) z)) (0, φ) (cd _ hp) (show ContDiffWithinAt ℝ 2 m (m ⁻¹' D) (0, φ) by fun_prop) fun q hq => hq
  refine b.mono_of_mem_nhdsWithin ?_
  have ev : ∀ᶠ x : Pl in 𝓝 (0, φ), x.1 + Real.log (R / l) < Real.log (κ i) :=
    (by fun_prop : ContinuousAt (fun x : Pl => x.1 + Real.log (R / l)) (0, φ)).eventually (gt_mem_nhds (by simpa using ll))
  have e1 : ∀ᶠ x : Pl in 𝓝 (0, φ), x.2 < φ + 1 := continuousAt_snd.eventually (gt_mem_nhds (by simp))
  have e2 : ∀ᶠ x : Pl in 𝓝 (0, φ), φ - 1 < x.2 := continuousAt_snd.eventually (lt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ev, mem_nhdsWithin_of_mem_nhds e1, mem_nhdsWithin_of_mem_nhds e2] with x hx h5 h6 h7
  have hx1 : 0 ≤ x.1 := hx
  exact ⟨⟨by change _ ≤ -(x.1 + _); linarith, by change -(x.1 + _) ≤ _; linarith⟩, h7.le, h6.le⟩

/-- **A sheet height extends across a full cut** as a function of class `C²`. -/
theorem fullHeight_extension (H : SheetHeightData) (hα : 0 < (H.α : ℝ)) (j : Fin H.T.γ) (hκ : sheetHole (β := H.T.β) H.R H.T.tF (.inl j) < H.T.κ (.inl j)) (far : filledDoublingA H.T.d + H.T.κ (.inl j) ≤ (H.T.tF j).val) (v : H.Space) (φ : ℝ) :
    ∃ E : Pl → ℝ, ContDiffAt ℝ 2 E (0, φ) ∧ ∀ x : Pl, 0 ≤ x.1 → E x = centreHeight (H.T.tF j).val (H.T.θF j) (filledDoublingScale H.T.d (H.T.tF j).val) H.R (H.toFun v) x :=
  half_space_extension (ℓ := ContinuousLinearMap.fst ℝ ℝ ℝ) (e := ((1, 0) : Pl)) rfl (x₀ := (0, φ)) rfl
    (fullCut_contDiffWithinAt hα (H.bound_of_lt (lt_add_one ‖v‖)) (filledDoublingScale_pos_all H.T.pole.le H.T.le_half _) H.pos (.inl j) rfl rfl rfl hκ far φ)

/-- **The equality of the conormal derivatives at a full cut.** `Y` is the chart of the neck, `P + q` its position, `Zc` the chart of the sheet at the cut; `E` and `G` extend the heights `U` and `v`. -/
theorem conormal_match_full {a S s R ψ : ℝ} (hS : 0 < S) {α : ℝ≥0} (U : NeckC2HolderJet hS.le α) (hs : |s| = 1) (hR : 0 < R) (cut : a * Real.cosh S = R) {Y Zc : Pl → ExteriorAmbient} {P₀ : ExteriorAmbient} (q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient)
    (h3 : 3 ≤ ‖P₀‖) (hY : DifferentiableAt ℝ Y (s * S, ψ)) (eqv : P₀ + q (Y (s * S, ψ)) = Zc (0, ψ)) {v E G : Pl → ℝ} (hE : DifferentiableAt ℝ E (s * S, ψ))
    (EU : ∀ᶠ y in 𝓝 ((s * S, ψ) : Pl), s * y.1 ≤ S → E y = heightJet hS.le U 0 y) (hG : DifferentiableAt ℝ G (0, ψ)) (Gv : ∀ x : Pl, 0 ≤ x.1 → G x = v x)
    (jump : ∀ P Q : ℝ, HasDerivWithinAt (fun ρ => v (ρ, ψ)) P (Ici 0) 0 → HasDerivAt (fun θ => v (0, θ)) Q ψ →
      a * Real.cosh (s * S) * (W (P₀ + q (bridgeCentre false)) / W (P₀ + q (Y (s * S, ψ))) * conormal (entries (jetOf Y) (neckFactor P₀ q Y) (s * S, ψ)) fun m => heightJet hS.le U m (s * S, ψ)) =
        R * (aux1 (chartEntries Zc (0, ψ)) * P + aux2 (chartEntries Zc (0, ψ)) * Q)) :
    conormal (surfaceEntries (fun x => P₀ + q (Y x)) (s * S, ψ)) (vjet E (s * S, ψ)) = conormal (surfaceEntries Zc (0, ψ)) (vjet G (0, ψ)) := by
  have l1 : HasDerivAt (fun ρ : ℝ => ((ρ, ψ) : Pl)) (1, 0) 0 := (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) ψ)
  have l2 : HasDerivAt (fun θ : ℝ => (((0 : ℝ), θ) : Pl)) (0, 1) ψ := (hasDerivAt_const ψ (0 : ℝ)).prodMk (hasDerivAt_id ψ)
  have d1 : HasDerivWithinAt (fun ρ => v (ρ, ψ)) (vjet G (0, ψ) 1) (Ici 0) 0 := by
    have h : HasDerivAt (fun ρ : ℝ => G (ρ, ψ)) (fderiv ℝ G (0, ψ) (1, 0)) 0 := HasFDerivAt.comp_hasDerivAt (l := G) (f := fun ρ : ℝ => ((ρ, ψ) : Pl)) 0 hG.hasFDerivAt l1
    exact h.hasDerivWithinAt.congr (fun ρ hρ => (Gv (ρ, ψ) hρ).symm) (Gv (0, ψ) (le_refl (0 : ℝ))).symm
  have d2 : HasDerivAt (fun θ => v (0, θ)) (vjet G (0, ψ) 2) ψ := by
    have h : HasDerivAt (fun θ : ℝ => G (0, θ)) (fderiv ℝ G (0, ψ) (0, 1)) ψ := HasFDerivAt.comp_hasDerivAt (l := G) (f := fun θ : ℝ => (((0 : ℝ), θ) : Pl)) ψ hG.hasFDerivAt l2
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun θ => (Gv (0, θ) (le_refl (0 : ℝ))).symm)
  have k := jump _ _ d1 d2
  have ch : Real.cosh (s * S) = Real.cosh S := by rw [← Real.cosh_abs, abs_mul, hs, one_mul, Real.cosh_abs]
  obtain ⟨e1, e2⟩ := extension_first hS U hs hE EU
  have cU : conormal (entries (jetOf Y) (neckFactor P₀ q Y) (s * S, ψ)) (fun m => heightJet hS.le U m (s * S, ψ)) = conormal (surfaceEntries (fun x => P₀ + q (Y x)) (s * S, ψ)) (vjet E (s * S, ψ)) := by
    rw [conormal_placed hY P₀ q (neckFactor P₀ q Y)]
    simp only [conormal, e1, e2]
  have w0 : 0 < W (Zc (0, ψ)) := articleAuxiliaryRadialOmegaProfile_pos _
  have ew : chartEntries Zc (0, ψ) (.inr 0) = W (Zc (0, ψ)) := by simp [chartEntries, entries, scalarJet, Jets.jetOf, scalarEmb]
  have wc : W (P₀ + q (bridgeCentre false)) = 1 := by
    have : P₀ + q (bridgeCentre false) = P₀ := by simp [bridgeCentre]
    rw [this]
    exact articleAuxiliaryRadialOmegaProfile_eq_one h3
  rw [ch, cut, wc, eqv, cU, aux1, aux2, ew] at k
  have k2 := mul_left_cancel₀ hR.ne' k
  change _ = con1 (chartEntries Zc (0, ψ)) * _ + con2 (chartEntries Zc (0, ψ)) * _
  field_simp at k2
  linarith

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

omit [Fintype I] in
/-- **The glued height of a surface with mean curvature zero is `C²` at every point of a full cut.** -/
theorem glued_minimal_full {K₀ m c₁ : ℝ} (small : CutSmall K₀ m c₁) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) (R1 : R ≤ 1) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (h : D.IsGluedImage eF eH χ hα1 x y) (p : EF × Bool) (v0 : fullValueAt p y.2.2.1 = 0) (t0 : fullDerivativeAt p y.2.2.2 = 0) (φ : ℝ)
    (cut : G.aF p.1 * Real.cosh (SF p.1) = R) (hκ : sheetHole (β := (T (eF p).1).β) R (T (eF p).1).tF (.inl (eF p).2) < (T (eF p).1).κ (.inl (eF p).2)) (far : filledDoublingA (T (eF p).1).d + (T (eF p).1).κ (.inl (eF p).2) ≤ ((T (eF p).1).tF (eF p).2).val)
    (h3 : 3 ≤ ‖G.pF p.1‖) (hY : ∀ᶠ z in 𝓝 φ, DifferentiableAt ℝ (G.YF p.1) (endSign p.2 * SF p.1, z)) {g : Pl → Pl}
    (C : RegularCut (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) (G.ZF (eF p).1 (eF p).2) g
      (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R) (endSign p.2) (SF p.1) φ
      {q | filledDoublingA (T (eF p).1).d < q.1 ∧ (T (eF p).1).outside R q})
    (B : CutBounds (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.ZF (eF p).1 (eF p).2) R (endSign p.2) (SF p.1) K₀ m φ)
    {v : Pl → ℝ} (hv : v = centreHeight ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R ((SheetHeightData.mk (T (eF p).1) R hR α δ).toFun (x.2 (eF p).1)))
    {U : NeckC2HolderJet (neckDN_pos (hF p.1)).le α} (hU : U = x.1.1 p.1) (hη : ‖U‖ < η) (hle : ‖U‖ ≤ c₁ * R)
    (mN : ∀ᶠ z in 𝓝 ((0, φ) : Pl), z.1 < 0 → mean (surfaceEntries (auxiliaryChartGraph β (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (chartNormal fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (heightJet (neckDN_pos (hF p.1)).le U 0)) (g z)) = 0)
    (mS : ∀ q, filledDoublingA (T (eF p).1).d < q.1 → (T (eF p).1).outside R q →
      mean (surfaceEntries (auxiliaryChartGraph β (G.X (eF p).1) (chartNormal (G.X (eF p).1)) ((SheetHeightData.mk (T (eF p).1) R hR α δ).toFun (x.2 (eF p).1))) q) = 0) :
    ContDiffAt ℝ 2 (fun z => if z.1 ≤ 0 then endSign p.2 * heightJet (neckDN_pos (hF p.1)).le U 0 (g z) else v z) (0, φ) := by
  have hS := neckDN_pos (hF p.1)
  have hs : |endSign p.2| = 1 := by cases p.2 <;> simp [endSign]
  have hg : g (0, φ) = (endSign p.2 * SF p.1, φ) := C.coord.cut.self_of_nhds rfl
  have l0 : 0 < filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val := filledDoublingScale_pos_all (T (eF p).1).pole.le (T (eF p).1).le_half _
  have rel (ψ : ℝ) := glued_full_cut hD h p v0 t0 ψ
  simp only [cylinderEndpoint_val, ← hv, ← hU] at rel
  obtain ⟨E, sE, EU⟩ := heightJet_extension hS U hs φ
  obtain ⟨b0, b1⟩ := extension_bound hS U hs sE EU
  obtain ⟨Gv, sG, eG⟩ : ∃ E : Pl → ℝ, ContDiffAt ℝ 2 E (0, φ) ∧ ∀ x : Pl, 0 ≤ x.1 → E x = v x := by
    rw [hv]; exact fullHeight_extension (SheetHeightData.mk (T (eF p).1) R hR α δ) hα (eF p).2 hκ far (x.2 (eF p).1) φ
  have imm := C.immersion hg
  have iZ : ∀ᶠ z in 𝓝 ((0, φ) : Pl), Injective (fderiv ℝ (G.ZF (eF p).1 (eF p).2) z) := imm.mono fun z h => injective_of_cross h.2
  have cg := C.coord.smooth.continuousAt
  rw [ContinuousAt, hg] at cg
  have snd : Tendsto (fun z : Pl => z.2) (𝓝 ((0, φ) : Pl)) (𝓝 φ) := continuous_snd.tendsto _
  have tr := small fl hβ hV hs hR R1 (C.coord.smooth.differentiableAt (by norm_num)) hg C.neck (C.neckSmooth.differentiableAt (by norm_num)) C.exterior.self_of_nhds iZ.self_of_nhds B (sE.differentiableAt (by norm_num)) b0 b1 hη hle
  -- the conormal derivatives
  have con : ∀ᶠ z in 𝓝 ((0, φ) : Pl), z.1 = 0 → conormal (surfaceEntries (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (g z)) (vjet E (g z)) = conormal (surfaceEntries (G.ZF (eF p).1 (eF p).2) z) (vjet Gv z) := by
    filter_upwards [C.coord.cut, C.neck, snd.eventually hY, cg.eventually (sE.eventually (by simp)), sG.eventually (by simp), cg.eventually (eventually_eventually_nhds.mpr EU)] with z h2 h3' h4 h5 h6 h7 z0
    have ez : z = (0, z.2) := Prod.ext z0 rfl
    rw [h2 z0] at h3' h5 h7 ⊢
    rw [ez] at h3' h6 ⊢
    exact conormal_match_full hS U hs hR cut (G.qF p.1) h3 h4 h3' (h5.differentiableAt (by norm_num)) h7 (h6.differentiableAt (by norm_num)) eG (rel z.2).2
  refine curvature_glue fl hβ hV (N := fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (Zc := G.ZF (eF p).1 (eF p).2) (g := g) (s := endSign p.2) (S := SF p.1) (U := heightJet hS.le U 0) (E := E) (v := v) (G := Gv) rfl hs C.coord C.neck
    (by rw [hg]; exact C.neckSmooth) (by rw [hg]; exact C.neckInj) C.exterior (by rw [hg]; exact sE) (by rw [hg]; exact EU) sG (Eventually.of_forall eG) con (by rw [hg]; exact b0.trans_lt hη) tr.1 tr.2 mN ?_ ?_ ?_
  · -- the sheet
    filter_upwards [C.inside, C.sheetSmooth, eventually_eventually_nhds.mpr C.sheet, imm, C.exterior] with z h1 h2 h3 h5 h6 z0 hz iG
    obtain ⟨o1, o2⟩ := h1 z0
    have inj : Function.Injective (fderiv ℝ (G.X (eF p).1) (fullCutPoint ((T (eF p).1).tF (eF p).2).val ((T (eF p).1).θF (eF p).2) (filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val) R z)) :=
      immersion_of_comp h3 (h2.differentiableAt (by norm_num)) ((fullCutPoint_contDiff (n := 1) _ _ _ _).contDiffAt.differentiableAt (by norm_num)) h5.2
    have hu := (((SheetHeightData.mk (T (eF p).1) R hR α δ).isHeight (x.2 (eF p).1)).regular _ o2).interior o1
    rw [hv] at hz iG ⊢
    exact mean_zero_pull fl hβ h3 h2 inj (fullCutPoint_contDiff _ _ _ _).contDiffAt (fullCutPoint_jacobian_pos l0.ne' hR _ _ z) (hV _ _ h6 (unitCross_norm (injective_of_cross h5.2))) hu hz iG (mS _ o1 o2)
  · exact Eventually.of_forall fun z hz => ite_eq_left hz
  · filter_upwards [C.coord.cut] with z h2 h3
    rcases h3.lt_or_eq with h | h
    · exact ite_eq_right (not_le.mpr h)
    · have ez : z = (0, z.2) := Prod.ext h.symm rfl
      rw [ite_eq_left h.symm.le, h2 h.symm]
      exact (rel z.2).1.symm.trans (congrArg v ez.symm)


end Steklov.Realization.Nonlinear

module

public import SteklovLean.Realization.Assembly.FullCutNormal
public import SteklovLean.Realization.Assembly.GlobalHeights
public import SteklovLean.Realization.Assembly.SolutionMatching
public import SteklovLean.Realization.Assembly.WideHalfCuts
public import SteklovLean.Realization.Nonlinear.FixedPoint

@[expose] public section

/-! **Solutions of the projected equation are global heights**, for any charts of a glued surface whose cuts satisfy `IsFullCut` and `Wide.IsHalfCut`.

Near a cut the right side `Ψ z` of the projected equation vanishes, since the profiles live in the core `|σ| < 1` of the necks. So the graphs over the neck and over the sheet have mean curvature zero there, and the height formed by them is `C²`. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_086f575c_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "W" => articleAuxiliaryRadialOmegaAmbient

/-- The constants of the full cuts, see `fullCut_constants`. -/
def FullCutConstants (e₀ R₀ : ℝ) : Prop :=
  ∀ (T : ReferenceSheet) (c : ℝ) (hc : 0 < c) (hc1 : c < 1) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.γ) (a S s R : ℝ), IsFullCut T hc hc1 N X Z j a S s R e₀ R₀ →
    ∀ φ : ℝ, RegularCut N X (cutChart R Z) (fullCutChange (fullPlane hc hc1 (T.tF j).val (T.θF j)) a s R Z φ) (fullCutPoint (T.tF j).val (T.θF j) (filledDoublingScale T.d (T.tF j).val) R) s S φ {q | filledDoublingA T.d < q.1 ∧ T.outside R q} ∧
      DifferentiableAt ℝ (chartNormal (cutChart R Z)) (0, φ) ∧ ∀ v, ‖fderiv ℝ (chartNormal (cutChart R Z)) (0, φ) v‖ ≤ 112 / R * ‖fderiv ℝ (cutChart R Z) (0, φ) v‖

theorem chartCurvature_eq_zero {β : Phase × ℝ → Phase} {X : Pl → ExteriorAmbient} {r : ℝ} (hr : r ≠ 0) {u : Pl → ℝ} {p : Pl} (h : chartCurvature β X r u p = 0) : mean (surfaceEntries (auxiliaryChartGraph β X (chartNormal X) u) p) = 0 := by
  have w : W (X p) ≠ 0 := (articleAuxiliaryRadialOmegaProfile_pos _).ne'
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero w (pow_ne_zero 2 hr))

/-- The profiles of the forces vanish outside the core of the neck. -/
theorem fullCoreSource_zero (χ : ForceProfileCutoff) {t : ℝ} (h : 1 < |t|) : fullCoreSource χ t = 0 := by
  have : χ.χ t = 0 := image_eq_zero_of_notMem_tsupport fun k => by
    have k2 := χ.tsupport_subset k
    exact absurd (abs_lt.mpr k2) (not_lt.mpr h.le)
  rw [fullCoreSource, this, zero_mul, zero_div]

/-- A point of the circle has a representative in `[-π, π]`. -/
theorem exists_small_angle (φ : ℝ) : ∃ (ψ : ℝ) (n : ℤ), |ψ| ≤ 4 ∧ φ = ψ + n * (2 * Real.pi) := by
  refine ⟨wrap φ, round (φ / (2 * Real.pi)), ?_, by rw [wrap]; ring⟩
  have h := abs_sub_round (φ / (2 * Real.pi))
  have e : wrap φ = 2 * Real.pi * (φ / (2 * Real.pi) - round (φ / (2 * Real.pi))) := by rw [wrap]; field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

theorem periodic_fderiv {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {Y : Pl → B} (h : ∀ x, Y (x + (0, 2 * Real.pi)) = Y x) (σ ψ : ℝ) (n : ℤ) : fderiv ℝ Y (σ, ψ + n * (2 * Real.pi)) = fderiv ℝ Y (σ, ψ) := by
  have p : Function.Periodic Y ((0, 2 * Real.pi) : Pl) := h
  have e : (fun x => Y (x + n • ((0, 2 * Real.pi) : Pl))) = Y := funext fun x => p.zsmul n x
  have k := congrArg (fun F => fderiv ℝ F (σ, ψ)) e
  simp only [fderiv_comp_add_right] at k
  have q : ((σ, ψ) : Pl) + n • ((0, 2 * Real.pi) : Pl) = (σ, ψ + n * (2 * Real.pi)) := by ext <;> simp
  rwa [q] at k

theorem periodic_differentiable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {Y : Pl → B} (h : ∀ x, Y (x + (0, 2 * Real.pi)) = Y x) {σ ψ : ℝ} {n : ℤ} (d : DifferentiableAt ℝ Y (σ, ψ + n * (2 * Real.pi))) : DifferentiableAt ℝ Y (σ, ψ) := by
  have p : Function.Periodic Y ((0, 2 * Real.pi) : Pl) := h
  have e : (fun x => Y (x + n • ((0, 2 * Real.pi) : Pl))) = Y := funext fun x => p.zsmul n x
  have q : ((σ, ψ) : Pl) + n • ((0, 2 * Real.pi) : Pl) = (σ, ψ + n * (2 * Real.pi)) := by ext <;> simp
  rw [← q] at d
  rw [← e]
  exact DifferentiableAt.comp (g := Y) (σ, ψ) d (by fun_prop)

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- The cuts of the surface with the charts `G`: closeness `e₀`, radius `R₀`, lower bound `m R` for the charts of the necks at the cuts. -/
structure CutsControlled (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R : ℝ) (eF : EF × Bool ≃ Σ i, Fin (T i).γ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (m e₀ R₀ : ℝ) : Prop where
  periodic : ∀ e x, G.YF e (x + (0, 2 * Real.pi)) = G.YF e x
  full : ∀ p : EF × Bool, 3 ≤ ‖G.pF p.1‖ ∧ (∃ (Z : ℂ → ExteriorAmbient) (c : ℝ) (hc : 0 < c) (hc1 : c < 1), G.ZF (eF p).1 (eF p).2 = cutChart R Z ∧
    IsFullCut (T (eF p).1) hc hc1 (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Z (eF p).2 (G.aF p.1) (SF p.1) (endSign p.2) R e₀ R₀) ∧
    ∀ φ : ℝ, |φ| ≤ 4 → DifferentiableAt ℝ (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (endSign p.2 * SF p.1, φ) → ∀ v, m * R * ‖v‖ ≤ ‖fderiv ℝ (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (endSign p.2 * SF p.1, φ) v‖
  half : ∀ p : EH × Bool, (∃ (Z : ℂ → ExteriorAmbient) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), G.ZH (eH p).1 (eH p).2 = cutChart R Z ∧
    Wide.IsHalfCut (T (eH p).1) (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) Z (eH p).2 θ L (G.aH p.1) (SH p.1) (endSign p.2) R e₀ R₀) ∧
    ∀ φ : ℝ, |φ| < Real.pi / 2 → DifferentiableAt ℝ (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (endSign p.2 * SH p.1, φ) → ∀ v, m * R * ‖v‖ ≤ ‖fderiv ℝ (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (endSign p.2 * SH p.1, φ) v‖

/-- The height formed by the pieces is `C²` on every closed half cut, up to the end points on the free boundary, in the coordinates of the cut given by the collar charts: `cutChange L` is the
coordinate change from the collar chart to the neck, so both read the same point of the surface. -/
def HalfCutsRegular (G : SurfaceCharts EF EH I T) (hH : ∀ e, neckDNThreshold ≤ SH e) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (x : BrokenHeights hF hH T hR α δ) : Prop :=
  ∀ p : EH × Bool, ∃ (Z : ℂ → ExteriorAmbient) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), G.ZH (eH p).1 (eH p).2 = cutChart R Z ∧
    ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → (∀ᶠ z in 𝓝[{z | |z.2| ≤ Real.pi / 2}] ((0, φ) : Pl), 0 + G.qH p.1 (G.YH p.1 (cutChange L (G.aH p.1) (endSign p.2) R Z z)) = cutChart R Z z) ∧
      ContDiffWithinAt ℝ 2 (cutHeight hH eH x p (cutChange L (G.aH p.1) (endSign p.2) R Z)) {z | |z.2| ≤ Real.pi / 2} (0, φ)

theorem log_hole_polar {R l t θ : ℝ} (hR : 0 < R) (hl : 0 < l) (z : Pl) : centreMark t θ l (polarPoint R z) = centrePolar t θ (-(z.1 + Real.log (R / l)), z.2) := by
  have hq : 0 < R / l := div_pos hR hl
  have ex : polarPoint R z = ⟨R * (Real.exp z.1 * Real.cos z.2), R * (Real.exp z.1 * Real.sin z.2)⟩ := by
    apply Complex.ext <;> simp [polarPoint, Jets.planeC_apply, Complex.exp_re, Complex.exp_im]
  rw [centrePolar, centreMark, ex]
  dsimp only
  rw [neg_neg, Real.exp_add, Real.exp_log hq]
  apply Prod.ext
  · change _ + R * (Real.exp z.1 * Real.cos z.2) / l = _; ring
  · change _ + R * (Real.exp z.1 * Real.sin z.2) / l = _; ring

theorem halfProfile_zero (χ : ForceProfileCutoff) {S : ℝ} (hα1 : (α : ℝ) ≤ 1) (z : ℝ) (p : HalfAngularCylinder S) (h : 1 < |p.1.val|) : values (articleBrokenHalfCoreProfileCLM (S := S) χ α hα1 z) p = 0 := by
  rw [articleBrokenHalfCoreProfileCLM_values, halfCoreSource, fullCoreSource_zero χ h]; ring

theorem fullProfile_zero (χ : ForceProfileCutoff) {S : ℝ} (hα1 : (α : ℝ) ≤ 1) (z : ℝ × ℝ) (p : AngularCylinder S) (h : 1 < |p.1.val|) : values (articleBrokenFullCoreProfileCLM (S := S) χ α hα1 z) p = 0 := by
  rw [articleBrokenFullCoreProfileCLM_values, fullCoreSource_zero χ h, zero_mul]

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- Outside the core the graph over a full neck has mean curvature zero. -/
theorem projected_full_mean {G : SurfaceCharts EF EH I T} {β : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {x : BrokenHeights hF hH T hR α δ} (eqn : G.Projected β hF hH hR δ χ hα1 𝔯 x) (e : EF) (ha : 0 < G.aF e) {q : Pl} (q1 : 1 < |q.1|) (q2 : |q.1| < SF e) :
    mean (surfaceEntries (auxiliaryChartGraph β (fun q => G.pF e + G.qF e (G.YF e q)) (chartNormal fun q => G.pF e + G.qF e (G.YF e q)) (heightJet (neckDN_pos (hF e)).le (x.1.1 e) 0)) q) = 0 := by
  have a0 : 0 < G.aF e * Real.cosh q.1 := mul_pos ha (Real.cosh_pos _)
  have k := (eqn.neckF e ⟨q.1, abs_le.mp q2.le⟩ q2 q.2).trans (fullProfile_zero χ hα1 _ _ q1)
  exact chartCurvature_eq_zero a0.ne' k

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- Outside the core the graph over a half neck has mean curvature zero. -/
theorem projected_half_mean {G : SurfaceCharts EF EH I T} {β : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {x : BrokenHeights hF hH T hR α δ} (eqn : G.Projected β hF hH hR δ χ hα1 𝔯 x) (e : EH) (ha : 0 < G.aH e) {q : Pl} (q1 : 1 < |q.1|) (q2 : |q.1| < SH e) (q3 : |q.2| < Real.pi / 2) :
    mean (surfaceEntries (auxiliaryChartGraph β (fun q => 0 + G.qH e (G.YH e q)) (chartNormal fun q => 0 + G.qH e (G.YH e q)) (heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0)) q) = 0 := by
  have a0 : 0 < G.aH e * Real.cosh q.1 := mul_pos ha (Real.cosh_pos _)
  have k := (eqn.neckH e (⟨q.1, abs_le.mp q2.le⟩, ⟨q.2, abs_le.mp q3.le⟩) q2 q3).trans (halfProfile_zero χ hα1 _ _ q1)
  exact chartCurvature_eq_zero a0.ne' k

/-- The cut condition at a half cut, for one sheet. -/
theorem half_cutMatch {T : ReferenceSheet} {N X : Pl → ExteriorAmbient} {Zc : Pl → ExteriorAmbient} {g : Pl → Pl} {j : Fin T.β} {S s R φ : ℝ} {D : Set Pl} (hR : 0 < R) (hd : 0 < filledDoublingC T.d) (C : RegularCut N X Zc g (cutPoint (filledDoublingC T.d) (T.θH j) R) s S φ D)
    (hs : |s| = 1) (hS : 0 < S) {α : ℝ≥0} {δ : ℝ} (U : NeckC2HolderJet hS.le α) (u : (SheetHeightData.mk T R hR α δ).Space) {w : Pl → ℝ} (hw : ContDiffAt ℝ 2 w (0, φ)) (h1 : ∀ z : Pl, z.1 ≤ 0 → w z = s * heightJet hS.le U 0 (g z))
    (h2 : ∀ᶠ z in 𝓝 ((0, φ) : Pl), 0 ≤ z.1 → w z = chartHeight (filledDoublingC T.d) R (T.θH j) ((SheetHeightData.mk T R hR α δ).toFun u) z) :
    (SheetHeightData.mk T R hR α δ).CutJetMatch (.inr j) X s N (s * S, φ) φ (fun k => heightJet hS.le U k (s * S, φ)) u := by
  refine cutMatch_of_glued (H := SheetHeightData.mk T R hR α δ) (j := .inr j) C hs hS (fun z => ?_) U u hw (Eventually.of_forall h1) h2
  have e := log_hole_polar (t := Real.artanh (filledDoublingC T.d)) (θ := T.θH j) hR hd z
  have e2 : sheetHole (β := T.β) R T.tF (.inr j) = R / filledDoublingC T.d := by rw [← filledDoublingScale_side T.pole.le T.le_half]; rfl
  change _ = centrePolar _ _ (-(z.1 + Real.log (sheetHole (β := T.β) R T.tF (.inr j))), z.2)
  rw [e2]
  exact e

omit [Fintype I] in
/-- The two formulas of the height at a half cut agree on the cut. -/
theorem cutHeight_nonneg {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ} {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y)
    (p : EH × Bool) (v0 : halfValueAt p y.2.2.1 = 0) (t0 : halfDerivativeAt p y.2.2.2 = 0) {g : Pl → Pl} {z : Pl} (hz : |z.2| ≤ Real.pi / 2) (hg : z.1 = 0 → g z = (endSign p.2 * SH p.1, z.2)) (h : 0 ≤ z.1) :
    cutHeight hH eH x p g z = chartHeight (filledDoublingC (T (eH p).1).d) R ((T (eH p).1).θH (eH p).2) ((SheetHeightData.mk (T (eH p).1) R hR α δ).toFun (x.2 (eH p).1)) z := by
  rcases h.lt_or_eq with h | h
  · rw [cutHeight, if_neg (not_le.mpr h)]
  · have rel := (glued_cut_relations hD im p v0 t0 hz rfl rfl rfl).1
    rw [cutHeight, if_pos h.symm.le, hg h.symm, ← rel, show ((0, z.2) : Pl) = z from Prod.ext h rfl]

/-- The height is `C²` on every closed half cut. -/
theorem projected_half_regular {e₁ R₁ e₂ R₂ K₀ m c₁ c₂ e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (hR₁ : R₁ ≤ 1 / 4) (HH : Wide.HalfCutConstants K₀ e₂ R₂) (small : CutSmall 112 m c₁) (small' : CutSmall K₀ m c₂) (he1 : e₀ ≤ e₁) (he2 : e₀ ≤ e₂) (hr1 : R₀ ≤ R₁) (hr2 : R₀ ≤ R₂)
    {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) (cuts : CutsControlled G SF SH R eF eH m e₀ R₀) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (jump : y.2.2 = 0) (eqn : G.Projected β hF hH hR δ χ hα1 𝔯 x) (pos : ∀ i q, (T i).outside R q → 0 < 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) q))
    (hη : ‖x‖ < η) (hle : ‖x‖ ≤ min c₁ c₂ * R) (p : EH × Bool) :
    ∃ (Z : ℂ → ExteriorAmbient) (θ : Real.Angle) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), G.ZH (eH p).1 (eH p).2 = cutChart R Z ∧
      Wide.IsHalfCut (T (eH p).1) (fun q => 0 + G.qH p.1 (G.YH p.1 q)) (G.X (eH p).1) Z (eH p).2 θ L (G.aH p.1) (SH p.1) (endSign p.2) R e₂ R₂ ∧
      ∀ φ : ℝ, |φ| ≤ Real.pi / 2 → ContDiffWithinAt ℝ 2 (cutHeight hH eH x p (cutChange L (G.aH p.1) (endSign p.2) R Z)) {z | |z.2| ≤ Real.pi / 2} (0, φ) := by
  have le1 : ‖x‖ ≤ c₁ * R := hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  have le2 : ‖x‖ ≤ c₂ * R := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  have nF (e : EF) : ‖x.1.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm _ e).trans ((norm_fst_le _).trans (norm_fst_le _))
  have nH (e : EH) : ‖(x.1.2.2.1 e).val‖ ≤ ‖x‖ := by
    have : ‖x.1.2.2.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm _ e).trans ((norm_fst_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_fst_le _))))
    exact this
  have sheet (i : I) (q : Pl) (h1 : filledDoublingA (T i).d < q.1) (h2 : (T i).outside R q) : mean (surfaceEntries (auxiliaryChartGraph β (G.X i) (chartNormal (G.X i)) ((SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i))) q) = 0 :=
    chartCurvature_eq_zero one_ne_zero ((mul_eq_zero.mp (eqn.sheet i q h1 h2)).resolve_left (pow_ne_zero 2 (pos i q h2).ne'))
  have core {S : ℝ} (r : Bool) {t : ℝ} (h : 1 < endSign r * t) : 1 < |t| := by
    have : |t| = |endSign r * t| := by rw [abs_mul]; cases r <;> simp [endSign]
    rw [this]; exact h.trans_le (le_abs_self _)
  obtain ⟨⟨Z, θ, L, hZ, hc⟩, low⟩ := cuts.half p
  have hc' := hc.mono he2 hr2
  refine ⟨Z, θ, L, hZ, hc', fun φ hφ => ?_⟩
  refine Wide.cutHeight_minimal HH small' fl hβ hV hD hα im p (by rw [jump]; exact map_zero _) (by rw [jump]; exact map_zero _) hZ hc'
    (fun ψ hψ => low ψ hψ (((HH _ _ _ Z _ θ L _ _ _ R hc').2.1 ψ hψ).1.neckSmooth.differentiableAt (by norm_num))) ((nH _).trans_lt hη) ((nH _).trans le2) (l := 1) (neckDN_one_lt (hH p.1)) (fun q q1 q2 q3 => projected_half_mean eqn p.1 hc.waist (core (S := SH p.1) p.2 q1) q2 q3) (sheet _) hφ

/-- The cut condition at the full cuts. -/
theorem projected_full_match {e₁ R₁ e₂ R₂ K₀ m c₁ c₂ e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (hR₁ : R₁ ≤ 1 / 4) (HH : Wide.HalfCutConstants K₀ e₂ R₂) (small : CutSmall 112 m c₁) (small' : CutSmall K₀ m c₂) (he1 : e₀ ≤ e₁) (he2 : e₀ ≤ e₂) (hr1 : R₀ ≤ R₁) (hr2 : R₀ ≤ R₂)
    {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) (cuts : CutsControlled G SF SH R eF eH m e₀ R₀) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (jump : y.2.2 = 0) (eqn : G.Projected β hF hH hR δ χ hα1 𝔯 x) (pos : ∀ i q, (T i).outside R q → 0 < 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) q))
    (hη : ‖x‖ < η) (hle : ‖x‖ ≤ min c₁ c₂ * R) (p : EF × Bool) (φ : ℝ) :
    (SheetHeightData.mk (T (eF p).1) R hR α δ).CutJetMatch (.inl (eF p).2) (G.X (eF p).1) (endSign p.2) (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (endSign p.2 * SF p.1, φ) φ
    (fun m => heightJet (neckDN_pos (hF p.1)).le (x.1.1 p.1) m (endSign p.2 * SF p.1, φ)) (x.2 (eF p).1) := by
  have le1 : ‖x‖ ≤ c₁ * R := hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
  have le2 : ‖x‖ ≤ c₂ * R := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le)
  have nF (e : EF) : ‖x.1.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm _ e).trans ((norm_fst_le _).trans (norm_fst_le _))
  have nH (e : EH) : ‖(x.1.2.2.1 e).val‖ ≤ ‖x‖ := by
    have : ‖x.1.2.2.1 e‖ ≤ ‖x‖ := (norm_le_pi_norm _ e).trans ((norm_fst_le _).trans ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_fst_le _))))
    exact this
  have sheet (i : I) (q : Pl) (h1 : filledDoublingA (T i).d < q.1) (h2 : (T i).outside R q) : mean (surfaceEntries (auxiliaryChartGraph β (G.X i) (chartNormal (G.X i)) ((SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i))) q) = 0 :=
    chartCurvature_eq_zero one_ne_zero ((mul_eq_zero.mp (eqn.sheet i q h1 h2)).resolve_left (pow_ne_zero 2 (pos i q h2).ne'))
  have core {S : ℝ} (r : Bool) {t : ℝ} (h : 1 < endSign r * t) : 1 < |t| := by
    have : |t| = |endSign r * t| := by rw [abs_mul]; cases r <;> simp [endSign]
    rw [this]; exact h.trans_le (le_abs_self _)
  obtain ⟨h3, ⟨Z, c, c0', c1', hZ, hc⟩, low⟩ := cuts.full p
  have hc' : IsFullCut (T (eF p).1) c0' c1' (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (G.X (eF p).1) Z (eF p).2 (G.aF p.1) (SF p.1) (endSign p.2) R e₁ R₁ := by
    obtain ⟨ε, h1, h2, h3⟩ := hc.collar
    exact { hc with small := hc.small.trans hr1, collar := ⟨ε, h1, h2.trans he1, h3⟩ }
  have reg := (HF _ c c0' c1' _ _ Z _ _ _ _ R hc' φ).1
  have hv : fullValueAt p y.2.2.1 = 0 := by rw [jump]; exact map_zero _
  have ht : fullDerivativeAt p y.2.2.2 = 0 := by rw [jump]; exact map_zero _
  have per : ∀ z, (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (z + (0, 2 * Real.pi)) = (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) z := fun z => by simp only [cuts.periodic]
  have low' : ∀ v, m * R * ‖v‖ ≤ ‖fderiv ℝ (fun q => G.pF p.1 + G.qF p.1 (G.YF p.1 q)) (endSign p.2 * SF p.1, φ) v‖ := by
    obtain ⟨ψ, n, h1, rfl⟩ := exists_small_angle φ
    rw [periodic_fderiv per]
    exact low ψ h1 (periodic_differentiable per (reg.neckSmooth.differentiableAt (by norm_num)))
  have C2 := fullHeight_minimal HF hR₁ small fl hβ hV hD hα im p hv ht hZ c0' c1' h3 hc' low' ((nF _).trans_lt hη) ((nF _).trans le1) (l := 1) (neckDN_one_lt (hF p.1)) (fun q q1 q2 => projected_full_mean eqn p.1 hc.waist (core (S := SF p.1) p.2 q1) q2) (sheet _)
  have l0 : 0 < filledDoublingScale (T (eF p).1).d ((T (eF p).1).tF (eF p).2).val := filledDoublingScale_pos_all (T (eF p).1).pole.le (T (eF p).1).le_half _
  refine cutMatch_of_glued (H := SheetHeightData.mk (T (eF p).1) R hR α δ) (j := .inl (eF p).2) reg hc.sign (neckDN_pos (hF p.1)) (fun z => log_hole_polar hR l0 z) (x.1.1 p.1) (x.2 (eF p).1) C2 (Eventually.of_forall fun z hz => ite_eq_left hz) ?_
  filter_upwards [reg.coord.cut] with z h2 h3
  rcases h3.lt_or_eq with h | h
  · exact ite_eq_right (not_le.mpr h)
  · have ez : z = (0, z.2) := Prod.ext h.symm rfl
    have rel := (glued_full_cut hD im p hv ht z.2).1
    simp only [cylinderEndpoint_val] at rel
    refine (ite_eq_left h.symm.le).trans ?_
    rw [h2 h.symm]
    exact rel.symm.trans (congrArg _ ez.symm)

/-- The cut condition at the half cuts. -/
theorem projected_half_match {e₁ R₁ e₂ R₂ K₀ m c₁ c₂ e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (hR₁ : R₁ ≤ 1 / 4) (HH : Wide.HalfCutConstants K₀ e₂ R₂) (small : CutSmall 112 m c₁) (small' : CutSmall K₀ m c₂) (he1 : e₀ ≤ e₁) (he2 : e₀ ≤ e₂) (hr1 : R₀ ≤ R₁) (hr2 : R₀ ≤ R₂)
    {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) (cuts : CutsControlled G SF SH R eF eH m e₀ R₀) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (jump : y.2.2 = 0) (eqn : G.Projected β hF hH hR δ χ hα1 𝔯 x) (pos : ∀ i q, (T i).outside R q → 0 < 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) q))
    (hη : ‖x‖ < η) (hle : ‖x‖ ≤ min c₁ c₂ * R) (p : EH × Bool) {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    (SheetHeightData.mk (T (eH p).1) R hR α δ).CutJetMatch (.inr (eH p).2) (G.X (eH p).1) (endSign p.2) (fun q => G.qH p.1 (G.YH p.1 q)) (endSign p.2 * SH p.1, φ) φ
    (fun m => heightJet (neckDN_pos (hH p.1)).le (x.1.2.2.1 p.1).val m (endSign p.2 * SH p.1, φ)) (x.2 (eH p).1) := by
  obtain ⟨Z, θ, L, hZ, hc, C2⟩ := projected_half_regular HF hR₁ HH small small' he1 he2 hr1 hr2 fl hβ hV hD hα cuts im jump eqn pos hη hle p
  have reg := ((HH _ _ _ Z _ θ L _ _ _ R hc).2.1 φ hφ).1
  have near : {z : Pl | |z.2| ≤ Real.pi / 2} ∈ 𝓝 ((0, φ) : Pl) := mem_of_superset ((isOpen_lt (by fun_prop : Continuous fun z : Pl => |z.2|) continuous_const).mem_nhds hφ) fun z hz => (show |z.2| < Real.pi / 2 from hz).le
  have k := half_cutMatch hR (by linarith [hc.lower]) reg hc.sign (neckDN_pos (hH p.1)) (x.1.2.2.1 p.1).val (x.2 (eH p).1) ((C2 φ hφ.le).contDiffAt near) (fun z hz => if_pos hz) (by
    filter_upwards [reg.coord.cut, near] with z h2 hz h3
    exact cutHeight_nonneg hD im p (by rw [jump]; exact map_zero _) (by rw [jump]; exact map_zero _) hz h2 h3)
  have z0 : (fun q => 0 + G.qH p.1 (G.YH p.1 q)) = fun q => G.qH p.1 (G.YH p.1 q) := funext fun q => zero_add _
  exact z0 ▸ k

/-- **Small solutions of the projected equation with vanishing jumps are global heights.** -/
theorem projected_global {e₁ R₁ e₂ R₂ K₀ m c₁ c₂ e₀ R₀ : ℝ} (HF : FullCutConstants e₁ R₁) (hR₁ : R₁ ≤ 1 / 4) (HH : Wide.HalfCutConstants K₀ e₂ R₂) (small : CutSmall 112 m c₁) (small' : CutSmall K₀ m c₂) (he1 : e₀ ≤ e₁) (he2 : e₀ ≤ e₂) (hr1 : R₀ ≤ R₁) (hr2 : R₀ ≤ R₂)
    {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η)) (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) (cuts : CutsControlled G SF SH R eF eH m e₀ R₀) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (jump : y.2.2 = 0) (eqn : G.Projected β hF hH hR δ χ hα1 𝔯 x) (pos : ∀ i q, (T i).outside R q → 0 < 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) q))
    (hη : ‖x‖ < η) (hle : ‖x‖ ≤ min c₁ c₂ * R) : x ∈ G.globalHeights hF hH hR δ eF eH ∧ HalfCutsRegular G hH eH x := by
  refine ⟨⟨projected_full_match HF hR₁ HH small small' he1 he2 hr1 hr2 fl hβ hV hD hα cuts im jump eqn pos hη hle, fun p φ hφ => projected_half_match HF hR₁ HH small small' he1 he2 hr1 hr2 fl hβ hV hD hα cuts im jump eqn pos hη hle p hφ⟩, fun p => ?_⟩
  obtain ⟨Z, θ, L, hZ, hc, C2⟩ := projected_half_regular HF hR₁ HH small small' he1 he2 hr1 hr2 fl hβ hV hD hα cuts im jump eqn pos hη hle p
  exact ⟨Z, L, hZ, fun φ hφ => ⟨((HH _ _ _ Z _ θ L _ _ _ R hc).2.2 φ hφ).2.2.mono fun _ h => h.2, C2 φ hφ⟩⟩


end Steklov.Realization.Nonlinear

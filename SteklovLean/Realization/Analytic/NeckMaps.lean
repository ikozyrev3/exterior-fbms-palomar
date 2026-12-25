module

public import SteklovLean.Realization.Analytic.DoublingCut
public import SteklovLean.Realization.Analytic.NeckEdge

@[expose] public section

/-! **prop:operator, the necks of the doubling and of the stacking: operator and derivative traces.** `FullNeckMaps`, `HalfNeckMaps` collect, for one neck, the bounded operator and the
bounded derivative traces on the spaces of def:broken, with their distance from the catenoid model. `doubling_neck_maps` proves them for every bridge of the doubling with a uniform
constant; `stacking_neck_maps` proves them for the half bridges of the stacking under the Neumann condition of the plateau. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.StackOuter Holder Neck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- The operator and the derivative traces of a full neck `Y` with waist `a`, placed by `P + Q·`, are `ε`-close to the model. -/
def FullNeckMaps {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (a : ℝ) (Y : ℝ × ℝ → ExteriorAmbient) (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (ε : ℝ) : Prop :=
  let W := fun X => articleAuxiliaryRadialOmegaAmbient (P + Q X)
  (∃ T : ArticleBrokenFullNeckHeight hS.le α →L[ℝ] ArticleBrokenFullNeckSource S α,
    (∀ U, ∀ p : Icc (-S) S, |p.1| < S → ∀ φ : ℝ, values (T U) (p, (φ : AddCircle (2 * Real.pi))) =
      (a * Real.cosh p.1) ^ 2 * conjJacobi (entries (jetOf Y) (neckFactor P Q Y) (p.1, φ)) fun m => heightJet hS.le U m (p.1, φ)) ∧ ‖T - neckClosedC2JacobiCLM hS.le hα1‖ ≤ ε) ∧
  ∀ t : Icc (-S) S, ∃ T : ArticleBrokenFullNeckHeight hS.le α →L[ℝ] CircleC1Jet α,
    (∀ U, ∀ φ : ℝ, values (T U).val.1 (φ : AddCircle (2 * Real.pi)) =
      a * Real.cosh t.1 * (W (bridgeCentre false) / W (Y (t.1, φ)) * conormal (entries (jetOf Y) (neckFactor P Q Y) (t.1, φ)) fun m => heightJet hS.le U m (t.1, φ))) ∧
      ‖T - neckC2RadialTraceCLM hS.le α t‖ ≤ ε

/-- The same for a half neck, with the Neumann spaces; the traces are at the two ends `σ = ±S`. -/
def HalfNeckMaps {S : ℝ} (hS : 0 < S) (α : ℝ≥0) (hα1 : (α : ℝ) ≤ 1) (a : ℝ) (Y : ℝ × ℝ → ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (ε : ℝ) : Prop :=
  let W := fun X => articleAuxiliaryRadialOmegaAmbient (0 + Q X)
  (∃ T : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] ArticleBrokenHalfNeckSource S α,
    (∀ U, ∀ p : HalfAngularCylinder S, |p.1.1| < S → |p.2.1| < Real.pi / 2 → values (T U) p =
      (a * Real.cosh p.1.1) ^ 2 * conjJacobi (entries (jetOf Y) (neckFactor 0 Q Y) (p.1.1, p.2.1)) fun m => heightJet hS.le U.val m (p.1.1, p.2.1)) ∧
      ‖T - articleBrokenHalfNeckJacobiCLM S hS α hα1‖ ≤ ε) ∧
  ∀ t : Icc (-S) S, |t.1| = S → ∃ T : ArticleBrokenHalfNeckHeight hS.le α →L[ℝ] HalfNeumannC1Jet α,
    (∀ U, ∀ x : NeckHalfAngle, |x.1| < Real.pi / 2 → (T U).val.val.1 x =
      a * Real.cosh t.1 * (W (bridgeCentre true) / W (Y (t.1, x.1)) * conormal (entries (jetOf Y) (neckFactor 0 Q Y) (t.1, x.1)) fun m => heightJet hS.le U.val m (t.1, x.1))) ∧
      ‖T - neckHalfC1RadialTraceCLM hS.le α t‖ ≤ ε

theorem edgeNeumann_congr {f g : ℝ × ℝ → ℝ} {y : ℝ} (h : f =ᶠ[𝓝 (0, y)] g) (hg : edgeNeumann g y) : edgeNeumann f y := by
  obtain ⟨G, sG, eG, dG⟩ := hg
  exact ⟨G, sG, (h.filter_mono nhdsWithin_le_nhds).trans eG, dG⟩

/-- Between `2ρ` and `3ρ` the three-stage interpolation is the plateau. -/
theorem interpolant_plateau {ρ : ℝ} (hρ : 0 < ρ) (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) (sign : ℝ) {x : ℝ × ℝ}
    (h1 : (2 * ρ) ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2) (h2 : x.1 ^ 2 + x.2 ^ 2 ≤ (3 * ρ) ^ 2) : interpolant χ a k c ρ B gap outer sign x = uncurry B x + sign * gap x := by
  unfold interpolant
  rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ h1]
  exact articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ h2

/-- The edge conditions of the interpolated graph on the cut `r = (5/2) ρ`. -/
theorem interpolant_edge {ρ : ℝ} (hρ : 0 < ρ) (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) (gap : ℝ × ℝ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) (sign : ℝ)
    (hN : ∀ y : ℝ, ρ < |y| → |y| < 4 * ρ → edgeNeumann (fun x => uncurry B x + sign * gap x) y) {y : ℝ} (hy : |y| = 5 / 2 * ρ) :
    (∀ᶠ y' in 𝓝 y, edgeNeumann (interpolant χ a k c ρ B gap outer sign) y') ∧ interpolant χ a k c ρ B gap outer sign (0, y) = uncurry B (0, y) + sign * gap (0, y) := by
  have sq (z : ℝ) (h1 : 2 * ρ < |z|) (h2 : |z| < 3 * ρ) : (2 * ρ) ^ 2 < (0 : ℝ) ^ 2 + z ^ 2 ∧ (0 : ℝ) ^ 2 + z ^ 2 < (3 * ρ) ^ 2 := by
    rw [← sq_abs z]; constructor <;> nlinarith
  constructor
  · filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds (show 2 * ρ < |y| by linarith)), continuous_abs.continuousAt.eventually (gt_mem_nhds (show |y| < 3 * ρ by linarith))]
      with z z1 z2
    obtain ⟨s1, s2⟩ := sq z z1 z2
    have cc : Continuous fun x : ℝ × ℝ => x.1 ^ 2 + x.2 ^ 2 := by fun_prop
    refine edgeNeumann_congr ?_ (hN z (by linarith) (by linarith))
    filter_upwards [cc.continuousAt.eventually (lt_mem_nhds (show (2 * ρ) ^ 2 < (((0 : ℝ), z) : ℝ × ℝ).1 ^ 2 + (((0 : ℝ), z) : ℝ × ℝ).2 ^ 2 from s1)),
      cc.continuousAt.eventually (gt_mem_nhds (show (((0 : ℝ), z) : ℝ × ℝ).1 ^ 2 + (((0 : ℝ), z) : ℝ × ℝ).2 ^ 2 < (3 * ρ) ^ 2 from s2))] with x x1 x2
    exact interpolant_plateau hρ χ a k c B gap outer sign x1.le x2.le
  · obtain ⟨s1, s2⟩ := sq y (by linarith) (by linarith)
    exact interpolant_plateau hρ χ a k c B gap outer sign s1.le s2.le

/-- A neck cut at `r = (5/2) ρ` with a small waist is long. -/
theorem long_neck {a S ρ : ℝ} (ha : 0 < a) (hS : 0 < S) (hcut : a * Real.cosh S = 5 / 2 * ρ) (h : a ≤ ρ) : 1 ≤ S := by
  by_contra hh
  have h1 : Real.cosh S ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS, abs_one]; linarith)
  have h2 : Real.cosh 1 < 2 := by
    rw [Real.cosh_eq]
    have := Real.exp_one_lt_d9
    have h3 : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    linarith
  nlinarith

/-- **One half neck with the interpolated graph.** -/
theorem half_neck_maps {χ ψ : ℝ → ℝ} {S a k c ρ C : ℝ} {α : ℝ≥0} {B : ℝ → ℝ → ℝ} {v : ℂ → ℝ} {outer : ℝ → ℝ × ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1)
    (hC : 0 ≤ C) (ha : 0 < a) (haρ : a ≤ ρ) (hS : 0 < S) (hcut : a * Real.cosh S = 5 / 2 * ρ)
    (h : NeckPieceComparison true χ ψ S a k 0 c α ρ C (uncurry B) fun sign x => interpolant χ a k c ρ B (gapPlane v) outer sign (x.re, x.im))
    (hN : ∀ sign y : ℝ, ρ < |y| → |y| < 4 * ρ → edgeNeumann (fun x => uncurry B x + sign * gapPlane v x) y) {L : ℝ} (hL : ∀ y : ℝ, |y| = 5 / 2 * ρ → |B 0 y| ≤ L * ρ ∧ |v ⟨0, y⟩| ≤ L * ρ)
    (hsm : (5 / 2 * ρ) ^ 2 + (2 * L * ρ) ^ 2 < 1 / 16) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) :
    HalfNeckMaps hS α hα1 a (neckPiece true χ ψ S a k 0 c (uncurry B) fun sign x => interpolant χ a k c ρ B (gapPlane v) outer sign (x.re, x.im)) Q (160 * C * ρ) := by
  have hρ : 0 < ρ := ha.trans_le haρ
  have hP : 1 ≤ ‖(0 : ExteriorAmbient) + Q (bridgeCentre true)‖ := by simp [bridgeCentre, sphereChartXAxis]
  have cρ : 10 * C * ρ ≤ 160 * C * ρ := by clear h; nlinarith [mul_nonneg hC hρ.le]
  refine ⟨(half_neck_operator h hα hα1 hC ha hS hcut hρ.le hP).elim fun T hT => ⟨T, hT.1, hT.2.trans cρ⟩, fun t ht => ?_⟩
  have ct : a * Real.cosh t.1 = 5 / 2 * ρ := by rw [← Real.cosh_abs, ht, hcut]
  have ey (e : ℝ) (he : e = 1 ∨ e = -1) : |e * (a * Real.cosh t.1)| = 5 / 2 * ρ := by
    rw [ct, abs_mul, abs_of_pos (by positivity : 0 < 5 / 2 * ρ)]
    rcases he with rfl | rfl <;> simp
  refine half_neck_trace h h1 hα hα1 hC ha hS (long_neck ha hS hcut haρ) hcut hρ.le Q t (by rw [ht]; linarith) (fun e he => ?_) fun e he => ?_
  · exact (interpolant_edge hρ χ a k c B (gapPlane v) outer _ (hN _) (ey e he)).1
  · clear h
    have e1 := (interpolant_edge hρ χ a k c B (gapPlane v) outer (SignType.sign t.1 : ℝ) (hN _) (ey e he)).2
    beta_reduce
    change (a * Real.cosh t.1) ^ 2 + interpolant χ a k c ρ B (gapPlane v) outer (SignType.sign t.1 : ℝ) (0, e * (a * Real.cosh t.1)) ^ 2 < 1 / 16
    obtain ⟨b1, b2⟩ := hL _ (ey e he)
    have sg : |(SignType.sign t.1 : ℝ)| ≤ 1 := by rcases lt_trichotomy t.1 0 with s | s | s <;> simp [s]
    have b3 : |interpolant χ a k c ρ B (gapPlane v) outer (SignType.sign t.1 : ℝ) (0, e * (a * Real.cosh t.1))| ≤ 2 * L * ρ := by
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have b4 : |(SignType.sign t.1 : ℝ)| * |gapPlane v (0, e * (a * Real.cosh t.1))| ≤ 1 * (L * ρ) := mul_le_mul sg b2 (abs_nonneg _) zero_le_one
      have b5 : |uncurry B (0, e * (a * Real.cosh t.1))| ≤ L * ρ := b1
      linarith
    have b6 := sq_le_sq' (by linarith [abs_le.mp b3]) (abs_le.mp b3).2
    rw [ct] at b6 ⊢
    linarith

theorem full_neck_maps {χ ψ : ℝ → ℝ} {S a k b c ρ C : ℝ} {α : ℝ≥0} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (h : NeckPieceComparison false χ ψ S a k b c α ρ C B I)
    (hα : 0 < α) (hα1 : (α : ℝ) ≤ 1) (hC : 0 ≤ C) (ha : 0 < a) (hS : 0 < S) (hcut : a * Real.cosh S = 5 / 2 * ρ) (hρ : 0 ≤ ρ) (P : ExteriorAmbient)
    (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) (hP : 1 ≤ ‖P + Q (bridgeCentre false)‖) :
    FullNeckMaps hS α hα1 a (neckPiece false χ ψ S a k b c B I) P Q (160 * C * ρ) := by
  have cρ : 10 * C * ρ ≤ 160 * C * ρ := by clear h; nlinarith [mul_nonneg hC hρ]
  exact ⟨(full_neck_operator h hα hα1 hC ha hS hcut hρ hP).elim fun T hT => ⟨T, hT.1, hT.2.trans cρ⟩, fun t => full_neck_trace h hα hα1 hC ha hS hcut hρ hP t⟩

theorem FullNeckMaps.mono {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {a : ℝ} {Y : ℝ × ℝ → ExteriorAmbient} {P : ExteriorAmbient} {Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient}
    {ε ε' : ℝ} (h : FullNeckMaps hS α hα1 a Y P Q ε) (hε : ε ≤ ε') : FullNeckMaps hS α hα1 a Y P Q ε' :=
  ⟨h.1.elim fun T hT => ⟨T, hT.1, hT.2.trans hε⟩, fun t => (h.2 t).elim fun T hT => ⟨T, hT.1, hT.2.trans hε⟩⟩

theorem HalfNeckMaps.mono {S : ℝ} {hS : 0 < S} {α : ℝ≥0} {hα1 : (α : ℝ) ≤ 1} {a : ℝ} {Y : ℝ × ℝ → ExteriorAmbient} {Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient}
    {ε ε' : ℝ} (h : HalfNeckMaps hS α hα1 a Y Q ε) (hε : ε ≤ ε') : HalfNeckMaps hS α hα1 a Y Q ε' :=
  ⟨h.1.elim fun T hT => ⟨T, hT.1, hT.2.trans hε⟩, fun t ht => (h.2 t ht).elim fun T hT => ⟨T, hT.1, hT.2.trans hε⟩⟩

/-- **prop:operator for the half necks**, for every family of doublings: the normalized operator up to the cut and the auxiliary conormal derivatives at the ends. -/
theorem half_neck_maps_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < α) (ha1 : (α : ℝ) < 1) (K' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let u := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        ∀ (S : ℝ) (hS : 0 < S), a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ Q,
          HalfNeckMaps hS α ha1.le a (neckPiece true χ ψ S a k 0 c (uncurry B) fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)) Q (C * Real.sqrt τ) := by
  obtain ⟨C, hC, main⟩ := half_neck_pieces_family DF hc he hs hn hm hψ h0 h1 hM (K' := K') (NNReal.coe_pos.mpr ha) ha1
  obtain ⟨ε, hε, neu⟩ := Collar.doubling_plateau_neumann U W
  have gp := DF.pos
  let K₁ := max 1 K'
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨160 * C, by positivity, ?_⟩
  filter_upwards [main, DF.waist, DF.above, DF.shells, waist_eventually gp (eventually_gap_size hK₁), waist_eventually gp (root_log_small (lt_min hε (lt_min (inv_pos.mpr hK₁) (by norm_num : (0 : ℝ) < 1 / 100)))),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d main waist above shells size small hd hd1 A v₀ hA u τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  have hp := above A v₀ hA
  have hsep := shells A v₀ hA
  obtain ⟨sm1, sm2⟩ := le_min_iff.mp (small _ hv).1
  obtain ⟨sm2, sm3⟩ := le_min_iff.mp sm2
  change Real.sqrt τ ≤ _ at sm1 sm2 sm3
  intro j B v hdata outer a k c S hS hcut Q
  have hcomp := main _ _ hA j B v hdata outer S hS hcut
  have hN := fun sign y => neu d hd hd1 τ ht sm1 A hp hsep α K' j B v hdata sign y
  obtain ⟨hp', hτa, haτ, hβ, _, _, _, _, _, hgap, ⟨_, hB⟩, _⟩ := hdata
  have haK : a ≤ K₁ * τ := haτ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
  have haρ : a ≤ Real.sqrt τ := by
    have e : K₁ * τ = K₁ * Real.sqrt τ * Real.sqrt τ := by rw [mul_assoc, Real.mul_self_sqrt ht.le]
    have e2 : K₁ * Real.sqrt τ ≤ 1 := (mul_le_mul_of_nonneg_left sm2 hK₁.le).trans_eq (mul_inv_cancel₀ hK₁.ne')
    clear hcomp main
    nlinarith
  have hsz := size _ hv a c α v hp' haK (hβ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp'.le)) (halfGapEstimate_mono (le_max_right _ _) hp' hgap)
  refine half_neck_maps h1 ha ha1.le hC hp' haρ hS hcut hcomp hN (L := 5) (fun y hy => ⟨?_, ?_⟩) ?_ Q
  · refine (hB (0, y) ?_).trans (by linarith)
    unfold physicalRadiusFlatDisplacement
    rw [show ((0 : ℝ), y).1 ^ 2 + ((0 : ℝ), y).2 ^ 2 = y ^ 2 by simp, Real.sqrt_sq_eq_abs, hy]
    linarith
  · have ny : ‖(⟨0, y⟩ : ℂ)‖ = 5 / 2 * Real.sqrt τ := by
      rw [← hy, Complex.norm_def, Complex.normSq_mk, zero_mul, zero_add, Real.sqrt_mul_self_eq_abs]
    obtain ⟨g1, g2⟩ := hsz ⟨0, y⟩ ⟨⟨by change Real.sqrt τ ≤ _; rw [ny]; linarith, by change _ ≤ 4 * Real.sqrt τ; rw [ny]; linarith⟩, le_refl (0 : ℝ)⟩
    rw [ny] at g2
    rw [abs_of_nonneg (hp'.le.trans g1)]
    linarith
  · clear hcomp main hN
    nlinarith

/-- **prop:operator for the necks of the doubling.** For all small `d`, uniformly for `|F| ≤ d²` and for every bridge, the normalized operator of the actual neck up to the cut and its
auxiliary conormal derivatives at the ends are bounded operators on the spaces of def:broken, at distance at most `C √τ` from the operator and the traces of the catenoid. -/
theorem doubling_neck_maps (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < α) (ha1 : (α : ℝ) < 1) (K K' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      (∀ (i : ZMod γ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.fullWeight i
        let l := annulusRadius u (A.fullPole i).val.1
        let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
        let b' := a / l * finiteDoublingFullRadialForce d A i
        let c := a / l * finiteDoublingFullAngularForce d A i
        ∀ (S : ℝ) (hS : 0 < S), a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ P Q, 1 ≤ ‖P + Q (bridgeCentre false)‖ →
          FullNeckMaps hS α ha1.le a (neckPiece false χ ψ S a k b' c B fun sign x => fullInterpolant χ a k b' c (Real.sqrt τ) (curry B) gap outer sign (x.re, x.im)) P Q (C * Real.sqrt τ)) ∧
      ∀ (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        ∀ (S : ℝ) (hS : 0 < S), a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ Q,
          HalfNeckMaps hS α ha1.le a (neckPiece true χ ψ S a k 0 c (uncurry B) fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)) Q (C * Real.sqrt τ) := by
  obtain ⟨C, hC, main⟩ := doubling_neck_pieces γ b hc he hs hn hm hψ h0 h1 hM (K := K) (K' := K') (NNReal.coe_pos.mpr ha) ha1
  obtain ⟨C', hC', halves⟩ := half_neck_maps_family (matched_doublingFamily γ b) hc he hs hn hm hψ h0 h1 hM ha ha1 K'
  refine ⟨max (160 * C) C', hC'.trans (le_max_right _ _), ?_⟩
  filter_upwards [main, halves] with d main halves F hF z hz u A τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨m1, -⟩ := main F hF z hz
  constructor
  · intro i B gap hdata outer a l k b' c S hS hcut P Q hP
    exact (full_neck_maps (m1 i B gap hdata outer S hS hcut) ha ha1.le hC hdata.1 hS hcut hρ.le P Q hP).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.le)
  · intro j B v hdata outer a k c S hS hcut Q
    exact (halves _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩ j B v hdata outer S hS hcut Q).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hρ.le)

/-- **prop:operator for the necks of the doubling with genus zero.** -/
theorem genusZero_neck_maps (b : ℕ) [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α : ℝ≥0} (ha : 0 < α) (ha1 : (α : ℝ) < 1) (K' : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let u := realizationCriticalParameter d
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      ∀ (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        ∀ (S : ℝ) (hS : 0 < S), a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ Q,
          HalfNeckMaps hS α ha1.le a (neckPiece true χ ψ S a k 0 c (uncurry B) fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)) Q (C * Real.sqrt τ) := by
  obtain ⟨C, hC, h⟩ := half_neck_maps_family (genusZero_doublingFamily b) hc he hs hn hm hψ h0 h1 hM ha ha1 K'
  exact ⟨C, hC, h.mono fun d h => h _ _ ⟨rfl, rfl⟩⟩

/-- A middle graph is Lipschitz with its `C¹` bound. -/
theorem middleGraph_small {half : Bool} {α K r k t η : ℝ} {B : ℝ × ℝ → ℝ} (h : MiddleGraph half α K r k t η B) (hr : 0 < r) {x : ℝ × ℝ} (hx : x ∈ ball 0 r) : |B x| ≤ K * ‖x‖ := by
  have m0 : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r := mem_ball_self hr
  have := (convex_ball (0 : ℝ × ℝ) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := B) (C := K)
    (fun y hy => (h.smooth.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
    (fun y hy => by have := h.jets (j := 1) (by norm_num) hy; rwa [norm_iteratedFDeriv_one] at this) m0 hx
  rwa [h.value, sub_zero, sub_zero, Real.norm_eq_abs] at this

/-- **prop:operator for the half necks of the stacking**, under the Neumann condition of the two plateau graphs `B ± gap` on the edge. -/
theorem stacking_neck_maps {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {A r : ℝ} {β : ℝ≥0} (hr : 0 < r) (hβ : 0 < β) (hβ1 : (β : ℝ) < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), halfInnerData A r τ a c β B v →
      (∀ sign y : ℝ, Real.sqrt τ < |y| → |y| < 4 * Real.sqrt τ → edgeNeumann (fun x => uncurry B x + sign * gapPlane v x) y) → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      let D := halfBridgeOf χ a c B v outer
      ∀ (S : ℝ) (hS : 0 < S), D.a * Real.cosh S = 5 / 2 * Real.sqrt τ → ∀ Q,
        HalfNeckMaps hS β hβ1.le D.a (neckPiece true D.χ ψ S D.a D.k 0 D.c (uncurry D.B)
          fun sign x => interpolant D.χ D.a D.k D.c (Real.sqrt τ) D.B D.gap D.outer sign (x.re, x.im)) Q (C * Real.sqrt τ) := by
  obtain ⟨C, hC, main⟩ := stacking_neck_pieces hc he hs hn hm hψ h0 h1 hM (A := A) hr (NNReal.coe_pos.mpr hβ) hβ1
  let K₁ := max 1 A
  have hK1 : 1 ≤ K₁ := le_max_left _ _
  have hK₁ : 0 < K₁ := lt_of_lt_of_le one_pos hK1
  refine ⟨160 * C, by positivity, ?_⟩
  filter_upwards [main, eventually_gap_size hK₁, root_log_small (lt_min (inv_pos.mpr hK₁) (lt_min (show 0 < r / 4 by positivity) (show 0 < 1 / (100 * K₁) by positivity))), self_mem_nhdsWithin]
    with τ main size small ht a c B v hdata hN outer D S hS hcut Q
  change 0 < τ at ht
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨sm1, sm2⟩ := le_min_iff.mp small.1
  obtain ⟨sm2, sm3⟩ := le_min_iff.mp sm2
  have hcomp := main a c B v hdata outer S hS hcut
  obtain ⟨⟨k, t, mid⟩, hp, _, h2, h3, hgap, _⟩ := hdata
  have haK : a ≤ K₁ * τ := h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
  have haρ : a ≤ Real.sqrt τ := by
    have e : K₁ * τ = K₁ * Real.sqrt τ * Real.sqrt τ := by rw [mul_assoc, Real.mul_self_sqrt ht.le]
    have e2 : K₁ * Real.sqrt τ ≤ 1 := (mul_le_mul_of_nonneg_left sm1 hK₁.le).trans_eq (mul_inv_cancel₀ hK₁.ne')
    clear hcomp main
    nlinarith
  have hsz := size a c β v hp haK (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le)) (halfGapEstimate_mono (le_max_right _ _) hp hgap)
  refine half_neck_maps h1 hβ hβ1.le hC hp haρ hS hcut hcomp hN (L := 5 * K₁) (fun y hy => ⟨?_, ?_⟩) ?_ Q
  · have ny : ‖((0 : ℝ), y)‖ = 5 / 2 * Real.sqrt τ := by simp [Prod.norm_def, hy, hρ.le]
    have b := middleGraph_small (mid β (NNReal.coe_pos.mpr hβ) hβ1) hr (x := (0, y)) (by rw [mem_ball_zero_iff, ny]; linarith)
    rw [ny] at b
    refine b.trans ?_
    have : A * (5 / 2 * Real.sqrt τ) ≤ K₁ * (5 / 2 * Real.sqrt τ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have := mul_pos hK₁ hρ
    clear hcomp main
    linarith
  · have ny : ‖(⟨0, y⟩ : ℂ)‖ = 5 / 2 * Real.sqrt τ := by
      rw [← hy, Complex.norm_def, Complex.normSq_mk, zero_mul, zero_add, Real.sqrt_mul_self_eq_abs]
    obtain ⟨g1, g2⟩ := hsz ⟨0, y⟩ ⟨⟨by change Real.sqrt τ ≤ _; rw [ny]; linarith, by change _ ≤ 4 * Real.sqrt τ; rw [ny]; linarith⟩, le_refl (0 : ℝ)⟩
    rw [ny] at g2
    rw [abs_of_nonneg (hp.le.trans g1)]
    clear hcomp main
    nlinarith
  · have s : K₁ * Real.sqrt τ ≤ 1 / 100 := by
      refine (mul_le_mul_of_nonneg_left sm3 hK₁.le).trans_eq ?_
      field_simp
    have s2 : Real.sqrt τ ≤ K₁ * Real.sqrt τ := le_mul_of_one_le_left hρ.le hK1
    clear hcomp main hN
    have q1 : (5 / 2 * Real.sqrt τ) ^ 2 ≤ (5 / 2 * (1 / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have q2 : (2 * (5 * K₁) * Real.sqrt τ) ^ 2 ≤ (10 * (1 / 100)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    norm_num at q1 q2 ⊢
    linarith


end Steklov.Realization.Analytic.Jets

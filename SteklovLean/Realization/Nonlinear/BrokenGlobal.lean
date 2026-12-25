module

public import SteklovLean.Realization.Nonlinear.CutOriented
public import SteklovLean.Realization.Nonlinear.MirrorZero
public import SteklovLean.Realization.Nonlinear.SheetEdge
public import SteklovLean.Realization.Nonlinear.SurfaceFreeBoundary

@[expose] public section

/-! **The global height of a broken solution.** For a broken surface with charts and a solution `x` of the projected equation without jumps and without forces, the heights of `x` on the pieces satisfy all conditions of `Atlas.global_height`: `broken_global_height`. -/
noncomputable section
open scoped NNReal ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_3183b3e9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}

/-- The heights of `x` on the half necks. -/
def neckHeight (x : BrokenHeights hF hH T hR α δ) (e : EH) : Pl → ℝ := heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0
/-- The heights of `x` on the sheets. -/
def sheetHeight (x : BrokenHeights hF hH T hR α δ) (i : I) : Pl → ℝ := (SheetHeightData.mk (T i) R hR α δ).toFun (x.2 i)

omit [Fintype I] in
/-- Without jumps the heights agree at the cuts. -/
theorem broken_agrees {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) {χ : ForceProfileCutoff} {x : BrokenHeights hF hH T hR α δ}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (y0 : y.2.2 = 0) : Agrees T SH R eH (neckHeight x) (sheetHeight x) := by
  refine ⟨fun i a b => ((SheetHeightData.mk (T i) R hR α δ).isHeight (x.2 i)).periodic a b, fun c φ hφ => ?_⟩
  have v0 : halfValueAt c y.2.2.1 = 0 := by rw [y0]; exact map_zero _
  have t0 : halfDerivativeAt c y.2.2.2 = 0 := by rw [y0]; exact map_zero _
  exact (glued_cut_relations hD im c v0 t0 hφ rfl rfl rfl).1

/-- The bounds of the scale `r` of the surface by the scales of the charts. -/
structure ScaleBounds (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R K : ℝ) (r : ExteriorAmbient → ℝ) : Prop where
  neck : ∀ e, ∀ x ∈ halfBox (SH e), r (G.qH e (G.YH e x)) ≤ K * (G.aH e * Real.cosh x.1)
  sheet : ∀ i (q : Pl), (T i).outside R q → r (G.X i q) ≤ K * filledDoublingScale (T i).d q.1 ∧
    ∀ j, holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q ≤ 1 → r (G.X i q) ≤ K * (filledDoublingScale (T i).d q.1 * holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q)

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem grad_bound {ρ K μ m r s L t : ℝ} (hr : 0 < r) (hs : r ≤ K * s) (h0 : 0 ≤ ρ) (hs0 : 0 ≤ s) (hμ : 8 * ρ * K ≤ μ * m) (hL : L ≤ 8 * ρ * t) (ht : 0 ≤ t) : L ≤ μ / r * (m * s * t) := by
  refine hL.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  calc 8 * ρ * t * r ≤ 8 * ρ * t * (K * s) := by gcongr
    _ = 8 * ρ * K * (s * t) := by ring
    _ ≤ μ * m * (s * t) := by gcongr
    _ = _ := by ring

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- At a point of the unit sphere the edge direction leaves the domain. -/
theorem edge_not_inner {D : Set Pl} {w : Pl} {ρ : ℝ} {Y E : Pl → ExteriorAmbient} {x : Pl} (h : IsEdgeExtension D w ρ Y x E) (hx : x ∈ D) (ext : ∀ᶠ y in 𝓝[D] x, 1 ≤ ‖Y y‖) (n : ‖Y x‖ = 1) (hw : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • w ∈ D) : False := by
  have e0 : Y x = E x := h.eq.self_of_nhdsWithin hx
  have n' : ‖E x‖ = 1 := by rw [← e0]; exact n
  obtain ⟨l, l0, hl⟩ := h.radial n'
  let c : ℝ → Pl := fun t => x + t • w
  have c0 : c 0 = x := by simp [c]
  have dc : HasDerivAt c w 0 := by
    have k := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
    rwa [one_smul] at k
  have tc : Tendsto c (𝓝 0) (𝓝[D] x) := tendsto_nhdsWithin_iff.mpr ⟨by have := dc.continuousAt.tendsto; rwa [c0] at this, hw⟩
  have dE : HasFDerivAt E (fderiv ℝ E x) (c 0) := by rw [c0]; exact (h.smooth.differentiableAt (by norm_num)).hasFDerivAt
  have d1 : HasDerivAt (fun t => ‖E (c t)‖ ^ 2) (2 * ⟪E (c 0), fderiv ℝ E x w⟫) 0 := (dE.comp_hasDerivAt 0 dc).norm_sq
  have m : IsLocalMin (fun t => ‖E (c t)‖ ^ 2) 0 := by
    filter_upwards [tc.eventually ext, tc.eventually h.eq] with t h1 h2
    rw [c0, n', ← h2]
    nlinarith
  have z := m.hasDerivAt_eq_zero d1
  rw [c0, hl, real_inner_smul_right, real_inner_self_eq_norm_sq, n'] at z
  exact l0 (by linarith)

variable {M : Set ExteriorAmbient} {G : SurfaceCharts EF EH I T} {m K μ ρ : ℝ} {r : ExteriorAmbient → ℝ} {x : BrokenHeights hF hH T hR α δ}

theorem omega_ne (Y : ExteriorAmbient) : articleAuxiliaryRadialOmegaAmbient Y ≠ 0 := (Real.exp_pos _).ne'

theorem half_norm_le (x : BrokenHeights hF hH T hR α δ) (e : EH) : ‖(x.1.2.2.1 e).val‖ ≤ ‖x‖ := (norm_le_pi_norm x.1.2.2.1 e).trans ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans ((norm_snd_le x.1).trans (norm_fst_le x))))

theorem broken_neckGrad (h : G.IsBrokenAtlas SF SH R m M eH) (hρ : 0 < ρ) (hx : ‖x‖ ≤ ρ) (rp : ∀ X ∈ M, 0 < r X) (sc : ScaleBounds G SH R K r) (hμ : 8 * ρ * K ≤ μ * m) (e : EH) (p : Pl) (hp : p ∈ halfBox (SH e)) :
    EdgeGradient (halfBox (SH e)) (0, 1) (m * (G.aH e * Real.cosh p.1)) μ (r (G.qH e (G.YH e p))) (fun y => G.qH e (G.YH e y)) (neckHeight x e) p := by
  have hS := neckDN_pos (hH e)
  have n2 := (half_norm_le x e).trans hx
  have nm := (mem_neckAngularInvariantJetSubmodule_iff hS.le α _).mp (x.1.2.2.1 e).property
  unfold neckHeight
  generalize (x.1.2.2.1 e).val = U at n2 nm ⊢
  have hb (j) : |heightJet hS.le U j p| ≤ ρ := ((heightJet_HB hS.le U j univ).bound p (mem_univ p)).trans n2
  refine ⟨_, (heightJet_gradient_closed hS U hp.1).mono fun q hq => hq.1, fun v => ?_, fun n => ?_⟩
  · have a0 : 0 ≤ G.aH e * Real.cosh p.1 := mul_nonneg (h.waist e).le (Real.cosh_pos _).le
    refine grad_bound (rp _ (Atlas.into h (.inl ⟨e, ⟨p, hp⟩⟩))) (sc.neck e p hp) hρ.le a0 hμ ((differential_le (hb 1) (hb 2) v).trans ?_) (norm_nonneg v)
    have := mul_nonneg hρ.le (norm_nonneg v)
    linarith
  · have pe : |p.2| = Real.pi / 2 := by
      refine hp.2.antisymm (not_lt.mp fun lt => ?_)
      obtain ⟨E, hE⟩ := (Atlas.neck_edge h e hp).extends_
      refine edge_not_inner hE hp (by filter_upwards [self_mem_nhdsWithin] with y hy using h.exterior _ (Atlas.into h (.inl ⟨e, ⟨y, hy⟩⟩))) n ?_
      have : ContinuousAt (fun t : ℝ => |p.2 + t|) 0 := by fun_prop
      filter_upwards [this.eventually_lt_const (u := Real.pi / 2) (by simpa using lt)] with t ht
      refine ⟨?_, ?_⟩
      · simpa using hp.1
      · simpa using ht.le
    have side (b : Bool) := angularInvariantJet_side_angular_value_zero hS.le U nm (projIcc (-SH e) (SH e) (by linarith) p.1) b
    have z : heightJet hS.le U 2 p = 0 := by
      rcases (abs_eq (by positivity)).mp pe with q | q
      · have := side true
        simp only [neckNeumannSideAngle, ite_true, ← q] at this
        exact this
      · have := side false
        simp only [neckNeumannSideAngle, Bool.false_eq_true, ite_false, ← q] at this
        exact this
    rw [realCoordinateDifferential_apply, z]; simp

theorem broken_neckMean (h : G.IsBrokenAtlas SF SH R m M eH) {flow : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} (pj : G.Projected flow hF hH hR δ χ hα1 𝔯 x) (z0 : ∀ e, x.1.2.2.2 e = 0) (e : EH) (p : Pl) (h1 : |p.1| < SH e) (h2 : |p.2| < Real.pi / 2) :
    mean (surfaceEntries (auxiliaryChartGraph flow (fun y => G.qH e (G.YH e y)) (chartNormal fun y => G.qH e (G.YH e y)) (neckHeight x e)) p) = 0 := by
  have z : (fun q => 0 + G.qH e (G.YH e q)) = fun q => G.qH e (G.YH e q) := funext fun q => zero_add _
  have k := pj.neckH e (⟨p.1, abs_le.mp h1.le⟩, ⟨p.2, abs_le.mp h2.le⟩) h1 h2
  have v : values (articleBrokenHalfCoreProfileCLM χ α hα1 (S := SH e) (x.1.2.2.2 e)) (⟨p.1, abs_le.mp h1.le⟩, ⟨p.2, abs_le.mp h2.le⟩) = 0 := by rw [z0 e, map_zero]; rfl
  have k1 := k.trans v
  rw [z] at k1
  unfold chartCurvature at k1
  exact (mul_eq_zero.mp k1).resolve_left (mul_ne_zero (omega_ne _) (pow_ne_zero 2 (mul_pos (h.waist e) (Real.cosh_pos _)).ne'))

theorem broken_sheetMean {flow : Phase × ℝ → Phase} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} (pj : G.Projected flow hF hH hR δ χ hα1 𝔯 x) (i : I) (q : Pl) (h1 : filledDoublingA (T i).d < q.1) (o : (T i).outside R q)
    (r0 : 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) q) ≠ 0) : mean (surfaceEntries (auxiliaryChartGraph flow (G.X i) (chartNormal (G.X i)) (sheetHeight x i)) q) = 0 := by
  have k1 := (mul_eq_zero.mp (pj.sheet i q h1 o)).resolve_left (pow_ne_zero 2 r0)
  unfold chartCurvature at k1
  exact (mul_eq_zero.mp k1).resolve_left (mul_ne_zero (omega_ne _) (by norm_num))

theorem broken_sheetGrad (h : G.IsBrokenAtlas SF SH R m M eH) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hκ : ∀ i j, (T i).κ j ≤ 1) (hρ : 0 < ρ) (hx : ‖x‖ ≤ ρ) (rp : ∀ X ∈ M, 0 < r X) (sc : ScaleBounds G SH R K r) (hμ : 8 * ρ * K ≤ μ * m) (i : I) (q : Pl) (o : (T i).outside R q) :
    EdgeGradient {q | filledDoublingA (T i).d ≤ q.1} (1, 0) (m * filledDoublingScale (T i).d q.1) μ (r (G.X i q)) (G.X i) (sheetHeight x i) q := by
  obtain ⟨h1, h2⟩ := id o
  have n3 : ‖x.2 i‖ ≤ ρ := ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans hx
  have big : filledDoublingA (T i).d < filledDoublingT (T i).d + 12 := by linarith [doublingA_le_T (T i).pole (T i).le_half]
  have hu := (SheetHeightData.mk (T i) R hR α δ).isHeight (x.2 i)
  have hb := (SheetHeightData.mk (T i) R hR α δ).bound_of_lt (n3.trans_lt (show ρ < 2 * ρ by linarith))
  have hole := (SheetHeightData.mk (T i) R hR α δ).hole_pos
  change (SheetHeightData.mk (T i) R hR α δ).IsHeight (sheetHeight x i) at hu
  change (SheetHeightData.mk (T i) R hR α δ).Bound (sheetHeight x i) _ at hb
  generalize sheetHeight x i = u at hu hb ⊢
  have near : ∀ᶠ p in 𝓝 q, filledDoublingA (T i).d ≤ p.1 → RegularAt (filledDoublingA (T i).d) u p := by
    have ho : ∀ᶠ p in 𝓝 q, ∀ j, sheetHole R (T i).tF j < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) p :=
      eventually_all.mpr fun j => (continuous_holeDist _ _).continuousAt.eventually (lt_mem_nhds (h2 j))
    exact ho.mono fun p hp ha => hu.regular p ⟨ha, hp⟩
  have du := hasFDerivWithinAt_of_regular h1 near
  have tj (j : Fin (T i).γ ⊕ Fin (T i).β) : filledDoublingA (T i).d ≤ sheetTau (T i).tF j := by
    rcases j with j | j
    · exact ((T i).tF j).2
    · exact le_rfl
  have qd : q ∈ sheetDom (T i) R := ⟨h1, fun j => (h2 j).le⟩
  have hrq := rp _ (Atlas.into h (.inr ⟨i, ⟨q, qd⟩⟩))
  have l0 := filledDoublingScale_pos_all (T i).pole.le (T i).le_half q.1
  refine ⟨_, du, fun v => ?_, fun n => ?_⟩
  · rcases sheet_gradient hb hu.periodic tj big (by linarith [filledDoublingA_nonneg (T i).le_half]) hδ hδ1 hole h1 h2 du with ⟨j, hj, k⟩ | k
    · have d0 : 0 < holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q := (hole j).trans (h2 j)
      have k1 := grad_bound (t := ‖v‖ / holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) q) hrq ((sc.sheet i q o).2 j (hj.trans (hκ i j))) hρ.le (mul_nonneg l0.le d0.le) hμ ((k v).trans_eq (by ring)) (by positivity)
      refine k1.trans_eq ?_
      change μ / r (G.X i q) * _ = μ / r (G.X i q) * _
      congr 1
      field_simp
    · exact grad_bound hrq (sc.sheet i q o).1 hρ.le l0.le hμ ((k v).trans_eq (by ring)) (norm_nonneg v)
  · have eA : filledDoublingA (T i).d = q.1 := by
      refine (show filledDoublingA (T i).d ≤ q.1 from h1).antisymm (not_lt.mp fun lt => ?_)
      obtain ⟨E, hE⟩ := (Atlas.sheet_edge h i qd).extends_
      refine edge_not_inner hE h1 ((h.charts.sheet i q h1 qd.2).into.mono fun y hy => h.exterior _ hy) n ?_
      have : ContinuousAt (fun t : ℝ => q.1 + t) 0 := by fun_prop
      filter_upwards [this.eventually_const_lt (u := filledDoublingA (T i).d) (by simpa using lt)] with t ht
      change _ ≤ (q + t • ((1 : ℝ), (0 : ℝ))).1
      simpa using ht.le
    have ep : q = (filledDoublingA (T i).d, q.2) := Prod.ext eA.symm rfl
    have := hu.neumann q.2 (by rw [← ep]; exact o)
    rw [← ep] at this
    rw [realCoordinateDifferential_apply]
    change radialD (filledDoublingA (T i).d) _ q * 1 + _ * 0 = 0
    rw [mul_zero, add_zero, mul_one]; exact this

/-- **The heights on the pieces.** -/
theorem broken_regular (h : G.IsBrokenAtlas SF SH R m M eH) {flow : Phase × ℝ → Phase} {χ : ForceProfileCutoff} (hα : 0 < (α : ℝ)) {hα1 : (α : ℝ) ≤ 1} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hκ : ∀ i j, (T i).κ j ≤ 1) (hSκ : ∀ i j, sheetHole R (T i).tF j < (T i).κ j)
    (dis : ∀ i, ∀ j k, j ≠ k → ∀ p, holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) p ≤ (T i).κ j → (T i).κ k < holeDist (sheetTau (T i).tF k) (mixAngle (T i).θF (T i).θH k) p)
    (r0 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0) (pj : G.Projected flow hF hH hR δ χ hα1 𝔯 x) (z0 : ∀ e, x.1.2.2.2 e = 0)
    (hρ : 0 < ρ) (hx : ‖x‖ ≤ ρ) (rp : ∀ X ∈ M, 0 < r X) (sc : ScaleBounds G SH R K r) (hμ : 8 * ρ * K ≤ μ * m) : PieceRegular G SH R m r μ flow (neckHeight x) (sheetHeight x) where
  neckSmooth e p h1 h2 := (heightJet_contDiffOn_closed (neckDN_pos (hH e)) (x.1.2.2.1 e).val p h1.le).mono fun q hq => hq.1
  neckGrad e p hp := broken_neckGrad h hρ hx rp sc hμ e p hp
  neckMean e p h1 h2 := broken_neckMean h pj z0 e p h1 h2
  sheetSmooth i q h1 h2 := sheetHeight_contDiffWithinAt (SheetHeightData.mk (T i) R hR α δ) hα (h.noFull i) (hκ i) (hSκ i) (dis i) (by have := doublingA_le_T (T i).pole (T i).le_half; change filledDoublingA (T i).d < filledDoublingT (T i).d + 12; linarith) (x.2 i) ⟨h1, h2⟩
  sheetGrad i q h1 h2 := broken_sheetGrad h hδ hδ1 hκ hρ hx rp sc hμ i q ⟨h1, h2⟩
  sheetMean i q h1 h2 := broken_sheetMean pj i q h1 ⟨h1.le, h2⟩ (r0 i q h1 ⟨h1.le, h2⟩)

/-- The constants of the half cuts for the coordinate change and for the normals, `halfCut_compat`. -/
def HalfCutCompat (e₀ R₀ : ℝ) : Prop :=
  ∀ (T : ReferenceSheet) (N X : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (j : Fin T.β) (θ : Real.Angle) (a S s R : ℝ), IsHalfCut T N X Z j θ a S s R e₀ R₀ →
    NeckChange N X (cutPoint (filledDoublingC T.d) (T.θH j) R) s S (cutChange (halfFrame (filledDoublingC T.d) θ) a s R Z) ∧
    ∀ φ : ℝ, |φ| < Real.pi / 2 → DifferentiableAt ℝ N (s * S, φ) ∧ DifferentiableAt ℝ X (cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ)) ∧
      chartNormal N (s * S, φ) = s • chartNormal X (cutPoint (filledDoublingC T.d) (T.θH j) R (0, φ))

theorem exists_halfCutCompat : ∃ e₀ R₀ : ℝ, 0 < e₀ ∧ 0 < R₀ ∧ HalfCutCompat e₀ R₀ := halfCut_compat

/-- All cuts of the broken surface are half cuts with the constants `e₀`, `R₀`. -/
def HasHalfCuts (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R : ℝ) (eH : EH × Bool ≃ Σ i, Fin (T i).β) (e₀ R₀ : ℝ) : Prop :=
  ∀ c : EH × Bool, ∃ (Z : ℂ → ExteriorAmbient) (θ : Real.Angle), G.ZH (eH c).1 (eH c).2 = cutChart R Z ∧ IsHalfCut (T (eH c).1) (fun q => 0 + G.qH c.1 (G.YH c.1 q)) (G.X (eH c).1) Z (eH c).2 θ (G.aH c.1) (SH c.1) (endSign c.2) R e₀ R₀

omit [Fintype EF] [Fintype EH] [Fintype I] in
theorem broken_oriented {e₀ R₀ : ℝ} (compat : HalfCutCompat e₀ R₀) (h : G.IsBrokenAtlas SF SH R m M eH) (cuts : HasHalfCuts G SH R eH e₀ R₀) : Oriented G SH R eH := by
  refine Atlas.oriented h fun c φ hφ => ?_
  obtain ⟨Z, θ, -, hc⟩ := cuts c
  have k := (compat _ _ _ _ _ _ _ _ _ _ hc).2 φ hφ
  simp only [zero_add] at k
  exact k

omit [Fintype I] in
/-- **The glued heights are `C²` at the cuts.** -/
theorem broken_cutRegular {K₀ e₀ R₀ c₁ : ℝ} (H : HalfCutConstants K₀ e₀ R₀) (compat : HalfCutCompat e₀ R₀) (small : CutSmall K₀ m c₁) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (fl : auxiliaryFlow η V β) (hβ : ContDiffOn ℝ ∞ β (V ×ˢ ball (0 : ℝ) η))
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) {χ : ForceProfileCutoff}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (y0 : y.2.2 = 0) (h : G.IsBrokenAtlas SF SH R m M eH) (cuts : HasHalfCuts G SH R eH e₀ R₀) (hη : ∀ e, ‖(x.1.2.2.1 e).val‖ < η) (hle : ∀ e, ‖(x.1.2.2.1 e).val‖ ≤ c₁ * R)
    (P : PieceRegular G SH R m r μ β (neckHeight x) (sheetHeight x)) : Atlas.CutRegularHeight G SH R eH (neckHeight x) (sheetHeight x) := by
  intro c
  obtain ⟨Z, θ, hZ, hc⟩ := cuts c
  have k := compat _ _ _ _ _ _ _ _ _ _ hc
  have z : (fun q => 0 + G.qH c.1 (G.YH c.1 q)) = fun q => G.qH c.1 (G.YH c.1 q) := funext fun q => zero_add _
  have v0 : halfValueAt c y.2.2.1 = 0 := by rw [y0]; exact map_zero _
  have t0 : halfDerivativeAt c y.2.2.2 = 0 := by rw [y0]; exact map_zero _
  refine ⟨_, by have := k.1; rw [z] at this; exact this, fun φ hφ => ?_⟩
  refine cutHeight_minimal H small fl hβ hV hD hα im c v0 t0 hZ hc (fun ψ hψ v => ?_) (hη c.1) (hle c.1) (l := 0) (neckDN_pos (hH c.1)) (fun q _ h1 h2 => ?_) (fun q h1 o => P.sheetMean _ q h1 o.2) hφ
  · have dN := (k.2 ψ hψ).1
    rw [z] at dN ⊢
    have mm := Atlas.end_mem h c hψ.le
    obtain ⟨E, hE⟩ := (Atlas.neck_edge h c.1 mm).extends_
    have b := edge_lower hE mm (uniqueDiffOn_convex (halfBox_convex _) (halfBox_fat (h.length _)) _ mm) dN v
    have e : m * (G.aH c.1 * Real.cosh ((endSign c.2 * SH c.1, ψ) : Pl).1) = m * R := by
      rw [← hc.cut]
      change m * (G.aH c.1 * Real.cosh (endSign c.2 * SH c.1)) = _
      cases c.2 <;> simp [endSign]
    rwa [e] at b
  · rw [z]; exact P.neckMean c.1 q h1 h2

/-- **The global height of a solution of the projected equation without jumps and without forces.** Its gradient is bounded by `μ/r`, it satisfies the Neumann condition, and its auxiliary graph is minimal. -/
theorem broken_global_height {ν : ExteriorAmbient → ExteriorAmbient} {K₀ e₀ R₀ c₁ : ℝ} (H : HalfCutConstants K₀ e₀ R₀) (compat : HalfCutCompat e₀ R₀) (small : CutSmall K₀ m c₁) {η : ℝ} {V : Set Phase} {β : Phase × ℝ → Phase} (F : FlowSetting M ν η V β)
    {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {hα1 : (α : ℝ) ≤ 1} (hD : D.Reads hα1 G) (hα : 0 < (α : ℝ)) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {χ : ForceProfileCutoff}
    {y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH} (im : D.IsGluedImage eF eH χ hα1 x y) (y0 : y.2.2 = 0) (h : G.IsBrokenAtlas SF SH R m M eH) (one : G.CoversOnce SH R M eH) (cuts : HasHalfCuts G SH R eH e₀ R₀)
    (hκ : ∀ i j, (T i).κ j ≤ 1) (hSκ : ∀ i j, sheetHole R (T i).tF j < (T i).κ j)
    (dis : ∀ i, ∀ j k, j ≠ k → ∀ p, holeDist (sheetTau (T i).tF j) (mixAngle (T i).θF (T i).θH j) p ≤ (T i).κ j → (T i).κ k < holeDist (sheetTau (T i).tF k) (mixAngle (T i).θF (T i).θH k) p)
    (r0 : ∀ i p, filledDoublingA (T i).d < p.1 → (T i).outside R p → 𝔯 i (sheetJetPoint (filledDoublingA (T i).d) p) ≠ 0) (pj : G.Projected β hF hH hR δ χ hα1 𝔯 x) (z0 : ∀ e, x.1.2.2.2 e = 0)
    (hρ : 0 < ρ) (hx : ‖x‖ ≤ ρ) (rp : ∀ X ∈ M, 0 < r X) (sc : ScaleBounds G SH R K r) (hμ : 8 * ρ * K ≤ μ * m) (hμ1 : 4 * ρ ≤ μ) (hμη : μ < η) (hle : ρ ≤ c₁ * R) :
    heightOn M r μ (globalHeight G SH R (neckHeight x) (sheetHeight x) ν) ∧ sourceEq M β ν r (globalHeight G SH R (neckHeight x) (sheetHeight x) ν) fun _ => 0 := by
  have P := broken_regular h hα hδ hδ1 hκ hSκ dis r0 pj z0 hρ hx rp sc hμ
  refine Atlas.global_height h F one (broken_agrees hD im y0) (broken_oriented compat h cuts) P
    (broken_cutRegular H compat small F.flow F.smooth F.phases hD hα im y0 h cuts (fun e => ((half_norm_le x e).trans hx).trans_lt (by linarith)) (fun e => ((half_norm_le x e).trans hx).trans hle) P) (fun p => ?_) hμη (by linarith) rp
  rcases p with ⟨e, p, hp⟩ | ⟨i, q, hq⟩
  · exact (half_value_le x e p).trans (by linarith)
  · have n3 : ‖x.2 i‖ ≤ ρ := ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans hx
    have hb := (SheetHeightData.mk (T i) R hR α δ).bound_of_lt (n3.trans_lt (show ρ < 2 * ρ by linarith))
    have k := hb.value_le ((SheetHeightData.mk (T i) R hR α δ).isHeight (x.2 i)).periodic (SheetHeightData.mk (T i) R hR α δ).hole_pos hq
    have q0 : 0 ≤ q.1 := (filledDoublingA_nonneg (T i).le_half).trans hq.1
    have e1 : Real.exp (-δ * q.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    refine k.trans ?_
    change (1 + Real.exp (-δ * q.1)) * (2 * ρ) ≤ μ
    nlinarith


end Steklov.Realization.Nonlinear

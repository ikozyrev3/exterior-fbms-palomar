module

public import SteklovLean.Realization.Assembly.GenusZeroFamily
public import SteklovLean.Realization.Nonlinear.GenusZeroChartsMirror
public import SteklovLean.Realization.Nonlinear.GenusZeroCuts
public import SteklovLean.Realization.Nonlinear.GenusZeroEdgeCharts
public import SteklovLean.Realization.Nonlinear.PieceFibres

@[expose] public section

/-! **The charts of a doubling of genus zero cover the surface exactly once**: half necks and sheets outside the cuts, glued at the cuts and by the period. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Set Metric Filter Function Topology
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_414cfaa4_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- **The pieces cover `M` exactly once.** -/
def _root_.Steklov.Realization.Analytic.SurfaceCharts.CoversOnce {EF EH I : Type} {T : I → ReferenceSheet} (G : SurfaceCharts EF EH I T) (SH : EH → ℝ) (R : ℝ) (M : Set ExteriorAmbient) (eH : EH × Bool ≃ Σ i, Fin (T i).β) : Prop :=
  (∀ X ∈ M, ∃ p, pieceMap G SH R p = X) ∧ ∀ a b, pieceMap G SH R a = pieceMap G SH R b → pieceRel eH a b

/-- Far from the centres of its sheet the point is far from the disc of its collar. -/
theorem centreCoord_far {t θ l R : ℝ} (hl : 0 < l) {q : Pl} (h : t + 2 * R / l < q.1) : 2 * R < ‖centreCoord t θ l q‖ := by
  rw [norm_centreCoord hl]
  have k : q.1 - t ≤ holeDist t θ q := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have : 2 * R / l < holeDist t θ q := by linarith
  rwa [div_lt_iff₀' hl] at this

/-- Properness and injectivity of two sheets near infinity, from the closed embedding of the retained sheets. -/
theorem vertical_tail {U W : Type} [Fintype U] [Fintype W] {d τ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (em : IsClosedEmbedding (verticalFamily A τ d)) {t₀ : ℝ} (hc : Real.artanh (realizationCriticalParameter d) ≤ t₀)
    (ver : ∀ i (y : Pl), t₀ < y.1 → StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) y ∈ verticalSheets A τ d i) :
    (∀ r : ℝ, ∃ t, ∀ i (q : Pl), t₀ < q.1 → ‖doublingOuter d τ A i q‖ ≤ r → q.1 ≤ t) ∧
    ∀ i i' (q q' : Pl), t₀ < q.1 → t₀ < q'.1 → doublingOuter d τ A i q = doublingOuter d τ A i' q' → i = i' ∧ ∃ n : ℤ, q' = (q.1, q.2 + 2 * Real.pi * n) := by
  constructor
  · intro r
    have c := em.isCompact_preimage (isCompact_closedBall (0 : ExteriorAmbient) r)
    have co : Continuous fun p : Σ i, ↥(verticalSheets A τ d i) => ((p.2.val.1 : ℝ)) := continuous_sigma fun i => continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    obtain ⟨t, ht⟩ := (c.image co).bddAbove
    refine ⟨t, fun i q hq hr => ?_⟩
    have k := ht ⟨⟨i, ⟨_, ver i q hq⟩⟩, by rw [mem_preimage, mem_closedBall_zero_iff]; exact hr, rfl⟩
    exact (le_max_right _ _).trans k
  · intro i i' q q' h1 h2 e
    have k := em.injective (a₁ := ⟨i, ⟨_, ver i q h1⟩⟩) (a₂ := ⟨i', ⟨_, ver i' q' h2⟩⟩) e
    obtain ⟨k1, k2⟩ := Sigma.mk.inj k
    subst k1
    have k3 := congrArg Subtype.val (eq_of_heq k2)
    dsimp only at k3
    rw [cylinderPoint_eq (hc.trans h1.le), cylinderPoint_eq (hc.trans h2.le)] at k3
    obtain ⟨k4, k5⟩ := Prod.mk.inj k3
    obtain ⟨n, hn⟩ := coe_eq_iff_period.mp k5
    exact ⟨rfl, n, Prod.ext (congrArg Subtype.val k4).symm hn⟩

theorem sideSheet_injective {r r' : Bool} (h : sideSheet (endSign r) = sideSheet (endSign r')) : r = r' := by
  cases r <;> cases r' <;> simp [sideSheet, endSign] at h ⊢ <;> norm_num at h

theorem doublingHalfNeck_sphere {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃) (χ ψ : ℝ → ℝ) (S : ℝ) (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {x : Pl}
    (hx : |x.2| = Real.pi / 2) : ‖L (doublingHalfNeck h χ ψ S j B v x)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map]
  unfold doublingHalfNeck
  exact neckPiece_sphere hx

/-- The edges of necks and sheets of a doubling of genus zero lie on the sphere. -/
theorem genusZero_sphereEdges {b : ℕ} (hb : 1 ≤ b) [NeZero b] {d r₃ ε : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (a : collarAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r₃) (χ ψ : ℝ → ℝ) (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ) (Z : Bool → Fin b → ℂ → ExteriorAmbient)
    (hcc : realizationCriticalParameter d ∈ Ioo (0 : ℝ) 1)
    (apart : CentresApart (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d)) fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j))
    (pieces : ∀ r, CollarPieces ε (realizationCriticalParameter d) (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
          (doublingOuter d (genusZeroWaist b d) (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r)))
    (out : ∀ r (y : Pl), y.1 = Real.artanh (realizationCriticalParameter d) → (∀ j, 173 / 100 * (5 / 2 * Real.sqrt (genusZeroWaist b d)) ≤ ‖centreCoord (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d) j) (annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j)) y‖) →
      ‖doublingOuter d (genusZeroWaist b d) (genusZeroNativeData b d) (sideSheet (endSign r)) y‖ = 1) (κ : ∀ r, Fin (genusZeroSheets hb hd hd1 r).γ ⊕ Fin (genusZeroSheets hb hd hd1 r).β → ℝ)
    (G : ∀ r, (Fin (genusZeroSheets hb hd hd1 r).γ ⊕ Fin (genusZeroSheets hb hd hd1 r).β → ℝ) ≃L[ℝ] (Fin (genusZeroSheets hb hd hd1 r).γ ⊕ Fin (genusZeroSheets hb hd hd1 r).β → ℝ)) :
    (genusZeroCharts hb hd hd1 a χ ψ B v Z κ G).HasSphereEdges (articleDoublingCutRadius (genusZeroOffsets hb) d) := by
  have lp (j : Fin 0 ⊕ Fin b) : 0 < annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) := annulusRadius_pos hcc.1 hcc.2 _
  have hs : 0 < Real.sqrt (genusZeroWaist b d) := Real.sqrt_pos.mpr (genusZeroWaist_pos b d)
  refine ⟨fun e x hx => doublingHalfNeck_sphere a χ ψ _ _ _ _ _ hx, fun r q hq far' => ?_⟩
  refine gluedChart_sphere (ε := ε) hcc.1 hcc.2 (by positivity) lp apart (pieces r) (doublingOuter_periodic _ _) (out r) (fun j hj => ?_) hq fun j => ?_
  · exfalso
    rcases j with j | j
    · exact j.elim0
    · change Real.artanh (realizationCriticalParameter d) + 1 ≤ Real.artanh (realizationCriticalParameter d) at hj
      linarith
  · have k := far' j
    rw [norm_centreCoord (lp j)]
    change 3 / 4 * (5 / 2 * Real.sqrt (genusZeroWaist b d) / annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j)) < _ at k
    rw [← mul_div_assoc, div_lt_iff₀' (lp j)] at k
    exact k

theorem genusZero_coversOnce {b : ℕ} (hb : 1 ≤ b) [NeZero b] (χ : ForceProfileCutoff) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {B₀ : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ B₀) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {P : SteklovLean.Realization.Assembly.GenusZeroParameters} (hP : P.Admissible) {CZ : ℝ} (hCZ : 0 ≤ CZ) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (_ : 0 < articleDoublingCutRadius (genusZeroOffsets hb) d)
      (_ : ∀ e, neckDNThreshold ≤ articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)),
      let τ := genusZeroWaist b d
      ∀ X : SteklovLean.Realization.Assembly.GenusZeroData b P.r d, SteklovLean.Realization.Assembly.GenusZeroMember χ.χ α P X → ∀ Z : Bool → Fin b → ℂ → ExteriorAmbient,
        (∀ r j, IsHalfCollarChart X.a (residue b j) (X.B (residue b j)) (X.v (residue b j)) (endSign r) CZ (Z r j)) →
        (∀ r, CollarPieces (CZ * (Real.sqrt τ * |Real.log τ|)) (realizationCriticalParameter d) (5 / 2 * Real.sqrt τ) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
          (doublingOuter d τ (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))) →
        ∀ κ G, (∀ r j, sheetHole (articleDoublingCutRadius (genusZeroOffsets hb) d) ((genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r)).tF j < κ r j) →
        (genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G).IsBrokenAtlas (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
          (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (articleDoublingCutRadius (genusZeroOffsets hb) d) m (X.surface χ.χ α) (doublingEquiv b) ∧
        (genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G).CoversOnce (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (articleDoublingCutRadius (genusZeroOffsets hb) d) (X.surface χ.χ α) (doublingEquiv b) := by
  have hm : 0 < forceMass χ.χ := force_mass_pos χ.smooth.continuous χ.nonneg χ.tsupport_subset χ.nonzero
  obtain ⟨m, hm0, edges⟩ := genusZero_edgeCharts hb χ hψ h0 h1 hM (α := α) hα hα1 (CZ := CZ) hP.2.1 hP.1
  obtain ⟨_, _, _, _, _, _, _, _, geo⟩ := SteklovLean.Realization.Assembly.genusZero_member_geometry b hP ⟨χ.smooth, χ.even, χ.tsupport_subset, χ.nonneg, hm⟩ hα hα1 (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨e₀, R₀, he₀, hR₀, mat⟩ := halfCut_match
  obtain ⟨_, _, _, _, away⟩ := doubling_sheets_away_bounds (genusZero_doublingFamily b)
  obtain ⟨_, _, set⟩ := genusZero_sheet_setting b
  refine ⟨m, hm0, ?_⟩
  filter_upwards [edges, geo, genusZero_isHalfCut hb χ (ψ := ψ) h1 (r₃ := P.r) he₀ hR₀ hCZ, away, set, genusZero_sheet_exterior b, genusZero_centresApart hb, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with d edges geo cuts away set out apart (hd2 : d < 1 / 2) hd hd1 hR hH τ X hX Z yH pieces κ G hκ
  obtain ⟨-, -, -, -, cur, -⟩ := geo X hX
  obtain ⟨⟨hf, hk, hval, emb, hq, hatt, -, -, -⟩, -, top⟩ := hX
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have ht : 0 < τ := genusZeroWaist_pos b d
  have hs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have ext : ∀ Y ∈ X.surface χ.χ α, 1 ≤ ‖Y‖ := fun Y hY => top.1 hY
  obtain ⟨-, near, set⟩ := set
  have set := set X.a emb hq hatt
  have mk := genusZero_marks (d := d) (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles_coe b d)
  have lp (j : Fin 0 ⊕ Fin b) : 0 < annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) := annulusRadius_pos hcc.1 hcc.2 _
  have aw (r : Bool) := (away (genusZeroNativeData b d) _ ⟨rfl, rfl⟩ _ set near out (sideSheet (endSign r)) (polygonEquiv b) _ _ mk).1
  have per (r : Bool) := doublingOuter_periodic (τ := τ) (genusZeroNativeData b d) (sideSheet (endSign r))
  -- the points outside the collars are points of the retained sheets
  have ver (r : Bool) (y : Pl) (y1 : Real.artanh (realizationCriticalParameter d) ≤ y.1)
      (y2 : ∀ j, 173 / 100 * (5 / 2 * Real.sqrt τ) ≤ ‖centreCoord (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d) j) (annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j)) y‖) :
      StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) y ∈ verticalSheets (genusZeroNativeData b d) τ d (sideSheet (endSign r)) := by
    have k (j) := y2 j
    simp only [norm_centreCoord (lp _)] at k
    have k1 (j) := lt_of_lt_of_le (show 37 / 10 * Real.sqrt τ < 173 / 100 * (5 / 2 * Real.sqrt τ) by linarith) (k j)
    have k2 (j) := lt_of_lt_of_le (show 43 / 10 * Real.sqrt τ < 173 / 100 * (5 / 2 * Real.sqrt τ) by linarith) (k j)
    exact aw r y y1 k1 fun j => .inl (k2 j)
  have ed := edges hd hd1 hH X.a X.B X.v hf hk hval emb hq hatt ext Z yH pieces κ G
  obtain ⟨ν, -⟩ := top.2.2.2.2.2.2.2.2.2
  obtain ⟨H, hH0⟩ := cur ν
  -- the height above which the sheets are the retained sheets
  let t₀ := Real.artanh (realizationCriticalParameter d) + 2 * (5 / 2 * Real.sqrt τ) / realizationCriticalParameter d
  have t0 : Real.artanh (realizationCriticalParameter d) ≤ t₀ := le_add_of_nonneg_right (div_nonneg (by positivity) hcc.1.le)
  have far (y : Pl) (hy : t₀ < y.1) (j : Fin 0 ⊕ Fin b) : 2 * (5 / 2 * Real.sqrt τ) < ‖centreCoord (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d) j) (annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j)) y‖ := by
    refine centreCoord_far (lp j) ?_
    rcases j with j | j
    · exact j.elim0
    · have e : annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) (.inr j)) = realizationCriticalParameter d := annulusRadius_boundary hcc.1 hcc.2
      rw [e]
      exact hy
  have same (r : Bool) (y : Pl) (hy : t₀ < y.1) : (genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G).X r y = doublingOuter d τ (genusZeroNativeData b d) (sideSheet (endSign r)) y :=
    gluedChart_away lp (per r) (fun j => (pieces r j).1) (t0.trans hy.le) fun j => by linarith [far y hy j]
  have ver' (i : Fin 2) (y : Pl) (hy : t₀ < y.1) : StackOuter.cylinderPoint (Real.artanh (realizationCriticalParameter d)) y ∈ verticalSheets (genusZeroNativeData b d) τ d i := by
    have k (r : Bool) := ver r y (t0.trans hy.le) fun j => by linarith [far y hy j]
    fin_cases i
    · have := k false; simpa [sideSheet, endSign] using this
    · have := k true; simpa [sideSheet, endSign, not_lt.mpr (zero_le_one' ℝ)] using this
  obtain ⟨prop, tail⟩ := vertical_tail set.family t0 ver'
  have sph := genusZero_sphereEdges hb hd hd1 X.a χ.χ ψ X.B X.v Z hcc (apart hd hd1 κ G true).2 pieces (fun r y y1 y2 => by
    refine ((out _ _ (ver r y y1.ge y2)).2).mpr ?_
    change max _ y.1 = _
    rw [y1, max_self]) κ G
  have atlas : (genusZeroCharts hb hd hd1 X.a χ.χ ψ X.B X.v Z κ G).IsBrokenAtlas (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inl e))
      (fun e => articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr e)) (articleDoublingCutRadius (genusZeroOffsets hb) d) m (X.surface χ.χ α) (doublingEquiv b) :=
    { noFull := fun _ => (inferInstance : IsEmpty (Fin 0))
      charts := ed
      edges := sph
      pos := hm0
      waist := fun e => mul_pos ht one_pos
      length := fun e => neckDN_pos (hH e)
      radius := hR
      exterior := ext
      hasCharts := fun Y hY => by
        obtain ⟨Φ, D, y, c, e, -⟩ := hH0 Y hY
        exact ⟨Φ, D, y, c, e⟩
      narrow := fun r => (apart hd hd1 κ G r).1
      apart := fun r => (apart hd hd1 κ G r).2
      cut := fun p => by
        obtain ⟨j, r⟩ := p
        have k := mat _ _ _ _ _ _ _ _ _ _ (cuts hd hd1 hR hH X.a X.B X.v Z yH pieces κ G hκ j r)
        simp only [zero_add] at k
        exact k
      periodic := fun r x y => gluedChart_periodic (per r) x y
      proper := fun ρ => by
        obtain ⟨t, ht⟩ := prop ρ
        refine ⟨max t t₀, fun r q _ hq => ?_⟩
        by_cases big : t₀ < q.1
        · rw [same r q big] at hq
          exact (ht _ q big hq).trans (le_max_left _ _)
        · exact (not_lt.mp big).trans (le_max_right _ _) }
  refine ⟨atlas, ?_⟩
  obtain ⟨p₀, one⟩ := Atlas.exists_simple atlas (t := t₀) fun r r' q q' h1 h2 _ _ e => by
    rw [same r q h1, same r' q' h2] at e
    obtain ⟨k1, k2⟩ := tail _ _ q q' h1 h2 e
    exact ⟨sideSheet_injective k1, k2⟩
  exact Atlas.single atlas top.2.2.1.isConnected.isPreconnected one


end Steklov.Realization.Nonlinear

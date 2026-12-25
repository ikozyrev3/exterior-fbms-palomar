module

public import SteklovLean.Realization.Assembly.PieceGluing
public import SteklovLean.Realization.Assembly.Rims
public import SteklovLean.Realization.Assembly.SheetInfinity
public import SteklovLean.Realization.Nonlinear.DoublingAwayCharts

@[expose] public section

/-! **The sheets of the doublings at the rim and far out**, for every family of doublings (`γ ≥ 1` and genus zero). `doubling_sheet_ends`: the edges of both sheets lie on the unit sphere, the sheets go to infinity, and far out they are injective up to the period and disjoint. -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Collar Analytic.Jets Analytic.Neck Analytic.Interface SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ

local instance localInstance_224b8f0a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


open SteklovLean.Realization.Finite.StackOuter

/-- Far out every point belongs to the kept part of the sheet. -/
theorem kept_far {U W : Type} [Fintype U] [Fintype W] {c d τ : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) (A : FiniteDoublingData c U W) (i : Fin 2) :
    ∃ b : ℝ, ∀ q : Pl, b < q.1 → StackOuter.cylinderPoint (Real.artanh c) q ∈ verticalSheets A τ d i := by
  have K := verticalDomain_cocompact hc hc1 A (Real.sqrt_pos.mpr ht) (doublingSheets τ d A i)
  obtain ⟨b, hb⟩ := (K.image (continuous_subtype_val.comp continuous_fst)).bddAbove
  refine ⟨b, fun q h1 => ?_⟩
  by_contra n
  have h : max (Real.artanh c) q.1 ≤ b := hb ⟨StackOuter.cylinderPoint (Real.artanh c) q, subset_closure n, rfl⟩
  linarith [le_max_right (Real.artanh c) q.1]

theorem cylinderPoint_same {T : ℝ} {q q' : Pl} (h : T ≤ q.1) (h' : T ≤ q'.1) (e : StackOuter.cylinderPoint T q = StackOuter.cylinderPoint T q') : SamePoint q q' := by
  rw [StackOuter.cylinderPoint_eq h, StackOuter.cylinderPoint_eq h'] at e
  obtain ⟨a, a'⟩ := Prod.mk.inj e
  refine ⟨congrArg Subtype.val a, ?_⟩
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp a')
  refine ⟨n, ?_⟩
  have : n * (2 * Real.pi) = -q.2 + q'.2 := by rw [← hn, zsmul_eq_mul]
  linarith

theorem verticalFamily_same {U W : Type} [Fintype U] [Fintype W] {c d τ : ℝ} {A : FiniteDoublingData c U W} (inj : Injective (verticalFamily A τ d)) {i i' : Fin 2} {x x' : SteklovLean.FraserSargentProperEmbedding.HalfCylinder (Real.artanh c)} (h : x ∈ verticalSheets A τ d i) (h' : x' ∈ verticalSheets A τ d i')
    (e : outerSheet c (doublingSheets τ d A i) x = outerSheet c (doublingSheets τ d A i') x') : i = i' ∧ x = x' := by
  have k : (⟨i, x, h⟩ : Σ i, ↥(verticalSheets A τ d i)) = ⟨i', x', h'⟩ := inj e
  obtain ⟨a, b⟩ := Sigma.mk.inj k
  subst a
  exact ⟨rfl, congrArg Subtype.val (eq_of_heq b)⟩

/-- **Far out the two sheets are injective and disjoint.** -/
theorem outerSheets_apart {U W : Type} [Fintype U] [Fintype W] {c d τ : ℝ} (hc : 0 < c) (hc1 : c < 1) (ht : 0 < τ) {A : FiniteDoublingData c U W} (inj : Injective (verticalFamily A τ d)) :
    ∃ B : ℝ, ∀ (i i' : Fin 2) (q q' : Pl), B ≤ q.1 → B ≤ q'.1 → outerSheet c (doublingSheets τ d A i) (StackOuter.cylinderPoint (Real.artanh c) q) = outerSheet c (doublingSheets τ d A i') (StackOuter.cylinderPoint (Real.artanh c) q') → i = i' ∧ SamePoint q q' := by
  choose b hb using kept_far (d := d) hc hc1 ht A
  obtain ⟨B, hB⟩ := (finite_range b).bddAbove
  refine ⟨max (B + 1) (Real.artanh c), fun i i' q q' h h' e => ?_⟩
  have l1 := (le_max_left _ _).trans h
  have l2 := (le_max_left _ _).trans h'
  have b1 := hB ⟨i, rfl⟩
  have b2 := hB ⟨i', rfl⟩
  obtain ⟨k1, k2⟩ := verticalFamily_same inj (hb i q (by linarith)) (hb i' q' (by linarith)) e
  exact ⟨k1, cylinderPoint_same ((le_max_right _ _).trans h) ((le_max_right _ _).trans h') k2⟩

/-- **The sheets at the rim and far out.** -/
theorem doubling_sheet_ends {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ P : U ⊕ W → Set ExteriorAmbient, doublingSetting A τ d P → nearCentres A τ d → sheetExterior A τ d → (∀ i, SteklovLean.Realization.Flux.EndDecay.endSheet (doublingSurface A τ d P) c (doublingSheets τ d A i)) →
      ∀ {J : Type} [Finite J] (e : J ≃ U ⊕ W) (t θ : J → ℝ), DoublingMarks A e t θ → CentresApart R t θ (fun j => annulusRadius c (t j)) → ∀ (Z : Fin 2 → J → ℂ → ExteriorAmbient) (ε : ℝ), (∀ i, CollarPieces ε c R t θ (doublingOuter d τ A i) (Z i)) →
        let X := fun i => gluedChart R t θ (fun j => annulusRadius c (t j)) (doublingOuter d τ A i) (Z i)
        (∀ i, ∀ q : Pl, q.1 = Real.artanh c → (∀ j, R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) → ‖X i q‖ = 1) ∧
        (∀ K : ℝ, ∃ B : ℝ, ∀ i, ∀ q : Pl, B ≤ q.1 → K ≤ ‖X i q‖) ∧
        ∃ B : ℝ, ∀ (i i' : Fin 2) (q q' : Pl), B ≤ q.1 → B ≤ q'.1 → X i q = X i' q' → i = i' ∧ SamePoint q q' := by
  obtain ⟨m, K, -, -, away⟩ := doubling_sheets_away_bounds DF
  filter_upwards [away, DF.waist, waist_power DF.pos (show (0 : ℝ) < 1 / 10 by norm_num) 0 0, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d away wv small hd hd1 A v₀ hA c τ R P set N ext ends J _ e t θ marks apart Z ε pieces X
  change 0 < d at hd
  have hcc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sm := small v₀ (wv A v₀ hA)
  simp only [pow_zero, mul_one] at sm
  change Real.sqrt τ ≤ _ at sm
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  have low (j : J) : 1 / 2 ≤ annulusRadius c (t j) := by
    have h : Real.artanh c ≤ t j := by rw [marks.height j]; exact (seamPole A (e j)).1.2
    have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hcc.1.le
    have b := annulusRadius_boundary hcc.1 hcc.2
    have : annulusRadius c (Real.artanh c) ≤ annulusRadius c (t j) :=
      mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg a0, abs_of_nonneg (a0.trans h)]; exact h)) (neckScale_pos hcc.1 hcc.2).le
    linarith
  have pos (j : J) : 0 < annulusRadius c (t j) := by linarith [low j]
  have outer (i : Fin 2) (L : ℝ) := gluedChart_far (R := R) (t := t) (θ := θ) (l := fun j => annulusRadius c (t j)) (O := doublingOuter d τ A i) (Z := Z i) pos (endSheet_far hcc.1 hcc.2 (ends i)) L
  refine ⟨fun i q hq0 out => ?_, fun L => ?_, ?_⟩
  · refine gluedChart_rim (by positivity) (pieces i) apart (fun j => by linarith [low j]) (doublingOuter_periodic A i) hq0 (fun h => ?_) out
    have ret := (away A v₀ hA P set N ext i e t θ marks).1 q hq0.ge
    have nr (j : J) : 43 / 10 * Real.sqrt τ < annulusRadius c (t j) * holeDist (t j) (θ j) q := by
      have := h j
      rw [norm_centreCoord (pos j)] at this
      linarith
    exact (ext i _ (ret (fun j => by linarith [nr j]) fun j => .inl (nr j))).2.mpr (by change max (Real.artanh c) q.1 = _; rw [hq0, max_self])
  · choose B hB using fun i => outer i L
    obtain ⟨b, hb⟩ := (finite_range B).bddAbove
    exact ⟨b, fun i q h => (hB i q ((hb ⟨i, rfl⟩).trans h)).2⟩
  · choose B hB using fun i => outer i 0
    obtain ⟨b, hb⟩ := (finite_range B).bddAbove
    obtain ⟨b', inj⟩ := outerSheets_apart (d := d) hcc.1 hcc.2 ht set.family.injective
    refine ⟨max b b', fun i i' q q' h h' s => inj i i' q q' ((le_max_right _ _).trans h) ((le_max_right _ _).trans h') ?_⟩
    exact (hB i q ((hb ⟨i, rfl⟩).trans ((le_max_left _ _).trans h))).1.symm.trans (s.trans (hB i' q' ((hb ⟨i', rfl⟩).trans ((le_max_left _ _).trans h'))).1)


end Steklov.Realization.Nonlinear

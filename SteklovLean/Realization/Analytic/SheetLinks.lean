module

public import SteklovLean.Realization.Analytic.ForceShifts
public import SteklovLean.Realization.Analytic.SheetIsomorphism

@[expose] public section

/-! **prop:operator, lem:continuity: the height spaces of the doubling for the force `F` and for the force `0` are isomorphic**, by the identification of the sheets, with norms polynomial in
`|log R|` in both directions. The radii of the annuli are arbitrary radii with `κ⁻¹ ≤ k (1 + |log R|)^k`, separately for the two forces. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_eeb99e6f_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The conditions on one sheet: the centres are far from the edge and from the end, and the radii are bounded below by `1/K`. -/
structure SheetMarks.Good {γ β : ℕ} {d : ℝ} (m : SheetMarks γ β d) (R K : ℝ) : Prop where
  far : ∀ j, filledDoublingA d + 1 ≤ (m.tF j).val
  top : ∀ j, (m.tF j).val + 1 < filledDoublingT d + 12
  radii : SheetHeightRadii (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole R m.tF) m.κ K

theorem SheetMarks.Good.pieces {γ β : ℕ} {d K : ℝ} {B : SheetBase d} {m : SheetMarks γ β d} (h : m.Good B.R K) (hK : 4 * B.R * K ≤ 1) :
    SheetPieces (filledDoublingA d) (filledDoublingT d + 12) (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF) m.κ :=
  ReferenceSheet.sheetPieces (T := (B.sheet m).T) B.pos hK h.far h.top h.radii

theorem SheetMarks.Good.lower {γ β : ℕ} {d K : ℝ} {B : SheetBase d} {m : SheetMarks γ β d} (h : m.Good B.R K) (hK : 4 * B.R * K ≤ 1) (j : Fin γ ⊕ Fin β) : 1 / K ≤ m.κ j := by
  have h1 := (h.pieces hK).hole_pos j
  have h2 := h1.trans (h.radii.above j)
  have h3 := h.radii.inv_le j
  rw [one_div]
  exact inv_le_of_inv_le₀ h2 h3

theorem SheetMarks.hole_le {γ β : ℕ} {d : ℝ} (B : SheetBase d) (m : SheetMarks γ β d) (j : Fin γ ⊕ Fin β) : sheetHole B.R m.tF j ≤ 2 * B.R := by
  have hτ : filledDoublingA d ≤ sheetTau m.tF j := by
    match j with
    | .inl j => exact (m.tF j).2
    | .inr j => exact le_rfl
  have h2 := filledDoublingScale_ge_half B.pole.le B.le_half hτ
  have := B.pos
  change B.R / filledDoublingScale d (sheetTau m.tF j) ≤ _
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **Links from displacements.** The displacements `Δ`, `μ` are small for the radius `ρ`, both sheets are good with the same `K`, and `4 R K ≤ 1`, `1/K ≤ ρ/2`. -/
theorem exists_good_links {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    ∃ C s₀ : ℝ, 0 < s₀ ∧ ∀ {γ β : ℕ} {d K : ℝ} (B : SheetBase d) (m m' : SheetMarks γ β d) (Δ : Fin γ ⊕ Fin β → ℝ × ℝ) (μ : Fin γ ⊕ Fin β → ℝ), B.α = α → 0 ≤ B.δ → B.δ ≤ 1 → 1 ≤ K →
      1 / K ≤ ρ / 2 → 4 * B.R * K ≤ 1 → m.Good B.R K → m'.Good B.R K →
      MovesApart ρ (sheetTau m.tF) (mixAngle m.θF m.θH) → EdgeMoves (filledDoublingA d) ρ (sheetTau m.tF) Δ → SmallMove ρ (sheetTau m.tF) (mixAngle m.θF m.θH) Δ μ → ∑ j, (‖Δ j‖ + |μ j|) ≤ s₀ →
      (∀ j, sheetTau m'.tF j = sheetTau m.tF j + (Δ j).1) → (∀ j, ((mixAngle m'.θF m'.θH j : ℝ) : Real.Angle) = ((mixAngle m.θF m.θH j + (Δ j).2 : ℝ) : Real.Angle)) → (∀ j : Fin γ ⊕ Fin β, sheetHole B.R m'.tF j = (1 + μ j) * sheetHole B.R m.tF j) →
        SheetLink B C K m m' (moveMap ρ (sheetTau m.tF) (mixAngle m.θF m.θH) Δ μ) ∧ SheetLink B C K m' m (moveInv ρ (sheetTau m.tF) (mixAngle m.θF m.θH) Δ μ) := by
  obtain ⟨C, s₀, hs₀, main⟩ := exists_moved_links hα hα1 hρ (by linarith) (by linarith [Real.pi_gt_three])
  refine ⟨C, min s₀ (1 / 2), lt_min hs₀ (by norm_num), fun {γ β d K} B m m' Δ μ hBα hδ hδ1 hK hKρ hRK g g' ha he hm hs hτ hc hh => ?_⟩
  have hl := B.pole.log_nonneg B.le_half
  have hA := filledDoublingA_nonneg B.le_half
  have hT : filledDoublingA d + 12 ≤ filledDoublingT d + 12 := by unfold filledDoublingT; linarith
  have hR : 4 * B.R ≤ 1 / K := by rwa [le_div_iff₀ (by linarith)]
  have small (m : SheetMarks γ β d) (j : Fin γ ⊕ Fin β) : 2 * sheetHole B.R m.tF j ≤ ρ / 2 := by linarith [m.hole_le B j]
  refine main B m m' Δ μ hBα hδ hδ1 hK (by linarith) ⟨hm, ha, he, hs.trans (min_le_right _ _), fun j => ?_⟩ (hs.trans (min_le_left _ _)) hτ hc hh (g.pieces hRK) (g'.pieces hRK) (g.lower hRK) (g'.lower hRK)
    hKρ (fun j => (small m j).trans (by linarith)) (small m')
  match j with
  | .inl j => exact (by linarith [g.top j] : (m.tF j).val + 2 * ρ ≤ filledDoublingT d + 12)
  | .inr j => exact (by linarith : filledDoublingA d + 2 * ρ ≤ filledDoublingT d + 12)

variable {γ b : ℕ} [NeZero γ] [NeZero b]

/-- The marks of the sheets of the doubling with the configuration `z`. -/
def doublingSheetMarks {d : ℝ} (z : AdmissibleCriticalDoublingCoordinates γ b d) (κ : Fin γ ⊕ Fin b → ℝ) (G : (Fin γ ⊕ Fin b → ℝ) ≃L[ℝ] (Fin γ ⊕ Fin b → ℝ)) : SheetMarks γ b d :=
  ⟨matchedHeights (referenceData γ b d z), matchedFullAngles (referenceData γ b d z), matchedHalfAngles (referenceData γ b d z), κ, G⟩

/-- The common data of the sheets of the doubling; the radius `R = (5/2)√τ` does not depend on the force. -/
def doublingSheetBase (γ b : ℕ) [NeZero γ] [NeZero b] {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (α : ℝ≥0) (δ : ℝ) : SheetBase d :=
  ⟨FilledPole.of_pos hd, hd1, 5 / 2 * Real.sqrt (referenceWaist γ b d), mul_pos (by norm_num) (Real.sqrt_pos.mpr (referenceWaist_pos (γ := γ) (b := b) d)), α, δ⟩

/-- **The radius of the identifications of the sheets of the doubling**: the number `ρ` of `force_shifts_small`. All identifications for the doubling use it. -/
def moveRadius (γ b : ℕ) [NeZero γ] [NeZero b] : ℝ := (force_shifts_small γ b).choose

theorem moveRadius_pos (γ b : ℕ) [NeZero γ] [NeZero b] : 0 < moveRadius γ b := (force_shifts_small γ b).choose_spec.choose_spec.1
theorem moveRadius_le (γ b : ℕ) [NeZero γ] [NeZero b] : moveRadius γ b ≤ 1 / 4 := (force_shifts_small γ b).choose_spec.choose_spec.2.1

/-- **The sheets of the doubling for the forces `0` and `F` are linked**, for all radii `κ₀`, `κ` of the annuli that are bounded below as in the norms of `𝒜₀`. -/
theorem doubling_sheet_links (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    ∃ (C : ℝ) (l : ℕ), ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2), ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z₀ z : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 → z.val = input γ b (branchRadius γ b) d F →
      let B := doublingSheetBase γ b hd hd1 α δ
      ∀ κ₀ κ G₀ G,
        let m₀ := doublingSheetMarks z₀ κ₀ G₀
        let m := doublingSheetMarks z κ G
        let τ := sheetTau m₀.tF
        let c := mixAngle m₀.θF m₀.θH
        let K := l * (1 + |Real.log B.R|) ^ l
        SheetHeightRadii τ c (sheetHole B.R m₀.tF) κ₀ (k * (1 + |Real.log B.R|) ^ k) → SheetHeightRadii (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF) κ (k * (1 + |Real.log B.R|) ^ k) →
          SmallMove (moveRadius γ b) τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) ∧
          SheetLink B C K m₀ m (moveMap (moveRadius γ b) τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F))) ∧
          SheetLink B C K m m₀ (moveInv (moveRadius γ b) τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F))) := by
  obtain ⟨D, -, -, hD, shifts⟩ := (force_shifts_small γ b).choose_spec
  change ∀ᶠ d : ℝ in 𝓝[>] 0, _ at shifts
  have hρ := moveRadius_pos γ b
  have hρ1 := moveRadius_le γ b
  let ρ := moveRadius γ b
  change 0 < ρ at hρ
  change ρ ≤ 1 / 4 at hρ1
  obtain ⟨C, s₀, hs₀, links⟩ := exists_good_links hα hα1 hρ hρ1
  let l : ℕ := max (max k 1) ⌈2 / ρ⌉₊
  have l1 : k ≤ l := (le_max_left _ _).trans (le_max_left _ _)
  have l2 : 1 ≤ l := (le_max_right _ _).trans (le_max_left _ _)
  have l3 : 2 / ρ ≤ (l : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let N : ℝ := Fintype.card (Fin γ ⊕ Fin b)
  have lim : Tendsto (fun d : ℝ => N * (2 * (D * d ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun d : ℝ => N * (2 * (D * d ^ 2))) (𝓝 0) (𝓝 (N * (2 * (D * 0 ^ 2)))) := Continuous.tendsto (by fun_prop) 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨C, l, ?_⟩
  filter_upwards [shifts, eventually_marks γ b, eventually_matched_centres γ b, eventually_normalized_geometry γ b (Nat.cast_nonneg l) l, lim.eventually_lt_const hs₀,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with d shifts marks cen ⟨hd, geo⟩ small (hd1 : d < 1 / 2)
  refine ⟨hd, hd1.le, ?_⟩
  intro F hF z₀ z hz₀ hz B κ₀ κ G₀ G m₀ m τ c K r₀ r
  have h0 : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  have M₀ := marks hd 0 h0 z₀ hz₀ _ _ _ (cen hd 0 h0 z₀ hz₀)
  have M := marks hd F hF z hz _ _ _ (cen hd F hF z hz)
  have M' := forceShift_marks hz₀ hz M₀
  obtain ⟨ap, ed, sm, bd⟩ := shifts F hF z₀ hz₀ τ c M₀
  have hx : 1 ≤ 1 + |Real.log B.R| := by linarith [abs_nonneg (Real.log B.R)]
  have hx' : 1 ≤ (1 + |Real.log B.R|) ^ l := one_le_pow₀ hx
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast l2
  have hlK : (l : ℝ) ≤ K := le_mul_of_one_le_right (by linarith) hx'
  have hK : 1 ≤ K := hl.trans hlK
  have hkK : k * (1 + |Real.log B.R|) ^ k ≤ K := mul_le_mul (Nat.cast_le.mpr l1) (pow_le_pow_right₀ hx l1) (by positivity) (by positivity)
  have hKρ : 1 / K ≤ ρ / 2 := by
    have h1 := l3.trans hlK
    rw [div_le_iff₀ hρ] at h1
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨g1, g2, g3⟩ := geo 0 h0
  obtain ⟨f1, f2, -⟩ := geo F hF
  have c₀ := (cen hd 0 h0 z₀ hz₀).1
  have c₁ := (cen hd F hF z hz).1
  have good₀ : m₀.Good B.R K := ⟨fun j => (g1 j).trans_eq (c₀ j).symm, fun j => (congrArg (· + 1) (c₀ j)).trans_lt (g2 j), ⟨r₀.above, r₀.le_one, r₀.disjoint, fun j => (r₀.inv_le j).trans hkK⟩⟩
  have good : m.Good B.R K := ⟨fun j => (f1 j).trans_eq (c₁ j).symm, fun j => (congrArg (· + 1) (c₁ j)).trans_lt (f2 j), ⟨r.above, r.le_one, r.disjoint, fun j => (r.inv_le j).trans hkK⟩⟩
  have hτ (j) : sheetTau m.tF j = τ j + (forceShift γ b d F j).1 := (M.height j).trans (M'.height j).symm
  refine ⟨sm, links B m₀ m _ _ rfl hδ hδ1 hK hKρ g3 good₀ good ap ed sm (le_trans ?_ small.le) hτ (fun j => (M.angle j).trans (M'.angle j).symm) fun j => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ (2 * (D * d ^ 2)) fun j _ => ?_).trans_eq (by rw [nsmul_eq_mul]; rfl)
    have h1 := mul_le_mul_of_nonneg_left hF hD.le
    linarith [(bd j).1, (bd j).2.1]
  · have h1 := heightDilation_hole τ (forceShift γ b d F) j d B.R
    rw [← hτ j] at h1
    exact h1.symm


end Steklov.Realization.Analytic

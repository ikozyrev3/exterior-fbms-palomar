module

public import SteklovLean.Realization.Analytic.DoublingSheetComparison
public import SteklovLean.Realization.Nonlinear.DoublingPiecesNonlinear
public import SteklovLean.Realization.Nonlinear.SheetGlued
public import SteklovLean.Realization.Nonlinear.SheetNonlinear

@[expose] public section

/-! **lem:nonlinear on the sheets of the constructed doubling**, for every family of doublings (`γ ≥ 1` and `γ = 0`). `doubling_chart_quadratic_family`: the estimate on patches for the chart of a sheet with its collars at all
full and half centres. `doubling_remainder_map_family`: in the spaces of def:broken the remainder is a map from the ball `‖u‖ ≤ ρ₀ √τ d¹⁰` of the height space of the sheet to its source space, with the
quadratic estimate with the constant `A Xᴺ / (√τ d¹⁰)`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar Jets
set_option maxHeartbeats 1600000
set_option autoImplicit false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local instance localInstance_ddbd45ab_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **lem:nonlinear on the sheets of a family of doublings, on patches.** `ρ₁`, `K₁` are the constants of the collars; `C₁` is the constant of `ChartPiece`. The constants `ρ₀`, `K₀` do not depend on `d`, on the data and on the
Hölder exponent. -/
theorem doubling_chart_quadratic_family {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {ρ₁ K₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hK₁ : 0 ≤ K₁) :
    ∃ ρ₀ K₀ : ℝ, 0 < ρ₀ ∧ 0 ≤ K₀ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (i : Fin 2) {J : Type} (e : J ≃ U ⊕ W) (t θ : J → ℝ), DoublingMarks A e t θ →
        let l := fun j => annulusRadius c (t j)
        CentresApart R t θ l ∧ ∀ (ε : ℝ) (Z : J → ℂ → ExteriorAmbient), (∀ j, ChartPiece (1 / 20) ε (Real.artanh c) c (t j) (θ j) (l j) R (doublingOuter d τ A i) (Z j)) →
          (∀ j, ChartPieceQuadratic flow ρ₁ K₁ (1 / 20) (Real.artanh c) c (t j) (l j) R (Z j)) →
          ∀ (α δ K : ℝ) (ρ : ℝ × ℝ → ℝ), 0 ≤ α → α ≤ 1 → 0 ≤ δ → δ ≤ 1 → 0 < K → (∀ p ∈ openSheet (Real.artanh c) t θ (fun j => R / l j), ρ p ≤ K ∧ ∀ j, ρ p ≤ K * holeDist (t j) (θ j) p) →
            SheetQuadratic flow α δ (Real.artanh c) t θ (fun j => R / l j) (annulusRadius c) ρ (90 * K) (35 / 8 * Real.exp (-3) * Real.sqrt τ * d ^ 10 / 1000) ρ₀ K₀
              (gluedChart R t θ l (doublingOuter d τ A i) Z) := by
  obtain ⟨L, hL, weights⟩ := DF.weights
  obtain ⟨ε₁, ρ₂, K₂, hε₁, hρ₂, hK₂, mid⟩ := doubling_sheet_quadratic (I := U) (J := W) fl hflow hη hV (show 0 < 3 * L by positivity)
  obtain ⟨ε₂, ρ₃, K₃, hε₂, hρ₃, hK₃, fin⟩ := doubling_end_quadratic (I := U) (J := W) fl hflow hη hV (show 0 < 3 * L by positivity)
  obtain ⟨ε, hε, seam⟩ := DF.seam
  have gp := DF.pos
  let ε₀ := ε₁
  have hε₀ : 0 < ε₀ := hε₁
  let M := 19 * (8 / 35 * Real.exp 3)
  have hM : 0 < M := by positivity
  let ρm := min ρ₁ (min ρ₂ ρ₃)
  let Km := max K₁ (max K₂ K₃)
  have hρm : 0 < ρm := by positivity
  have hKm : 0 ≤ Km := le_max_of_le_left hK₁
  refine ⟨ρm / 8, 64 * Km, by positivity, by positivity, ?_⟩
  filter_upwards [weights, mid, fin, doubling_exterior_family DF, waist_power gp (show 0 < Real.exp (-3) by positivity) 0 10, waist_power gp (show 0 < min ε₂ 1 by positivity) 0 1,
    DF.waist, seam, DF.centres, full_centres_far 1, waist_eventually gp (root_log_small (show 0 < min (1 / 20) (ε / 8) by positivity)),
    waist_power gp (show 0 < ε₀ / 40 / M by positivity) 1 11, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d weights mid fin outer power0 power1 waist seam cen far small power hd hd1 A v₀ hA c τ R i J e t θ marks l
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  obtain ⟨sm, _, lg⟩ := small _ hv
  change Real.sqrt τ ≤ _ at sm
  change 1 ≤ |Real.log τ| at lg
  rw [le_min_iff] at sm
  have pw : Real.sqrt τ * ((d⁻¹ + |Real.log τ|) ^ 1 * d⁻¹ ^ 11) ≤ ε₀ / 40 / M := power _ hv
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  have hR : 0 < R := by positivity
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have di0 : 0 < d⁻¹ := by linarith
  obtain ⟨c0, c1⟩ : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
  have hW : Real.artanh c ≤ realizationCriticalHeight d := by
    unfold realizationCriticalHeight
    have : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [one_div]; exact di)
    linarith
  have gap := seam A v₀ hA
  have top (j) : t j ≤ realizationCriticalHeight d + 1 := by rw [marks.height]; exact gap.1 _
  have t0 (j) : 0 ≤ t j := by rw [marks.height]; exact a0.trans (seamPole A (e j)).1.2
  have hl (j) : 1 / 2 ≤ l j := by
    change 1 / 2 ≤ annulusRadius c (t j)
    rw [marks.height]
    rcases e j with u | w
    · exact le_trans (by norm_num) (far _ (cen A v₀ hA u))
    · change 1 / 2 ≤ annulusRadius c (Real.artanh c)
      rw [annulusRadius_boundary c0 c1]
      exact c2
  have lE (j) : l j ≤ Real.exp 3 * d⁻¹ ^ 10 := full_radius_power hd hd1 (t0 j) (top j)
  have apart : CentresApart R t θ l := marks.apart gap hl hR (by linarith [sm.2])
  refine ⟨apart, fun _ Z hZ hQ α δ K ρ hα hα1 hδ0 hδ1 hK hρ => ?_⟩
  let s := 35 / 8 * Real.exp (-3) * Real.sqrt τ * d ^ 10
  have hs : 0 < s := by positivity
  have hsl (j) : s ≤ 7 / 4 * R / l j := by
    rw [le_div_iff₀ (by linarith [hl j])]
    calc s * l j ≤ s * (Real.exp 3 * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_left (lE j) hs.le
      _ = 7 / 4 * R * (Real.exp (-3) * Real.exp 3) * (d * d⁻¹) ^ 10 := by simp only [s]; rw [eR]; ring
      _ = 7 / 4 * R := by rw [← Real.exp_add, mul_inv_cancel₀ hd.ne']; norm_num
  have hs1 : s ≤ 1 := by
    have h1 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h2 : d ^ 10 ≤ 1 := pow_le_one₀ hd.le (by linarith)
    calc s ≤ 35 / 8 * 1 * Real.sqrt τ * 1 := by simp only [s]; gcongr
      _ ≤ 1 := by linarith [sm.1]
  -- the error in terms of `d` and `τ`
  have err : τ * (d⁻¹ + |Real.log (s / 40)|) / s ≤ M * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 11) := by
    rw [div_le_iff₀ hs]
    calc τ * (d⁻¹ + |Real.log (s / 40)|) ≤ τ * (19 * (|Real.log τ| * d⁻¹)) := mul_le_mul_of_nonneg_left (doubling_log_bound hd hd1 ht lg) ht.le
      _ = 19 * (Real.sqrt τ * Real.sqrt τ) * (|Real.log τ| * d⁻¹) * (Real.exp 3 * Real.exp (-3)) * (d * d⁻¹) ^ 10 := by
          rw [← Real.exp_add, mul_inv_cancel₀ hd.ne', Real.mul_self_sqrt ht.le]; norm_num; ring
      _ = _ := by simp only [s, M]; ring
  have hsmall : τ * (d⁻¹ + |Real.log (s / 40)|) ≤ ε₀ * (s / 40) := by
    have h2 : Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 11 ≤ ε₀ / 40 / M := by
      refine le_trans ?_ pw
      rw [pow_one, mul_assoc]
      gcongr
      linarith
    rw [le_div_iff₀ hM] at h2
    have h3 := err.trans ((mul_comm _ _).trans_le h2)
    rw [div_le_iff₀ hs] at h3
    linarith
  obtain ⟨w1, w2, w3⟩ := weights A v₀ hA
  have hm : FieldChord.mass A ≤ 3 * L := by unfold FieldChord.mass; linarith
  have hl0 (j) : 0 < l j := by linarith [hl j]
  have t1 : Real.sqrt τ ≤ 1 := by linarith [sm.1]
  -- the points outside the collars are at the distance `τ` from the poles
  have ext (q : ℝ × ℝ) (hq : Real.artanh c ≤ q.1) (h : ∀ j, 33 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) q‖) : 1 ≤ ‖doublingOuter d τ A i q‖ := by
    have p0 : Real.sqrt τ * d⁻¹ ^ 10 ≤ Real.exp (-3) := by simpa using power0 _ hv
    have far (x : U ⊕ W) : τ ≤ cylinderPoleChordSeparation (seamPole A x) (StackOuter.cylinderPoint (Real.artanh c) q) := by
      have h1 := h (e.symm x)
      rw [norm_centreCoord (hl0 _)] at h1
      have h2 := holeDist_le_chord (seamPole A x) (t := t (e.symm x)) (θ := θ (e.symm x)) (by rw [marks.height, e.apply_symm_apply]) (by rw [marks.angle, e.apply_symm_apply]) hq
      have h0 : 0 ≤ holeDist (t (e.symm x)) (θ (e.symm x)) q := Real.sqrt_nonneg _
      have h3 := mul_le_mul_of_nonneg_right (lE (e.symm x)) h0
      have h4 : Real.sqrt τ * (Real.exp 3 * d⁻¹ ^ 10) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left p0 (Real.exp_pos 3).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
        linarith
      have h5 : 33 / 8 * Real.sqrt τ ≤ Real.exp 3 * d⁻¹ ^ 10 * holeDist (t (e.symm x)) (θ (e.symm x)) q := by rw [eR] at h1; linarith
      have h6 : Real.sqrt τ * (33 / 8 * Real.sqrt τ) ≤ holeDist (t (e.symm x)) (θ (e.symm x)) q := by
        calc _ ≤ Real.sqrt τ * (Real.exp 3 * d⁻¹ ^ 10 * holeDist (t (e.symm x)) (θ (e.symm x)) q) := mul_le_mul_of_nonneg_left h5 hr.le
          _ = Real.sqrt τ * (Real.exp 3 * d⁻¹ ^ 10) * holeDist (t (e.symm x)) (θ (e.symm x)) q := by ring
          _ ≤ _ := mul_le_of_le_one_left h0 h4
      have h7 : Real.sqrt τ * (33 / 8 * Real.sqrt τ) = 33 / 8 * τ := by
        have := Real.mul_self_sqrt ht.le
        linear_combination 33 / 8 * this
      linarith
    exact outer A v₀ hA i _ ⟨fun u => far (.inl u), fun w => far (.inr w)⟩
  have hc4 : 1 / 4 ≤ neckScale c := critical_neck_lower hd hd1
  have hτd : τ / d ≤ ε₂ := by
    have p1 : Real.sqrt τ * d⁻¹ ≤ min ε₂ 1 := by simpa using power1 _ hv
    calc τ / d = Real.sqrt τ * (Real.sqrt τ * d⁻¹) := by rw [← mul_assoc, Real.mul_self_sqrt ht.le]; rfl
      _ ≤ 1 * (Real.sqrt τ * d⁻¹) := mul_le_mul_of_nonneg_right t1 (by positivity)
      _ ≤ ε₂ := by rw [one_mul]; exact p1.trans (min_le_left _ _)
  have m1 : ρm ≤ ρ₁ := min_le_left _ _
  have m2 : ρm ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : ρm ≤ ρ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have k1 : K₁ ≤ Km := le_max_left _ _
  have k2 : K₂ ≤ Km := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : K₃ ≤ Km := (le_max_right _ _).trans (le_max_right _ _)
  have quad' (j) : ChartPieceQuadratic flow ρm Km (1 / 20) (Real.artanh c) c (t j) (l j) R (Z j) := fun α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    (hQ j α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mono (mul_pos (annulusRadius_pos c0 c1 _) (div_pos ((by positivity : 0 < 1 / 20 * R).trans_le h3) (hl0 j))) m1 k1
  refine gluedChart_quadratic (s := s) quad' apart hR (by linarith [sm.1]) hl c0 c1 hc4 a0 hα hα1 hδ1 hK hρm hKm hs hsl (fun p hp => (hρ p hp).2) fun p hp far' => ?_
  obtain ⟨r, q1, q2, q3, q4⟩ := doubling_away_quadratic (β := flow) (α := α) (ρ₀ := ρm) (K₀ := Km) (ε₀ := ε₀) i
    (fun ρ r t θ D a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => (mid A hm (cen A v₀ hA) α τ ρ r t θ i D hα hα1 a1 a2 a3 ht a4 a5 a6 a7 a8 a9 a10 a11).mono (mul_pos (annulusRadius_pos c0 c1 _) a6) m2 k2)
    (fun t θ D a1 a2 a3 a4 a5 => (fin A hm (cen A v₀ hA) gap.1 α τ t θ i D hα hα1 a1 a2 a3 ht hτd a4 a5).mono (annulusRadius_pos c0 c1 _) m3 k3)
    hd ht hε₀ hK hR (by linarith [sm.1]) hs hs1 hl hW (fun x => ⟨e.symm x, by rw [marks.height, e.apply_symm_apply], by rw [marks.angle, e.apply_symm_apply]⟩) top hsl hsmall
    (Y' := gluedChart R t θ l (doublingOuter d τ A i) Z) ext
    (fun q hq hq' => gluedChart_away hl0 (doublingOuter_periodic A i) hZ hq hq') hp.1.le (hρ p hp).1 (hρ p hp).2 far'
  exact ⟨r, q1, q2, q3, fun E e1 e2 e3 e4 => q4 E e1 e2 e3 fun w hw => (e4 w hw).1.le⟩

/-- **lem:nonlinear on the sheets of a family of doublings.** `O` is a sheet with the parameter `d`, the radius `R = (5/2)√τ` and centres at the poles of the construction, `Z` are the collar maps. -/
theorem doubling_remainder_map_family {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (hα1 : (α : ℝ) ≤ 1) {δ ρ₁ K₁ C Λ0 c0 K1 : ℝ} (N0 : ℕ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hρ₁ : 0 < ρ₁) (hK₁ : 0 ≤ K₁) (hC : 1 ≤ C) (hΛ0 : 0 ≤ Λ0) (hc0 : 0 < c0) (hK1 : 1 ≤ K1) :
    ∃ (B ρ₀ : ℝ) (N : ℕ), 0 ≤ B ∧ 0 < ρ₀ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ (i : Fin 2) (O : SheetOperatorData) (e : Fin O.T.γ ⊕ Fin O.T.β ≃ U ⊕ W) {K r1 Kκ X : ℝ}, O.α = α → O.δ = δ → O.c0 = c0 → O.T.d = d → O.R = R → O.Admissible C Λ0 K r1 Kκ →
        1 / |d| ≤ X → r1⁻¹ ≤ K1 * X ^ N0 → K ≤ K1 * X ^ N0 → DoublingMarks A e (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) →
        let l := fun j => annulusRadius c (sheetTau O.T.tF j)
        ∀ (ε : ℝ) (Z : Fin O.T.γ ⊕ Fin O.T.β → ℂ → ExteriorAmbient),
          (∀ j, ChartPiece (1 / 20) ε (Real.artanh c) c (sheetTau O.T.tF j) (mixAngle O.T.θF O.T.θH j) (l j) R (doublingOuter d τ A i) (Z j)) →
          (∀ j, ChartPieceQuadratic flow ρ₁ K₁ (1 / 20) (Real.artanh c) c (sheetTau O.T.tF j) (l j) R (Z j)) →
          ∃ Q : O.Space → O.src.Space, Q 0 = 0 ∧
            (∀ w, ‖w‖ ≤ ρ₀ * (Real.sqrt τ * d ^ 10) → ∀ p, filledDoublingA O.T.d < p.1 → O.T.outside O.R p → O.src.toFun (Q w) (sheetJetPoint (filledDoublingA O.T.d) p) =
              O.𝔯 (sheetJetPoint (filledDoublingA O.T.d) p) ^ 2 * Nonlinear.chartRemainder flow (gluedChart R (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) l (doublingOuter d τ A i) Z) 1 (O.toFun w) p) ∧
            ∀ w w', ‖w‖ ≤ ρ₀ * (Real.sqrt τ * d ^ 10) → ‖w'‖ ≤ ρ₀ * (Real.sqrt τ * d ^ 10) → ‖Q w - Q w'‖ ≤ B * X ^ N / (Real.sqrt τ * d ^ 10) * ((‖w‖ + ‖w'‖) * ‖w - w'‖) := by
  obtain ⟨ρ₂, K₂, hρ₂, hK₂, quad⟩ := doubling_chart_quadratic_family fl hflow hη hV DF hρ₁ hK₁
  obtain ⟨A₀, N, hA₀, main⟩ := exists_remainder_map hα hα1 N0 hδ0 hδ hC hΛ0 hc0 hK1
  let m := 35 / 8 * Real.exp (-3) / 1000
  have hm : 0 < m := by positivity
  have hm1 : m ≤ 1 := by
    have : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    simp only [m]; linarith
  refine ⟨A₀ * K₂ / m, ρ₂ * m / (217600 * 2), N, by positivity, by positivity, ?_⟩
  filter_upwards [quad, waist_eventually DF.pos (root_log_small (show (0 : ℝ) < 1 by norm_num)), DF.waist, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d quad small waist hd hd1 A v₀ hA c τ R i O e K r1 Kκ X e1 e2 e3 e4 e5 h hX hr hK marks l ε Z hZ hQ
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have sq0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have sq1 : Real.sqrt τ ≤ 1 := (small _ (waist A v₀ hA)).1
  let x := Real.sqrt τ * d ^ 10
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1 := mul_le_one₀ sq1 (by positivity) (pow_le_one₀ hd.le (by linarith))
  have eμ : 35 / 8 * Real.exp (-3) * Real.sqrt τ * d ^ 10 / 1000 = m * x := by simp only [m, x]; ring
  have mx1 : m * x ≤ 1 := mul_le_one₀ hm1 x0.le x1
  subst e4
  have cmp := (quad A v₀ hA i e _ _ marks).2 ε Z hZ hQ
  obtain ⟨Q, q0, q1, q2⟩ := main O (β := flow) (Y := gluedChart R (sheetTau O.T.tF) (mixAngle O.T.θF O.T.θH) l (doublingOuter O.T.d τ A i) Z) (μ := m * x) (ρ₀ := ρ₂) (K₀ := K₂) e1 e2 e3 h hX hr hK (by positivity) hρ₂ hK₂
    (gluedChart_periodic (doublingOuter_periodic A i)) fun K' ρ hK' hρ => by
      rw [e5] at hρ ⊢
      rw [← eμ]
      exact cmp α δ K' ρ hα.le hα1 hδ0 hδ hK' hρ
  have small {y : ℝ} (hy : y ≤ ρ₂ * m / (217600 * 2) * x) : 217600 * y < ρ₂ * min 1 (m * x) := by
    rw [min_eq_right mx1]
    have : 0 < ρ₂ * (m * x) := by positivity
    linarith
  refine ⟨Q, q0, fun w hw => q1 w (small hw), fun w w' hw hw' => (q2 w w' (small hw) (small hw')).trans (le_of_eq ?_)⟩
  change _ = A₀ * K₂ / m * X ^ N / x * _
  field_simp


end Steklov.Realization.Nonlinear

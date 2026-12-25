module

public import SteklovLean.Realization.Analytic.DoublingHalfMirror
public import SteklovLean.Realization.Analytic.GluedChartMirror

@[expose] public section

/-! **The charts of the doublings with full centres are mirror images** (`matchedCharts_isAxisMirror`). `SurfaceCharts.IsAxisMirror` collects the statements for the bridges, the sheets and the cuts; the reflection permutes the bridges
and the centres, `i ↦ -i`, `j ↦ -j`. -/
noncomputable section
open Filter Set Metric Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Analytic
open Neck Collar Jets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "flp" => SteklovLean.Realization.Flux.flip
local notation "Mir" => SteklovLean.Realization.Flux.mirror
local notation "cj" => starRingEnd ℂ

/-- **The charts are mirror images** under `S`, with permutations of the full necks, the half necks and the centres. Only the germs at the points of the pieces are compared. -/
structure SurfaceCharts.IsAxisMirror {EF EH I : Type} {T : I → ReferenceSheet} (G : SurfaceCharts EF EH I T) (SF : EF → ℝ) (SH : EH → ℝ) (R : ℝ) (S : E3 → E3) (ςF : EF → EF) (ςH : EH → EH)
    (πF : ∀ i, Fin (T i).γ → Fin (T i).γ) (πH : ∀ i, Fin (T i).β → Fin (T i).β) : Prop where
  waistF : ∀ e, G.aF (ςF e) = G.aF e
  waistH : ∀ e, G.aH (ςH e) = G.aH e
  full : ∀ e (p : Pl), |p.1| ≤ SF e → ∀ᶠ q in 𝓝 p, G.pF (ςF e) + G.qF (ςF e) (G.YF (ςF e) (flp q)) = S (G.pF e + G.qF e (G.YF e q))
  half : ∀ e (p : Pl), |p.1| ≤ SH e → |p.2| < Real.pi / 2 → ∀ᶠ q in 𝓝 p, 0 + G.qH (ςH e) (G.YH (ςH e) (flp q)) = S (0 + G.qH e (G.YH e q))
  sheet : ∀ i (p : Pl), filledDoublingA (T i).d < p.1 → (T i).outside R p → ∀ᶠ q in 𝓝 p, G.X i (flp q) = S (G.X i q)
  holeF : ∀ i j (φ : ℝ), ∀ᶠ q in 𝓝 ((0, φ) : Pl), G.ZF i (πF i j) (flp q) = S (G.ZF i j q)
  holeH : ∀ i j (φ : ℝ), |φ| < Real.pi / 2 → ∀ᶠ q in 𝓝 ((0, φ) : Pl), G.ZH i (πH i j) (flp q) = S (G.ZH i j q)

/-- The points near the part of a neck up to the cut. -/
theorem near_cut {τ w S : ℝ} (ht : 0 < τ) (hw : 0 < w) (hS : τ * w * Real.cosh S = 5 / 2 * Real.sqrt τ) {p : Pl} (hp : |p.1| ≤ S) : ∀ᶠ q : Pl in 𝓝 p, τ * w * Real.cosh q.1 ≤ 3 * Real.sqrt τ := by
  have s := Real.sqrt_pos.mpr ht
  have c : Continuous fun q : Pl => τ * w * Real.cosh q.1 := continuous_const.mul (Real.continuous_cosh.comp continuous_fst)
  have h : τ * w * Real.cosh p.1 < 3 * Real.sqrt τ := by
    have := mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (hp.trans (le_abs_self S))) (mul_pos ht hw).le
    linarith
  exact (c.continuousAt.eventually (gt_mem_nhds h)).mono fun _ h => le_of_lt h

theorem cutChart_flp (R : ℝ) (Z : ℂ → E3) (q : Pl) : cutChart R Z (flp q) = Z (cj ((R : ℂ) * Complex.exp (planeC q))) := by
  have e : planeC (flp q) = cj (planeC q) := Complex.ext rfl rfl
  unfold cutChart
  rw [e, map_mul, Complex.conj_ofReal, Complex.exp_conj]

theorem norm_cutPoint {R : ℝ} (hR : 0 < R) (q : Pl) : ‖(R : ℂ) * Complex.exp (planeC q)‖ = R * Real.exp q.1 := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hR.le]
  rfl

/-- The points near the cut lie in the ring `3R/4 < |y| < 7R/4`. -/
theorem near_cut_ring {R : ℝ} (hR : 0 < R) (φ : ℝ) : ∀ᶠ q : Pl in 𝓝 ((0, φ) : Pl), 3 / 4 * R < ‖(R : ℂ) * Complex.exp (planeC q)‖ ∧ ‖(R : ℂ) * Complex.exp (planeC q)‖ < 7 / 4 * R := by
  have c : Continuous fun q : Pl => Real.exp q.1 := Real.continuous_exp.comp continuous_fst
  have o1 : ∀ᶠ q : Pl in 𝓝 ((0, φ) : Pl), 3 / 4 < Real.exp q.1 := c.continuousAt.eventually (lt_mem_nhds (by change _ < Real.exp 0; rw [Real.exp_zero]; norm_num))
  have o2 : ∀ᶠ q : Pl in 𝓝 ((0, φ) : Pl), Real.exp q.1 < 7 / 4 := c.continuousAt.eventually (gt_mem_nhds (by change Real.exp 0 < _; rw [Real.exp_zero]; norm_num))
  filter_upwards [o1, o2] with q q1 q2
  rw [norm_cutPoint hR]
  constructor <;> nlinarith

theorem cutPoint_side {R : ℝ} (hR : 0 < R) {q : Pl} (h : |q.2| ≤ Real.pi / 2) : (R : ℂ) * Complex.exp (planeC q) ∈ side true := by
  change 0 ≤ ((R : ℂ) * Complex.exp (planeC q)).re
  rw [Complex.re_ofReal_mul, Complex.exp_re]
  exact mul_nonneg hR.le (mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (abs_le.mp h)))

/-- **The charts of the doublings with `γ, b ≥ 1` are mirror images** under the reflection of space, for all matched data and all collar charts of the explicit form. -/
theorem matchedCharts_isAxisMirror (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (cχ : ContDiff ℝ ∞ χ) (eχ : ∀ x, χ (-x) = χ x) (sχ : tsupport χ ⊆ Ioo (-1) 1) (nχ : ∀ x, 0 ≤ χ x) (mχ : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (hψ : ∀ x, ψ x ∈ Icc (0 : ℝ) 1) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (Kf Kh r₃ : ℝ) {C : ℝ} (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (hd1 : d ≤ 1 / 2)
    (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 → ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      let q := normalizedData (branchRadius γ b) hd F τ
      (∀ e, 0 < q.len (.inl e)) → (∀ e, 0 < q.len (.inr e)) →
      ∀ (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
      (∀ i, fullMatchedData A τ d α Kf i (B i) (gap i)) → (∀ j, forcedHalfData A τ d α Kh j (P j) (v j)) → ∀ ZF ZH,
        (∀ r j, IsFullCollarGraph hc hc1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) C (ZF r j)) →
        (∀ r j, IsHalfCollarGraph a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) C (ZH r j)) → ∀ κ G,
        (matchedCharts hd hd1 hc hc1 F z h a χ ψ B gap P v ZF ZH κ G).IsAxisMirror (fun e => q.len (.inl e)) (fun e => q.len (.inr e)) (5 / 2 * Real.sqrt τ) Mir (negIndex γ) (negIndex b) (fun _ => negIndex γ) (fun _ => negIndex b) := by
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  filter_upwards [win, reference_weights γ b, waist_eventually_small (half_pos (doublingSourceGamma_pos γ b)) (show (0 : ℝ) < 5 / 4 by norm_num), doubling_full_necks_mirror γ b cχ eχ sχ nχ mχ hψ ha ha1 Kf,
    doubling_half_necks_mirror γ b cχ eχ sχ nχ mχ hψ α Kh, doubling_glued_sheets_mirror γ b (Kf := Kf) (Kh := Kh) (r₃ := r₃) ha ha1 hC, doubling_full_collars_mirror γ b (K := Kf) ha ha1 hC,
    doubling_half_collars_mirror γ b (K := Kh) (r := r₃) ha ha1 hC] with d win wts small nF nH glued cF cH
  intro hd hd1 hc hc1 F hF z hz A τ q pF pH h a B gap P v dataF dataH ZF ZH gF gH κ G
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have s := Real.sqrt_pos.mpr ht
  have R0 : 0 < 5 / 2 * Real.sqrt τ := by positivity
  have hq10 : Real.sqrt τ ≤ 5 / 4 := small _ (win F hF z hz).1
  have q0 := Real.sqrt_nonneg τ
  obtain ⟨wF, wH⟩ := wts F hF z hz
  have hcoshF (j : Fin γ) : τ * A.fullWeight (residue γ j) * Real.cosh (q.len (.inl j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inl j) = _ := normalizedData_len hd F z hz (.inl j)
    rw [e]
    have w := wF (residue γ j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, hq10, q0])
  have hcoshH (j : Fin b) : τ * A.boundaryWeight (residue b j) * Real.cosh (q.len (.inr j)) = 5 / 2 * Real.sqrt τ := by
    have e : q.len (.inr j) = _ := normalizedData_len hd F z hz (.inr j)
    rw [e]
    have w := wH (residue b j)
    exact cosh_stackingCutLength ht (by linarith [w.1]) (by nlinarith only [w.1, w.2, hq10, q0])
  obtain ⟨l1, l2⟩ := neckLen_negIndex hd hz
  replace l1 (e) : q.len (.inl (negIndex γ e)) = q.len (.inl e) := l1 e
  replace l2 (e) : q.len (.inr (negIndex b e)) = q.len (.inr e) := l2 e
  obtain ⟨r1, r2, -⟩ := referenceData_reflected z
  have sg (r) : |endSign r| = 1 := by cases r <;> simp [endSign]
  refine ⟨fun e => ?_, fun e => ?_, fun e p hp => ?_, fun e p hp hp2 => ?_, fun r p hp out => ?_, fun r j φ => ?_, fun r j φ hφ => ?_⟩
  · change τ * A.fullWeight (residue γ (negIndex γ e)) = τ * A.fullWeight (residue γ e)
    rw [residue_negIndex, r1]
  · change τ * A.boundaryWeight (residue b (negIndex b e)) = τ * A.boundaryWeight (residue b e)
    rw [residue_negIndex, r2]
  · filter_upwards [near_cut ht (by linarith [(wF (residue γ e)).1]) (hcoshF e) hp] with x hx
    have m := nF F hF z hz hc hc1 h B gap dataF (residue γ e) _ (pF e) (hcoshF e) x hx
    rw [← residue_negIndex, ← l1] at m
    refine (fullPlace_apply _ _ _ _).symm.trans (m.trans (congrArg Mir ?_))
    rw [l1]
    exact fullPlace_apply _ _ _ _
  · have o3 : ∀ᶠ x : Pl in 𝓝 p, |x.2| < Real.pi / 2 := (continuous_snd.abs.continuousAt (x := p)).eventually (gt_mem_nhds hp2)
    filter_upwards [near_cut ht (by linarith [(wH (residue b e)).1]) (hcoshH e) hp, o3] with x hx hx2
    have m := nH F hF z hz r₃ a P v dataH (residue b e) _ (pH e) (hcoshH e) x hx2.le hx
    rw [← residue_negIndex, ← l2] at m
    rw [zero_add, zero_add]
    refine m.trans (congrArg Mir ?_)
    rw [l2]
    rfl
  · obtain ⟨-, out⟩ := out
    have l0 (j) : 0 < annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) j) := annulusRadius_pos hc hc1 _
    have out (j : Fin γ ⊕ Fin b) : 5 / 2 * Real.sqrt τ / annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) j) <
        holeDist (sheetTau (β := b) (matchedHeights A) j) (mixAngle (matchedFullAngles A) (matchedHalfAngles A) j) p := out j
    have near (j : Fin γ ⊕ Fin b) := (continuous_holeDist (sheetTau (β := b) (matchedHeights A) j) (mixAngle (matchedFullAngles A) (matchedHalfAngles A) j)).continuousAt.eventually (lt_mem_nhds (out j))
    filter_upwards [eventually_all.mpr near, continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with x hx hx1
    refine glued F hF z hz hc hc1 r h a B gap P v (ZF r) (ZH r) dataF dataH (gF r) (gH r) x (le_of_lt hx1) fun j => ?_
    have := hx j
    rw [div_lt_iff₀' (l0 j)] at this
    rw [norm_centreCoord (l0 j)]
    linarith
  · filter_upwards [near_cut_ring R0 φ] with x hx
    have g := gF r (negIndex γ j)
    rw [residue_negIndex] at g
    exact (cutChart_flp _ _ x).trans (cF F hF z hz hc hc1 h B gap dataF _ _ (sg r) _ _ (gF r j) g _ hx.1 hx.2)
  · have o3 : ∀ᶠ x : Pl in 𝓝 ((0, φ) : Pl), |x.2| < Real.pi / 2 := (continuous_snd.abs.continuousAt (x := ((0, φ) : Pl))).eventually (gt_mem_nhds hφ)
    filter_upwards [near_cut_ring R0 φ, o3] with x hx hx2
    have g := gH r (negIndex b j)
    rw [residue_negIndex] at g
    exact (cutChart_flp _ _ x).trans (cH F hF z hz a P v dataH _ _ (sg r) _ _ (gH r j) g _ (cutPoint_side R0 hx2.le) hx.1 hx.2)


end Steklov.Realization.Analytic

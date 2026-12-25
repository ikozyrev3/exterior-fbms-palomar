module

public import SteklovLean.Realization.Assembly.ScaleNearCentre
public import SteklovLean.Realization.Assembly.ScaleOnPieces

@[expose] public section

/-! **The radii of the sheets and the bounds up to the edges of the necks.** `radii_of_cuts`: the radii `κ` of the height norm satisfy `SheetRadii`, and the holes are smaller than `4/7 κ`, when the cut radius is small. `closed_necks`: a bound of the scale
inside the necks holds up to the edges. -/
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
local instance localInstance_f6a585be_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ : ℝ} {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β}


/-- `R (1 + |log R|)^k` is small. -/
theorem radius_log_small (k : ℝ) (n : ℕ) : ∀ᶠ R : ℝ in 𝓝[>] 0, 4 * R * (k * (1 + |Real.log R|) ^ n) ≤ 1 := by
  have t1 : Tendsto (fun R : ℝ => 1 + |Real.log R|) (𝓝[>] 0) atTop := tendsto_atTop_add_const_left _ _ (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have t2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp t1
  have t3 : Tendsto (fun R : ℝ => 4 * k * Real.exp 1 * ((1 + |Real.log R|) ^ n * Real.exp (-(1 + |Real.log R|)))) (𝓝[>] 0) (𝓝 (4 * k * Real.exp 1 * 0)) := t2.const_mul _
  rw [mul_zero] at t3
  filter_upwards [t3.eventually (ge_mem_nhds one_pos), Ioo_mem_nhdsGT one_pos] with R h hR
  have e : Real.exp (-(1 + |Real.log R|)) = Real.exp (-1) * R := by
    rw [abs_of_neg (Real.log_neg hR.1 hR.2), show -(1 + -Real.log R) = -1 + Real.log R by ring, Real.exp_add, Real.exp_log hR.1]
  rw [e] at h
  have e1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
  calc _ = 4 * k * (1 + |Real.log R|) ^ n * R * (Real.exp 1 * Real.exp (-1)) := by rw [e1]; ring
    _ = _ := by ring
    _ ≤ 1 := h

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The full poles are higher than `a + 1`. -/
theorem CutsPlaced.high {G : SurfaceCharts EF EH I T} {e₀ R₀ : ℝ} (cuts : CutsPlaced G SF SH R eF eH e₀ R₀) (i : I) (j : Fin (T i).γ) : filledDoublingA (T i).d + 1 < ((T i).tF j).val := by
  obtain ⟨p, hp⟩ := eF.surjective ⟨i, j⟩
  obtain ⟨-, Z, c, hc, hc1, -, k⟩ := cuts.full p
  have f := k.far
  rw [← k.scale] at f
  rw [hp] at f
  have f : 12 ≤ filledDoublingScale (T i).d ((T i).tF j).val := f
  by_contra n
  have m := scale_near (T i) ((T i).tF j).2 le_rfl (not_lt.mp n)
  rw [filledDoublingScale_side (T i).pole.le (T i).le_half] at m
  have e := Real.exp_one_lt_d9
  have := filledDoublingC_upper (T i).pole.le
  have := filledDoublingC_pos (T i).le_half
  nlinarith [Real.exp_pos 1]

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- The conformal factor at the centres is at least `1/2`. -/
theorem centre_scale_lower (i : I) (j : Fin (T i).γ ⊕ Fin (T i).β) : 1 / 2 ≤ filledDoublingScale (T i).d (sheetTau (T i).tF j) := by
  refine (filledDoublingC_lower (T i).le_half).trans ?_
  rw [← filledDoublingScale_side (T i).pole.le (T i).le_half]
  refine scale_mono (T i).pole.le (T i).le_half le_rfl ?_
  rcases j with j | j
  · exact ((T i).tF j).2
  · exact le_rfl

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The radii of the sheets.** -/
theorem CutsPlaced.radii {G : SurfaceCharts EF EH I T} {e₀ R₀ K : ℝ} (cuts : CutsPlaced G SF SH R eF eH e₀ R₀) (hR : 0 < R) (i : I) (h : SheetHeightRadii (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF) (T i).κ K) (small : 4 * R * K ≤ 1) :
    SheetRadii (T i) R ∧ ∀ j, 7 / 4 * sheetHole R (T i).tF j ≤ (T i).κ j := by
  refine ⟨sheetRadii_of_height h (cuts.high i), fun j => ?_⟩
  have l := centre_scale_lower (T := T) i j
  have h0 : 0 < sheetHole R (T i).tF j := div_pos hR (by linarith)
  have κ0 := h0.trans (h.above j)
  have hole : sheetHole R (T i).tF j ≤ 2 * R := by
    change R / _ ≤ _
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have inv := h.inv_le j
  have : 1 ≤ K * (T i).κ j := by
    calc 1 = ((T i).κ j)⁻¹ * (T i).κ j := (inv_mul_cancel₀ κ0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right inv κ0.le
  have : 4 * R ≤ 4 * R * (K * (T i).κ j) := le_mul_of_one_le_right (by linarith) this
  have : 4 * R * K * (T i).κ j ≤ 1 * (T i).κ j := mul_le_mul_of_nonneg_right small κ0.le
  linarith

omit [Fintype EF] [Fintype EH] [Fintype I] in
/-- **The bound of the scale up to the edges of the necks.** -/
theorem PiecesOn.closed_necks {G : SurfaceCharts EF EH I T} {M : Set ExteriorAmbient} (h : PiecesOn G SF SH R eF eH M) {s : ExteriorAmbient → ℝ} (cs : ContinuousOn s M) {K : ℝ} :
    (∀ e, (∀ q : Pl, |q.1| < SF e → s (G.pF e + G.qF e (G.YF e q)) ≤ K * (G.aF e * Real.cosh q.1)) → ∀ q : Pl, |q.1| ≤ SF e → s (G.pF e + G.qF e (G.YF e q)) ≤ K * (G.aF e * Real.cosh q.1)) ∧
    ∀ e, (∀ q ∈ neckInterior true (SH e), s (0 + G.qH e (G.YH e q)) ≤ K * (G.aH e * Real.cosh q.1)) → ∀ q ∈ halfBox (SH e), s (0 + G.qH e (G.YH e q)) ≤ K * (G.aH e * Real.cosh q.1) := by
  have shrink {x S : ℝ} (hS : 0 < S) (hx : |x| ≤ S) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : |t * x| < S := by
    rw [abs_mul, abs_of_pos ht.1]
    nlinarith [ht.1, ht.2, abs_nonneg x]
  have lim (q : Pl) : Tendsto (fun t : ℝ => ((t * q.1, t * q.2) : Pl)) (𝓝[<] 1) (𝓝 q) := by
    have c : Continuous fun t : ℝ => ((t * q.1, t * q.2) : Pl) := by fun_prop
    have := c.tendsto 1
    simp only [one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  constructor
  · intro e b q hq
    have cc : ContinuousOn (fun q => s (G.pF e + G.qF e (G.YF e q))) {q : Pl | |q.1| ≤ SF e} := cs.comp (h.chart_continuous (.inl e)) fun q hq => h.chart_into (.inl e) (q := q) hq
    have t1 : Tendsto (fun t : ℝ => ((t * q.1, t * q.2) : Pl)) (𝓝[<] 1) (𝓝[{q : Pl | |q.1| ≤ SF e}] q) :=
      tendsto_nhdsWithin_iff.mpr ⟨lim q, by filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using (shrink (h.posF e) hq ht).le⟩
    have c2 : Continuous fun q : Pl => K * (G.aF e * Real.cosh q.1) := by fun_prop
    refine le_of_tendsto_of_tendsto ((cc q hq).tendsto.comp t1) (c2.continuousAt.tendsto.comp (lim q)) ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using b _ (shrink (h.posF e) hq ht)
  · intro e b q hq
    have hp := Real.pi_pos
    have cN : ContinuousOn (fun q => 0 + G.qH e (G.YH e q)) (halfBox (SH e)) := fun q hq => by
      obtain ⟨r, -, ch⟩ := h.edgeH e q hq
      exact ch.continuousWithinAt_edge
    have mN : MapsTo (fun q => 0 + G.qH e (G.YH e q)) (halfBox (SH e)) M := fun q hq => by
      obtain ⟨r, -, ch⟩ := h.edgeH e q hq
      exact ch.into.self_of_nhdsWithin ch.mem
    have cc := cs.comp cN mN
    have t1 : Tendsto (fun t : ℝ => ((t * q.1, t * q.2) : Pl)) (𝓝[<] 1) (𝓝[halfBox (SH e)] q) :=
      tendsto_nhdsWithin_iff.mpr ⟨lim q, by filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using ⟨(shrink (h.posH e) hq.1 ht).le, (shrink (by linarith) hq.2 ht).le⟩⟩
    have c2 : Continuous fun q : Pl => K * (G.aH e * Real.cosh q.1) := by fun_prop
    refine le_of_tendsto_of_tendsto ((cc q hq).tendsto.comp t1) (c2.continuousAt.tendsto.comp (lim q)) ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using b _ ⟨shrink (h.posH e) hq.1 ht, fun _ => shrink (by linarith) hq.2 ht⟩


end Steklov.Realization.Nonlinear

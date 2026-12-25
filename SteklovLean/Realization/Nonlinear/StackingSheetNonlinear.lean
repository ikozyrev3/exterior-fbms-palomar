module

public import SteklovLean.Realization.Nonlinear.SheetGlued

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:nonlinear on the sheets of the constructed stacking.** The collar chart is the one of `StackCollar.exists_chart`, so the chart of a sheet is the one of `stackingCharts`. The exterior condition holds:
in the collars the surface is a graph over the half plane `x ≥ 0` in the chart of the sphere, and the outer sheets are exterior by `stack_sheet_exterior`. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff NNReal
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Holder Analytic.Neck Analytic.Collar
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
local notation "T₀" => Real.artanh (4 / 5 : ℝ)
local instance localInstance_d68db38e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The chart of the sphere maps the half space `x ≥ 0` to the exterior of the ball.** -/
theorem sphereChart_exterior {Y : ExteriorAmbient} (h : 0 ≤ Y.ofLp 0) : 1 ≤ ‖sphereChart Y‖ := by
  have n : ‖Y‖ ^ 2 = Y.ofLp 0 ^ 2 + Y.ofLp 1 ^ 2 + Y.ofLp 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, sq_abs]
  have d : 0 ≤ sphereChartDenom Y := by
    unfold sphereChartDenom
    rw [n]
    nlinarith [sq_nonneg (Y.ofLp 0 - 2), sq_nonneg (Y.ofLp 1), sq_nonneg (Y.ofLp 2)]
  rcases d.eq_or_lt with d | d
  · have e : sphereChart Y = sphereChartXAxis := by
      unfold sphereChart
      rw [← d, inv_zero, zero_smul, add_zero]
    rw [e]
    simp [sphereChartXAxis]
  · have e := sphereChart_norm_sq_sub_one Y d.ne'
    have : 0 ≤ 2 * Y.ofLp 0 / sphereChartDenom Y := by positivity
    nlinarith [norm_nonneg (sphereChart Y)]

theorem vertical_first (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (articlePregluingVerticalGraphPoint f p).ofLp 0 = p.1 := by simp [articlePregluingVerticalGraphPoint]


section chart
variable {J : Type} {τ : ℝ} {v : J → ℝ} {u : stackCylinder → ℝ} {Z : J → ℂ → ExteriorAmbient}

/-- The chart of a sheet of the stacking is the general one. -/
theorem stackChart_eq_glued : stackChart τ v u Z = gluedChart (5 / 2 * Real.sqrt τ) (fun _ => T₀) v (fun _ => 4 / 5) (fun q => outerSheet (4 / 5) u (StackOuter.cylinderPoint T₀ q)) Z := rfl

theorem marksApart_centres (h : MarksApart τ v) : CentresApart (5 / 2 * Real.sqrt τ) (fun _ => T₀) v fun _ => 4 / 5 := by
  intro q j k ne hj
  have hk : 37 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖markCoord (v k) q‖ := by
    by_contra hk
    exact ne (h q j k hj (not_le.mp hk))
  refine ⟨hk, ?_⟩
  rw [norm_markCoord] at hk
  rw [div_le_iff₀ (by norm_num)]
  linarith [Real.sqrt_nonneg τ]

end chart

theorem SheetQuadratic.weaken {ι : Type*} {β : Phase × ℝ → Phase} {α δ a K μ μ' ρ₀ K₀ : ℝ} {τ c Sh : ι → ℝ} {lam : ℝ → ℝ} {ρ : ℝ × ℝ → ℝ} {X : ℝ × ℝ → ExteriorAmbient}
    (h : SheetQuadratic β α δ a τ c Sh lam ρ K μ ρ₀ K₀ X) (hμ : μ' ≤ μ) : SheetQuadratic β α δ a τ c Sh lam ρ K μ' ρ₀ K₀ X := fun p hp => by
  obtain ⟨r, h1, h2, h3, h4⟩ := h p hp
  exact ⟨r, h1, h2, (mul_le_mul_of_nonneg_right hμ (Real.exp_pos _).le).trans h3, h4⟩

/-- **lem:nonlinear on the sheets of the constructed stacking, on patches.** `ρ₁`, `K₁` are the constants of the collars (`stacking_bridges_collars_four`). The constants `ρ₀`, `K₀` do not depend on `τ`, on the forces and
on the Hölder exponent. -/
theorem stacking_chart_quadratic {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow) (hflow : ContDiffOn ℝ ∞ flow (V ×ˢ ball (0 : ℝ) η)) (hη : 0 < η)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) (n : ℕ → ℕ) (m : ℕ) {d ρ₁ K₁ : ℝ} (hd : 0 < d) (hρ₁ : 0 < ρ₁) (hK₁ : 0 ≤ K₁) :
    ∃ ρ₀ K₀ : ℝ, 0 < ρ₀ ∧ 0 ≤ K₀ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q : ℝ) (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      ∀ k ∈ Finset.Icc 1 (m + 2), let θ := markAngle (ell := m + 2) (k := k) a
        ∀ (C₁ : ℝ) (Z : stackMarks (m + 2) (stackingHeightSourceCount n) k → ℂ → ExteriorAmbient), (∀ j, CollarPiece (1 / 20) C₁ τ (θ j) (u k) (Z j)) →
          (∀ j, ChartPieceQuadratic flow ρ₁ K₁ (1 / 20) T₀ (4 / 5) T₀ (4 / 5) (5 / 2 * Real.sqrt τ) (Z j)) →
          ∀ (α δ K : ℝ) (ρ : ℝ × ℝ → ℝ), 0 ≤ α → α ≤ 1 → 0 ≤ δ → δ ≤ 1 → 0 < K →
            (∀ p ∈ openSheet T₀ (fun _ => T₀) θ (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)), ρ p ≤ K ∧ ∀ j, ρ p ≤ K * holeDist T₀ (θ j) p) →
            SheetQuadratic flow α δ T₀ (fun _ => T₀) θ (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)) (annulusRadius (4 / 5)) ρ (90 * K) (Real.sqrt τ / 1000) ρ₀ K₀ (stackChart τ θ (u k) Z) := by
  let KK := ∑ k ∈ Finset.Icc 1 (m + 2), (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ)
  have hKK : 0 ≤ KK := Finset.sum_nonneg fun _ _ => by positivity
  let L := 8 * ((m + 2 : ℕ) : ℝ) + KK * (stackSize n m * Real.exp 1)
  have hN := stackSize_pos n m
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨ε, ρ₂, K₂, hε, hρ₂, hK₂, main⟩ := stacking_sheet_quadratic fl hflow hη hV hL
  obtain ⟨κ, hκ, ext⟩ := stack_sheet_exterior
  refine ⟨min ρ₁ ρ₂ / 8, 64 * max K₁ K₂, by positivity, mul_nonneg (by norm_num) (le_max_of_le_left hK₁), ?_⟩
  filter_upwards [stack_physical_small n m hκ, InitialError.root_log_small (show 0 < min (1 / 10) (d / 12) by positivity), Analytic.root_log_sq_small (show 0 < ε / 360 by positivity), self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with τ thin small sm2 ht hlog
  change 0 < τ at ht
  obtain ⟨sm, -, lg⟩ := small
  rw [le_min_iff] at sm
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have ht1 : τ ≤ Real.exp (-1) := (Real.log_le_iff_le_exp ht).mp hlog
  have ht2 : τ ≤ 1 := ht1.trans (Real.exp_le_one_iff.mpr (by norm_num))
  intro v q z hq hq1 hz sep data β a s u k hk θ C₁ Z hZ quad α δ K ρ hα hα1 hδ hδ1 hK hρ
  have et : Real.exp (-|Real.log τ|) = τ := by rw [abs_of_nonpos (by linarith), neg_neg, Real.exp_log ht]
  obtain ⟨mass, growth⟩ := stack_physical_bounds hq hq1 ht hz et data
  have hk' := Finset.mem_Icc.mp hk
  have hb : |β k| ≤ L * (τ * |Real.log τ|) := by
    refine (growth k hk).trans ?_
    have : 0 ≤ KK * (stackSize n m * Real.exp 1) * (τ * |Real.log τ|) := by positivity
    simp only [L]; linarith
  have hw : ∑ j, |markWeight (ell := m + 2) (k := k) s j| ≤ L * τ := by
    refine (mark_mass s (A := stackSize n m * (τ * Real.exp 1)) fun j => ?_).trans ?_
    · refine le_trans ?_ (mass j.1.val.val ⟨j.1.2.1, j.1.val.2⟩)
      exact Finset.single_le_sum (f := fun l => |s j.1.val.val l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j.2)
    · have h : (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ) ≤ KK :=
        Finset.single_le_sum (f := fun k => (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ)) (fun _ _ => by positivity) hk
      have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ stackSize n m * (τ * Real.exp 1))
      have : 0 ≤ 8 * ((m + 2 : ℕ) : ℝ) * τ := by positivity
      simp only [L]; linarith
  have main := main τ ht ht1 (β k) θ (markWeight s) (u k) hb hw fun r hr x hx => sheet_wallField a s β hr hx
  have apart : MarksApart τ θ := by
    refine marksApart_of_dist (d := d) (θ := fun j : stackMarks (m + 2) (stackingHeightSourceCount n) k => a j.1.val.val j.2) ?_ (by linarith [sm.2])
    rintro ⟨⟨⟨i, hi⟩, i0, ik⟩, j⟩ ⟨⟨⟨r, hr'⟩, r0, rk⟩, l⟩ ne
    change i = k - 1 ∨ i = k at ik
    change r = k - 1 ∨ r = k at rk
    have near : r = i ∨ r + 1 = i ∨ r = i + 1 := by omega
    refine marks_apart sep ⟨i0, hi⟩ ⟨r0, hr'⟩ near j l fun e => ne ?_
    obtain ⟨h1, h2⟩ := Sigma.mk.inj e
    subst h1
    rw [eq_of_heq h2]
  set R := 5 / 2 * Real.sqrt τ with hRd
  have hR : 0 < R := by positivity
  set h := 35 / 16 * R with hh
  have h0 : 0 < h := by positivity
  -- the outer sheet is exterior
  have outer (q : ℝ × ℝ) (hq : T₀ ≤ q.1) (far : ∀ j, 19 / 20 * h ≤ holeDist T₀ (θ j) q) : 1 ≤ ‖outerSheet (4 / 5) (u k) (StackOuter.cylinderPoint T₀ q)‖ := by
    have away (i : ℕ) (hi : i = k - 1 ∨ i = k) : stackAway (m + 2) (stackingHeightSourceCount n) a τ i (StackOuter.cylinderPoint T₀ q) := by
      intro h' j
      let J : stackMarks (m + 2) (stackingHeightSourceCount n) k := ⟨⟨⟨i, h'.2⟩, h'.1, hi⟩, j⟩
      have h1 := far J
      have h2 := holeDist_le_chord (boundaryCylinderPoint (4 / 5) (a i j)) (t := T₀) (θ := θ J) rfl (Real.Angle.coe_toReal (a i j)) hq
      have h3 : τ ≤ Real.sqrt τ := by
        have e := Real.mul_self_sqrt ht.le
        nlinarith [sm.1, mul_le_mul_of_nonneg_left lg hr.le]
      rw [hh, hRd] at h1
      linarith
    obtain ⟨-, rel⟩ := stack_relative ht ht2 (by positivity) mass k (growth k hk) _ (show StackOuter.cylinderPoint T₀ q ∈ stackRetained (m + 2) (stackingHeightSourceCount n) a τ k from ⟨away _ (.inl rfl), away _ (.inr rfl)⟩)
    exact (ext _ _ (rel.trans (mul_le_mul_of_nonneg_right thin (norm_nonneg _)))).1
  have hc : (0 : ℝ) < 4 / 5 := by norm_num
  have err := stackPatchError_cut ht lg
  have hsmall : τ * |Real.log τ| * (1 + |Real.log (h / 40)|) ≤ ε * (h / 40) := by
    have h1 := (div_le_iff₀ (by positivity)).mp err
    refine h1.trans ?_
    have h2 := mul_le_mul_of_nonneg_right sm2 (show 0 ≤ 9 * (35 / 16 * (5 / 2 * Real.sqrt τ)) by positivity)
    rw [hh, hRd]
    linarith
  have R4 : R ≤ 1 / 4 := by nlinarith [sm.1, mul_le_mul_of_nonneg_left lg hr.le]
  rw [stackChart_eq_glued]
  have quad' (j) : ChartPieceQuadratic flow (min ρ₁ ρ₂) (max K₁ K₂) (1 / 20) T₀ (4 / 5) T₀ (4 / 5) R (Z j) := fun α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    (quad j α s z₀ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10).mono (mul_pos (annulusRadius_pos hc (by norm_num) _) (div_pos ((by positivity : 0 < 1 / 20 * R).trans_le h3) hc)) (min_le_left _ _) (le_max_left _ _)
  refine (gluedChart_quadratic (s := h) quad' (marksApart_centres apart) hR R4 (fun _ => by norm_num) hc (by norm_num) stack_neck wall_pos hα hα1 hδ1 hK (lt_min hρ₁ hρ₂) (le_max_of_le_left hK₁) h0
    (fun _ => le_of_eq (by rw [hh]; ring)) (fun p hp => (hρ p hp).2) fun p hp far => ?_).weaken (by
      rw [hh, hRd]; linarith)
  have far' (j) : h ≤ holeDist T₀ (θ j) p := by
    have := far j
    rw [norm_centreCoord hc] at this
    rw [hh]; linarith
  obtain ⟨r1, r2⟩ := hρ p hp
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ : ∃ x, h ≤ x ∧ x ≤ 1 ∧ ρ p ≤ K * x ∧ ∀ j, x ≤ holeDist T₀ (θ j) p := by
    have hx (a b : ℝ) (hab : a ≤ K * b) : a / K ≤ b := by rw [div_le_iff₀ hK]; linarith
    refine ⟨max (ρ p / K) h, le_max_right _ _, max_le (hx _ _ (by linarith)) (by rw [hh]; linarith), ?_, fun j => max_le (hx _ _ (r2 j)) (far' j)⟩
    rw [← div_le_iff₀' hK]
    exact le_max_left _ _
  obtain ⟨r, a1, a2, a3, a4⟩ := stacking_away_quadratic (β := flow) (α := α) (ρ₀ := ρ₂) (K₀ := K₂) (v := θ) (u := u k) (s := h)
    (fun ρ r t θ' D q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 => main α ρ r t θ' D hα hα1 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11) ht h0 hsmall hε (Y' := stackChart τ θ (u k) Z) outer
    (fun q hq far => stackChart_away hZ hq fun j => by
      have := far j
      rw [norm_markCoord]
      rw [hh] at this
      linarith) hp.1.le hx1 hx2 hx4
  refine ⟨r, a1, ?_, a3, fun E e1 e2 e3 e4 => (a4 E e1 e2 e3 fun w hw => (e4 w hw).1.le).mono (mul_pos (annulusRadius_pos hc (by norm_num) _) a1.pos) (min_le_right _ _) (le_max_right _ _)⟩
  have := mul_le_mul_of_nonneg_left a2 hK.le
  nlinarith [mul_pos hK a1.pos]


end Steklov.Realization.Nonlinear

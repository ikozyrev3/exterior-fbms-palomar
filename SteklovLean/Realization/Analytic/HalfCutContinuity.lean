module

public import SteklovLean.Realization.Analytic.DoublingCutContinuity

@[expose] public section

/-! **lem:continuity: the conormals at the half cuts are continuous in the parameter.** On the closed arc the coefficients of the auxiliary conormal are continuous in `C^{1,α}`, and by the orthogonality at the sphere the limits at
the ends that define the trace space are preserved (`half_cut_coefficients`). So the differences of prop:operator at a half cut are continuous in the operator norm; for the doubling this is `doubling_half_cut_continuous`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter Jets Metric Collar Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local instance localInstance_edbc9d64_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- **The conditions at the ends of a half cut**: `aux2 → 0` and `∂_φ aux1 → 0`, as for a surface that meets the sphere orthogonally (`EdgeOrthogonal.limits`). -/
def CutEndsFlat (W : ℝ × ℝ → ExteriorAmbient) : Prop :=
  ∀ φ₀ : ℝ, φ₀ = Real.pi / 2 ∨ φ₀ = -(Real.pi / 2) → Tendsto (fun φ => aux2 (chartEntries W (0, φ))) (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) (𝓝 0) ∧
    Tendsto (deriv fun φ => aux1 (chartEntries W (0, φ))) (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) (𝓝 0) ∧
    ∀ᶠ φ in 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀, DifferentiableAt ℝ (fun φ => aux1 (chartEntries W (0, φ))) φ

/-- The collars of the half centres satisfy the conditions at the ends. -/
theorem HalfPiece.cutEndsFlat : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (σ ε c θ R : ℝ) (Z : ℂ → ExteriorAmbient), σ ≤ 1 / 5 → 1 / 2 ≤ c → c < 1 → 0 < R → R ≤ 1 / 4 → 0 ≤ ε → ε ≤ ε₀ → HalfPiece σ ε c θ R Z → CutEndsFlat (cutChart R Z) := by
  obtain ⟨ε₀, C, h0, -, pol⟩ := HalfPiece.polar
  refine ⟨ε₀, h0, fun σ ε c θ R Z hσ g2 g1 hR R1 hε hε0 hZ φ₀ he => ?_⟩
  obtain ⟨-, -, -, r2⟩ := pol σ ε c θ R Z hσ g2 g1 hR R1 hε hε0 hZ 0 φ₀ le_rfl zero_le_one (by
    have := Real.pi_pos
    rcases he with rfl | rfl
    · rw [abs_of_pos (by linarith)]
    · rw [abs_neg, abs_of_pos (by linarith)])
  exact EdgeOrthogonal.limits (W := Z) hZ.1 hR he r2

/-- **The coefficients of the auxiliary conormal on a half cut are continuous in the parameter**, in `C^{1,α}` of the open arc. -/
theorem half_cut_aux_continuity {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P} {L : P → V} {p₀ : P} {W : P → ℝ × ℝ → ExteriorAmbient} (hl : pure p₀ ≤ l) (hL : Tendsto L l (𝓝 (L p₀)))
    (loc : ∀ x ∈ HalfAngle, ∃ 𝒳, IsLocalChart l L p₀ {q | q.2 ∈ HalfAngle} W (0, x) 𝒳) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in l, HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α ε (fun φ => aux1 (chartEntries (W p₀) (0, φ)) - aux1 (chartEntries (W p) (0, φ))) ∧
      HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α ε (fun φ => aux2 (chartEntries (W p₀) (0, φ)) - aux2 (chartEntries (W p) (0, φ))) := by
  obtain ⟨ρ, hρ, main⟩ := charts_aux_continuity_compact (K := {(0 : ℝ)} ×ˢ HalfAngle) hl hL (isCompact_singleton.prod isCompact_Icc)
    (fun q hq => by obtain ⟨x, y⟩ := q; obtain rfl : x = 0 := hq.1; exact loc y hq.2) hα hα1
  let s := min ρ 1
  have hs : 0 < s := lt_min hρ one_pos
  filter_upwards [main (ε / (2 * s⁻¹)) (by positivity)] with p main
  have e : 2 * s⁻¹ * (ε / (2 * s⁻¹)) = ε := by field_simp
  let D := fun x : ℝ => ball ((0 : ℝ), x) s ∩ (univ ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2) : Set (ℝ × ℝ))
  have run (x : ℝ) (hx : x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) := main (0, x) ⟨rfl, Ioo_subset_Icc_self hx⟩ (D x) (isOpen_ball.inter (isOpen_univ.prod isOpen_Ioo)) ((convex_ball _ _).inter (convex_univ.prod (convex_Ioo _ _)))
    (fun q hq => Ioo_subset_Icc_self hq.2.2) (inter_subset_left.trans (ball_subset_ball (min_le_left _ _))) 0
  have slice (x : ℝ) : {t : ℝ | ((0 : ℝ), t) ∈ D x} = Ioo (-(Real.pi / 2)) (Real.pi / 2) ∩ ball x s := by
    ext t
    simp only [D, Set.mem_ofPred_eq, mem_inter_iff, mem_ball, Prod.dist_eq, dist_self, mem_prod, mem_univ, true_and]
    rw [max_eq_right dist_nonneg, and_comm]
  simp only [one_mul, slice] at run
  exact ⟨e ▸ HB1.of_local isOpen_Ioo hα hα1 (by positivity) hs (min_le_right _ _) fun x hx => (run x hx).1, e ▸ HB1.of_local isOpen_Ioo hα hα1 (by positivity) hs (min_le_right _ _) fun x hx => (run x hx).2⟩

/-- **The closed coefficients** of the difference of two charts that satisfy the conditions at the ends. -/
theorem half_cut_coefficients {W W' : ℝ × ℝ → ExteriorAmbient} (hW : CutEndsFlat W) (hW' : CutEndsFlat W') {α ε R : ℝ} (hα : 0 < α) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (h1 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α ε fun φ => aux1 (chartEntries W (0, φ)) - aux1 (chartEntries W' (0, φ)))
    (h2 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α ε fun φ => aux2 (chartEntries W (0, φ)) - aux2 (chartEntries W' (0, φ))) :
    ∃ F₁ F₂ : ℝ → ℝ, InT1 α (R * ε) F₁ ∧ HB1 HalfAngle α (R * ε) F₂ ∧ F₂ (Real.pi / 2) = 0 ∧ F₂ (-(Real.pi / 2)) = 0 ∧
      (∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), R * aux1 (chartEntries W (0, φ)) - R * aux1 (chartEntries W' (0, φ)) = F₁ φ) ∧
      ∀ φ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), R * aux2 (chartEntries W (0, φ)) - R * aux2 (chartEntries W' (0, φ)) = F₂ φ := by
  have hpi : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have a1 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α (R * ε) fun φ => R * aux1 (chartEntries W (0, φ)) - R * aux1 (chartEntries W' (0, φ)) := (h1.const_mul hR le_rfl hε).congr_on fun _ _ => by ring
  have a2 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) α (R * ε) fun φ => R * aux2 (chartEntries W (0, φ)) - R * aux2 (chartEntries W' (0, φ)) := (h2.const_mul hR le_rfl hε).congr_on fun _ _ => by ring
  obtain ⟨F₁, F₁', c1, c1', d1, b1, b1', e1, e1'⟩ := HB1.exists_closed hpi hα a1
  obtain ⟨F₂, F₂', c2, -, d2, b2, b2', e2, -⟩ := HB1.exists_closed hpi hα a2
  have lim (φ₀ : ℝ) (he : φ₀ = Real.pi / 2 ∨ φ₀ = -(Real.pi / 2)) : F₁' φ₀ = 0 ∧ F₂ φ₀ = 0 := by
    obtain ⟨m1, m2, m3⟩ := hW φ₀ he
    obtain ⟨n1, n2, n3⟩ := hW' φ₀ he
    have nb : (𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.mp ?_
      rw [closure_Ioo hpi.ne]
      rcases he with rfl | rfl <;> constructor <;> linarith
    constructor
    · refine tendsto_nhds_unique (l := 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) ((c1'.tendsto φ₀).mono_left nhdsWithin_le_nhds) ?_
      have := (m2.const_mul R).sub (n2.const_mul R)
      rw [mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin, m3, n3] with φ h1 h2 h3
      rw [← e1' h1]
      exact ((h2.hasDerivAt.const_mul R).sub (h3.hasDerivAt.const_mul R)).deriv.symm
    · refine tendsto_nhds_unique (l := 𝓝[Ioo (-(Real.pi / 2)) (Real.pi / 2)] φ₀) ((c2.tendsto φ₀).mono_left nhdsWithin_le_nhds) ?_
      have := (m1.const_mul R).sub (n1.const_mul R)
      rw [mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with φ h1 using e2 h1
  exact ⟨F₁, F₂, ⟨F₁', d1, b1, b1', (lim _ (.inl rfl)).1, (lim _ (.inr rfl)).1⟩, ⟨b2, F₂', d2, b2'⟩, (lim _ (.inl rfl)).2, (lim _ (.inr rfl)).2, e1, e2⟩

/-- An element of the space of derivative traces on the half cut is determined by its values inside the arc. -/
theorem halfNeumannC1Jet_ext {α : ℝ≥0} {J J' : HalfNeumannC1Jet α} (h : ∀ x : NeckHalfAngle, |x.val| < Real.pi / 2 → J.val.val.1 x = J'.val.val.1 x) : J = J' := by
  have hle : -(Real.pi / 2) ≤ Real.pi / 2 := lt_halfAngle.le
  refine Subtype.ext (halfNormalReading_injective α (funext fun x => ?_))
  have k : EqOn (fun t => J.val.val.1 (projIcc _ _ hle t)) (fun t => J'.val.val.1 (projIcc _ _ hle t)) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := fun t ht => by
    have e : projIcc _ _ hle t = ⟨t, Ioo_subset_Icc_self ht⟩ := projIcc_of_mem hle _
    dsimp only
    rw [e]
    exact h _ (abs_lt.mpr ht)
  have c := k.closure (J.val.val.1.continuous.comp continuous_projIcc) (J'.val.val.1.continuous.comp continuous_projIcc)
  rw [closure_Ioo lt_halfAngle.ne] at c
  have := c x.property
  dsimp only at this
  rwa [projIcc_val] at this

theorem add_eq_of_difference {a b e f : ℝ} (h : a = e) (k : b = f - e) : a + b = f := by linarith
theorem eq_of_add_difference {a b e f : ℝ} (h : a + b = f) (k : b = f - e) : a = e := by linarith

namespace SheetHeightData
variable {H : SheetHeightData} {K : ℝ}

/-- The difference at a half cut is unique. -/
theorem halfFlatDifference_unique (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1) (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val)
    (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) (j : Fin H.T.β) {W : ℝ × ℝ → ExteriorAmbient} {L L' : H.Space →L[ℝ] HalfNeumannC1Jet H.α}
    (h : IsHalfFlatDifference H (filledDoublingC H.T.d) H.R (H.T.θH j) W L) (h' : IsHalfFlatDifference H (filledDoublingC H.T.d) H.R (H.T.θH j) W L') : L = L' := by
  obtain ⟨P, Q, tr⟩ := H.exists_trace_maps hα hα1 hfar hr
  refine ContinuousLinearMap.ext fun v => halfNeumannC1Jet_ext fun x hx => ?_
  have a := (tr v).1.chart_radial H.pos j x
  have b := (tr v).1.chart_angular j x
  rw [h v x hx _ _ a b, h' v x hx _ _ a b]

/-- **Two charts with close coefficients of the auxiliary conormal have close differences at a half cut.** -/
theorem exists_half_cut_step (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1) (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val)
    (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) (j : Fin H.T.β) {W W' : ℝ × ℝ → ExteriorAmbient} {ε : ℝ} (hε : 0 ≤ ε) (hW : CutEndsFlat W) (hW' : CutEndsFlat W')
    (h1 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) H.α ε fun φ => aux1 (chartEntries W (0, φ)) - aux1 (chartEntries W' (0, φ)))
    (h2 : HB1 (Ioo (-(Real.pi / 2)) (Real.pi / 2)) H.α ε fun φ => aux2 (chartEntries W (0, φ)) - aux2 (chartEntries W' (0, φ))) :
    ∃ D : H.Space →L[ℝ] HalfNeumannC1Jet H.α, ‖D‖ ≤ 96 * H.R * ε ∧ ∀ L, IsHalfFlatDifference H (filledDoublingC H.T.d) H.R (H.T.θH j) W L ↔ IsHalfFlatDifference H (filledDoublingC H.T.d) H.R (H.T.θH j) W' (L + D) := by
  have R0 := H.pos
  obtain ⟨P, Q, hP, hQ, hh⟩ := H.exists_half_trace_maps hα hα1 hfar hr j
  obtain ⟨P', Q', h'⟩ := H.exists_trace_maps hα hα1 hfar hr
  obtain ⟨D, d1, d2⟩ := exists_trace_difference hα hα1 (by norm_num : (0 : ℝ) ≤ 3) P Q hP hQ (a₁ := fun φ => H.R * aux1 (chartEntries W (0, φ))) (b₁ := fun φ => H.R * aux1 (chartEntries W' (0, φ)))
    (a₂ := fun φ => H.R * aux2 (chartEntries W (0, φ))) (b₂ := fun φ => H.R * aux2 (chartEntries W' (0, φ))) (half_cut_coefficients hW hW' hα R0.le hε h1 h2)
  have key (v : H.Space) (x : NeckHalfAngle) (hx : |x.val| < Real.pi / 2) (p q : ℝ) (hp : HasDerivWithinAt (fun ρ => chartHeight (filledDoublingC H.T.d) H.R (H.T.θH j) (H.toFun v) (ρ, x.val)) p (Ici 0) 0)
      (hq : HasDerivWithinAt (fun φ => chartHeight (filledDoublingC H.T.d) H.R (H.T.θH j) (H.toFun v) (0, φ)) q HalfAngle x.val) :
      (D v).val.val.1 x = (H.R * (aux1 (chartEntries W' (0, x.val)) * p + aux2 (chartEntries W' (0, x.val)) * q) - p) - (H.R * (aux1 (chartEntries W (0, x.val)) * p + aux2 (chartEntries W (0, x.val)) * q) - p) := by
    have tr := (h' v).1
    have e1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hp (tr.chart_radial R0 j x)
    have e2 := (uniqueDiffOn_Icc lt_halfAngle x.val x.property).eq_deriv _ hq (tr.chart_angular j x)
    rw [(hh v _ _ tr).2] at e1
    rw [(hh v _ _ tr).1] at e2
    rw [d1 v x hx, e1, e2]
    ring
  have ad (L : H.Space →L[ℝ] HalfNeumannC1Jet H.α) (v : H.Space) (x : NeckHalfAngle) : ((L + D) v).val.val.1 x = (L v).val.val.1 x + (D v).val.val.1 x := rfl
  refine ⟨D, d2.trans_eq (by ring), fun L => ⟨fun h v x hx p q hp hq => ?_, fun h v x hx p q hp hq => ?_⟩⟩
  · exact (ad L v x).trans (add_eq_of_difference (h v x hx p q hp hq) (key v x hx p q hp hq))
  · exact eq_of_add_difference ((ad L v x).symm.trans (h v x hx p q hp hq)) (key v x hx p q hp hq)

/-- **The differences of prop:operator at a half cut are continuous in the parameter.** -/
theorem exists_continuous_half_cut {P V : Type*} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set P} (hS : IsPreconnected S) (hα : 0 < (H.α : ℝ)) (hα1 : (H.α : ℝ) ≤ 1)
    (hfar : ∀ j, filledDoublingA H.T.d + 1 ≤ (H.T.tF j).val) (hr : SheetHeightRadii (sheetTau H.T.tF) (mixAngle H.T.θF H.T.θH) (sheetHole H.R H.T.tF) H.T.κ K) (j : Fin H.T.β) {N : P → V} (hN : ContinuousOn N S)
    {W : P → ℝ × ℝ → ExteriorAmbient} (ends : ∀ p ∈ S, CutEndsFlat (W p)) (loc : ∀ p₀ ∈ S, ∀ x ∈ HalfAngle, ∃ 𝒳, IsLocalChart (𝓝[S] p₀) N p₀ {q | q.2 ∈ HalfAngle} W (0, x) 𝒳) {p₁ : P} (hp₁ : p₁ ∈ S)
    {L₁ : H.Space →L[ℝ] HalfNeumannC1Jet H.α} (h₁ : IsHalfFlatDifference H (filledDoublingC H.T.d) H.R (H.T.θH j) (W p₁) L₁) :
    ∃ L : P → H.Space →L[ℝ] HalfNeumannC1Jet H.α, ContinuousOn L S ∧ ∀ p ∈ S, IsHalfFlatDifference H (filledDoublingC H.T.d) H.R (H.T.θH j) (W p) (L p) := by
  refine exists_continuous_solution hS (Q := fun p L => IsHalfFlatDifference H (filledDoublingC H.T.d) H.R (H.T.θH j) (W p) L) (fun p _ x y hx hy => halfFlatDifference_unique hα hα1 hfar hr j hx hy) (fun p₀ hp₀ ε hε => ?_) hp₁ h₁
  have R0 := H.pos
  have h0 : 0 < ε / (96 * H.R) := by positivity
  filter_upwards [half_cut_aux_continuity (pure_le_nhdsWithin hp₀) (hN p₀ hp₀) (loc p₀ hp₀) hα.le hα1 h0, self_mem_nhdsWithin] with p hp hpS
  obtain ⟨D, h1, h2⟩ := exists_half_cut_step hα hα1 hfar hr j h0.le (ends p₀ hp₀) (ends p hpS) hp.1 hp.2
  exact ⟨D, h1.trans_eq (by field_simp), h2⟩
end SheetHeightData

/-- **lem:continuity, the conormals at the half cuts of the doubling.** On the sheet of the force `0` the difference of prop:operator at a half cut exists for all forces of the ball if it exists for the force `0`, and is continuous in the
force in the operator norm. `Z F` are the collar charts of the glued sheet `Y F`; the conditions at the ends hold for the collars of the construction by `HalfPiece.cutEndsFlat`. -/
theorem doubling_half_cut_continuous (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) (δ : ℝ) {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1),
      ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 → ∀ κ G,
        let m₀ := doublingSheetMarks z₀ κ G
        let B := doublingSheetBase γ b hd hd1 α δ
        let τ := sheetTau m₀.tF
        let c := mixAngle m₀.θF m₀.θH
        ForceMoves γ b d ρ τ c → ∀ {K : ℝ}, SheetHeightRadii τ c (sheetHole B.R m₀.tF) κ K → ∀ (r : Bool) (Y : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient)
          (Z : IndependentDoublingForces γ b → Fin γ ⊕ Fin b → ℂ → ExteriorAmbient), (∀ F ∈ closedBall 0 (d ^ 2), IsGluedSheet hu hu1 r C F (Y F)) →
          (∀ F ∈ closedBall 0 (d ^ 2), HasCollars d (sideSheet (endSign r)) F (Y F) (Z F)) → ∀ j : Fin b, (∀ F ∈ closedBall 0 (d ^ 2), CutEndsFlat (cutChart B.R (Z F (.inr j)))) →
            ∀ L₀ : (B.sheet m₀).Space →L[ℝ] HalfNeumannC1Jet α, IsHalfFlatDifference (B.sheet m₀) (filledDoublingC d) B.R (m₀.θH j) (cutChart B.R (Z 0 (.inr j))) L₀ →
              ∃ L : IndependentDoublingForces γ b → (B.sheet m₀).Space →L[ℝ] HalfNeumannC1Jet α, L 0 = L₀ ∧ ContinuousOn L (closedBall 0 (d ^ 2)) ∧
                ∀ F ∈ closedBall 0 (d ^ 2), IsHalfFlatDifference (B.sheet m₀) (filledDoublingC d) B.R (m₀.θH j) (cutChart B.R (Z F (.inr j))) (L F) := by
  filter_upwards [doubling_cut_local_chart γ b hC hρ hρ1, eventually_small_holes γ b hρ, forceShift_continuousOn γ b, referenceLift_continuousOn γ b, self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d loc ⟨_, _, small, geo⟩ cs cl hd hd1
  change 0 < d at hd
  obtain ⟨hu, hu1, loc⟩ := loc
  refine ⟨hd, hd1.le, hu, hu1, fun z₀ hz₀ κ G => ?_⟩
  intro m₀ B τ c mv K hr r Y Z hY hZ j ends L₀ hL₀
  have h0' : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  have h0 : (0 : IndependentDoublingForces γ b) ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2) := mem_closedBall_zero_iff.mpr h0'
  obtain ⟨far, rad⟩ := geo 0 h0' z₀ hz₀
  have R0 : 0 < B.R := B.pos
  have l0 : 0 < annulusRadius (realizationCriticalParameter d) (τ (.inr j)) := lt_of_lt_of_le one_half_pos (rad (.inr j))
  have edge (q : ℝ × ℝ) (hq : q.2 ∈ HalfAngle) : Real.artanh (realizationCriticalParameter d) ≤ (polarMark (τ (.inr j)) (c (.inr j)) (annulusRadius (realizationCriticalParameter d) (τ (.inr j))) B.R q).1 := by
    rw [polarMark_eq]
    have : 0 ≤ Real.cos q.2 := Real.cos_nonneg_of_mem_Icc hq
    have h1 : 0 ≤ B.R * (Real.exp q.1 * Real.cos q.2) / annulusRadius (realizationCriticalParameter d) (τ (.inr j)) := by positivity
    exact le_add_of_nonneg_right h1
  obtain ⟨L, hL, hL'⟩ := SheetHeightData.exists_continuous_half_cut (H := B.sheet m₀) (convex_closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)).isPreconnected hα hα1 far hr j (cl.prodMk (cs τ))
    (W := fun F => cutChart B.R (Z F (.inr j))) ends (fun F₀ hF₀ x hx => loc z₀ hz₀ mv r Y Z hY hZ F₀ hF₀ (.inr j) x {q | q.2 ∈ HalfAngle} (edge (0, x) hx) (by
      filter_upwards [self_mem_nhdsWithin] with q hq using edge q hq)) h0 hL₀
  exact ⟨L, SheetHeightData.halfFlatDifference_unique (H := B.sheet m₀) hα hα1 far hr j (hL' 0 h0) hL₀, hL, hL'⟩


end Steklov.Realization.Analytic

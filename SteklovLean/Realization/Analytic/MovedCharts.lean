module

public import SteklovLean.Realization.Analytic.ChartContinuity
public import SteklovLean.Realization.Analytic.GluedNonzero
public import SteklovLean.Realization.Analytic.SheetImmersion
public import SteklovLean.Realization.Analytic.SheetLinks

@[expose] public section

/-! **lem:continuity: charts composed with the identifications of the sheets.** A family of charts that is represented locally by a smooth function of a lifted parameter stays so after composition with maps of the plane that
depend smoothly on a parameter and do not contract distances to zero. Applied to `moveMap` this gives the charts of the sheets for all forces on the sheet of the force `0`. -/
noncomputable section
open scoped Topology ContDiff NNReal
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open Jets Collar Neck
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A map with a lower Lipschitz bound has no zero of the Jacobian. -/
theorem planeJac_ne_zero {ψ : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ} {k : ℝ} (hk : 0 < k) (hψ : DifferentiableAt ℝ ψ q) (h : ∀ p q, k * ‖p - q‖ ≤ ‖ψ p - ψ q‖) : planeJac ψ q ≠ 0 := by
  have low (v : ℝ × ℝ) : k * ‖v‖ ≤ ‖fderiv ℝ ψ q v‖ := by
    have l := (hψ.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
    refine le_of_tendsto_of_tendsto (b := 𝓝[≠] (0 : ℝ)) tendsto_const_nhds l.norm ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have h1 := h (q + t • v) q
    rw [add_sub_cancel_left, norm_smul] at h1
    rw [norm_smul, norm_inv, ← div_eq_inv_mul, le_div_iff₀ (norm_pos_iff.mpr ht)]
    linarith
  intro e
  set A := fderiv ℝ ψ q
  have lin (x y : ℝ) : A (x, y) = (x * (A (1, 0)).1 + y * (A (0, 1)).1, x * (A (1, 0)).2 + y * (A (0, 1)).2) := by
    have : ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]
    rfl
  have zero (v : ℝ × ℝ) (hv : A v = 0) : v = 0 := by
    have := low v
    rw [hv, norm_zero] at this
    exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg v])
  change (A (1, 0)).1 * (A (0, 1)).2 - (A (1, 0)).2 * (A (0, 1)).1 = 0 at e
  have z1 := zero ((A (0, 1)).2, -(A (1, 0)).2) (by rw [lin]; ext <;> simp <;> linarith)
  have z2 := zero ((A (0, 1)).1, -(A (1, 0)).1) (by rw [lin]; ext <;> simp <;> linarith)
  have a1 : (A (1, 0)).2 = 0 := neg_eq_zero.mp (congrArg Prod.snd z1)
  have a2 : (A (1, 0)).1 = 0 := neg_eq_zero.mp (congrArg Prod.snd z2)
  have := zero (1, 0) (Prod.ext a2 a1)
  exact one_ne_zero (congrArg Prod.fst this)

/-- **Local charts composed with a smooth family of maps.** -/
theorem IsLocalChart.move {P V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter P} {L : P → V} {N : P → W} {p₀ : P} {S : Set (ℝ × ℝ)}
    {Y : P → ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ} {𝒳 : V × ℝ × ℝ → ExteriorAmbient} {M : W × ℝ × ℝ → ℝ × ℝ} (h : IsLocalChart l L p₀ S Y (M (N p₀, q₀)) 𝒳) (hM : ContDiffAt ℝ 3 M (N p₀, q₀))
    (hN : Tendsto N l (𝓝 (N p₀))) (hS : ∀ᶠ p in l, MapsTo (fun q => M (N p, q)) S S) {k : ℝ} (hk : 0 < k) (low : ∀ p q, k * ‖p - q‖ ≤ ‖M (N p₀, p) - M (N p₀, q)‖) :
    IsLocalChart l (fun p => (L p, N p)) p₀ S (fun p q => Y p (M (N p, q))) q₀ fun x => 𝒳 (x.1.1, M (x.1.2, x.2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hψ : ContDiffAt ℝ 3 (fun q => M (N p₀, q)) q₀ := ContDiffAt.comp q₀ (g := M) (f := fun q => (N p₀, q)) hM (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨?_, ?_, h3, ?_⟩
  · refine ContDiffAt.comp ((L p₀, N p₀), q₀) (g := 𝒳) (f := fun x : (V × W) × ℝ × ℝ => (x.1.1, M (x.1.2, x.2))) h1 ?_
    refine ContDiffAt.prodMk (by fun_prop) ?_
    exact ContDiffAt.comp ((L p₀, N p₀), q₀) (g := M) (f := fun x : (V × W) × ℝ × ℝ => (x.1.2, x.2)) hM (by fun_prop)
  · have d1 : DifferentiableAt ℝ (fun q => 𝒳 (L p₀, q)) (M (N p₀, q₀)) :=
      (ContDiffAt.comp (M (N p₀, q₀)) (g := 𝒳) (f := fun q => (L p₀, q)) h1 (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
    have d2 := hψ.differentiableAt (by norm_num)
    have e := gdet_comp (Y := fun q => 𝒳 (L p₀, q)) (ψ := fun q => M (N p₀, q)) 0 0 d1 d2
    refine lt_of_lt_of_eq ?_ e.symm
    have := planeJac_ne_zero hk d2 low
    positivity
  · have t : Tendsto (fun y : P × ℝ × ℝ => (y.1, M (N y.1, y.2))) (l ×ˢ 𝓝[S] q₀) (l ×ˢ 𝓝[S] (M (N p₀, q₀))) := by
      refine tendsto_fst.prodMk (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
      · have a : Tendsto (fun y : P × ℝ × ℝ => (N y.1, y.2)) (l ×ˢ 𝓝[S] q₀) (𝓝 (N p₀, q₀)) := by
          rw [nhds_prod_eq]
          exact (hN.comp tendsto_fst).prodMk (tendsto_snd.mono_right nhdsWithin_le_nhds)
        exact hM.continuousAt.tendsto.comp a
      · filter_upwards [tendsto_snd.eventually (self_mem_nhdsWithin (s := S) (a := q₀)), tendsto_fst.eventually hS] with y hy h using h hy
    exact t.eventually h4

section
variable {γ b : ℕ} [NeZero γ] [NeZero b]

/-- The displacements of the centres are continuous in the force. -/
theorem forceShift_continuousOn (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ τ : Fin γ ⊕ Fin b → ℝ,
    ContinuousOn (fun F => (forceShift γ b d F, heightDilation τ (forceShift γ b d F))) (closedBall 0 (d ^ 2)) := by
  filter_upwards [referenceLift_continuousOn γ b] with d c τ
  let g : LiftedData (ZMod γ) (ZMod b) → Fin γ ⊕ Fin b → ℝ × ℝ := fun P => Sum.elim (fun i => P.1 (residue γ i) - (referenceLift γ b d 0).1 (residue γ i)) fun j => (0, P.2.1 (residue b j) - (referenceLift γ b d 0).2.1 (residue b j))
  have hg : Continuous g := by
    refine continuous_pi fun e => ?_
    rcases e with i | j
    · exact (by fun_prop : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => P.1 (residue γ i) - (referenceLift γ b d 0).1 (residue γ i))
    · exact (by fun_prop : Continuous fun P : LiftedData (ZMod γ) (ZMod b) => ((0 : ℝ), P.2.1 (residue b j) - (referenceLift γ b d 0).2.1 (residue b j)))
  have e (F) : forceShift γ b d F = g (referenceLift γ b d F) := by
    funext e
    rcases e with i | j
    · refine Prod.ext ?_ rfl
      change doublingOffset _ _ - doublingOffset _ _ = realizationCriticalHeight d + doublingOffset _ _ - (realizationCriticalHeight d + doublingOffset _ _)
      ring
    · rfl
  have h1 : ContinuousOn (forceShift γ b d) (closedBall 0 (d ^ 2)) := (hg.comp_continuousOn c).congr fun F _ => e F
  refine h1.prodMk ?_
  have h2 : Continuous fun Δ : Fin γ ⊕ Fin b → ℝ × ℝ => heightDilation τ Δ := by
    refine continuous_pi fun e => ?_
    unfold heightDilation
    exact (continuous_const.div (by fun_prop) fun _ => (Real.cosh_pos _).ne').sub continuous_const
  exact h2.comp_continuousOn h1

/-- The displacements for all forces of the ball are admissible for `moveMap` with the radius `ρ`. -/
structure ForceMoves (γ b : ℕ) [NeZero γ] [NeZero b] (d ρ : ℝ) (τ c : Fin γ ⊕ Fin b → ℝ) : Prop where
  apart : MovesApart ρ τ c
  edge : ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → EdgeMoves (filledDoublingA d) ρ τ (forceShift γ b d F)
  small : ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → SmallMove ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F))
  pos : ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ e, 0 < 1 + heightDilation τ (forceShift γ b d F) e
  lt : ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ e, (1 + heightDilation τ (forceShift γ b d F) e) * ρ < Real.pi

theorem doubling_forceMoves (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 →
    ForceMoves γ b d (moveRadius γ b) (sheetTau (β := b) (matchedHeights (referenceData γ b d z₀))) (mixAngle (matchedFullAngles (referenceData γ b d z₀)) (matchedHalfAngles (referenceData γ b d z₀))) := by
  obtain ⟨C, -, -, -, shifts⟩ := (force_shifts_small γ b).choose_spec
  filter_upwards [shifts] with d shifts z₀ hz₀
  have h (F : IndependentDoublingForces γ b) (hF : ‖F‖ ≤ d ^ 2) := shifts F hF z₀ hz₀ _ _ (matched_marks _)
  refine ⟨(h 0 (by rw [norm_zero]; positivity)).1, fun F hF => (h F hF).2.1, fun F hF => (h F hF).2.2.1, fun F hF e => ((h F hF).2.2.2 e).2.2.1, fun F hF e => ?_⟩
  have := ((h F hF).2.2.2 e).2.2.2
  rwa [abs_of_pos ((h F hF).2.2.2 e).2.2.1] at this

/-- **`X` is a chart of the glued sheet `r` for the force `F`**: it is glued from the outer sheet and collar charts of the explicit form with the constant `C`, for some choice of the graphs, atlases and profiles. -/
def IsGluedSheet {d : ℝ} (hu : 0 < realizationCriticalParameter d) (hu1 : realizationCriticalParameter d < 1) (r : Bool) (C : ℝ) (F : IndependentDoublingForces γ b) (X : ℝ × ℝ → ExteriorAmbient) : Prop :=
  let τ := referenceWaist γ b d
  let u := realizationCriticalParameter d
  ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F ∧
    let A := ForceBallField.referenceData γ b d z
    ∃ (r₃ : ℝ) (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (α K K' : ℝ) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ) (ZF : Fin γ → ℂ → ExteriorAmbient) (ZH : Fin b → ℂ → ExteriorAmbient),
      (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) ∧ (∀ j, forcedHalfData A τ d α K' j (P j) (v j)) ∧
      (∀ j, IsFullCollarGraph hu hu1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) C (ZF j)) ∧
      (∀ j, IsHalfCollarGraph a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) C (ZH j)) ∧
      X = gluedChart (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) (fun j => annulusRadius u (sheetTau (β := b) (matchedHeights A) j))
        (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim ZF ZH)

theorem holeDist_congr_angle {t c c' : ℝ} (h : (c : Real.Angle) = c') (p : ℝ × ℝ) : holeDist t c p = holeDist t c' p := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have : wrap (p.2 - c') = wrap (p.2 - c) := by rw [show p.2 - c' = p.2 - c + 2 * Real.pi * n by linarith, wrap_add_int]
  unfold holeDist
  rw [this]

/-- **The sheets of the doubling for all forces, on the closed sheet of the force `0`.** Let `Y F` be a chart of the glued sheet for every force `F` of the ball. Then the charts `Y F ∘ moveMap_F` are represented, near every
force `F₀` and every point `q₀` of the closed sheet of the force `0`, by one function of the lifted data, the displacements and the point that is three times differentiable and an immersion in the point; the function does
not depend on the choice of `Y`. -/
theorem doubling_moved_sheet_local_chart (γ b : ℕ) [NeZero γ] [NeZero b] {C : ℝ} (hC : 0 < C) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let u := realizationCriticalParameter d
    let R := 5 / 2 * Real.sqrt (referenceWaist γ b d)
    ∃ (hu : 0 < u) (hu1 : u < 1), ∀ z₀ : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 →
      let τ := sheetTau (β := b) (matchedHeights (referenceData γ b d z₀))
      let c := mixAngle (matchedFullAngles (referenceData γ b d z₀)) (matchedHalfAngles (referenceData γ b d z₀))
      ForceMoves γ b d ρ τ c → ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ (r : Bool), ∀ q₀ ∈ closedSheet (Real.artanh u) τ c fun j => R / annulusRadius u (τ j),
        ∃ 𝒴 : (LiftedData (ZMod γ) (ZMod b) × (Fin γ ⊕ Fin b → ℝ × ℝ) × (Fin γ ⊕ Fin b → ℝ)) × ℝ × ℝ → ExteriorAmbient,
          ∀ Y : IndependentDoublingForces γ b → ℝ × ℝ → ExteriorAmbient, (∀ F ∈ closedBall 0 (d ^ 2), IsGluedSheet hu hu1 r C F (Y F)) →
            IsLocalChart (𝓝[closedBall 0 (d ^ 2)] F₀) (fun F => (referenceLift γ b d F, forceShift γ b d F, heightDilation τ (forceShift γ b d F))) F₀ {q | Real.artanh u ≤ q.1}
              (fun F q => Y F (moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) q)) q₀ 𝒴 := by
  obtain ⟨_, exist⟩ := doubling_half_profile_exists γ b
  filter_upwards [doubling_glued_sheet_immersion γ b hC, doubling_glued_ne_zero γ b hC, forceShift_continuousOn γ b, referenceLift_continuousOn γ b, eventually_normalized_geometry γ b (B := 1 / ρ) (by positivity) 0,
    eventually_matched_centres γ b, exist, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d imm nz cs cl ⟨_, geo⟩ cen exist hd hd1
  change 0 < d at hd
  intro u R
  obtain ⟨hu, hu1, imm⟩ := imm
  refine ⟨hu, hu1, fun z₀ hz₀ => ?_⟩
  intro τ c mv F₀ hF₀ r q₀ hq₀
  have hπ : 2 * ρ < Real.pi := by linarith [Real.pi_gt_three]
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  have h0 : ‖(0 : IndependentDoublingForces γ b)‖ ≤ d ^ 2 := by rw [norm_zero]; positivity
  have R0 : 0 < R := mul_pos (by norm_num) (Real.sqrt_pos.mpr (referenceWaist_pos (γ := γ) (b := b) d))
  set Δ := forceShift γ b d F₀ with hΔ
  set μ := heightDilation τ Δ with hμ
  let Φ := moveMap ρ τ c Δ μ
  have sm : SmallMove ρ τ c Δ μ := mv.small F₀ hF₀'
  -- the sheet of the force `0`
  let B := doublingSheetBase γ b hd hd1.le 1 0
  let m₀ : SheetMarks γ b d := doublingSheetMarks z₀ (fun _ => ρ) (ContinuousLinearEquiv.refl ℝ _)
  have g3 : 4 * B.R * (1 / ρ) ≤ 1 := by
    have h := (geo 0 h0).2.2
    simp only [pow_zero, mul_one] at h
    exact h
  have hole (j) : sheetHole (β := b) B.R m₀.tF j ≤ ρ / 2 := by
    have h1 := m₀.hole_le B j
    rw [mul_one_div, div_le_one hρ] at g3
    linarith
  have c₀ := (cen hd 0 h0 z₀ hz₀).1
  have good : m₀.Good B.R (1 / ρ) := ⟨fun j => ((geo 0 h0).1 j).trans_eq (c₀ j).symm, fun j => (congrArg (· + 1) (c₀ j)).trans_lt ((geo 0 h0).2.1 j),
    ⟨fun j => (hole j).trans_lt (half_lt_self hρ), fun _ => hρ1.trans (by norm_num), fun i j ne p hp => lt_of_lt_of_le (show ρ < 2 * ρ by linarith) (mv.apart i j ne p (hp.trans (show ρ ≤ 2 * ρ by linarith))), fun j => (one_div ρ).ge⟩⟩
  have pieces := good.pieces g3
  have clo : q₀ ∈ closure (openSheet (Real.artanh u) τ c (sheetHole (β := b) B.R m₀.tF)) := mem_closure_openSheet pieces hq₀.1 hq₀.2
  have half (F) (hF : F ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2)) (p : ℝ × ℝ) (hp : Real.artanh u ≤ p.1) : Real.artanh u ≤ (moveMap ρ τ c (forceShift γ b d F) (heightDilation τ (forceShift γ b d F)) p).1 :=
    ((mv.small F (mem_closedBall_zero_iff.mp hF)).half_plane hρ (mv.edge F (mem_closedBall_zero_iff.mp hF)) p).mpr hp
  -- the holes of the force `F₀`
  have dist (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F₀) (j) (p : ℝ × ℝ) :
      let A := ForceBallField.referenceData γ b d z
      (sheetTau (β := b) (matchedHeights A) j = τ j + (Δ j).1) ∧
      (holeDist (sheetTau (β := b) (matchedHeights A) j) (mixAngle (matchedFullAngles A) (matchedHalfAngles A) j) (Φ p) ≤ R / annulusRadius u (sheetTau (β := b) (matchedHeights A) j) ↔ holeDist (τ j) (c j) p ≤ R / annulusRadius u (τ j)) := by
    intro A
    have M := matched_marks A
    have M' := forceShift_marks hz₀ hz (matched_marks (referenceData γ b d z₀))
    have e1 : sheetTau (β := b) (matchedHeights A) j = τ j + (Δ j).1 := (M.height j).trans (M'.height j).symm
    have e2 := (M.angle j).trans (M'.angle j).symm
    refine ⟨e1, ?_⟩
    rw [holeDist_congr_angle e2, e1]
    have e3 : (1 + μ j) * (R / annulusRadius u (τ j)) = R / annulusRadius u (τ j + (Δ j).1) := heightDilation_hole τ Δ j d R
    rw [← e3]
    exact sm.outside hρ hπ mv.apart (mv.pos F₀ hF₀') (mv.lt F₀ hF₀') j ((hole j).trans (by linarith)) p
  have cΦ : Continuous Φ := (moveMap_contDiff_point hρ hπ τ c Δ μ).continuous
  have cloF (z : AdmissibleCriticalDoublingCoordinates γ b d) (hz : z.val = input γ b (branchRadius γ b) d F₀) : let A := ForceBallField.referenceData γ b d z
      Φ q₀ ∈ closure (openSheet (Real.artanh u) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) fun j => R / annulusRadius u (sheetTau (β := b) (matchedHeights A) j)) := by
    intro A
    refine map_mem_closure cΦ clo fun p hp => ⟨?_, fun j => ?_⟩
    · have h1 := sm.edge_lower hρ (mv.edge F₀ hF₀') p
      have h2 : Real.artanh u < p.1 := hp.1
      change |(Φ p).1 - p.1| ≤ 1 / 2 * |p.1 - Real.artanh u| at h1
      rw [abs_of_pos (sub_pos.mpr h2)] at h1
      linarith [(abs_le.mp h1).1]
    · exact lt_of_not_ge fun h => (hp.2 j).not_ge ((dist z hz j p).2.mp h)
  obtain ⟨z, hz, -⟩ := exist F₀ hF₀'
  have L := referenceLift_isLift γ b hz
  have big (j) : R ≤ ‖centreFlat u (centreEquiv γ b j) (referenceLift γ b d F₀, Φ q₀)‖ := by
    have l0 := annulusRadius_pos hu hu1 (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j)
    rw [← matched_coord L j (Φ q₀), norm_centreCoord l0]
    have cl' : IsClosed {p : ℝ × ℝ | R / annulusRadius u (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j) ≤ holeDist (sheetTau (β := b) (matchedHeights (referenceData γ b d z)) j) (mixAngle (matchedFullAngles (referenceData γ b d z)) (matchedHalfAngles (referenceData γ b d z)) j) p} :=
      isClosed_le continuous_const (continuous_holeDist _ _)
    have h1 := closure_minimal (fun p hp => (hp.2 j).le) cl' (cloF z hz)
    rwa [mem_ofPred_eq, div_le_iff₀' l0] at h1
  obtain ⟨𝒳, s1, s2, eq⟩ := imm F₀ hF₀ r (Φ q₀) (half F₀ hF₀ q₀ hq₀.1) (fun e => by
    have := big ((centreEquiv γ b).symm e)
    rw [Equiv.apply_symm_apply] at this
    exact lt_of_lt_of_le (show 3 / 4 * R < R by linarith) this) cloF
  let M : ((Fin γ ⊕ Fin b → ℝ × ℝ) × (Fin γ ⊕ Fin b → ℝ)) × ℝ × ℝ → ℝ × ℝ := fun x => moveMap ρ τ c x.1.1 x.1.2 x.2
  refine ⟨fun x => 𝒳 (x.1.1, M (x.1.2, x.2)), fun Y hY => ?_⟩
  have loc : IsLocalChart (𝓝[closedBall 0 (d ^ 2)] F₀) (referenceLift γ b d) F₀ {q | Real.artanh u ≤ q.1} Y (Φ q₀) 𝒳 := by
    have ev : ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, Φ q₀), Y y.1 y.2 = 𝒳 (referenceLift γ b d y.1, y.2) := by
      filter_upwards [eq, eventually_mem_nhdsWithin] with y h1 hy
      obtain ⟨z, hz, r₃, h, a, α, K, K', B, gap, P, v, ZF, ZH, dF, dH, gF, gH, e⟩ := hY y.1 hy.1
      rw [e]
      exact h1 z hz r₃ h a α K K' B gap P v dF dH ZF ZH gF gH
    refine ⟨s1.of_le (by norm_num), s2, ?_, by rwa [← nhdsWithin_prod_eq]⟩
    have e0 : Y F₀ (Φ q₀) = 𝒳 (referenceLift γ b d F₀, Φ q₀) := ev.self_of_nhdsWithin (show (F₀, Φ q₀) ∈ _ from ⟨hF₀, half F₀ hF₀ q₀ hq₀.1⟩)
    rw [← e0]
    refine (articleAuxiliaryRadialOmegaAmbient_contDiffAt _ ?_).of_le (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨z, hz, r₃, h, a, α, K, K', B, gap, P, v, ZF, ZH, dF, dH, gF, gH, e⟩ := hY F₀ hF₀
    rw [e]
    exact nz hu hu1 F₀ hF₀' z hz r r₃ h a B gap P v ZF ZH gF gH _ (half F₀ hF₀ q₀ hq₀.1) big
  have mc : ContDiffAt ℝ 3 M ((Δ, μ), q₀) := ((moveMap_contDiff hρ hπ τ c).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  exact IsLocalChart.move (N := fun F => (forceShift γ b d F, heightDilation τ (forceShift γ b d F))) (M := M) loc mc (cs τ F₀ hF₀)
    (by filter_upwards [self_mem_nhdsWithin] with F hF q hq using half F hF q hq) one_half_pos sm.lower
end


end Steklov.Realization.Analytic

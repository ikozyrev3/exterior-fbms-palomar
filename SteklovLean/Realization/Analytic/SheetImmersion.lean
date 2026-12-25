module

public import SteklovLean.Realization.Analytic.GluedForce
public import SteklovLean.Realization.Analytic.MatchedOperator

@[expose] public section

/-! **lem:continuity: the charts of the sheets are immersions up to the boundary.** The leading coefficients of the operator are the entries of the inverse metric, so a comparison of the operators of two charts bounds the
metric determinant of the second from below. For a sheet compared with the catenoid this gives `λ⁴ ≤ (1 + ε)² det g` at all points of the open sheet, and by continuity also on the closed sheet. -/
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

/-- `R² g^{vv} ≤ k` and `R² g^{φφ} ≤ k` bound the determinant from below. -/
theorem gdet_lower (a : Entry → ℝ) {R k : ℝ} (hg : 0 < gdet a) (h1 : R ^ 2 * i11 a ≤ k) (h2 : R ^ 2 * i22 a ≤ k) : R ^ 4 ≤ k ^ 2 * gdet a := by
  have sq (i : Fin 5) : 0 ≤ dot a i i := by unfold dot; nlinarith [mul_self_nonneg (a (.inl (0, i))), mul_self_nonneg (a (.inl (1, i))), mul_self_nonneg (a (.inl (2, i)))]
  have e : gdet a ≤ dot a 0 0 * dot a 1 1 := by unfold gdet; nlinarith [mul_self_nonneg (dot a 0 1)]
  unfold i11 at h1
  unfold i22 at h2
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hg] at h1 h2
  have h := mul_le_mul h1 h2 (mul_nonneg (sq_nonneg R) (sq 0)) ((mul_nonneg (sq_nonneg R) (sq 1)).trans h1)
  have h' := mul_le_mul_of_nonneg_left e (show 0 ≤ R ^ 4 by positivity)
  refine le_of_mul_le_mul_right ?_ hg
  calc R ^ 4 * gdet a ≤ R ^ 4 * (dot a 0 0 * dot a 1 1) := h'
    _ = R ^ 2 * dot a 1 1 * (R ^ 2 * dot a 0 0) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- **A comparison of the operators bounds the metric determinant of the second chart from below.** -/
theorem ChartComparison.gdet_lower {α R e K : ℝ} {D : Set (ℝ × ℝ)} {Y Y' : ℝ × ℝ → ExteriorAmbient} (h : ChartComparison α R e D Y Y') {p : ℝ × ℝ} (hp : p ∈ D)
    (h1 : R ^ 2 * i11 (entries (jetOf Y) 0 p) ≤ K) (h2 : R ^ 2 * i22 (entries (jetOf Y) 0 p) ≤ K) : R ^ 4 ≤ (K + e) ^ 2 * gdet (entries (jetOf Y') 0 p) := by
  obtain ⟨-, -, a3, a4, a5⟩ := h
  have w0 (Z : ℝ × ℝ → ExteriorAmbient) : scalarJet (fun q => articleAuxiliaryRadialOmegaAmbient (Z q)) 0 p ≠ 0 := by
    have : scalarJet (fun q => articleAuxiliaryRadialOmegaAmbient (Z q)) 0 p = articleAuxiliaryRadialOmegaAmbient (Z p) := by simp [scalarJet, jetOf, scalarEmb]
    rw [this]
    exact (articleAuxiliaryRadialOmegaProfile_pos _).ne'
  -- the operator on a second derivative
  have test (m : Fin 6) := ((a5 1 (fun j _ => if j = m then 1 else 0) zero_le_one fun j => by
    refine ⟨fun _ _ => by split <;> simp, fun x _ y _ => ?_⟩
    rw [sub_self, abs_zero, one_mul]
    exact hd_nonneg α x y).1).bound p hp
  have c3 (Z : ℝ × ℝ → ExteriorAmbient) : conjJacobi (entries (jetOf Z) (scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (Z q)) p) (fun j => if j = (3 : Fin 6) then 1 else 0) = i11 (entries (jetOf Z) 0 p) := by
    rw [conjJacobi_eq]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change _ * (i11 (entries (jetOf Z) 0 p) * (_)⁻¹) = _
    rw [mul_comm (i11 _), ← mul_assoc]
    change scalarJet (fun q => articleAuxiliaryRadialOmegaAmbient (Z q)) 0 p * (scalarJet (fun q => articleAuxiliaryRadialOmegaAmbient (Z q)) 0 p)⁻¹ * _ = _
    rw [mul_inv_cancel₀ (w0 Z), one_mul]
  have c5 (Z : ℝ × ℝ → ExteriorAmbient) : conjJacobi (entries (jetOf Z) (scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (Z q)) p) (fun j => if j = (5 : Fin 6) then 1 else 0) = i22 (entries (jetOf Z) 0 p) := by
    rw [conjJacobi_eq]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change _ * (i22 (entries (jetOf Z) 0 p) * (_)⁻¹) = _
    rw [mul_comm (i22 _), ← mul_assoc]
    change scalarJet (fun q => articleAuxiliaryRadialOmegaAmbient (Z q)) 0 p * (scalarJet (fun q => articleAuxiliaryRadialOmegaAmbient (Z q)) 0 p)⁻¹ * _ = _
    rw [mul_inv_cancel₀ (w0 Z), one_mul]
  have t3 := (abs_le.mp (test 3)).1
  have t5 := (abs_le.mp (test 5)).1
  rw [c3, c3] at t3
  rw [c5, c5] at t5
  exact Analytic.gdet_lower _ (a3 p hp) (by linarith) (by linarith)

/-- The metric of a patch of the catenoid is conformal. -/
theorem patch_dot {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ r : ℝ) (v : ℝ × ℝ) (hd : DifferentiableAt ℝ (fun v => (patchPhase c t θ r v).1) v) :
    dot (entries (jetOf fun v => (patchPhase c t θ r v).1) 0 v) 0 0 = (r * annulusRadius c (t + r * v.1)) ^ 2 ∧
      dot (entries (jetOf fun v => (patchPhase c t θ r v).1) 0 v) 1 1 = (r * annulusRadius c (t + r * v.1)) ^ 2 := by
  let T := t + r * v.1
  let Θ := θ + r * v.2
  have d1 : fderiv ℝ (fun v => (patchPhase c t θ r v).1) v (1, 0) = r • annulusTimeVector c T Θ := by
    have a := hd.hasFDerivAt.comp_hasDerivAt_of_eq v.1 ((hasDerivAt_id v.1).prodMk (hasDerivAt_const v.1 v.2)) rfl
    have b : HasDerivAt (fun s => annulusPosition c (t + r * s) Θ) (r • annulusTimeVector c T Θ) v.1 :=
      (annulus_time_derivative c T Θ).scomp_of_eq (h := fun s => t + r * s) v.1 (by simpa using ((hasDerivAt_id v.1).const_mul r).const_add t) rfl
    exact a.unique b
  have d2 : fderiv ℝ (fun v => (patchPhase c t θ r v).1) v (0, 1) = r • annulusAngleVector c T Θ := by
    have a := hd.hasFDerivAt.comp_hasDerivAt_of_eq v.2 ((hasDerivAt_const v.2 v.1).prodMk (hasDerivAt_id v.2)) rfl
    have b : HasDerivAt (fun s => annulusPosition c T (θ + r * s)) (r • annulusAngleVector c T Θ) v.2 :=
      (annulus_angle_derivative c T Θ).scomp_of_eq (h := fun s => θ + r * s) v.2 (by simpa using ((hasDerivAt_id v.2).const_mul r).const_add θ) rfl
    exact a.unique b
  have m1 := annulus_time_metric hc hc1 T Θ
  have m2 := annulus_angle_metric hc hc1 T Θ
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at m1 m2
  simp only [dot, entries, Sum.elim_inl, jetOf]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, d1, d2, PiLp.smul_apply, smul_eq_mul]
  generalize annulusRadius c (t + r * v.1) = l at *
  generalize annulusTimeVector c T Θ = a at *
  generalize annulusAngleVector c T Θ = b at *
  change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = l ^ 2 at m1
  change b 0 * b 0 + b 1 * b 1 + b 2 * b 2 = l ^ 2 at m2
  exact ⟨by linear_combination r ^ 2 * m1, by linear_combination r ^ 2 * m2⟩

/-- **The metric determinant of a sheet compared with the catenoid**: `λ⁴ ≤ (1 + ε)² det g` on the open sheet. -/
theorem sheet_gdet_lower {ι : Type*} [Finite ι] {α δ a K ε c : ℝ} {τ θ Sh : ι → ℝ} {ρ : ℝ × ℝ → ℝ} {X : ℝ × ℝ → ExteriorAmbient} (hc : 0 < c) (hc1 : c < 1) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h : SheetChartComparison α δ a τ θ Sh (annulusRadius c) ρ K ε (fun p => annulusPosition c p.1 p.2) X) {p : ℝ × ℝ} (hp : p ∈ openSheet a τ θ Sh) :
    annulusRadius c p.1 ^ 4 ≤ (1 + ε) ^ 2 * gdet (entries (jetOf X) 0 p) := by
  obtain ⟨r, hr, -, cmp⟩ := h p hp
  have r0 : 0 < r := hr.1
  have l0 := annulusRadius_pos hc hc1 p.1
  have op : IsOpen (openSheet a τ θ Sh) := by
    have : openSheet a τ θ Sh = {p | a < p.1} ∩ ⋂ j, {p | Sh j < holeDist (τ j) (θ j) p} := by ext; simp [openSheet]
    rw [this]
    refine (isOpen_lt continuous_const continuous_fst).inter (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_)
    exact holeDist_continuous.comp (f := fun q : ℝ × ℝ => ((τ j, θ j), q)) (by fun_prop)
  have c0 : ContinuousAt (patchPoint p.1 p.2 r) 0 := by unfold patchPoint; fun_prop
  have p0 : patchPoint p.1 p.2 r 0 = p := by simp [patchPoint]
  obtain ⟨s, hs, sub⟩ := Metric.mem_nhds_iff.mp (c0.preimage_mem_nhds (by rw [p0]; exact op.mem_nhds hp))
  have cmp := cmp (ball 0 (min s 1)) isOpen_ball (convex_ball _ _) (ball_subset_ball (min_le_right _ _)) fun v hv => sub (ball_subset_ball (min_le_left _ _) hv)
  have m0 : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) (min s 1) := mem_ball_self (by positivity)
  have df : DifferentiableAt ℝ (fun v => (patchPhase c p.1 p.2 r v).1) 0 := by
    obtain ⟨p1, -⟩ := annulusVectors_contDiff c
    exact ((p1.comp (by unfold patchPoint; fun_prop : ContDiff ℝ ∞ (patchPoint p.1 p.2 r))).differentiable (by simp)).differentiableAt
  obtain ⟨d0, d1⟩ := patch_dot hc hc1 p.1 p.2 r 0 df
  have dg := patch_det hc hc1 p.1 p.2 r 0 0 df
  simp only [Prod.fst_zero, mul_zero, add_zero] at d0 d1 dg
  have rl : 0 < r * annulusRadius c p.1 := by positivity
  have low := ChartComparison.gdet_lower (K := 1) cmp m0
    (by change _ * (dot (entries (jetOf fun v => (patchPhase c p.1 p.2 r v).1) 0 0) 1 1 * (gdet (entries (jetOf fun v => (patchPhase c p.1 p.2 r v).1) 0 0))⁻¹) ≤ 1
        rw [d1, dg]; exact le_of_eq (by field_simp))
    (by change _ * (dot (entries (jetOf fun v => (patchPhase c p.1 p.2 r v).1) 0 0) 0 0 * (gdet (entries (jetOf fun v => (patchPhase c p.1 p.2 r v).1) 0 0))⁻¹) ≤ 1
        rw [d0, dg]; exact le_of_eq (by field_simp))
  have g : gdet (entries (jetOf fun v => X (patchPoint p.1 p.2 r v)) 0 0) = r ^ 4 * gdet (entries (jetOf X) 0 p) := by
    have o0 : jetOrder (0 : Fin 5).succ = 1 := rfl
    have o1 : jetOrder (1 : Fin 5).succ = 1 := rfl
    simp only [gdet, dot, entries, Sum.elim_inl, jetOf_patch, o0, o1, p0]
    ring
  rw [g] at low
  have ex : ε * Real.exp (-δ * p.1) ≤ ε := mul_le_of_le_one_right hε (Real.exp_le_one_iff.mpr (by nlinarith [ha.trans hp.1.le]))
  have dp : 0 ≤ gdet (entries (jetOf X) 0 p) := by
    have := cmp.2.2.1 0 m0
    change 0 < gdet (entries (jetOf fun v => X (patchPoint p.1 p.2 r v)) 0 0) at this
    rw [g] at this
    exact (pos_of_mul_pos_right this (by positivity)).le
  have k : (1 + ε * Real.exp (-δ * p.1)) ^ 2 ≤ (1 + ε) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine le_of_mul_le_mul_left ?_ (show 0 < r ^ 4 by positivity)
  calc r ^ 4 * annulusRadius c p.1 ^ 4 = (annulusRadius c p.1 * r) ^ 4 := by ring
    _ ≤ (1 + ε * Real.exp (-δ * p.1)) ^ 2 * (r ^ 4 * gdet (entries (jetOf X) 0 p)) := low
    _ ≤ (1 + ε) ^ 2 * (r ^ 4 * gdet (entries (jetOf X) 0 p)) := mul_le_mul_of_nonneg_right k (by positivity)
    _ = _ := by ring

/-- The metric determinant is continuous. -/
theorem gdet_continuousAt {Z : ℝ × ℝ → ExteriorAmbient} {q₀ : ℝ × ℝ} (hZ : ContDiffAt ℝ 2 Z q₀) : ContinuousAt (fun q => gdet (entries (jetOf Z) 0 q)) q₀ := by
  have c1 : ContinuousAt (fderiv ℝ Z) q₀ := (hZ.fderiv_right (m := 1) (by norm_num)).continuousAt
  have c (v : ℝ × ℝ) (k : Fin 3) : ContinuousAt (fun q => (fderiv ℝ Z q v) k) q₀ :=
    (PiLp.continuous_apply 2 _ k).continuousAt.comp (f := fun q => fderiv ℝ Z q v) (c1.clm_apply continuousAt_const)
  have d (i j : Fin 5) (hi : ∀ k, ContinuousAt (fun q => jetOf Z k i.succ q) q₀) (hj : ∀ k, ContinuousAt (fun q => jetOf Z k j.succ q) q₀) : ContinuousAt (fun q => dot (entries (jetOf Z) 0 q) i j) q₀ := by
    unfold dot
    exact (((hi 0).mul (hj 0)).add ((hi 1).mul (hj 1))).add ((hi 2).mul (hj 2))
  have h0 (k) : ContinuousAt (fun q => jetOf Z k (0 : Fin 5).succ q) q₀ := c (1, 0) k
  have h1 (k) : ContinuousAt (fun q => jetOf Z k (1 : Fin 5).succ q) q₀ := c (0, 1) k
  unfold gdet
  exact ((d 0 0 h0 h0).mul (d 1 1 h1 h1)).sub ((d 0 1 h0 h1).mul (d 0 1 h0 h1))

/-- **The chart of a sheet is an immersion up to the boundary.** `Z` is a smooth function which has the values of the chart `X` near `q₀` on the open sheet, and `q₀` is a point of its closure. -/
theorem sheet_immersion {ι : Type*} [Finite ι] {α δ a K ε c : ℝ} {τ θ Sh : ι → ℝ} {ρ : ℝ × ℝ → ℝ} {X Z : ℝ × ℝ → ExteriorAmbient} (hc : 0 < c) (hc1 : c < 1) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h : SheetChartComparison α δ a τ θ Sh (annulusRadius c) ρ K ε (fun p => annulusPosition c p.1 p.2) X) {q₀ : ℝ × ℝ} (hq : q₀ ∈ closure (openSheet a τ θ Sh)) (hZ : ContDiffAt ℝ 2 Z q₀)
    (eq : ∀ᶠ q in 𝓝[openSheet a τ θ Sh] q₀, X q = Z q) : 0 < gdet (entries (jetOf Z) 0 q₀) := by
  have : NeBot (𝓝[openSheet a τ θ Sh] q₀) := mem_closure_iff_nhdsWithin_neBot.mp hq
  have op : IsOpen (openSheet a τ θ Sh) := by
    have : openSheet a τ θ Sh = {p | a < p.1} ∩ ⋂ j, {p | Sh j < holeDist (τ j) (θ j) p} := by ext; simp [openSheet]
    rw [this]
    refine (isOpen_lt continuous_const continuous_fst).inter (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ?_)
    exact holeDist_continuous.comp (f := fun q : ℝ × ℝ => ((τ j, θ j), q)) (by fun_prop)
  have cl : ContinuousAt (fun q : ℝ × ℝ => annulusRadius c q.1 ^ 4) q₀ := ((continuous_const.mul (Real.continuous_cosh.comp continuous_fst)).pow 4).continuousAt
  have le : annulusRadius c q₀.1 ^ 4 ≤ (1 + ε) ^ 2 * gdet (entries (jetOf Z) 0 q₀) := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[openSheet a τ θ Sh] q₀) (cl.tendsto.mono_left nhdsWithin_le_nhds) (((gdet_continuousAt hZ).tendsto.mono_left nhdsWithin_le_nhds).const_mul ((1 + ε) ^ 2)) ?_
    filter_upwards [eventually_eventually_nhdsWithin.mpr eq, eventually_mem_nhdsWithin] with q h1 h2
    rw [op.nhdsWithin_eq h2] at h1
    have h1 : X =ᶠ[𝓝 q] Z := h1
    have g := sheet_gdet_lower hc hc1 ha hδ hε h h2
    have e : gdet (entries (jetOf X) 0 q) = gdet (entries (jetOf Z) 0 q) := by
      have k (i : Fin 5) (hi : i = 0 ∨ i = 1) (j : Fin 3) : jetOf X j i.succ q = jetOf Z j i.succ q := by
        rcases hi with rfl | rfl
        · change (fderiv ℝ X q (1, 0)) j = (fderiv ℝ Z q (1, 0)) j
          rw [h1.fderiv_eq]
        · change (fderiv ℝ X q (0, 1)) j = (fderiv ℝ Z q (0, 1)) j
          rw [h1.fderiv_eq]
      simp only [gdet, dot, entries, Sum.elim_inl, k 0 (.inl rfl), k 1 (.inr rfl)]
    rwa [e] at g
  exact pos_of_mul_pos_right ((pow_pos (annulusRadius_pos hc hc1 _) 4).trans_le le) (by positivity)

theorem ChartPiece.mono' {σ ε ε' a c t θ l R : ℝ} {O : ℝ × ℝ → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} (h : ChartPiece σ ε a c t θ l R O Z) (he : ε ≤ ε') : ChartPiece σ ε' a c t θ l R O Z :=
  ⟨h.overlap, fun α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 => (h.patches α s z₀ D p1 p2 p3 p4 p5 p6 p7 p8 p9 p10).mono he⟩

/-- **The glued sheets of the doubling and the force, with the immersion property.** As `doubling_glued_sheet_and_force`; if moreover `q₀` is a limit of points of the open sheet of the force `F₀`, then `𝒳 (referenceLift F₀, ·)` is an
immersion at `q₀`. -/
theorem doubling_glued_sheet_immersion (γ b : ℕ) [NeZero γ] [NeZero b] {C : ℝ} (hC : 0 < C) : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ∃ (hu : 0 < u) (hu1 : u < 1), ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ (r : Bool) (q₀ : ℝ × ℝ), Real.artanh u ≤ q₀.1 →
      (∀ e, 3 / 4 * (5 / 2 * Real.sqrt τ) < ‖centreFlat u e (referenceLift γ b d F₀, q₀)‖) →
      (∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F₀ → let A := ForceBallField.referenceData γ b d z
        q₀ ∈ closure (openSheet (Real.artanh u) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) fun j => 5 / 2 * Real.sqrt τ / annulusRadius u (sheetTau (β := b) (matchedHeights A) j))) →
      ∃ 𝒳 : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ 6 𝒳 (referenceLift γ b d F₀, q₀) ∧
        0 < gdet (entries (jetOf fun q => 𝒳 (referenceLift γ b d F₀, q)) 0 q₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, q₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 →
            let A := ForceBallField.referenceData γ b d z
            ∀ (r₃ : ℝ) (h : fullGraphs A τ d) (a : collarAtlas A τ d r₃) (α K K' : ℝ) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ),
              (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) → (∀ j, forcedHalfData A τ d α K' j (P j) (v j)) → ∀ (ZF : Fin γ → ℂ → ExteriorAmbient) (ZH : Fin b → ℂ → ExteriorAmbient),
              (∀ j, IsFullCollarGraph hu hu1 h (residue γ j) (B (residue γ j)) (gap (residue γ j)) (endSign r) C (ZF j)) →
              (∀ j, IsHalfCollarGraph a (residue b j) (P (residue b j)) (v (residue b j)) (endSign r) C (ZH j)) →
              gluedChart (5 / 2 * Real.sqrt τ) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) (fun j => annulusRadius u (sheetTau (β := b) (matchedHeights A) j))
                (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim ZF ZH) y.2 = 𝒳 (referenceLift γ b d y.1, y.2) := by
  obtain ⟨r₃, Kf, Kh, _, _, -, -, -, -, -, glue⟩ := matched_doubling_pregluing γ b (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C₁, hC₁, chF⟩ := full_collar_chart_explicit γ b (α₀ := 1 / 2) (K₀ := Kf) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, chH⟩ := half_collar_chart_family_explicit (matched_doublingFamily γ b) (α₀ := 1 / 2) (K₀ := Kh) (r₃ := r₃) (by norm_num) (by norm_num)
  let C' := max C (max C₁ C₂)
  have hC' : 0 < C' := lt_max_of_lt_left hC
  obtain ⟨C₃, hC₃, cmp⟩ := doubling_chart_comparison γ b (α := 0) (δ := 0) (C₁ := C') le_rfl zero_le_one le_rfl zero_lt_one hC'.le
  filter_upwards [glue, chF, chH, cmp, doubling_glued_sheet_and_force γ b hC', self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d glue chF chH cmp main hd hd1
  change 0 < d at hd
  intro τ u
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  obtain ⟨hu, hu1, main⟩ := main
  refine ⟨hu, hu1, fun F₀ hF₀ r q₀ hq₀ away clo => ?_⟩
  obtain ⟨𝒳, h𝒳, eq⟩ := main F₀ hF₀ r q₀ hq₀ away
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  have hsign : |endSign r| = 1 := by cases r <;> simp [endSign]
  refine ⟨𝒳, h𝒳, ?_, ?_⟩
  · -- charts for the force `F₀` with the estimate of the operator
    obtain ⟨z, hz, -, h, a, B, gap, P, v, -, dF, dH, -⟩ := glue F₀ hF₀'
    obtain ⟨_, _, chF⟩ := chF F₀ hF₀' z hz
    choose _ ZF f1 _ _ f4 using fun j : Fin γ => chF h (residue γ j) (B _) (gap _) (dF (residue γ j)) (endSign r) hsign
    choose ZH g1 _ _ g4 using fun j : Fin b => chH _ _ ⟨⟨F₀, z, hF₀', hz, rfl⟩, rfl⟩ a (residue b j) (P _) (v _) (dH (residue b j)) (endSign r) hsign
    let A := ForceBallField.referenceData γ b d z
    have di : 1 ≤ d⁻¹ ^ 10 := one_le_pow₀ ((one_le_inv₀ hd).mpr (by linarith))
    have el : annulusRadius u (Real.artanh u) = u := annulusRadius_boundary hu hu1
    obtain ⟨-, cmp⟩ := cmp F₀ hF₀' z hz (sideSheet (endSign r)) (centreEquiv γ b) _ _ (matched_marks A)
    have cmp := cmp (Sum.elim ZF ZH) (by
      rintro (j | j)
      · exact (f4 j).mono' (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
      · change ChartPiece _ _ _ _ _ _ (annulusRadius u (Real.artanh u)) _ _ _
        rw [el]
        refine (g4 j).mono' (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) ?_ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hC'.le)
        exact le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) di) 1 (fun _ => 0) one_pos fun p _ => ⟨zero_le_one, fun j => by rw [one_mul]; exact Real.sqrt_nonneg _⟩
    have sl : ContDiffAt ℝ 2 (fun q => 𝒳 (referenceLift γ b d F₀, q)) q₀ :=
      ContDiffAt.comp q₀ (g := 𝒳) (f := fun q => (referenceLift γ b d F₀, q)) (h𝒳.of_le (by norm_num)) (contDiffAt_const.prodMk contDiffAt_id)
    refine sheet_immersion hu hu1 (Real.artanh_nonneg hu.le) le_rfl (by positivity) cmp (clo z hz) sl ?_
    have t : Tendsto (fun q : ℝ × ℝ => (F₀, q)) (𝓝[openSheet (Real.artanh u) (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A)) fun j => 5 / 2 * Real.sqrt τ / annulusRadius u (sheetTau (β := b) (matchedHeights A) j)] q₀)
        (𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, q₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (((by fun_prop : Continuous fun q : ℝ × ℝ => (F₀, q)).tendsto q₀).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [eventually_mem_nhdsWithin] with q hq
      exact ⟨hF₀, hq.1.le⟩
    filter_upwards [t.eventually eq] with q h1
    exact h1 z hz r₃ h a _ _ _ B gap P v dF dH ZF ZH (fun j => (f1 j).mono ht.le ((le_max_left _ _).trans (le_max_right _ _))) fun j => (g1 j).mono ht.le ((le_max_right _ _).trans (le_max_right _ _))
  · filter_upwards [eq] with y h1 z hz
    intro A r₃ h a α K K' B gap P v dF dH ZF ZH gF gH
    exact h1 z hz r₃ h a α K K' B gap P v dF dH ZF ZH (fun j => (gF j).mono ht.le (le_max_left _ _)) fun j => (gH j).mono ht.le (le_max_left _ _)


end Steklov.Realization.Analytic

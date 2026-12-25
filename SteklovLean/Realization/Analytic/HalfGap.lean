module

public import SteklovLean.Realization.Analytic.FieldGerm
public import SteklovLean.Realization.Analytic.GapForce

@[expose] public section

/-! **lem:continuity: the half bridges of the doubling and the force.** The middle graph of a half bridge does not depend on the force; its gap function is a function of the lifted
finite data and the point, smooth up to the straight edge. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The point of the middle surface over `x` in the chart of a mark, as an increment of the coordinates at the mark. -/
def halfPoint (r c : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := invFunOn (nativeBoundaryHorizontal c 0) (ball 0 r) x

/-- The middle graph of a half bridge. -/
def halfMiddle (r c : ℝ) (x : ℝ × ℝ) : ℝ := nativeBoundaryChartHeight c 0 (halfPoint r c x)

/-- The gap function of the half bridge `j` as a function of the lifted data and the point. -/
def halfGapLift {U V : Type} [Fintype U] [Fintype V] (r c τ d : ℝ) (j : V) (y : LiftedData U V × ℝ × ℝ) : ℝ :=
  fullBaseDensity (halfMiddle r c) y.2 * (nativeBoundaryVerticalDenom c 0 (halfPoint r c y.2) *
    (τ * liftedField c d (y.1, (Real.artanh c + (halfPoint r c y.2).1, y.1.2.1 j + (halfPoint r c y.2).2))))

theorem nativeBoundaryVerticalDenom_rotate' (c θ : ℝ) : nativeBoundaryVerticalDenom c θ = nativeBoundaryVerticalDenom c 0 := by
  funext w
  simp only [nativeBoundaryVerticalDenom, articleActualAnnulusChart_rotate, zero_add]

/-- **The smooth inverse of the chart of a mark**, on one ball for all small `d`. -/
theorem exists_halfPoint : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1 / 2 → let c := realizationCriticalParameter d
    InjOn (nativeBoundaryHorizontal c 0) (ball 0 r) ∧ ∀ x : ℝ × ℝ, ‖x‖ < δ → ‖halfPoint r c x‖ ≤ 4 * ‖x‖ ∧ halfPoint r c x ∈ ball (0 : ℝ × ℝ) r ∧ nativeBoundaryHorizontal c 0 (halfPoint r c x) = x ∧
      (0 ≤ x.1 → 0 ≤ (halfPoint r c x).1) ∧ ContDiffAt ℝ ∞ (halfPoint r c) x ∧ ContDiffAt ℝ ∞ (halfMiddle r c) x := by
  obtain ⟨r₁, δ₁, h₁, k₁, inv⟩ := criticalBranch_nativeBoundary_uniform_halfDisk_inverse
  obtain ⟨ε₁, e₁, H⟩ := nativeChart_smooth_uniform
  obtain ⟨ε₂, e₂, D⟩ := criticalBranch_native_normalized_displacement 0
  refine ⟨min r₁ (min ε₁ ε₂), by positivity, fun r hr hr' => ⟨min δ₁ (r / 4), by positivity, fun d hd hd1 => ?_⟩⟩
  intro c
  have m1 : r ≤ r₁ := hr'.trans (min_le_left _ _)
  have m2 : r ≤ ε₁ := hr'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have m3 : r ≤ ε₂ := hr'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1
  have hc1 : c ≤ 4 / 5 := by
    have h : c ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
    nlinarith
  have I := inv d hd hd1 0
  rw [Real.Angle.toReal_zero] at I
  have inj : InjOn (nativeBoundaryHorizontal c 0) (ball 0 r) := I.1.mono (ball_subset_ball m1)
  have pt (x : ℝ × ℝ) (hx : ‖x‖ < min δ₁ (r / 4)) : ‖halfPoint r c x‖ ≤ 4 * ‖x‖ ∧ halfPoint r c x ∈ ball (0 : ℝ × ℝ) r ∧ nativeBoundaryHorizontal c 0 (halfPoint r c x) = x ∧ (0 ≤ x.1 → 0 ≤ (halfPoint r c x).1) := by
    obtain ⟨w, ⟨-, w2, w3, -, w5⟩, -⟩ := I.2 x (mem_closedBall_zero_iff.mpr (hx.le.trans (min_le_left _ _)))
    have hw : w ∈ ball (0 : ℝ × ℝ) r := mem_ball_zero_iff.mpr (by linarith [hx.trans_le (min_le_right δ₁ (r / 4))])
    have ex : ∃ w ∈ ball (0 : ℝ × ℝ) r, nativeBoundaryHorizontal c 0 w = x := ⟨w, hw, w2⟩
    have e : halfPoint r c x = w := inj (invFunOn_mem ex) hw ((invFunOn_eq ex).trans w2.symm)
    rw [e]
    exact ⟨w5, hw, w2, w3.mpr⟩
  refine ⟨inj, fun x hx => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := pt x hx
  have hL (w) (hw : w ∈ ball (0 : ℝ × ℝ) r) := by
    have := H c hc hc1 0 w (ball_subset_ball m2 hw)
    rwa [Real.Angle.toReal_zero] at this
  have lip := (D d hd hd1 0).2.1.mono (ball_subset_ball m3)
  rw [Real.Angle.toReal_zero] at lip
  have small : 4 * ‖x‖ < r := by linarith [hx.trans_le (min_le_right δ₁ (r / 4))]
  have ev : ∀ᶠ y in 𝓝 x, ‖y‖ < min δ₁ (r / 4) := (continuous_norm.continuousAt (x := x)).eventually (gt_mem_nhds hx)
  have gr (h : ℝ × ℝ → ℝ) (hh : ∀ w ∈ ball (0 : ℝ × ℝ) r, ContDiffAt ℝ ∞ h w) : ContDiffAt ℝ ∞ (fun x => h (halfPoint r c x)) x :=
    graph_smooth_of_lipschitz (by linarith) (fun w hw => (hL w hw).1) hh lip small (ev.mono fun y hy => ⟨halfPoint r c y, (pt y hy).1, (pt y hy).2.2.1, rfl⟩)
  exact ⟨p1, p2, p3, p4, (gr Prod.fst fun _ _ => contDiffAt_fst).prodMk (gr Prod.snd fun _ _ => contDiffAt_snd), gr _ fun w hw => (hL w hw).2⟩

/-- The area density of a graph over the complex plane is that over the coordinate plane. -/
theorem heightGraphAreaDensity_eq {P : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : DifferentiableAt ℝ P x) : heightGraphAreaDensity (fun z : ℂ => P (z.re, z.im)) ⟨x.1, x.2⟩ = fullBaseDensity P x := by
  have e : HasFDerivAt (fun z : ℂ => P (z.re, z.im)) ((fderiv ℝ P x).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) ⟨x.1, x.2⟩ :=
    HasFDerivAt.comp (g := P) (f := fun z : ℂ => (z.re, z.im)) (⟨x.1, x.2⟩ : ℂ) h.hasFDerivAt Complex.equivRealProdCLM.hasFDerivAt
  unfold heightGraphAreaDensity fullBaseDensity
  rw [e.fderiv]
  have a1 : Complex.equivRealProdCLM (1 : ℂ) = (1, 0) := by simp [Complex.equivRealProdCLM_apply]
  have a2 : Complex.equivRealProdCLM Complex.I = (0, 1) := by simp [Complex.equivRealProdCLM_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, a1, a2]

theorem fullBaseDensity_contDiffAt {P : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : ContDiffAt ℝ ∞ P x) : ContDiffAt ℝ ∞ (fullBaseDensity P) x := by
  have D : ContDiffAt ℝ ∞ (fderiv ℝ P) x := h.fderiv_right (by simp)
  have g (v : ℝ × ℝ) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ P z v) x := D.clm_apply contDiffAt_const
  exact ((contDiffAt_const.add ((g _).pow 2)).add ((g _).pow 2)).sqrt (by positivity)

/-- Densities of graphs that agree on a closed ball agree at all its points. -/
theorem fullBaseDensity_congr {P Q : ℝ × ℝ → ℝ} {s : ℝ} (hs : 0 < s) {x : ℝ × ℝ} (hx : ‖x‖ ≤ s) (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) (e : ∀ y : ℝ × ℝ, ‖y‖ ≤ s → P y = Q y) :
    fullBaseDensity P x = fullBaseDensity Q x := by
  have mx : x ∈ closedBall (0 : ℝ × ℝ) s := mem_closedBall_zero_iff.mpr hx
  have U : UniqueDiffWithinAt ℝ (closedBall (0 : ℝ × ℝ) s) x :=
    uniqueDiffOn_convex (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall (mem_ball_self hs)⟩ x mx
  have : fderiv ℝ P x = fderiv ℝ Q x := by
    rw [← hP.fderivWithin U, ← hQ.fderivWithin U]
    exact fderivWithin_congr (fun y hy => e y (mem_closedBall_zero_iff.mp hy)) (e x hx)
  unfold fullBaseDensity
  rw [this]

/-- **The half bridges of the doubling depend on the force through `referenceLift` only, and smoothly on that.** For small `d` and every force of the ball, the middle graph of every half bridge
is `halfMiddle` on `|x| ≤ 4 √τ`, and its gap function on the collar is `halfGapLift` at the lift, which near every point of the closed half plane coincides there
with a function with six derivatives jointly in the lift and the point on both sides of the edge `x₁ = 0`. -/
theorem doubling_half_bridges_germ (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    (∀ x : ℝ × ℝ, ‖x‖ ≤ 4 * Real.sqrt τ → ContDiffAt ℝ ∞ (halfMiddle r u) x) ∧
    ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ j : ZMod b, let P := referenceLift γ b d F
      (∀ x : ℝ × ℝ, 0 ≤ x.1 → x ≠ 0 → ‖x‖ ≤ 4 * Real.sqrt τ → ∃ G : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ℝ, ContDiffAt ℝ 6 G (P, x) ∧ ∀ᶠ y in 𝓝 (P, x), 0 ≤ y.2.1 → halfGapLift r u τ d j y = G y) ∧
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        ∀ (α K : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData (ForceBallField.referenceData γ b d z) τ d α K j B v →
          (∀ x : ℝ × ℝ, ‖x‖ ≤ 4 * Real.sqrt τ → uncurry B x = halfMiddle r u x) ∧ ∀ x ∈ halfCollar (Real.sqrt τ), gapPlane v x = halfGapLift r u τ d j (P, x) := by
  obtain ⟨r₀, h₀, chart⟩ := exists_halfPoint
  obtain ⟨ε, hε, -, gap⟩ := matched_seam_gap γ b
  let r := min (1 / 2) (min ε r₀)
  have hr : 0 < r := by positivity
  have r1 : r ≤ 1 / 2 := min_le_left _ _
  have r2 : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨δ, hδ, chart⟩ := chart r hr ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, _, _, e, he, hdata⟩ := Classical.choose_spec (estimates γ b)
  have half : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  refine ⟨r, hr, ?_⟩
  filter_upwards [doubling_size_condition γ b (show 0 < min δ (r / 4) by positivity), half, self_mem_nhdsWithin, gap, hdata, he.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num), high_centres one_pos]
    with d size h1 h0 hgap hest hη high
  have d0 : (0 : ℝ) < d := h0
  intro τ u
  have hu : 1 / 2 ≤ u := realizationCriticalParameter_ge_half h1.le
  have u0 : 0 < u := by linarith
  have hu1 : u < 1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨d0, by linarith⟩)).2
  have hcrit : criticality u ≠ 0 := by rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]; exact d0.ne'
  have hτ : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have small : 4 * Real.sqrt τ < min δ (r / 4) := by
    have h := size (Real.artanh u)
    have a0 : 0 < min δ (r / 4) := by positivity
    have a1 : annulusRadius u (Real.artanh u) ≤ 1 := (annulusRadius_boundary u0 hu1).trans_le hu1.le
    change 16 * (5 / 2 * Real.sqrt τ) ≤ _ at h
    nlinarith
  obtain ⟨inj, chart⟩ := chart d d0 h1.le
  have near (x : ℝ × ℝ) (hx : ‖x‖ ≤ 4 * Real.sqrt τ) := chart x (hx.trans_lt (small.trans_le (min_le_left _ _)))
  refine ⟨fun x hx => (near x hx).2.2.2.2.2, fun F hF j => ?_⟩
  intro P
  have dev := (hest F hF).2.1
  have hP (i) : Real.artanh u + 1 < (P.1 i).1 := by
    have o := ((doublingCoordinateDifference_abs_le (input γ b (branchRadius γ b) d F) (regularPolygonDoublingCoordinates γ b)).2.2.2.2.1 i).trans (dev.trans hη.le)
    change |doublingOffset (input γ b (branchRadius γ b) d F) i - 0| ≤ 1 / 2 at o
    rw [sub_zero] at o
    exact (high (realizationCriticalHeight d + doublingOffset (input γ b (branchRadius γ b) d F) i) (abs_le.mpr ⟨by linarith [(abs_le.mp o).1], by linarith [(abs_le.mp o).2]⟩)).1
  obtain ⟨z₀, hz₀⟩ : ∃ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F := (hest F hF).2.2.imp fun _ h => h.1
  -- the point `(artanh u + w₁, φ_j + w₂)` avoids all poles
  have off (w : ℝ × ℝ) (hw : ‖w‖ < r) (i) : OffPole (Real.artanh u + w.1, P.2.1 j + w.2) (P.1 i) := by
    intro e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
    have re := congrArg Complex.re hn
    simp at re
    linarith [hP i, (abs_le.mp ((norm_fst_le w).trans hw.le)).2]
  have off' (w : ℝ × ℝ) (hw : ‖w‖ < r) (w0 : w ≠ 0) (hw1 : 0 ≤ w.1) (k) : Real.artanh u < Real.artanh u + w.1 ∨ ((P.2.1 j + w.2 - P.2.1 k : ℝ) : Real.Angle) ≠ 0 := by
    rcases hw1.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · refine Or.inr fun e => ?_
      have hw2 : |w.2| < r := (norm_snd_le w).trans_lt hw
      by_cases hk : k = j
      · rw [hk, add_sub_cancel_left, Real.Angle.coe_eq_zero_iff] at e
        obtain ⟨n, hn⟩ := e
        have n0 : n = 0 := by
          by_contra hne
          have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
          rw [← hn, zsmul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hw2
          nlinarith [Real.pi_gt_three]
        rw [n0, zero_smul] at hn
        exact w0 (Prod.ext h.symm hn.symm)
      · have L := referenceLift_isLift γ b hz₀
        have s := (hgap F hF z₀ hz₀).1.2 (.inr j) (.inr k) (fun e => hk (Sum.inr_injective e).symm)
        change 6 * ε ≤ |Real.artanh u - Real.artanh u| + angleChord (((ForceBallField.referenceData γ b d z₀).boundaryAngle k : Real.Angle) - ((ForceBallField.referenceData γ b d z₀).boundaryAngle j : Real.Angle)) at s
        rw [L.boundary, L.boundary, sub_self, abs_zero, zero_add] at s
        change 6 * ε ≤ angleChord ((P.2.1 k : Real.Angle) - (P.2.1 j : Real.Angle)) at s
        have a : (P.2.1 k : Real.Angle) - (P.2.1 j : Real.Angle) = (w.2 : Real.Angle) := by
          rw [Real.Angle.coe_sub, Real.Angle.coe_add] at e
          rw [← sub_eq_zero, ← neg_eq_zero, ← e]
          abel
        rw [a] at s
        linarith [angleChord_coe_le_abs w.2]
  refine ⟨fun x hx x0 hs => ?_, fun z hz α K B v hB => ?_⟩
  · obtain ⟨-, p2, p3, p4, p5, p6⟩ := near x hs
    have w0 : halfPoint r u x ≠ 0 := by
      intro e
      have : nativeBoundaryHorizontal u 0 0 = 0 := by
        have := (near 0 (by rw [norm_zero]; positivity))
        have h0 : halfPoint r u 0 = 0 := norm_le_zero_iff.mp (by simpa using this.1)
        rw [← h0]
        exact this.2.2.1.trans h0.symm
      rw [e, this] at p3
      exact x0 p3.symm
    have hw := mem_ball_zero_iff.mp p2
    obtain ⟨G, cG, eG⟩ := liftedField_germ (U := ZMod γ) (V := ZMod b) d u0 hu1 hcrit (P, (Real.artanh u + (halfPoint r u x).1, P.2.1 j + (halfPoint r u x).2)) (by change _ ≤ _ + _; linarith [p4 hx]) hP
      (off _ hw) (off' _ hw w0 (p4 hx))
    have sn : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => halfPoint r u y.2) (P, x) := ContDiffAt.comp (P, x) (g := halfPoint r u) p5 contDiffAt_snd
    have q : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => (y.1, (Real.artanh u + (halfPoint r u y.2).1, y.1.2.1 j + (halfPoint r u y.2).2))) (P, x) :=
      contDiffAt_fst.prodMk ((contDiffAt_const.add sn.fst).prodMk ((by fun_prop : ContDiff ℝ ∞ fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => y.1.2.1 j).contDiffAt.add sn.snd))
    have ne : nativeBoundaryHorizontal u 0 (halfPoint r u x) ≠ 0 := by rw [p3]; exact x0
    have den : ContDiffAt ℝ 6 (fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => nativeBoundaryVerticalDenom u 0 (halfPoint r u y.2)) (P, x) :=
      ContDiffAt.comp (P, x) (g := nativeBoundaryVerticalDenom u 0) (verticalDenom_regular ne) (sn.of_le (by simp))
    have dens : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => fullBaseDensity (halfMiddle r u) y.2) (P, x) :=
      ContDiffAt.comp (P, x) (g := fullBaseDensity (halfMiddle r u)) (fullBaseDensity_contDiffAt p6) contDiffAt_snd
    have ev : ∀ᶠ y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ in 𝓝 (P, x), ‖y.2‖ < min δ (r / 4) :=
      (continuous_snd.norm.continuousAt (x := (P, x))).eventually (gt_mem_nhds (hs.trans_lt small))
    let q' : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ := fun y => (y.1, (Real.artanh u + (halfPoint r u y.2).1, y.1.2.1 j + (halfPoint r u y.2).2))
    refine ⟨fun y => fullBaseDensity (halfMiddle r u) y.2 * (nativeBoundaryVerticalDenom u 0 (halfPoint r u y.2) * (τ * G (q' y))),
      (dens.of_le (by simp)).mul (den.mul (contDiffAt_const.mul ((ContDiffAt.comp (P, x) (g := G) (f := q') cG q).of_le (by simp)))), ?_⟩
    filter_upwards [ev, q.continuousAt.eventually eG] with y h1 h2 h3
    unfold halfGapLift
    rw [h2 (by
      change Real.artanh u ≤ Real.artanh u + (halfPoint r u y.2).1
      linarith [(chart y.2 (lt_of_lt_of_le h1 (min_le_left _ _))).2.2.2.1 h3])]
  · have L := referenceLift_isLift γ b hz
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨⟨-, mg⟩, -⟩, g⟩ := hB
    have key (x w : ℝ × ℝ) (hx : ‖x‖ ≤ 4 * Real.sqrt τ) (hw : ‖w‖ ≤ 4 * ‖x‖) (e : nativeBoundaryHorizontal u (Real.Angle.toReal ((ForceBallField.referenceData γ b d z).boundaryAngle j)) w = x) : w = halfPoint r u x := by
      rw [nativeBoundaryHorizontal_rotate] at e
      exact inj (mem_ball_zero_iff.mpr (by linarith [small.trans_le (min_le_right δ (r / 4))])) (near x hx).2.1 (e.trans (near x hx).2.2.1.symm)
    have mid (x : ℝ × ℝ) (hx : ‖x‖ ≤ 4 * Real.sqrt τ) : uncurry B x = halfMiddle r u x := by
      obtain ⟨w, w1, w2, w3, -⟩ := mg x hx
      rw [nativeBoundaryChartHeight_rotate, key x w hx w1 w2] at w3
      exact w3.symm
    refine ⟨mid, fun x hx => ?_⟩
    obtain ⟨-, w, w1, w2, w3, -, w5⟩ := g x hx
    have xs : ‖x‖ ≤ 4 * Real.sqrt τ := by
      have h := hx.2.2
      unfold articlePregluingRadiusSq at h
      exact max_le (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.2]) (by positivity)) (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg x.1]) (by positivity))
    have ew := key x w xs w2 w3
    have hw : ‖w‖ < r := by linarith [small.trans_le (min_le_right δ (r / 4))]
    have hd : DifferentiableAt ℝ (uncurry B) x := by
      obtain ⟨_, _, _, _, h⟩ := mg x xs
      exact h.differentiableAt (by simp)
    rw [w5, heightGraphAreaDensity_eq hd, fullBaseDensity_congr (by positivity) xs hd ((near x xs).2.2.2.2.2.differentiableAt (by simp)) mid]
    unfold halfGapLift finiteDoublingVerticalHalfGapPullback
    have c1 : Real.artanh u ≤ Real.artanh u + w.1 := by linarith
    rw [dite_eq_left c1]
    simp only [← ew]
    congr 1
    have eD : sphereChartDenom (articleActualAnnulusChart u (Real.Angle.toReal ((ForceBallField.referenceData γ b d z).boundaryAngle j)) 0 (Real.artanh u + w.1) (Real.Angle.toReal ((ForceBallField.referenceData γ b d z).boundaryAngle j) + w.2)) =
        nativeBoundaryVerticalDenom u 0 w := congrFun (nativeBoundaryVerticalDenom_rotate' u _) w
    rw [eD]
    congr 1
    have ang : (((Real.Angle.toReal ((ForceBallField.referenceData γ b d z).boundaryAngle j) + w.2 : ℝ)) : AddCircle (2 * Real.pi)) = ((P.2.1 j + w.2 : ℝ) : AddCircle (2 * Real.pi)) := by
      change ((_ : ℝ) : Real.Angle) = ((_ : ℝ) : Real.Angle)
      rw [Real.Angle.coe_add, Real.Angle.coe_add, Real.Angle.coe_toReal, L.boundary j]
      rfl
    have fe := field_eq_liftedField (d := d) L (z := (Real.artanh u + w.1, P.2.1 j + w.2)) c1 (off w hw)
    rw [StackOuter.cylinderPoint_eq (y := (Real.artanh u + w.1, P.2.1 j + w.2)) c1] at fe
    unfold finiteDoublingBridgeUpperGraph finiteDoublingBridgeLowerGraph finiteDoublingField
    rw [ang, fe]
    ring

/-- **The half bridges of the doubling depend on the force through `referenceLift` only, and smoothly on that.** For small `d` and every force of the ball, the middle graph of every half bridge
is `halfMiddle` on `|x| ≤ 4 √τ`, and its gap function on the collar is `halfGapLift` at the lift, which has six derivatives jointly in the lift and the point up to the edge `x₁ = 0`. -/
theorem doubling_half_bridges_and_force (γ b : ℕ) [NeZero γ] [NeZero b] : ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    (∀ x : ℝ × ℝ, ‖x‖ ≤ 4 * Real.sqrt τ → ContDiffAt ℝ ∞ (halfMiddle r u) x) ∧
    ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 → ∀ j : ZMod b, let P := referenceLift γ b d F
      (∀ x : ℝ × ℝ, 0 ≤ x.1 → x ≠ 0 → ‖x‖ ≤ 4 * Real.sqrt τ → ContDiffWithinAt ℝ 6 (halfGapLift r u τ d j) {y | 0 ≤ y.2.1} (P, x)) ∧
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
        ∀ (α K : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData (ForceBallField.referenceData γ b d z) τ d α K j B v →
          (∀ x : ℝ × ℝ, ‖x‖ ≤ 4 * Real.sqrt τ → uncurry B x = halfMiddle r u x) ∧ ∀ x ∈ halfCollar (Real.sqrt τ), gapPlane v x = halfGapLift r u τ d j (P, x) := by
  obtain ⟨r, hr, h⟩ := doubling_half_bridges_germ γ b
  refine ⟨r, hr, h.mono fun d h => ⟨h.1, fun F hF j => ⟨fun x x1 x0 hx => ?_, (h.2 F hF j).2⟩⟩⟩
  obtain ⟨G, cG, eG⟩ := (h.2 F hF j).1 x x1 x0 hx
  exact cG.contDiffWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.mpr eG) (eG.self_of_nhds x1)


end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Assembly.CutLink
public import SteklovLean.Realization.Assembly.FullCutSheet

@[expose] public section

/-! **The pieces near a full cut.** `RegularCut.link`: the data `RegularCut` of a full cut give `CutLink`. The two sides correspond exactly: `g` is increasing across the cut (`CutCoordinates.outer`), and the distance of the cut point `m x` from the centre is `R e^{x₁}/l` (`fullCutPoint_hole`). -/
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace Steklov.Realization.Nonlinear
open Analytic SteklovLean.Realization.Finite SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Flux
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "Pl" => ℝ × ℝ


/-- **The outer side**: beyond the cut the coordinate change leaves the neck. -/
theorem CutCoordinates.outer {g : Pl → Pl} {s S φ : ℝ} (h : CutCoordinates g s S (0, φ)) (hs : |s| = 1) : ∀ᶠ x in 𝓝 ((0, φ) : Pl), 0 < x.1 → S < s * (g x).1 := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  obtain ⟨ε, h0, hb⟩ := Metric.eventually_nhds_iff_ball.mp (((h.smooth.of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)).eventually (by simp)).and (h.across.and h.cut))
  refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, h0, fun x hx x0 => ?_⟩
  have hx' : |x.1| < ε ∧ |x.2 - φ| < ε := by
    have := mem_ball.mp hx
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero] at this
    exact this
  have mem {t : ℝ} (ht : t ∈ Icc 0 x.1) : ((t, x.2) : Pl) ∈ ball ((0, φ) : Pl) ε := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt ((le_abs_self _).trans_lt hx'.1), hx'.2⟩
  have d {t : ℝ} (ht : t ∈ Icc 0 x.1) : HasDerivAt (fun t : ℝ => s * (g (t, x.2)).1) (s * (fderiv ℝ g (t, x.2) (1, 0)).1) t := by
    have a : HasDerivAt (fun t : ℝ => ((t, x.2) : Pl)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x.2)
    have b := ((hb _ (mem ht)).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t a
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t b).const_mul s
  have mono : StrictMonoOn (fun t : ℝ => s * (g (t, x.2)).1) (Icc 0 x.1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (d ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(d ht').deriv]
    exact (hb _ (mem ht')).2.1
  have k := mono (left_mem_Icc.mpr x0.le) (right_mem_Icc.mpr x0.le) x0
  have c := (hb _ (mem (left_mem_Icc.mpr x0.le))).2.2 rfl
  simp only [c, ← mul_assoc, ss, one_mul] at k
  exact k

/-- The distance of a point of the collar from the centre. -/
theorem fullCutPoint_hole {t θ l R : ℝ} (hl : 0 < l) (hR : 0 < R) (hRl : R ≤ l) {x : Pl} (hx : Real.exp x.1 < 37 / 20) : holeDist t θ (fullCutPoint t θ l R x) = R / l * Real.exp x.1 := by
  have h := norm_centreCoord hl t θ (fullCutPoint t θ l R x)
  rw [centreCoord_fullCutPoint hl hR (by nlinarith), norm_polarPoint hR] at h
  rw [div_mul_eq_mul_div, eq_div_iff hl.ne', mul_comm, ← h]

/-- An immersion is injective near the point. -/
theorem immersion_injOn {E : Pl → ExteriorAmbient} {z : Pl} (h : ContDiffAt ℝ 2 E z) (inj : Injective (fderiv ℝ E z)) : ∃ A ∈ 𝓝 z, InjOn E A := by
  obtain ⟨L, -, left⟩ := exists_left_inverse h inj
  exact ⟨_, left, fun a ha b hb e => ((show L (E a) = a from ha).symm.trans (congrArg L e)).trans hb⟩

/-- The closed sheet outside the open holes. -/
def closedOutside (T : ReferenceSheet) (R : ℝ) : Set Pl := {q | filledDoublingA T.d ≤ q.1 ∧ ∀ j, sheetHole R T.tF j ≤ holeDist (sheetTau T.tF j) (mixAngle T.θF T.θH j) q}

/-- **A full cut links the neck and the sheet.** -/
theorem RegularCut.link {M : Set ExteriorAmbient} {N X Zc : Pl → ExteriorAmbient} {g m : Pl → Pl} {s S φ : ℝ} {D DX : Set Pl} (h : RegularCut N X Zc g m s S φ D) (hs : |s| = 1) (hS : 0 < S) (cm : Continuous m) (cl : IsClosed DX) (sub : D ⊆ DX)
    (hole : ∀ᶠ x in 𝓝 ((0, φ) : Pl), x.1 < 0 → m x ∉ DX) (dm : DifferentiableAt ℝ m (0, φ)) (intoN : ∀ᶠ a in 𝓝[{q | |q.1| ≤ S}] ((s * S, φ) : Pl), N a ∈ M) (intoX : ∀ᶠ a in 𝓝[DX] (m (0, φ)), X a ∈ M)
    (some : ∃ Φ D' y, surfaceChart M Φ D' y ∧ Φ y = Zc (0, φ)) : CutLink M N X Zc g m {q | |q.1| ≤ S} DX univ (0, φ) := by
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have g0 : g (0, φ) = (s * S, φ) := h.coord.cut.self_of_nhds rfl
  have cg : ContinuousAt g (0, φ) := h.coord.smooth.continuousAt
  have imm := h.immersion g0
  have left : ∀ᶠ x in 𝓝 ((0, φ) : Pl), g x ∈ {q : Pl | |q.1| ≤ S} ↔ x.1 ≤ 0 := by
    have pos : ∀ᶠ x in 𝓝 ((0, φ) : Pl), 0 < s * (g x).1 := by
      refine cg.eventually ((by fun_prop : ContinuousAt (fun w : Pl => s * w.1) _).eventually (lt_mem_nhds ?_))
      rw [g0]; change 0 < s * (s * S); rw [← mul_assoc, ss, one_mul]; exact hS
    filter_upwards [pos, h.coord.inner, h.coord.outer hs, h.coord.cut] with x h1 h2 h3 h4
    have e : |(g x).1| = s * (g x).1 := by rw [← abs_of_pos h1, abs_mul, hs, one_mul]
    change |(g x).1| ≤ S ↔ _
    rw [e]
    refine ⟨fun k => by by_contra q; exact absurd (h3 (not_le.mp q)) (not_lt.mpr k), fun k => ?_⟩
    rcases k.lt_or_eq with k | k
    · exact (h2 k).le
    · rw [h4 k]; change s * (s * S) ≤ S; rw [← mul_assoc, ss, one_mul]
  have right : ∀ᶠ x in 𝓝 ((0, φ) : Pl), m x ∈ DX ↔ 0 ≤ x.1 := by
    filter_upwards [hole, eventually_eventually_nhds.mpr h.inside] with x h1 h2
    refine ⟨fun k => by by_contra q; exact h1 (not_le.mp q) k, fun k => ?_⟩
    rcases k.lt_or_eq with k | k
    · exact sub (h2.self_of_nhds k)
    · have t : Tendsto (fun t : ℝ => ((t, x.2) : Pl)) (𝓝[>] 0) (𝓝 x) := by
        have : ContinuousAt (fun t : ℝ => ((t, x.2) : Pl)) 0 := by fun_prop
        have e : ((0, x.2) : Pl) = x := Prod.ext k rfl
        rw [ContinuousAt, e] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine cl.mem_of_tendsto ((cm.tendsto x).comp t) ?_
      filter_upwards [t.eventually h2, self_mem_nhdsWithin] with t a b using sub (a b)
  have sZ : ContDiffAt ℝ 2 Zc (0, φ) := imm.self_of_nhds.1.of_le (by norm_num)
  have iZ : Injective (fderiv ℝ Zc (0, φ)) := injective_of_cross imm.self_of_nhds.2
  have tg : Tendsto g (𝓝 (0, φ)) (𝓝 (s * S, φ)) := by rw [← g0]; exact cg
  have into : ∀ᶠ x in 𝓝 ((0, φ) : Pl), Zc x ∈ M := by
    filter_upwards [left, right, h.neck, h.sheet, tg.eventually (eventually_nhdsWithin_iff.mp intoN), (cm.tendsto _).eventually (eventually_nhdsWithin_iff.mp intoX)] with x h1 h2 h3 h4 h5 h6
    rcases le_total x.1 0 with q | q
    · rw [← h3]; exact h5 (h1.mpr q)
    · rw [← h4]; exact h6 (h2.mpr q)
  have sX : ContDiffAt ℝ 2 X (m (0, φ)) := h.sheetSmooth.self_of_nhds.of_le (by norm_num)
  have iX : Injective (fderiv ℝ X (m (0, φ))) := immersion_of_comp h.sheet (sX.differentiableAt (by norm_num)) dm imm.self_of_nhds.2
  obtain ⟨A, hA, injA⟩ := immersion_injOn (h.neckSmooth.of_le (by norm_num)) h.neckInj
  obtain ⟨B, hB, injB⟩ := immersion_injOn sX iX
  refine { mem := mem_univ _, zero := rfl, covers := ?_, contG := cg.continuousWithinAt, contM := cm.continuousAt.continuousWithinAt, neck := by rw [nhdsWithin_univ]; exact h.neck, sheet := by rw [nhdsWithin_univ]; exact h.sheet
           left := by rw [nhdsWithin_univ]; exact left, right := by rw [nhdsWithin_univ]; exact right, contN := by rw [g0]; exact h.neckSmooth.continuousAt.continuousWithinAt, contX := sX.continuousAt.continuousWithinAt
           intoN := by rw [g0]; exact intoN, intoX := intoX, injN := ⟨A, by rw [g0]; exact hA, univ, subset_univ _, Eventually.of_forall fun _ => mem_univ _, by rw [inter_univ]; exact injA⟩
           injX := ⟨B, hB, univ, subset_univ _, Eventually.of_forall fun _ => mem_univ _, by rw [inter_univ]; exact injB⟩ }
  obtain ⟨Φ, D', y, hΦ, e⟩ := some
  have into' : ∀ᶠ q in 𝓝[(univ : Set Pl)] ((0, φ) : Pl), Zc q ∈ M := by rw [nhdsWithin_univ]; exact into
  obtain ⟨T, sT, Tp, hT⟩ := exists_transition hΦ sZ e (mem_univ _) into'
  exact covers_of_transition hΦ sZ iZ (uniqueDiffWithinAt_univ) (mem_univ _) sT Tp hT (Eventually.of_forall fun _ _ => mem_univ _)


end Steklov.Realization.Nonlinear

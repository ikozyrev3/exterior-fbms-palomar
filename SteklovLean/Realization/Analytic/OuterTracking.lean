module

public import SteklovLean.Realization.Analytic.GapLift
public import SteklovLean.Realization.Analytic.OuterForce
public import SteklovLean.Realization.Analytic.TrackInverse

@[expose] public section

/-! **lem:continuity: the graphs of the outer sheets of the doubling are functions of the force.** The point of the sheet over a point `x` of the tangent plane is defined implicitly. It is unique in the
shell of the centre, so it is one smooth function of the lifted finite data and `x`. -/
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

variable {U V : Type} [Fintype U] [Fintype V]

theorem position_of_lift (c : ℝ) {y : ℝ × ℝ} (h : Real.artanh c ≤ y.1) : annulusCylinderPosition c (StackOuter.cylinderPoint (Real.artanh c) y) = annulusPosition c y.1 y.2 := by
  rw [StackOuter.cylinderPoint_eq h]
  exact annulusCylinderPosition_coe c ⟨y.1, h⟩ y.2

/-- The distance of the lifted point `P i + w` from the centre `i`. -/
def liftedDistance (c : ℝ) (i : U) (y : LiftedData U V × ℝ × ℝ) : ℝ := dist (annulusPosition c (y.1.1 i).1 (y.1.1 i).2) (annulusPosition c (y.1.1 i + y.2).1 (y.1.1 i + y.2).2)

theorem liftedDistance_continuous (c : ℝ) (i : U) : Continuous (liftedDistance (V := V) c i) := by
  have h := (annulusVectors_contDiff c).1.continuous
  have a : Continuous fun y : LiftedData U V × ℝ × ℝ => y.1.1 i := by fun_prop
  have b : Continuous fun y : LiftedData U V × ℝ × ℝ => y.1.1 i + y.2 := by fun_prop
  exact (h.comp a).dist (h.comp b)

/-- A differentiable map of a finite-dimensional space which expands distances from a point has an invertible derivative there. -/
theorem derivative_of_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E} {w₀ : E} {m : ℝ} (hm : 0 < m) (hf : DifferentiableAt ℝ f w₀)
    (h : ∀ᶠ w in 𝓝 w₀, m * ‖w - w₀‖ ≤ ‖f w - f w₀‖) : ∃ D : E ≃L[ℝ] E, HasFDerivAt f (D : E →L[ℝ] E) w₀ := by
  have key (v : E) : m * ‖v‖ ≤ ‖fderiv ℝ f w₀ v‖ := by
    have hl : HasDerivAt (fun t : ℝ => f (w₀ + t • v)) (fderiv ℝ f w₀ v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => w₀ + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w₀
      have h2 : HasFDerivAt f (fderiv ℝ f w₀) (w₀ + (0 : ℝ) • v) := by simpa using hf.hasFDerivAt
      exact h2.comp_hasDerivAt (0 : ℝ) h1
    have t := (hasDerivAt_iff_tendsto_slope.mp hl).norm
    refine ge_of_tendsto t ?_
    have c : Tendsto (fun t : ℝ => w₀ + t • v) (𝓝[≠] 0) (𝓝 w₀) := by
      have : Continuous fun t : ℝ => w₀ + t • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [c.eventually h, self_mem_nhdsWithin] with t ht t0
    have t0 : t ≠ 0 := t0
    rw [slope_def_module, zero_smul, add_zero, sub_zero, norm_smul, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.mpr t0)]
    rw [add_sub_cancel_left, norm_smul] at ht
    linarith
  have inj : Function.Injective (fderiv ℝ f w₀) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have := key v
    rw [hv, norm_zero] at this
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f w₀ : E →ₗ[ℝ] E) inj).toContinuousLinearEquiv
  refine ⟨e, ?_⟩
  have : (e : E →L[ℝ] E) = fderiv ℝ f w₀ := by ext v; rfl
  rw [this]
  exact hf.hasFDerivAt

/-- **The points of the outer sheet at a full centre are smooth functions of the lifted data and the point of the tangent plane.** Near `(P₀, x₀)` one pair of smooth functions gives the coordinates and the
height of every point `q` of the sheet in the shell of the centre which lies over the point `x`. The point `x` itself need not lie in the annulus of the graph.
The base point `x₀` lies in the annulus, or its point `q₀` of the sheet lies in the interior of the shell. -/
theorem exists_outer_solution_at : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ {c ρ r τ d : ℝ} (hc : 1 / 2 ≤ c) (hc0 : 0 < c) (hc1 : c < 1), criticality c ≠ 0 → 1 / 4 ≤ neckScale c → 0 < ρ → 360 * ρ ≤ r → r ≤ δ →
    ∀ (A₀ : FiniteDoublingData c U V) (P₀ : LiftedData U V) (k : Fin 2) (i : U), IsLift A₀ P₀ → fullSheetBounds (A₀.fullPole i).val ρ (doublingSheets τ d A₀ k) →
      (∀ j, Real.artanh c + 1 + δ < (P₀.1 j).1) → (∀ j, j ≠ i → ∀ w : ℝ × ℝ, ‖w‖ ≤ r → OffPole (P₀.1 i + w) (P₀.1 j)) →
      ∀ q₀ ∈ fullShell (A₀.fullPole i).val ρ, ∀ x₀ : ℝ × ℝ, fullSheetPlane hc0 hc1 (A₀.fullPole i).val (doublingSheets τ d A₀ k) q₀ = x₀ →
        (x₀ ∈ fullAnnulus ρ ∨ (ρ / 2 < centreDistance (A₀.fullPole i).val q₀ ∧ centreDistance (A₀.fullPole i).val q₀ < 15 * ρ ∧ ‖cylinderPoleCoordinates (A₀.fullPole i).val q₀‖ < r)) →
        ∃ (W : LiftedData U V × ℝ × ℝ → ℝ × ℝ) (Z : LiftedData U V × ℝ × ℝ → ℝ), ContDiffAt ℝ ∞ W (P₀, x₀) ∧ ContDiffAt ℝ ∞ Z (P₀, x₀) ∧
          ∀ᶠ y : LiftedData U V × ℝ × ℝ in 𝓝 (P₀, x₀), ∀ A : FiniteDoublingData c U V, IsLift A y.1 → fullSheetBounds (A.fullPole i).val ρ (doublingSheets τ d A k) →
            (∀ j, Real.artanh c + 1 + δ < (y.1.1 j).1) → (∀ j, j ≠ i → ∀ w : ℝ × ℝ, ‖w‖ ≤ r → OffPole (y.1.1 i + w) (y.1.1 j)) →
            ∀ q ∈ fullShell (A.fullPole i).val ρ, fullSheetPlane hc0 hc1 (A.fullPole i).val (doublingSheets τ d A k) q = y.2 →
              cylinderPoleCoordinates (A.fullPole i).val q = W y ∧
              ∀ v : ℝ × ℝ → ℝ, fullPlace hc0 hc1 (A.fullPole i).val (articlePregluingVerticalGraphPoint v y.2) = outerSheet c (doublingSheets τ d A k) q → v y.2 = Z y := by
  obtain ⟨δ₁, h₁, chart⟩ := exists_outer_chart (U := U) (V := V)
  obtain ⟨δ₂, h₂, sep⟩ := fullSheetPlane_separation
  let δ := min (1 / 2) (min δ₁ δ₂)
  have hδ : 0 < δ := by positivity
  have m0 : δ ≤ 1 / 2 := min_le_left _ _
  have m1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, m0, ?_⟩
  intro c ρ r τ d hc hc0 hc1 hcrit hn hρ hr hrδ A₀ P₀ k i L₀ B₀ high₀ off₀ q₀ hq₀ x₀ sol₀ which
  let s : ℝ := if k = 0 then -1 else 1
  let H : LiftedData U V × ℝ × ℝ → ℝ × ℝ := fun y => outerPlane c (outerArg c τ d s i y)
  let C : Set (LiftedData U V × ℝ × ℝ) := {y | ‖y.2‖ ≤ r ∧ liftedDistance c i y ∈ Icc (ρ / 2) (15 * ρ)}
  have hC : IsClosed C := (isClosed_le continuous_snd.norm continuous_const).inter (isClosed_Icc.preimage (liftedDistance_continuous c i))
  have pi3 := Real.pi_gt_three
  -- a base point in the shell gives a point of `C` and a solution
  have fwd (A : FiniteDoublingData c U V) (P : LiftedData U V) (L : IsLift A P) (B : fullSheetBounds (A.fullPole i).val ρ (doublingSheets τ d A k)) (high : ∀ j, Real.artanh c + 1 + δ < (P.1 j).1)
      (off : ∀ j, j ≠ i → ∀ w : ℝ × ℝ, ‖w‖ ≤ r → OffPole (P.1 i + w) (P.1 j)) (q : HalfCylinder (Real.artanh c)) (hq : q ∈ fullShell (A.fullPole i).val ρ) :
      let w := cylinderPoleCoordinates (A.fullPole i).val q
      (P, w) ∈ C ∧ Real.artanh c + 1 < (P.1 i + w).1 ∧ (∀ j, OffPole (P.1 i + w) (P.1 j)) ∧ outerArg c τ d s i (P, w) = (((A.fullPole i).val.1 : ℝ), doublingSheets τ d A k q, w) := by
    intro w
    obtain ⟨ne, pos, fl⟩ := fullShell_coordinates hn hρ (A.fullPole i).val q hq
    have wr : ‖w‖ ≤ r := (norm_le_flat w).trans (fl.trans hr)
    have pq : StackOuter.cylinderPoint (Real.artanh c) (P.1 i + w) = q := lift_of_coordinates _ q (L.height i) (L.angle i)
    have hw1 : |w.1| ≤ δ := (norm_fst_le w).trans (wr.trans hrδ)
    have hw2 : |w.2| ≤ δ := (norm_snd_le w).trans (wr.trans hrδ)
    have t1 : Real.artanh c + 1 < (P.1 i + w).1 := by
      change _ < (P.1 i).1 + w.1
      linarith [high i, (abs_le.mp hw1).1]
    have w0 : w ≠ 0 := fun e => by
      change 0 < physicalRadiusFlatDisplacement w at pos
      rw [e] at pos
      simp [physicalRadiusFlatDisplacement] at pos
    have o (j) : OffPole (P.1 i + w) (P.1 j) := by
      by_cases h : j = i
      · subst h
        exact offPole_add (by linarith) w0
      · exact off j h w wr
    have p0 : StackOuter.cylinderPoint (Real.artanh c) (P.1 i) = (A.fullPole i).val := by
      have a : Real.artanh c ≤ (P.1 i).1 := by linarith [high i]
      rw [StackOuter.cylinderPoint_eq a]
      exact Prod.ext (Subtype.ext (L.height i).symm) (L.angle i).symm
    refine ⟨⟨wr, ?_⟩, t1, o, ?_⟩
    · have e : liftedDistance c i (P, w) = centreDistance (A.fullPole i).val q := by
        unfold liftedDistance centreDistance
        rw [← position_of_lift c (by linarith : Real.artanh c ≤ (P.1 i + w).1), ← position_of_lift c (by linarith [high i] : Real.artanh c ≤ (P.1 i).1), pq, p0]
      rw [e]
      exact hq
    · have e := field_eq_liftedField (d := d) L (by linarith : Real.artanh c ≤ (P.1 i + w).1) o
      rw [pq] at e
      unfold outerArg
      rw [sheet_value, e, L.height i]
  -- and conversely at `P₀`
  have back (w : ℝ × ℝ) (hw : (P₀, w) ∈ C) : ∃ q ∈ fullShell (A₀.fullPole i).val ρ, cylinderPoleCoordinates (A₀.fullPole i).val q = w := by
    have wr : ‖w‖ ≤ δ := hw.1.trans hrδ
    have hw1 : |w.1| ≤ δ := (norm_fst_le w).trans wr
    have hw2 : |w.2| ≤ δ := (norm_snd_le w).trans wr
    have t : Real.artanh c ≤ (P₀.1 i + w).1 := by
      change _ ≤ (P₀.1 i).1 + w.1
      linarith [high₀ i, (abs_le.mp hw1).1]
    have p0 : StackOuter.cylinderPoint (Real.artanh c) (P₀.1 i) = (A₀.fullPole i).val := by
      have a : Real.artanh c ≤ (P₀.1 i).1 := by linarith [high₀ i]
      rw [StackOuter.cylinderPoint_eq a]
      exact Prod.ext (Subtype.ext (L₀.height i).symm) (L₀.angle i).symm
    refine ⟨StackOuter.cylinderPoint (Real.artanh c) (P₀.1 i + w), ?_, coordinates_of_lift _ (L₀.height i) (L₀.angle i) t (by linarith)⟩
    have e : liftedDistance c i (P₀, w) = centreDistance (A₀.fullPole i).val (StackOuter.cylinderPoint (Real.artanh c) (P₀.1 i + w)) := by
      unfold liftedDistance centreDistance
      rw [← position_of_lift c t, ← position_of_lift c (by linarith [high₀ i] : Real.artanh c ≤ (P₀.1 i).1), p0]
    have := hw.2
    rw [e] at this
    exact this
  have solves (A : FiniteDoublingData c U V) (P : LiftedData U V) (L : IsLift A P) (B : fullSheetBounds (A.fullPole i).val ρ (doublingSheets τ d A k)) (high : ∀ j, Real.artanh c + 1 + δ < (P.1 j).1)
      (off : ∀ j, j ≠ i → ∀ w : ℝ × ℝ, ‖w‖ ≤ r → OffPole (P.1 i + w) (P.1 j)) (q : HalfCylinder (Real.artanh c)) (hq : q ∈ fullShell (A.fullPole i).val ρ) :
      H (P, cylinderPoleCoordinates (A.fullPole i).val q) = fullSheetPlane hc0 hc1 (A.fullPole i).val (doublingSheets τ d A k) q := by
    change outerPlane c (outerArg c τ d s i _) = _
    rw [(fwd A P L B high off q hq).2.2.2, (sheet_components hc0 hc1 _ q _ (B.flat q hq)).1]
  have smoothArg (w : ℝ × ℝ) (hw : (P₀, w) ∈ C) : ContDiffAt ℝ ∞ (outerArg (V := V) c τ d s i) (P₀, w) := by
    obtain ⟨q, hq, rfl⟩ := back w hw
    obtain ⟨-, t1, o, -⟩ := fwd A₀ P₀ L₀ B₀ high₀ off₀ q hq
    exact outerArg_contDiffAt τ d s i (liftedField_contDiffAt d hc hc1 hcrit _ t1 (fun j => by linarith [high₀ j]) o)
  have smoothH (w : ℝ × ℝ) (hw : (P₀, w) ∈ C) : ContDiffAt ℝ ∞ H (P₀, w) := (outerPlane_contDiff c).contDiffAt.comp _ (smoothArg w hw)
  let w₀ := cylinderPoleCoordinates (A₀.fullPole i).val q₀
  obtain ⟨c₀, t₀, o₀, -⟩ := fwd A₀ P₀ L₀ B₀ high₀ off₀ q₀ hq₀
  have H₀ : H (P₀, w₀) = x₀ := (solves A₀ P₀ L₀ B₀ high₀ off₀ _ hq₀).trans sol₀
  have hr' : 1 / 4 ≤ annulusRadius c (A₀.fullPole i).val.1 := hn.trans (le_mul_of_one_le_right (neckScale_pos hc0 hc1).le (Real.one_le_cosh _))
  have lower (v : ℝ × ℝ) (hv : (P₀, v) ∈ C) : annulusRadius c (A₀.fullPole i).val.1 / 4 * ‖v - w₀‖ ≤ ‖H (P₀, v) - H (P₀, w₀)‖ := by
    obtain ⟨q, hq, rfl⟩ := back v hv
    rw [solves A₀ P₀ L₀ B₀ high₀ off₀ q hq, solves A₀ P₀ L₀ B₀ high₀ off₀ _ hq₀]
    exact sep hc0 hc1 (A₀.fullPole i).val q q₀ (doublingSheets τ d A₀ k) (hv.1.trans (hrδ.trans m2)) (c₀.1.trans (hrδ.trans m2)) (B₀.flat q hq) (B₀.flat _ hq₀)
      ((B₀.small q hq).trans (by linarith)) (B₀.difference q hq _ hq₀)
  obtain ⟨D, hD⟩ : ∃ D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, HasFDerivAt (fun w => H (P₀, w)) (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) w₀ := by
    rcases which with hx₀ | ⟨s1, s2, s3⟩
    · exact chart hc0 hc1 hn hρ (by linarith) τ d A₀ P₀ k i L₀ B₀ q₀ hq₀ (by rw [sol₀]; exact hx₀) (by linarith) o₀
        (liftedField_contDiffAt d hc hc1 hcrit _ t₀ (fun j => by linarith [high₀ j]) o₀)
    · have dist₀ : liftedDistance c i (P₀, w₀) = centreDistance (A₀.fullPole i).val q₀ := by
        have p0 : StackOuter.cylinderPoint (Real.artanh c) (P₀.1 i) = (A₀.fullPole i).val := by
          have a : Real.artanh c ≤ (P₀.1 i).1 := by linarith [high₀ i]
          rw [StackOuter.cylinderPoint_eq a]
          exact Prod.ext (Subtype.ext (L₀.height i).symm) (L₀.angle i).symm
        unfold liftedDistance centreDistance
        rw [← position_of_lift c (by linarith : Real.artanh c ≤ (P₀.1 i + w₀).1), ← position_of_lift c (by linarith [high₀ i] : Real.artanh c ≤ (P₀.1 i).1), p0,
          show StackOuter.cylinderPoint (Real.artanh c) (P₀.1 i + w₀) = q₀ from lift_of_coordinates _ q₀ (L₀.height i) (L₀.angle i)]
      have cd : ContinuousAt (fun w : ℝ × ℝ => liftedDistance c i (P₀, w)) w₀ := ((liftedDistance_continuous c i).comp (Continuous.prodMk_right P₀)).continuousAt
      have near : ∀ᶠ w in 𝓝 w₀, annulusRadius c (A₀.fullPole i).val.1 / 4 * ‖w - w₀‖ ≤ ‖H (P₀, w) - H (P₀, w₀)‖ := by
        filter_upwards [cd.eventually (lt_mem_nhds (s1.trans_eq dist₀.symm)), cd.eventually (gt_mem_nhds (dist₀.trans_lt s2)), continuous_norm.continuousAt.eventually (gt_mem_nhds s3)] with w a1 a2 a3
        exact lower w ⟨a3.le, a1.le, a2.le⟩
      exact derivative_of_lower (by linarith) (((smoothH w₀ c₀).comp w₀ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)) near
  -- the solutions over all nearby data
  let S : Set ((LiftedData U V × ℝ × ℝ) × ℝ × ℝ) := {a | (a.1.1, a.2) ∈ C ∧ H (a.1.1, a.2) = a.1.2}
  let l : Filter ((LiftedData U V × ℝ × ℝ) × ℝ × ℝ) := comap Prod.fst (𝓝 (P₀, x₀)) ⊓ 𝓟 S
  have tl : Tendsto (Prod.fst : (LiftedData U V × ℝ × ℝ) × ℝ × ℝ → _) l (𝓝 (P₀, x₀)) := tendsto_comap.mono_left inf_le_left
  have hS : ∀ᶠ a in l, a ∈ S := mem_inf_of_right (mem_principal_self S)
  have uniq (v : ℝ × ℝ) (hv : (P₀, v) ∈ C) (e : H (P₀, v) = H (P₀, w₀)) : v = w₀ := by
    have h := lower v hv
    rw [e, sub_self, norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (v - w₀)]) (norm_nonneg _)))
  obtain ⟨-, W, cW, eW, near⟩ := exists_solution_function (l := l) (H := H) (p := fun a => a.1.1) (w := fun a => a.2) (x := fun a => a.1.2) (p₀ := P₀) (w₀ := w₀) (n := ∞) (K := closedBall 0 r) (C := C)
    (by exact_mod_cast le_top) (smoothH w₀ c₀) hD (isCompact_closedBall _ _) hC ((continuous_fst.tendsto _).comp tl) (by rw [H₀]; exact (continuous_snd.tendsto _).comp tl)
    (hS.mono fun a h => mem_closedBall_zero_iff.mpr h.1.1) (hS.mono fun a h => h.1) (hS.mono fun a h => h.2) (fun v hv => (smoothH v hv).continuousAt) uniq
  rw [H₀] at cW eW
  refine ⟨W, fun y => outerVert c (outerArg c τ d s i (y.1, W y)), cW, ?_, ?_⟩
  · have a : ContDiffAt ℝ ∞ (fun y : LiftedData U V × ℝ × ℝ => (y.1, W y)) (P₀, x₀) := contDiffAt_fst.prodMk cW
    have b : ContDiffAt ℝ ∞ (outerArg (V := V) c τ d s i) (P₀, W (P₀, x₀)) := by rw [eW]; exact smoothArg w₀ c₀
    exact (outerVert_contDiff c).contDiffAt.comp _ (ContDiffAt.comp (P₀, x₀) (g := outerArg (V := V) c τ d s i) b a)
  · have near' := eventually_comap.mp (eventually_inf_principal.mp near)
    filter_upwards [near'] with y hy A L B high off q hq hx
    obtain ⟨m, -, -, arg⟩ := fwd A y.1 L B high off q hq
    have e : cylinderPoleCoordinates (A.fullPole i).val q = W y := hy (y, cylinderPoleCoordinates (A.fullPole i).val q) rfl ⟨m, (solves A y.1 L B high off _ hq).trans hx⟩
    refine ⟨e, fun v hv => ?_⟩
    rw [← e, arg]
    exact (sheet_components hc0 hc1 _ _ _ (B.flat _ hq)).2 v y.2 hv


end Steklov.Realization.Analytic

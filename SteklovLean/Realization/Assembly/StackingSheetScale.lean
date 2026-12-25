module

public import SteklovLean.Realization.Nonlinear.SheetSurfaceScale

@[expose] public section

/-! **The scale and the source along the chart of a sheet of the stacking.** `stack_sheetError`: the chart of a sheet with its collars satisfies `SheetError`, with constants that do not depend on `τ`, for every function bounded in the norm of the source space of the
stacking. `SheetError.reindex`: the marks may be renamed. -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.Realization.Finite.BridgeScale hiding patchPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option autoImplicit false
local instance localInstance_cf2e17ad_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

theorem openSheet_reindex {ι ι' : Type*} (f : ι' ≃ ι) (a : ℝ) (τ c Sh : ι → ℝ) : openSheet a (τ ∘ f) (c ∘ f) (Sh ∘ f) = openSheet a τ c Sh := by
  ext p
  exact and_congr_right fun _ => f.forall_congr_left.trans (forall_congr' fun j => by simp)

theorem _root_.Steklov.Realization.Analytic.IsScaleAt.reindex {ι ι' : Type*} (f : ι' ≃ ι) {τ c : ι → ℝ} {r : ℝ} {p : Pl} (h : IsScaleAt (τ ∘ f) (c ∘ f) r p) : IsScaleAt τ c r p :=
  ⟨h.pos, h.le_one, fun j => by simpa using h.le_dist (f.symm j)⟩

/-- The marks may be renamed. -/
theorem SheetError.reindex {ι ι' : Type*} (f : ι' ≃ ι) {M : Set ExteriorAmbient} {R q : ExteriorAmbient → ℝ} {α δ a : ℝ} {τ c Sh : ι → ℝ} {lam : ℝ → ℝ} {L Kr Λ κ B : ℝ} {X : Pl → ExteriorAmbient}
    (h : SheetError M R q α δ a τ c Sh lam L Kr Λ κ B X) : SheetError M R q α δ a (τ ∘ f) (c ∘ f) (Sh ∘ f) lam L Kr Λ κ B X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  constructor <;> rw [openSheet_reindex f]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact fun p hp s hs => h5 p hp s (hs.reindex f)
  · exact fun p hp p' hp' sg s hs => h6 p hp p' hp' sg s (hs.reindex f)
  · exact h7
  · exact h8

theorem annulusRadius_sub_le {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {x y : ℝ} (h : |x - y| ≤ 1) : |annulusRadius c x - annulusRadius c y| ≤ 3 * annulusRadius c x * |x - y| := by
  have k := (convex_closedBall x |x - y|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := annulusRadius c) (f' := fun z => neckScale c * Real.sinh z) (C := 3 * annulusRadius c x)
    (fun z _ => ((Real.hasDerivAt_cosh z).const_mul (neckScale c)).hasDerivWithinAt)
    (fun z hz => by
      rw [mem_closedBall, dist_comm, Real.dist_eq] at hz
      refine le_trans ?_ (annulusRadius_near hc hc1 (hz.trans h))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (neckScale_pos hc hc1)]
      exact mul_le_mul_of_nonneg_left (Real.abs_sinh z ▸ (Real.sinh_lt_cosh _).le.trans_eq (Real.cosh_abs z)) (neckScale_pos hc hc1).le)
    (x := y) (y := x) (by rw [mem_closedBall, dist_comm, Real.dist_eq]) (mem_closedBall_self (abs_nonneg _))
  simpa only [Real.norm_eq_abs] using k

theorem markCentre_eq (θ : Real.Angle) : annulusCylinderPosition (4 / 5) (boundaryCylinderPoint (4 / 5) θ) = catPos (4 / 5) (T₀, θ.toReal) := by
  have k := annulusCylinderPosition_coe (4 / 5) (boundaryCylinderPoint (4 / 5) θ).1 θ.toReal
  rw [show ((θ.toReal : ℝ) : AddCircle (2 * Real.pi)) = θ from Real.Angle.coe_toReal θ] at k
  exact k

/-- **The scale and the source along the chart of a sheet of the stacking.** The hypotheses `ret` and `up` are given by `stacking_sheets_retained`, `edge` by `stack_sheet_edgeChart`, `mem` by the collar charts. -/
theorem stack_sheetError {δ δ' α K m : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 8) (hα : 0 < α) (hα1 : α ≤ 1) (hδ0 : 0 ≤ δ') (hδ' : δ' ≤ 1) (hm : 0 < m) (κ : ℝ) :
    ∃ L Λ C : ℝ, 0 ≤ L ∧ 0 ≤ Λ ∧ 1 ≤ C ∧ ∀ {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {τ ζ C₀ C₁ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
      {s : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ}, 0 < τ → Real.sqrt τ ≤ δ / 1000 → C₁ * (Real.sqrt τ * |Real.log τ|) ≤ δ / 20 → ζ ≤ 1 / 4 → sheetSetting a o p ell (Real.sqrt τ) ζ u D k →
      stackingScale a o p ell (Real.sqrt τ) δ u D s R → stackingScaleEnds a o p ell (Real.sqrt τ) δ C₀ u R → (∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).placedScale (Real.sqrt τ) (a i j) (o i j) (p i j) (s i j)) →
      let θ := markAngle (ell := ell) (k := k) a
      let O := fun y => outerSheet (4 / 5) (u k) (StackOuter.cylinderPoint T₀ y)
      let M := stackSurface a o p ell (Real.sqrt τ) u D
      MarksApart τ θ →
      (∀ y : Pl, T₀ ≤ y.1 → (∀ j, 173 / 100 * (5 / 2 * Real.sqrt τ) ≤ ‖markCoord (θ j) y‖) → StackOuter.cylinderPoint T₀ y ∈ stackCut a o p ell (Real.sqrt τ) k (u k)) →
      (∀ x : Pl, T₀ < x.1 → (∀ j, 173 / 100 * (5 / 2 * Real.sqrt τ) ≤ ‖markCoord (θ j) x‖) → ∀ w, ‖fderiv ℝ O x w‖ ≤ K * annulusRadius (4 / 5) x.1 * ‖w‖) →
      ∀ Z : stackMarks ell N k → ℂ → ExteriorAmbient, (∀ j, CollarPiece (1 / 20) C₁ τ (θ j) (u k) (Z j)) →
      (∀ j, ∀ y ∈ side true, 17 / 20 * (5 / 2 * Real.sqrt τ) ≤ ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * Real.sqrt τ) → 2 * Real.sqrt τ ≤ stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (Z j y) ∧
        (Z j y ∈ (D j.1.val.val j.2).patch (Real.sqrt τ) (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) ∨ Z j y ∈ outerSheet (4 / 5) (u k) '' stackCut a o p ell (Real.sqrt τ) k (u k))) →
      (∀ x : Pl, T₀ ≤ x.1 → (∀ j, 5 / 2 * Real.sqrt τ ≤ ‖markCoord (θ j) x‖) → EdgeChart M {y | T₀ ≤ y.1} (1, 0) (m * annulusRadius (4 / 5) x.1) (stackChart τ θ (u k) Z) x) →
      ∀ (q : ExteriorAmbient → ℝ) (B : ℝ), 0 ≤ B → stackNormLE a o p ell (Real.sqrt τ) u D R α κ δ' B q →
        SheetError M R q α δ' T₀ (fun _ => T₀) θ (fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)) (annulusRadius (4 / 5)) L C Λ κ (C * B) (stackChart τ θ (u k) Z) := by
  have hc : (0 : ℝ) < 4 / 5 := by norm_num
  have hc1 : (4 / 5 : ℝ) < 1 := by norm_num
  let Λ₀ := annulusRadius (4 / 5) (T₀ + 3)
  have lp (x : ℝ) : 0 < annulusRadius (4 / 5) x := annulusRadius_pos hc hc1 x
  have a0 : 0 ≤ T₀ := Real.artanh_nonneg hc.le
  have T2 : T₀ ≤ 2 := stack_wall_le_two
  have mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : annulusRadius (4 / 5) x ≤ annulusRadius (4 / 5) y :=
    mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans h)]; exact h)) (neckScale_pos hc hc1).le
  obtain ⟨Ks, hKs, lipS⟩ := stackingScale_lipschitz hδ hδ1 (lp (T₀ + 3)).le
  obtain ⟨Kc, hKc, lipC⟩ := stackRadius_lipschitz
  let L := max 2 K
  have L2 : 2 ≤ L := le_max_left _ _
  have LK : K ≤ L := le_max_right _ _
  let C := 10 + 100 * Λ₀ + 2 / δ * Λ₀ + 3 * Real.exp 5
  have hΛ₀ : 0 < Λ₀ := lp _
  have C10 : 10 ≤ C := by have : 0 ≤ 100 * Λ₀ + 2 / δ * Λ₀ + 3 * Real.exp 5 := by positivity
                          linarith
  refine ⟨L, (Kc + Ks) * (3 * L) + 3 * Ks + 3, C, by linarith, by positivity, by linarith, ?_⟩
  intro N a o p ell τ ζ C₀ C₁ u D k s R ht s1 hC₁ hζ set hRs hEnds hs θ O M apart ret up Z pieces mem edge q B hB norm
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  let r := 5 / 2 * Real.sqrt τ
  have er : r = 5 / 2 * Real.sqrt τ := rfl
  have hr : 0 < r := by positivity
  have hδs : δ / 1000 ≤ 1 / 8000 := by linarith
  let X := stackChart τ θ (u k) Z
  let S := openSheet T₀ (fun _ : stackMarks ell N k => T₀) θ fun _ => 5 / 2 * Real.sqrt τ / (4 / 5)
  let ctr := fun j : stackMarks ell N k => stackPoint (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  let rad := fun j : stackMarks ell N k => stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  have ids (j : stackMarks ell N k) : j.1.val.val ∈ Finset.Ioo 0 ell := Finset.mem_Ioo.mpr ⟨j.1.2.1, j.1.val.2⟩
  have nrm (j) (x : Pl) : ‖markCoord (θ j) x‖ = 4 / 5 * holeDist T₀ (θ j) x := norm_markCoord _ _
  have far0 (x) (hx : x ∈ S) (j) : r < ‖markCoord (θ j) x‖ := by
    rw [nrm]; exact (div_lt_iff₀' hc).mp (hx.2 j)
  have cont (j) : Continuous fun x => ‖markCoord (θ j) x‖ := by
    simp only [nrm]
    exact continuous_const.mul (holeDist_continuous _ _)
  have ec (x) (hx : x ∈ S) := edge x hx.1.le fun j => (far0 x hx j).le
  have ei (x) (hx : x ∈ S) : 𝓝[{y : Pl | T₀ ≤ y.1}] x = 𝓝 x :=
    nhdsWithin_eq_nhds.mpr (mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hx.1) fun z (hz : T₀ < z.1) => hz.le)
  have memM (x) (hx : x ∈ S) : X x ∈ M := by
    have h := (ec x hx).into
    rw [ei x hx] at h
    exact h.self_of_nhds
  -- near a centre
  have nearX (x) (j) (h : ‖markCoord (θ j) x‖ < 7 / 4 * r) : X x = Z j (markCoord (θ j) x) := stackChart_near apart (by linarith)
  have ys (x) (hx : x ∈ S) (j) : markCoord (θ j) x ∈ side true := mul_nonneg hc.le (sub_nonneg.mpr hx.1.le)
  have hd2 (x) (j) (h : ‖markCoord (θ j) x‖ < 7 / 4 * r) : holeDist T₀ (θ j) x < 1 := by
    rw [nrm] at h
    linarith
  have patch (x) (hx : x ∈ S) (j) (h : ‖markCoord (θ j) x‖ < 7 / 4 * r) : ContDiffAt ℝ 2 (fun z => Z j (markCoord (θ j) z)) x ∧
      ‖fderiv ℝ (fun z => Z j (markCoord (θ j) z)) x - fderiv ℝ (catPos (4 / 5)) x‖ ≤ C₁ * (Real.sqrt τ * |Real.log τ|) * annulusRadius (4 / 5) x.1 ∧
      ‖Z j (markCoord (θ j) x) - catPos (4 / 5) x‖ ≤ C₁ * (Real.sqrt τ * |Real.log τ|) * annulusRadius (4 / 5) x.1 * (1 / 20) :=
    collar_patch (O := O) (t := T₀) (θ := θ j) (l := 4 / 5) (R := r) (HalfPiece.chartPiece hc ⟨(pieces j).1.2, (pieces j).2⟩ (pieces j).1.1) hc hc1 hc hr (by linarith) hx.1 (by have := far0 x hx j; change _ ≤ ‖markCoord (θ j) x‖; linarith) h
  have lam3 (x) (j) (h : ‖markCoord (θ j) x‖ < 7 / 4 * r) : annulusRadius (4 / 5) x.1 ≤ 3 * (4 / 5) := by
    have := annulusRadius_near hc hc1 (x := T₀) (y := x.1) (by rw [abs_sub_comm]; exact (fst_le_holeDist _ _ x).trans (hd2 x j h).le)
    rwa [annulusRadius_side] at this
  have nearC (x) (hx : x ∈ S) (j) (h : ‖markCoord (θ j) x‖ < 7 / 4 * r) : ‖X x - ctr j‖ ≤ δ / 2 := by
    have a1 := (patch x hx j h).2.2
    have b := catPos_centre hc hc1 (hd2 x j h).le
    rw [annulusRadius_side, ← nrm] at b
    have c := set.centre _ (ids j) j.2
    rw [markCentre_eq, norm_sub_rev] at c
    have e1 : X x - ctr j = (Z j (markCoord (θ j) x) - catPos (4 / 5) x) + (catPos (4 / 5) x - catPos (4 / 5) (T₀, θ j)) + (catPos (4 / 5) (T₀, θ j) - ctr j) := by rw [nearX x j h]; abel
    rw [e1]
    have a2 : C₁ * (Real.sqrt τ * |Real.log τ|) * annulusRadius (4 / 5) x.1 ≤ δ := by
      refine (mul_le_mul_of_nonneg_right hC₁ (lp _).le).trans ?_
      nlinarith [lam3 x j h]
    refine (norm_add₃_le).trans ((add_le_add (add_le_add a1 b) c).trans ?_)
    linarith
  have nearR (x) (hx : x ∈ S) (j) (h : ‖markCoord (θ j) x‖ < 7 / 4 * r) : 2 * Real.sqrt τ ≤ R (X x) ∧ R (X x) = rad j (X x) := by
    obtain ⟨a1, b⟩ := mem j _ (ys x hx j) (by linarith [far0 x hx j]) h
    rw [← nearX x j h] at a1 b
    have k' : R (X x) = rad j (X x) := by
      rcases b with b | ⟨z, hz, ez⟩
      · rw [hRs.2.1 _ (ids j) _ _ b]
        exact (hs _ (ids j) j.2).2.1 _ b a1
      · have := ((hRs.2.2 k set.mem z hz).1 _ (ids j) j.1.2.2 j.2 (by rw [ez]; exact (nearC x hx j h).trans (by linarith))).1
        rwa [ez] at this
    exact ⟨k' ▸ a1, k'⟩
  -- a point of the sheet
  have farX (x) (hx : x ∈ S) (h : ∀ j, 173 / 100 * r ≤ ‖markCoord (θ j) x‖) : X x = O x := stackChart_away pieces hx.1.le fun j => by linarith [h j]
  have farS (x) (hx : x ∈ S) (h : ∀ j, 173 / 100 * r ≤ ‖markCoord (θ j) x‖) : StackOuter.cylinderPoint T₀ x ∈ stackCut a o p ell (Real.sqrt τ) k (u k) := ret x hx.1.le h
  have e1 (x : Pl) (hx : x ∈ S) : ((StackOuter.cylinderPoint T₀ x).1 : ℝ) = x.1 := max_eq_right hx.1.le
  have high (x) (h : T₀ + 1 ≤ x.1) (j) : 7 / 4 * r ≤ ‖markCoord (θ j) x‖ := by
    rw [nrm]
    have k := (le_abs_self _).trans (fst_le_holeDist T₀ (θ j) x)
    linarith
  -- the derivative
  have upper (x) (hx : x ∈ S) (v : Pl) : ‖fderiv ℝ X x v‖ ≤ L * annulusRadius (4 / 5) x.1 * ‖v‖ := by
    have lv : 0 ≤ annulusRadius (4 / 5) x.1 * ‖v‖ := mul_nonneg (lp _).le (norm_nonneg v)
    by_cases near : ∃ j, ‖markCoord (θ j) x‖ < 7 / 4 * r
    · obtain ⟨j, hj⟩ := near
      have germ : X =ᶠ[𝓝 x] fun z => Z j (markCoord (θ j) z) := by
        filter_upwards [(cont j).continuousAt.eventually (gt_mem_nhds hj)] with z hz using nearX z j hz
      rw [germ.fderiv_eq]
      have a1 := (fderiv ℝ (fun z => Z j (markCoord (θ j) z)) x - fderiv ℝ (catPos (4 / 5)) x).le_of_opNorm_le (patch x hx j hj).2.1 v
      have b := catPos_upper hc hc1 x v
      have k' := norm_add_le (fderiv ℝ (fun z => Z j (markCoord (θ j) z)) x v - fderiv ℝ (catPos (4 / 5)) x v) (fderiv ℝ (catPos (4 / 5)) x v)
      rw [sub_add_cancel] at k'
      change ‖fderiv ℝ (fun z => Z j (markCoord (θ j) z)) x v - fderiv ℝ (catPos (4 / 5)) x v‖ ≤ _ at a1
      have a' : C₁ * (Real.sqrt τ * |Real.log τ|) * annulusRadius (4 / 5) x.1 * ‖v‖ ≤ 1 / 20 * (annulusRadius (4 / 5) x.1 * ‖v‖) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) lv
      have b' := mul_le_mul_of_nonneg_right L2 lv
      linarith
    · push Not at near
      have germ : X =ᶠ[𝓝 x] O := by
        filter_upwards [eventually_all.mpr fun j => (cont j).continuousAt.eventually (lt_mem_nhds (show 33 / 20 * r < ‖markCoord (θ j) x‖ by linarith [near j])), (isOpen_lt continuous_const continuous_fst).mem_nhds hx.1] with z hz hz'
        exact stackChart_away pieces (le_of_lt hz') fun j => (hz j).le
      rw [germ.fderiv_eq]
      refine (up x hx.1 (fun j => by linarith [near j]) v).trans ?_
      have := mul_le_mul_of_nonneg_right LK lv
      linarith
  have smooth (x) (hx : x ∈ S) : ContDiffAt ℝ 2 X x ∧ Injective (fderiv ℝ X x) := by
    obtain ⟨E, sE, qE, lE, -⟩ := (ec x hx).extends_
    rw [ei x hx] at qE
    refine ⟨sE.congr_of_eventuallyEq qE, ?_⟩
    have : fderiv ℝ X x = fderiv ℝ E x := qE.fderiv_eq
    rw [this]
    refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
    have k' := lE v
    rw [hv, norm_zero] at k'
    have : 0 < m * annulusRadius (4 / 5) x.1 := mul_pos hm (lp _)
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right k' this) (norm_nonneg v))
  -- the distance along a segment
  have along (x x' : Pl) (sg : segment ℝ x x' ⊆ S) (h1 : dist x x' ≤ 1) : ‖X x - X x'‖ ≤ 3 * L * annulusRadius (4 / 5) x.1 * dist x x' := by
    have := (convex_segment x x').norm_image_sub_le_of_norm_hasFDerivWithin_le (f := X) (f' := fun z => fderiv ℝ X z) (C := 3 * L * annulusRadius (4 / 5) x.1)
      (fun z hz => ((smooth z (sg hz)).1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz => ContinuousLinearMap.opNorm_le_bound _ (by have := lp x.1; positivity) fun v => (upper z (sg hz) v).trans (mul_le_mul_of_nonneg_right (by
        have d1 : |x.1 - z.1| ≤ 1 := by
          have d2 := (convex_closedBall x (dist x x')).segment_subset (mem_closedBall_self dist_nonneg) (by rw [mem_closedBall, dist_comm]) hz
          rw [mem_closedBall, dist_comm, Prod.dist_eq, Real.dist_eq] at d2
          exact ((le_max_left _ _).trans d2).trans h1
        have := mul_le_mul_of_nonneg_left (annulusRadius_near hc hc1 d1) (show 0 ≤ L by linarith)
        linarith) (norm_nonneg v))) (right_mem_segment ℝ x x') (left_mem_segment ℝ x x')
    simpa only [← dist_eq_norm] using this
  -- the bounds of the source below the height `T₀ + 1`
  have lowq (x) (hx : x ∈ S) (h : x.1 ≤ T₀ + 1) : sourceBoundAt M (R (X x)) α κ B q (X x) := by
    have onSheet (z : stackCylinder) (hz : z ∈ stackCut a o p ell (Real.sqrt τ) k (u k)) (h : (z.1 : ℝ) ≤ T₀ + 1) := norm.1 (outerSheet (4 / 5) (u k) z) (.inl (mem_iUnion.mpr ⟨⟨k, set.mem⟩, mem_image_of_mem _ ⟨hz, h⟩⟩))
    by_cases near : ∃ j, ‖markCoord (θ j) x‖ < 7 / 4 * r
    · obtain ⟨j, hj⟩ := near
      have b := (mem j _ (ys x hx j) (by linarith [far0 x hx j]) hj).2
      rw [← nearX x j hj] at b
      rcases b with b | ⟨z, hz, ez⟩
      · exact norm.1 _ (.inr (mem_iUnion.mpr ⟨⟨_, ids j⟩, mem_iUnion.mpr ⟨j.2, b⟩⟩))
      · rcases le_total (z.1 : ℝ) (T₀ + 1) with h' | h'
        · rw [← ez]; exact onSheet z hz h'
        · -- a point of the end is far from the centres
          exfalso
          have k1 := nearC x hx j hj
          rw [← ez] at k1
          have k2 := end_distance (a j.1.val.val j.2) h'
          by_cases h4 : ‖annulusCylinderPosition (4 / 5) z‖ ≤ 4
          · have k3 := (abs_le.mp (set.distance hζ hq hz.1 h4 (ids j) j.2)).1
            linarith
          · have k3 := set.far z hz.1 (not_le.mp h4).le
            have k4 : ‖ctr j‖ = 1 := by
              change ‖stackFrame _ _ _ sphereChartXAxis‖ = 1
              rw [LinearIsometryEquiv.norm_map]
              simp [sphereChartXAxis]
            have k5 := norm_sub_norm_le (outerSheet (4 / 5) (u k) z) (ctr j)
            linarith
    · push Not at near
      have f1 (j) : 173 / 100 * r ≤ ‖markCoord (θ j) x‖ := by linarith [near j]
      rw [show X x = outerSheet (4 / 5) (u k) (StackOuter.cylinderPoint T₀ x) from farX x hx f1]
      exact onSheet _ (farS x hx f1) (by rw [e1 x hx]; exact h)
  have highq (x) (h : T₀ + 1 ≤ x.1) : |Real.exp (δ' * x.1) * q (O x)| ≤ B ∧ ∀ y : Pl, T₀ + 1 ≤ y.1 → dist x y ≤ 1 → |Real.exp (δ' * x.1) * q (O x) - Real.exp (δ' * y.1) * q (O y)| ≤ B * dist x y ^ α := norm.2 k set.mem x h
  have highX (x) (hx : x ∈ S) (h : T₀ + 1 ≤ x.1) : X x = O x := farX x hx fun j => by linarith [high x h j]
  have highR (x) (hx : x ∈ S) (h : T₀ + 1 ≤ x.1) : R (X x) = annulusRadius (4 / 5) x.1 := by
    have k' := (hEnds k set.mem _ (farS x hx fun j => by linarith [high x h j])).1 (by rw [e1 x hx]; exact h)
    rw [e1 x hx] at k'
    rw [highX x hx h]
    exact k'
  let E := Real.exp 5
  have E0 : 0 < E := Real.exp_pos _
  have E1 : 1 ≤ E := Real.one_le_exp (by norm_num)
  have CE : E * 3 ≤ C := by
    have : 0 ≤ 100 * Λ₀ + 2 / δ * Λ₀ := by positivity
    simp only [C, E]; linarith
  have wt (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ T₀ + 2) : 1 ≤ E * Real.exp (-δ' * x) := by
    have k' : Real.exp (δ' * x) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
    calc (1 : ℝ) = Real.exp (δ' * x) * Real.exp (-δ' * x) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_right k' (Real.exp_pos _).le
  have pp0 (x) (hx : x ∈ S) : 0 ≤ x.1 := a0.trans hx.1.le
  have unw (x y : ℝ) : y = Real.exp (-δ' * x) * (Real.exp (δ' * x) * y) := by rw [← mul_assoc, ← Real.exp_add]; simp
  have BE : B * (3 * E) ≤ C * B := by
    have := mul_le_mul_of_nonneg_left CE hB
    linarith
  have B3 (x : ℝ) : B * 3 * Real.exp (-δ' * x) ≤ C * B * Real.exp (-δ' * x) := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ BE) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_left (by linarith) hB
  have Bw (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ T₀ + 2) : B ≤ C * B * Real.exp (-δ' * x) := by
    have k1 := mul_le_mul_of_nonneg_left (wt x hx0 hx) hB
    have k2 := mul_le_mul_of_nonneg_right BE (Real.exp_pos (-δ' * x)).le
    have k3 : 0 ≤ B * (E * Real.exp (-δ' * x)) := by positivity
    linarith
  refine ⟨fun x hx => (smooth x hx).1, fun x hx => (smooth x hx).2, memM, upper, fun x hx t hxt => ?_, fun x hx x' hx' sg t hxt dx => ?_, fun x hx => ?_, fun x hx x' hx' sg t x0 x1 xκ dx k1 k2 => ?_⟩
  · -- the reference scale and the scale of the surface
    have R0 : 0 < R (X x) := (hRs.1 _ (memM x hx)).2
    rcases le_total (T₀ + 1) x.1 with h | h
    · rw [highR x hx h]
      have := lp x.1
      nlinarith [hxt.le_one]
    have lE : annulusRadius (4 / 5) x.1 ≤ Λ₀ := mono (pp0 x hx) (by linarith)
    have key : ∃ c : ℝ, 0 ≤ c ∧ t ≤ c * R (X x) ∧ c * Λ₀ ≤ C := by
      by_cases near : ∃ j, ‖markCoord (θ j) x‖ < 7 / 4 * r
      · obtain ⟨j, hj⟩ := near
        have k1 := (nearR x hx j hj).1
        have k2 := hxt.le_dist j
        rw [nrm] at hj
        refine ⟨100, by norm_num, by linarith, ?_⟩
        have : 0 ≤ 2 / δ * Λ₀ + 3 * Real.exp 5 := by positivity
        simp only [C]; linarith
      · push Not at near
        have f1 (j) : 173 / 100 * r ≤ ‖markCoord (θ j) x‖ := by linarith [near j]
        have hz := farS x hx f1
        have eX : X x = outerSheet (4 / 5) (u k) (StackOuter.cylinderPoint T₀ x) := farX x hx f1
        have g := hRs.2.2 k set.mem _ hz
        by_cases cl : ∃ j, ‖X x - ctr j‖ ≤ δ
        · obtain ⟨j, hj⟩ := cl
          rw [eX] at hj
          have r1 := (g.1 _ (ids j) j.1.2.2 j.2 hj).2.1
          have r2 := set.distance hζ hq hz.1 ((compact_position (by rw [e1 x hx]; exact h)).trans (by norm_num)) (ids j) j.2
          have r3 := ambient_chord_lower stack_neck (boundaryCylinderPoint (4 / 5) (a j.1.val.val j.2)) (StackOuter.cylinderPoint T₀ x)
          have r4 := holeDist_le_chord (boundaryCylinderPoint (4 / 5) (a j.1.val.val j.2)) (t := T₀) (θ := θ j) rfl (Real.Angle.coe_toReal _) hx.1.le
          have r5 := hxt.le_dist j
          have r6 := hz.1 j
          change _ ≤ 8 * centreDistance _ _ at r3
          change Real.sqrt τ ≤ centreDistance (boundaryCylinderPoint (4 / 5) (a j.1.val.val j.2)) _ at r6
          have r7 := (abs_le.mp r2).1
          rw [← eX] at r1 r7
          refine ⟨100, by norm_num, by linarith, ?_⟩
          have : 0 ≤ 2 / δ * Λ₀ + 3 * Real.exp 5 := by positivity
          simp only [C]; linarith
        · push Not at cl
          have r1 := (g.2.2.1 fun i hi hik j => by
            have hi' := Finset.mem_Ioo.mp hi
            rw [← eX]; exact (cl ⟨⟨⟨i, hi'.2⟩, hi'.1, hik⟩, j⟩).le).1
          rw [← eX] at r1
          refine ⟨2 / δ, by positivity, ?_, ?_⟩
          · have : 2 / δ * (δ / 2) = 1 := by field_simp
            linarith [mul_le_mul_of_nonneg_left r1 (show 0 ≤ 2 / δ by positivity), hxt.le_one]
          · have : 0 ≤ 100 * Λ₀ + 3 * Real.exp 5 := by positivity
            simp only [C]; linarith
    obtain ⟨c, c0, c1, c2⟩ := key
    calc annulusRadius (4 / 5) x.1 * t ≤ Λ₀ * (c * R (X x)) := mul_le_mul lE c1 hxt.pos.le hΛ₀.le
      _ = c * Λ₀ * R (X x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c2 R0.le
  · -- the variation of the scale
    have dd : 0 ≤ dist x x' := dist_nonneg
    have d1 : dist x x' ≤ 1 := by linarith [hxt.le_one]
    have dX := along x x' sg d1
    have ld : 0 ≤ annulusRadius (4 / 5) x.1 * dist x x' := mul_nonneg (lp _).le dd
    have d2 : |x.1 - x'.1| ≤ dist x x' := by rw [← Real.dist_eq]; exact le_max_left _ _
    have dlam : |annulusRadius (4 / 5) x.1 - annulusRadius (4 / 5) x'.1| ≤ 3 * (annulusRadius (4 / 5) x.1 * dist x x') := by
      refine (annulusRadius_sub_le hc hc1 (d2.trans d1)).trans ?_
      have := mul_le_mul_of_nonneg_left d2 (lp x.1).le
      linarith
    have move (j) : |‖markCoord (θ j) x'‖ - ‖markCoord (θ j) x‖| ≤ ‖markCoord (θ j) x‖ / 200 := by
      rw [nrm, nrm, ← mul_sub, abs_mul, abs_of_pos hc, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have h1 := holeDist_sub_le T₀ (θ j) x x'
      have h2 := holeDist_sub_le T₀ (θ j) x' x
      rw [dist_comm] at h2
      have h3 := hxt.le_dist j
      rw [abs_le]; constructor <;> linarith
    have pA : 0 ≤ Kc * (3 * L) * (annulusRadius (4 / 5) x.1 * dist x x') := by positivity
    have pB : 0 ≤ Ks * (3 * L) * (annulusRadius (4 / 5) x.1 * dist x x') := by positivity
    have pC : 0 ≤ 3 * Ks * (annulusRadius (4 / 5) x.1 * dist x x') := by positivity
    by_cases near : ∃ j, ‖markCoord (θ j) x‖ < 174 / 100 * r
    · obtain ⟨j, hj⟩ := near
      have hj1 : ‖markCoord (θ j) x‖ < 7 / 4 * r := by linarith
      have hj2 : ‖markCoord (θ j) x'‖ < 7 / 4 * r := by linarith [(abs_le.mp (move j)).2]
      rw [(nearR x hx j hj1).2, (nearR x' hx' j hj2).2]
      refine (lipC _ _ _ _ _ ((nearC x hx j hj1).trans (by linarith)) ((nearC x' hx' j hj2).trans (by linarith))).2.trans ?_
      have k1 := mul_le_mul_of_nonneg_left dX hKc
      linarith
    · push Not at near
      have f1 (j) : 173 / 100 * r ≤ ‖markCoord (θ j) x‖ := by linarith [near j]
      have f2 (j) : 173 / 100 * r ≤ ‖markCoord (θ j) x'‖ := by linarith [near j, (abs_le.mp (move j)).1]
      rcases le_total x.1 (T₀ + 2) with h | h
      · have k' := lipS hRs k set.mem _ (farS x hx f1) _ (farS x' hx' f2) (by rw [e1 x hx]; exact mono (pp0 x hx) (by linarith)) (by rw [e1 x' hx']; exact mono (pp0 x' hx') (by linarith [(abs_le.mp d2).1]))
        rw [e1 x hx, e1 x' hx'] at k'
        have x1 : X x = outerSheet (4 / 5) (u k) (StackOuter.cylinderPoint T₀ x) := farX x hx f1
        have x2 : X x' = outerSheet (4 / 5) (u k) (StackOuter.cylinderPoint T₀ x') := farX x' hx' f2
        rw [← x1, ← x2] at k'
        refine k'.trans ?_
        have k1 := mul_le_mul_of_nonneg_left (add_le_add dX dlam) (show 0 ≤ Ks by linarith)
        linarith
      · rw [highR x hx (by linarith), highR x' hx' (by linarith [(abs_le.mp d2).2])]
        linarith
  · -- the size of the source
    rcases le_total x.1 (T₀ + 1) with h | h
    · exact (lowq x hx h).1.trans (Bw _ (pp0 x hx) (by linarith))
    · have k' := (highq x h).1
      rw [← highX x hx h] at k'
      rw [unw x.1 (q (X x)), abs_mul, abs_of_pos (Real.exp_pos _)]
      have k0 := (Real.exp_pos (-δ' * x.1)).le
      calc _ ≤ Real.exp (-δ' * x.1) * B := mul_le_mul_of_nonneg_left k' k0
        _ ≤ B * 3 * Real.exp (-δ' * x.1) := by linarith [mul_nonneg k0 hB]
        _ ≤ _ := B3 _
  · -- the variation of the source
    have dd : 0 ≤ dist x x' := dist_nonneg
    have d1 : dist x x' ≤ 1 := dx.trans x1
    have xa : 0 ≤ t ^ α := Real.rpow_nonneg x0 _
    have hx1 : |x.1 - x'.1| ≤ dist x x' := by rw [← Real.dist_eq]; exact le_max_left _ _
    have one (b b' : Pl) (ha : b ∈ S) (hb : b' ∈ S) (sg : segment ℝ b b' ⊆ S) (h : b.1 ≤ T₀ + 1) (da : dist b b' ≤ t) (ka : 4 * L * (annulusRadius (4 / 5) b.1 * dist b b') ≤ t * R (X b)) : |q (X b) - q (X b')| ≤ B * t ^ α := by
      rcases (dist_nonneg (x := b) (y := b')).eq_or_lt with z | z
      · rw [dist_eq_zero.mp z.symm, sub_self, abs_zero]; positivity
      have R0 : 0 < R (X b) := (hRs.1 _ (memM b ha)).2
      have := surface_holder_chart (L := t / dist b b') R0 hα.le hB (by positivity) (lowq b ha h) (fun y hy => memM y (sg hy)) (fun y hy => (smooth y (sg hy)).1.continuousAt.continuousWithinAt) (fun y hy => by
        have d2 := (convex_closedBall b (dist b b')).segment_subset (mem_closedBall_self dist_nonneg) (by rw [mem_closedBall, dist_comm]) hy
        rw [mem_closedBall, dist_comm] at d2
        refine (along b y ((convex_segment b b').segment_subset (left_mem_segment ℝ b b') hy |>.trans sg) (d2.trans (da.trans x1))).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
        rw [div_mul_eq_mul_div, le_div_iff₀ z]
        have : 0 ≤ L * (annulusRadius (4 / 5) b.1 * dist b b') := mul_nonneg (by linarith) (mul_nonneg (lp _).le z.le)
        linarith) (by rw [div_mul_cancel₀ _ z.ne']; exact xκ)
      rwa [div_mul_cancel₀ _ z.ne'] at this
    have fin (h : x.1 ≤ T₀ + 2) (k' : |q (X x) - q (X x')| ≤ B * t ^ α) : |q (X x) - q (X x')| ≤ C * B * Real.exp (-δ' * x.1) * t ^ α :=
      k'.trans (mul_le_mul_of_nonneg_right (Bw _ (pp0 x hx) h) xa)
    rcases le_total x.1 (T₀ + 1) with h | h
    · exact fin (by linarith) (one x x' hx hx' sg h dx k1)
    rcases le_total x'.1 (T₀ + 1) with h' | h'
    · refine fin (by linarith [(abs_le.mp hx1).2]) ?_
      rw [abs_sub_comm]
      rw [segment_symm] at sg
      rw [dist_comm] at dx k2
      exact one x' x hx' hx sg h' dx k2
    · have a1 := (highq x h).2 x' h' d1
      have a2 := (highq x' h').1
      rw [← highX x hx h, ← highX x' hx' h'] at a1
      rw [← highX x' hx' h'] at a2
      have dα : dist x x' ^ α ≤ t ^ α := Real.rpow_le_rpow dd dx hα.le
      have dle : dist x x' ≤ t ^ α := by
        refine le_trans ?_ dα
        calc dist x x' = dist x x' ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' dd d1 hα.le hα1
      let w := δ' * (x.1 - x'.1)
      have u1 : |w| ≤ dist x x' := by
        simp only [w]
        rw [abs_mul, abs_of_nonneg hδ0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hδ').trans hx1
      have u2 : |1 - Real.exp w| ≤ 2 * t ^ α := by
        rw [abs_sub_comm]
        refine (Real.abs_exp_sub_one_le (u1.trans d1)).trans ?_
        linarith
      have id : q (X x) - q (X x') = Real.exp (-δ' * x.1) * ((Real.exp (δ' * x.1) * q (X x) - Real.exp (δ' * x'.1) * q (X x')) + Real.exp (δ' * x'.1) * q (X x') * (1 - Real.exp w)) := by
        have f1 : Real.exp (-δ' * x.1) * Real.exp (δ' * x.1) = 1 := by rw [← Real.exp_add]; simp
        have f2 : Real.exp (-δ' * x.1) * (Real.exp (δ' * x'.1) * Real.exp w) = 1 := by rw [← Real.exp_add, ← Real.exp_add]; simp only [w]; ring_nf; simp
        linear_combination (-(q (X x))) * f1 + q (X x') * f2
      rw [id, abs_mul, abs_of_pos (Real.exp_pos _)]
      have k3 : |(Real.exp (δ' * x.1) * q (X x) - Real.exp (δ' * x'.1) * q (X x')) + Real.exp (δ' * x'.1) * q (X x') * (1 - Real.exp w)| ≤ B * 3 * t ^ α := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]
        have b1 := a1.trans (mul_le_mul_of_nonneg_left dα hB)
        have b2 := mul_le_mul a2 u2 (abs_nonneg _) hB
        linarith
      calc _ ≤ Real.exp (-δ' * x.1) * (B * 3 * t ^ α) := mul_le_mul_of_nonneg_left k3 (Real.exp_pos _).le
        _ = B * 3 * Real.exp (-δ' * x.1) * t ^ α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (B3 _) xa


end Steklov.Realization.Nonlinear

module

public import SteklovLean.Realization.Assembly.StackingCollarForce
public import SteklovLean.Realization.Assembly.StackingNecks

@[expose] public section

/-! # The outer sheets of the stackings as functions of finitely many numbers

The sheet `k` is one function `liftedField` of the angles and weights of its marks, its growth and the point (`sheet_eq_lift`); this function has a
smooth extension across the edge near every point off the marks (`sheetField_germ`). `tubeHeight_local`: the parameter of the sheet on the
auxiliary normals at a mark is locally one function of these numbers and the point. -/
noncomputable section
open Set Metric Filter Topology Function
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.StackOuter (mark_sum markWeight)
namespace SteklovLean.Realization.Assembly
open Steklov.Realization.Analytic Steklov.Realization.Analytic.Collar
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {n : ℕ → ℕ} {m : ℕ}

local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The angles, the weights and the growth of the sheet `k`. -/
def sheetData {N : ℕ → ℕ} (θ s : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ) (ell k : ℕ) : LiftedData Empty (stackMarks ell N k) :=
  (fun e => e.elim, fun l => θ l.1.val.val l.2, fun e => e.elim, markWeight s, α k)

/-- **The sheet is the lifted field.** -/
theorem sheet_eq_lift {N : ℕ → ℕ} (θ s : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ) (ell k : ℕ) {p : ℝ × ℝ} (hp : T₀ ≤ p.1) :
    stackingSheetField ell N (fun r l => (θ r l : Real.Angle)) s α k (StackOuter.cylinderPoint T₀ p) = liftedField (4 / 5) 1 (sheetData θ s α ell k, p) := by
  have pole (t : ℝ) : boundaryCylinderPolePullback (4 / 5) 0 p.1 (p.2 - t) = boundaryCylinderPoleFieldExtension (4 / 5) (t : Real.Angle) (⟨p.1, hp⟩, (p.2 : Real.Angle)) := by
    rw [← boundaryCylinderPolePullback_rotate (4 / 5) (t : Real.Angle)]
    unfold boundaryCylinderPolePullback
    rw [dite_eq_left hp]
    congr 1
    refine Prod.ext rfl ?_
    change (t : Real.Angle) + ((p.2 - t : ℝ) : Real.Angle) = _
    rw [← Real.Angle.coe_add]
    congr 1
    ring
  rw [StackOuter.cylinderPoint_eq hp]
  unfold liftedField sheetData
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, div_one]
  have h := mark_sum (ell := ell) (k := k) fun r l => s r l * boundaryCylinderPoleFieldExtension (4 / 5) (θ r l : Real.Angle) (⟨p.1, hp⟩, (p.2 : Real.Angle))
  have h' : ∑ l : stackMarks ell N k, markWeight s l * boundaryCylinderPolePullback (4 / 5) 0 p.1 (p.2 - θ l.1.val.val l.2) =
      ∑ l : stackMarks ell N k, (if l.1.val.val = k then -1 else 1) * (s l.1.val.val l.2 * boundaryCylinderPoleFieldExtension (4 / 5) (θ l.1.val.val l.2 : Real.Angle) (⟨p.1, hp⟩, (p.2 : Real.Angle))) :=
    Finset.sum_congr rfl fun l _ => by rw [pole]; unfold markWeight; ring
  rw [h', h]
  change α k * upsilon (4 / 5) p.1 + _ - _ = _
  unfold stackingInterfaceField
  exact add_sub_assoc _ _ _

/-- The sheet has a smooth extension across the edge near every point off the marks. -/
theorem sheetField_germ {J : Type} [Fintype J] (D : LiftedData Empty J) {p : ℝ × ℝ} (hp : T₀ ≤ p.1) (off : ∀ l, T₀ < p.1 ∨ ((p.2 - D.2.1 l : ℝ) : Real.Angle) ≠ 0) :
    HasSmoothGerm (liftedField (U := Empty) (V := J) (4 / 5) 1) {y | T₀ ≤ y.2.1} (D, p) :=
  liftedField_germ 1 (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num) (by unfold criticality; norm_num) (D, p) hp (fun i => i.elim) (fun i => i.elim) off

/-- The data of the sheet `k` at the phases and heights `z`. -/
def heightData (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (k : ℕ) (z : StackingNormalizedHeightInput n m) : LiftedData Empty (stackMarks (m + 2) (stackingHeightSourceCount n) k) :=
  sheetData (heightAngle v z) (stackingPhysicalWaist n m v q τ z) (heightGrowth v q τ z) (m + 2) k

theorem heightData_continuous (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (k : ℕ) : Continuous (heightData (m := m) v q τ k) := by
  have hθ (r) (k : Fin (stackingHeightSourceCount n r)) : Continuous fun z : StackingNormalizedHeightInput n m => heightAngle v z r k := stackingHeightChartAngle_continuous v r k
  have hw (r) (k : Fin (stackingHeightSourceCount n r)) : Continuous fun z : StackingNormalizedHeightInput n m => stackingPhysicalWaist n m v q τ z r k := stackingPhysicalWaist_continuous v q τ r k
  have hα (k : ℕ) : Continuous fun z : StackingNormalizedHeightInput n m => heightGrowth v q τ z k := stackingPhysicalRadialGrowth_continuous v (m + 2) _ _ k
  refine Continuous.prodMk (continuous_pi fun e => e.elim) (Continuous.prodMk (continuous_pi fun l => hθ _ _) (Continuous.prodMk (continuous_pi fun e => e.elim) (Continuous.prodMk (continuous_pi fun l => ?_) (hα k))))
  exact continuous_const.mul (hw _ _)

theorem heightSheets_eq_lift (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (k : ℕ) {p : ℝ × ℝ} (hp : T₀ ≤ p.1) :
    heightSheets v q τ z k (StackOuter.cylinderPoint T₀ p) = liftedField (4 / 5) 1 (heightData v q τ k z, p) := sheet_eq_lift _ _ _ _ _ hp

/-- The points near a mark, except the mark, are off all marks of the sheet. -/
theorem marks_off {v : (i : ℕ) → Fin (n i + 1) → Real.Angle} (q τ : ℝ) {d : ℝ} {z : StackingNormalizedHeightInput n m} (sep : stackingPhaseMetricSeparated n m v z.2.1 d) {k : ℕ}
    (j : stackMarks (m + 2) (stackingHeightSourceCount n) k) {y : ℂ} (h0 : y ∈ side true) (ne : y ≠ 0) (small : ‖y‖ < min d 3 / 2) (l : stackMarks (m + 2) (stackingHeightSourceCount n) k) :
    T₀ < T₀ + y.re / (4 / 5) ∨ (((heightData v q τ k z).2.1 j + y.im / (4 / 5) - (heightData v q τ k z).2.1 l : ℝ) : Real.Angle) ≠ 0 := by
  have h0 : 0 ≤ y.re := h0
  rcases h0.lt_or_eq with h | h
  · exact .inl (by have := div_pos h (by norm_num : (0 : ℝ) < 4 / 5); linarith)
  have im0 : y.im ≠ 0 := fun h' => ne (Complex.ext h.symm h')
  have ib : |y.im / (4 / 5)| < min d 3 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), div_lt_iff₀ (by norm_num)]
    have := Complex.abs_im_le_norm y
    have := norm_nonneg y
    linarith
  refine .inr ?_
  by_cases hl : l = j
  · intro e
    rw [hl, add_sub_cancel_left, Real.Angle.coe_eq_zero_iff] at e
    obtain ⟨w, hw⟩ := e
    have w0 : w = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have ib := ib.trans_le (min_le_right _ _)
      rw [← hw, zsmul_eq_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at ib
      nlinarith [Real.pi_gt_three]
    rw [w0, zero_smul] at hw
    exact im0 (by linarith)
  · refine coe_ne_of_dist (d := d) ?_ (ib.trans_le (min_le_left _ _))
    obtain ⟨⟨i, i0, ik⟩, a⟩ := j
    obtain ⟨⟨r, r0, rk⟩, b⟩ := l
    refine marks_apart sep ⟨i0, i.isLt⟩ ⟨r0, r.isLt⟩ (by omega) a b fun e => hl ?_
    obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.mp e
    obtain rfl : r = i := Fin.ext e1
    rw [eq_of_heq e2]

/-- The length of the position does not depend on the angle of the mark. -/
theorem halfLength_angle (c θ : ℝ) (y : ℂ) : Collar.halfLength c θ y = Collar.halfLength c 0 y := by
  have h := congrArg Prod.fst (turn_halfPhase c θ y)
  change (normalPhase c (markPoint c θ y)).1 = Collar.turn θ (normalPhase c (markPoint c 0 y)).1 at h
  unfold Collar.halfLength
  rw [h, LinearIsometryEquiv.norm_map]

/-- The parameter of the sheet `u` on the auxiliary normals at the mark `θ`. -/
def tubeHeight (u : stackCylinder → ℝ) (θ : Real.Angle) (y : ℂ) : ℝ := u (StackOuter.cylinderPoint T₀ (markPoint (4 / 5) θ.toReal y)) / Collar.halfLength (4 / 5) θ.toReal y

theorem tubeHeight_eq (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ) (z : StackingNormalizedHeightInput n m) (k : ℕ) (j : stackMarks (m + 2) (stackingHeightSourceCount n) k) {y : ℂ} (h0 : y ∈ side true) :
    tubeHeight (heightSheets v q τ z k) (stackingPhysicalAngle n m v z j.1.val.val j.2) y =
      liftedField (4 / 5) 1 (heightData v q τ k z, (T₀ + y.re / (4 / 5), (heightData v q τ k z).2.1 j + y.im / (4 / 5))) / Collar.halfLength (4 / 5) 0 y := by
  have h : T₀ ≤ T₀ + y.re / (4 / 5) := le_add_of_nonneg_right (div_nonneg h0 (by norm_num))
  unfold tubeHeight
  rw [halfLength_angle, ← heightSheets_eq_lift v q τ z k h]
  congr 2
  rw [StackOuter.cylinderPoint_eq (y := markPoint (4 / 5) _ y) h, StackOuter.cylinderPoint_eq h]
  refine Prod.ext rfl ?_
  change (((stackingPhysicalAngle n m v z j.1.val.val j.2).toReal + y.im / (4 / 5) : ℝ) : Real.Angle) = ((heightAngle v z j.1.val.val j.2 + y.im / (4 / 5) : ℝ) : Real.Angle)
  rw [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_add]
  rfl

/-- **The sheet over the normals at a mark is locally one function** of its data and the point. -/
theorem tubeHeight_local {X : Type} [TopologicalSpace X] {s : Set X} {z : X → StackingNormalizedHeightInput n m} {x₀ : X} (cz : ContinuousWithinAt z s x₀) (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (q τ : ℝ)
    {d : ℝ} (sep : stackingPhaseMetricSeparated n m v (z x₀).2.1 d) {k : ℕ} (j : stackMarks (m + 2) (stackingHeightSourceCount n) k) {y₀ : ℂ} (h0 : y₀ ∈ side true) (ne : y₀ ≠ 0) (small : ‖y₀‖ < min d 3 / 2) :
    LocalProfile s (fun x => heightData v q τ k (z x)) (fun x => tubeHeight (heightSheets v q τ (z x) k) (stackingPhysicalAngle n m v (z x) j.1.val.val j.2)) x₀ y₀ := by
  let D := LiftedData Empty (stackMarks (m + 2) (stackingHeightSourceCount n) k)
  let g : D × ℂ → D × ℝ × ℝ := fun y => (y.1, (T₀ + y.2.re / (4 / 5), y.1.2.1 j + y.2.im / (4 / 5)))
  have cg : ContDiff ℝ ∞ g := by
    have re : ContDiff ℝ ∞ fun y : D × ℂ => y.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have im : ContDiff ℝ ∞ fun y : D × ℂ => y.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    have an : ContDiff ℝ ∞ fun y : LiftedData Empty (stackMarks (m + 2) (stackingHeightSourceCount n) k) × ℂ => y.1.2.1 j := by fun_prop
    exact contDiff_fst.prodMk ((contDiff_const.add (re.div_const _)).prodMk (an.add (im.div_const _)))
  obtain ⟨G, cG, eG⟩ := sheetField_germ (heightData v q τ k (z x₀)) (p := (T₀ + y₀.re / (4 / 5), (heightData v q τ k (z x₀)).2.1 j + y₀.im / (4 / 5)))
    (le_add_of_nonneg_right (div_nonneg h0 (by norm_num))) (marks_off q τ sep j h0 ne small)
  have c0 : (0 : ℝ) < 4 / 5 := by norm_num
  have c1 : (4 / 5 : ℝ) < 1 := by norm_num
  have len := zero_lt_one.trans_le (halfLength_one c0 c1 0 h0)
  have cl : ContDiffAt ℝ ∞ (Collar.halfLength (4 / 5) 0) y₀ := (markPhase_smooth c0 c1 0 y₀).fst.norm ℝ (norm_pos_iff.mp len)
  refine ⟨fun y => G (g y) / Collar.halfLength (4 / 5) 0 y.2, ((ContDiffAt.comp (heightData v q τ k (z x₀), y₀) (g := G) (f := g) cG cg.contDiffAt).div
    (ContDiffAt.comp (heightData v q τ k (z x₀), y₀) (g := Collar.halfLength (4 / 5) 0) (f := fun y : D × ℂ => y.2) cl contDiffAt_snd) len.ne').of_le (WithTop.coe_le_coe.mpr (le_top : (6 : ℕ∞) ≤ ⊤)), ?_⟩
  have t1 : Tendsto (fun y : X × ℂ => y.1) (𝓝[s ×ˢ side true] (x₀, y₀)) (𝓝[s] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun y hy => hy.1⟩
  have t2 : Tendsto (fun y : X × ℂ => (heightData v q τ k (z y.1), y.2)) (𝓝[s ×ˢ side true] (x₀, y₀)) (𝓝 (heightData v q τ k (z x₀), y₀)) :=
    ((((heightData_continuous v q τ k).tendsto _).comp cz.tendsto).comp t1).prodMk_nhds (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [((cg.continuous.tendsto _).comp t2).eventually eG, eventually_mem_nhdsWithin] with y h1 hy
  rw [tubeHeight_eq v q τ (z y.1) k j hy.2]
  exact congrArg (· / Collar.halfLength (4 / 5) 0 y.2) (h1 (le_add_of_nonneg_right (div_nonneg hy.2 (by norm_num))))


end SteklovLean.Realization.Assembly

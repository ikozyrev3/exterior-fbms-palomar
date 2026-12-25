module

public import SteklovLean.Realization.Analytic.FieldGerm
public import SteklovLean.Realization.Analytic.OuterForce
public import SteklovLean.Realization.Analytic.RimChart
public import SteklovLean.Realization.Analytic.TrackInverse

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **lem:continuity: the graphs of the outer sheets at the boundary marks.** The base point of a sheet over a point of the half annulus is defined implicitly. It is unique in the shell of the mark
and the field extends smoothly across the circle, so the base point and the height are smooth functions of the lifted finite data and the point, up to the straight edge. -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {U V : Type} [Fintype U] [Fintype V]

theorem pair_lt {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {x : E × F} {r : ℝ} (h : ‖x.1‖ < r ∧ ‖x.2‖ < r) : ‖x‖ < r := max_lt h.1 h.2

/-- The solutions converge, with continuity relative to the closed set only. -/
theorem solutions_tendsto_within {X W Y : Type*} [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace Y] [T2Space Y] {ι : Type*} {l : Filter ι} {H : X × W → Y} {p : ι → X} {w : ι → W} {x : ι → Y}
    {p₀ : X} {w₀ : W} {x₀ : Y} {K : Set W} {C : Set (X × W)} (hK : IsCompact K) (hC : IsClosed C) (hp : Tendsto p l (𝓝 p₀)) (hx : Tendsto x l (𝓝 x₀)) (wK : ∀ᶠ i in l, w i ∈ K)
    (wC : ∀ᶠ i in l, (p i, w i) ∈ C) (sol : ∀ᶠ i in l, H (p i, w i) = x i) (cont : ∀ v, (p₀, v) ∈ C → ContinuousWithinAt H C (p₀, v)) (uniq : ∀ v, (p₀, v) ∈ C → H (p₀, v) = x₀ → v = w₀) :
    Tendsto w l (𝓝 w₀) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.mpr fun u hu => ?_
  obtain ⟨v, -, hv⟩ := hK.ultrafilter_le_nhds (u.map w) (by rw [Filter.le_principal_iff]; exact hu wK)
  have tw : Tendsto w u (𝓝 v) := hv
  have t : Tendsto (fun i => (p i, w i)) u (𝓝 (p₀, v)) := (hp.mono_left hu).prodMk_nhds tw
  have mC : (p₀, v) ∈ C := hC.mem_of_tendsto t (hu wC)
  have lim : Tendsto x u (𝓝 (H (p₀, v))) := ((cont v mC).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨t, hu wC⟩)).congr' (hu sol)
  rw [← uniq v mC (tendsto_nhds_unique lim (hx.mono_left hu))]
  exact tw

/-- A map of the plane that is close to `c w` on the closed half plane `0 ≤ w₁` near a point of it has an invertible derivative there. -/
theorem halfPlane_derivative {G : ℝ × ℝ → ℝ × ℝ} {w₀ : ℝ × ℝ} {c : ℝ} (hc : 1 / 2 ≤ c) (hG : DifferentiableAt ℝ G w₀) (h0 : 0 ≤ w₀.1)
    (near : ∀ᶠ w in 𝓝 w₀, 0 ≤ w.1 → ‖G w - G w₀ - c • (w - w₀)‖ ≤ 1 / 20 * ‖w - w₀‖) : ∃ D : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, HasFDerivAt G (D : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) w₀ := by
  let L := fderiv ℝ G w₀
  have hL : HasFDerivAt G L w₀ := hG.hasFDerivAt
  have pos (v : ℝ × ℝ) (hv : 0 ≤ v.1) : ‖L v - c • v‖ ≤ 1 / 20 * ‖v‖ := by
    have t := hL.lim_real v
    have t' : Tendsto (fun a : ℝ => a • (G (w₀ + a⁻¹ • v) - G w₀) - c • v) atTop (𝓝 (L v - c • v)) := t.sub_const _
    have lim : Tendsto (fun a : ℝ => w₀ + a⁻¹ • v) atTop (𝓝 w₀) := by
      have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v
      simpa using this.const_add w₀
    refine le_of_tendsto t'.norm ?_
    filter_upwards [lim.eventually near, eventually_gt_atTop 0] with a h ha
    have hi : 0 < a⁻¹ := inv_pos.mpr ha
    have h1 := h (by change 0 ≤ w₀.1 + a⁻¹ * v.1; positivity)
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hi] at h1
    have e : a • (G (w₀ + a⁻¹ • v) - G w₀) - c • v = a • (G (w₀ + a⁻¹ • v) - G w₀ - c • a⁻¹ • v) := by
      rw [smul_sub a _ (c • a⁻¹ • v), smul_comm c a⁻¹ v, smul_inv_smul₀ ha.ne']
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    calc a * _ ≤ a * (1 / 20 * (a⁻¹ * ‖v‖)) := mul_le_mul_of_nonneg_left h1 ha.le
      _ = 1 / 20 * ‖v‖ := by field_simp
  have all (v : ℝ × ℝ) : ‖L v - c • v‖ ≤ 1 / 20 * ‖v‖ := by
    rcases le_total 0 v.1 with h | h
    · exact pos v h
    · have := pos (-v) (by change 0 ≤ -v.1; linarith)
      rwa [map_neg, smul_neg, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev, norm_neg] at this
  have inj : Function.Injective (L : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) := (injective_iff_map_eq_zero _).mpr fun v hv => by
    have h := all v
    change L v = 0 at hv
    rw [hv, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))
  exact ⟨(LinearEquiv.ofInjectiveEndo _ inj).toContinuousLinearEquiv, hL⟩

/-- The argument of `rimChart` at the mark `j` on the sheet `s = ± 1`. -/
def halfArg (c τ d s : ℝ) (j : V) (y : LiftedData U V × ℝ × ℝ) : ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ :=
  (edgeMark c (y.1.2.1 j), (y.2, s * (τ * liftedField c d (y.1, (Real.artanh c + y.2.1, y.1.2.1 j + y.2.2)))))

def horizontal (X : ExteriorAmbient) : ℝ × ℝ := (X.ofLp 0, X.ofLp 1)

theorem horizontal_contDiff : ContDiff ℝ ∞ horizontal := by unfold horizontal; fun_prop

/-- The conditions on the finite data at the scale `τ`. -/
structure HalfGood {c : ℝ} (A : FiniteDoublingData c U V) (P : LiftedData U V) (τ d : ℝ) : Prop where
  lift : IsLift A P
  high : ∀ i, Real.artanh c + 1 < (P.1 i).1
  shells : separateShells A τ
  bound : collarBound A τ d (1 / 2)
  small : ∀ k, ∀ q ∈ collarSet A (Real.sqrt τ), |doublingSheets τ d A k q| ≤ Real.sqrt τ

/-- The shell of increments. -/
def markShell (c ρ : ℝ) : Set (ℝ × ℝ) := {w | 0 ≤ w.1 ∧ 3 * ρ / 2 ≤ c * ‖w‖ ∧ c * ‖w‖ ≤ 5 * ρ}

theorem markShell_closed (c ρ : ℝ) : IsClosed (markShell c ρ) :=
  (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const (continuous_const.mul continuous_norm)).inter (isClosed_le (continuous_const.mul continuous_norm) continuous_const))

/-- The field at a point of the collar, with its smooth extension. -/
theorem collar_field {c τ d : ℝ} (hc : 0 < c) (hc1 : c < 1) (hcrit : criticality c ≠ 0) (hρ : 0 < Real.sqrt τ) {A : FiniteDoublingData c U V} {P : LiftedData U V} (G : HalfGood A P τ d) (k : Fin 2) (j : V)
    {q : HalfCylinder (Real.artanh c)} (hq : q ∈ collarSet A (Real.sqrt τ)) : let w := collarLift (A.boundaryAngle j) q
      halfArg c τ d (if k = 0 then -1 else 1) j (P, w) = (edgeMark c (P.2.1 j), (w, doublingSheets τ d A k q)) ∧
      HasSmoothGerm (liftedField (U := U) (V := V) c d) {y | Real.artanh c ≤ y.2.1} (P, (Real.artanh c + w.1, P.2.1 j + w.2)) := by
  intro w
  let z : ℝ × ℝ := (Real.artanh c + w.1, P.2.1 j + w.2)
  have z1 : z.1 = q.1 := add_sub_cancel _ _
  have zt : Real.artanh c ≤ z.1 := z1 ▸ q.1.2
  have zq : StackOuter.cylinderPoint (Real.artanh c) z = q := by
    rw [StackOuter.cylinderPoint_eq zt]
    refine Prod.ext (Subtype.ext z1) ?_
    let a : Real.Angle := A.boundaryAngle j
    let b : Real.Angle := q.2
    have ha : a = ((P.2.1 j : ℝ) : Real.Angle) := G.lift.boundary j
    change ((P.2.1 j + Real.Angle.toReal (b - a) : ℝ) : Real.Angle) = b
    rw [Real.Angle.coe_add, Real.Angle.coe_toReal, ← ha, add_sub_cancel]
  have off (i) : OffPole z (P.1 i) := fun e => by
    have h := congrArg norm e
    rw [Complex.norm_exp, Complex.norm_exp] at h
    have h' := Real.exp_injective h
    simp at h'
    linarith [G.high i, hq.2, z1]
  have off' (j' : V) : Real.artanh c < z.1 ∨ ((z.2 - P.2.1 j' : ℝ) : Real.Angle) ≠ 0 := by
    by_contra! h
    have h1 : z.1 = Real.artanh c := le_antisymm h.1 zt
    have h2 : (z.2 : Real.Angle) = P.2.1 j' := by have := h.2; rwa [Real.Angle.coe_sub, sub_eq_zero] at this
    have e : q = boundaryCylinderPoint c (A.boundaryAngle j') := by
      rw [← zq, StackOuter.cylinderPoint_eq zt]
      exact Prod.ext (Subtype.ext h1) (h2.trans (G.lift.boundary j').symm)
    have := hq.1 (.inr j')
    change _ ≤ centreDistance (boundaryCylinderPoint c (A.boundaryAngle j')) q at this
    rw [e, centreDistance, dist_self] at this
    linarith
  refine ⟨?_, liftedField_germ d hc hc1 hcrit (P, z) zt G.high off off'⟩
  have e := field_eq_liftedField (d := d) G.lift zt off
  rw [zq] at e
  unfold halfArg
  rw [sheet_value, e]

/-- **The points of the outer sheet at a boundary mark are smooth functions of the lifted data and the point.** As `exists_outer_solution`: the point `x` over which the point `q` of the sheet lies need not
be in the half annulus; it is enough that `19/10 √τ < ‖x₀‖ < 22/5 √τ`. -/
theorem exists_half_outer_solution : ∃ δ : ℝ, 0 < δ ∧ ∀ {d τ : ℝ}, 0 < d → d < 1 / 2 → 0 < τ → Real.sqrt τ ≤ δ → let c := realizationCriticalParameter d
    ∀ (A₀ : FiniteDoublingData c U V) (P₀ : LiftedData U V) (k : Fin 2) (j : V), HalfGood A₀ P₀ τ d → ∀ x₀ : ℝ × ℝ, 19 / 10 * Real.sqrt τ < ‖x₀‖ → ‖x₀‖ < 22 / 5 * Real.sqrt τ →
      ∀ q₀ ∈ collarSet A₀ (Real.sqrt τ), centreDistance (boundaryCylinderPoint c (A₀.boundaryAngle j)) q₀ ≤ 15 * Real.sqrt τ → collarCoord c (A₀.boundaryAngle j) (outerSheet c (doublingSheets τ d A₀ k) q₀) = x₀ →
        ∃ (W : LiftedData U V × ℝ × ℝ → ℝ × ℝ) (Z : LiftedData U V × ℝ × ℝ → ℝ), ContDiffAt ℝ 6 W (P₀, x₀) ∧ ContDiffAt ℝ 6 Z (P₀, x₀) ∧
          ∀ᶠ y : LiftedData U V × ℝ × ℝ in 𝓝 (P₀, x₀), ∀ A : FiniteDoublingData c U V, HalfGood A y.1 τ d →
            ∀ q ∈ collarSet A (Real.sqrt τ), centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q ≤ 15 * Real.sqrt τ → collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A k) q) = y.2 →
              collarLift (A.boundaryAngle j) q = W y ∧ rimHeight c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A k) q) = Z y := by
  obtain ⟨ε, hε, chart⟩ := exists_rimChart_size
  obtain ⟨δ₁, h₁, box⟩ := collarSource_bounds
  refine ⟨min δ₁ (min (ε / 400) (1 / 1000)), by positivity, ?_⟩
  intro d τ hd hd1 ht hs c A₀ P₀ k j G₀ x₀ n1 n2 q₀ hq₀ dist₀ sol₀
  have hc2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)).2
  have hcrit : criticality c ≠ 0 := by rw [realizationCriticalParameter_criticality (by linarith : d ≤ 1)]; exact hd.ne'
  have hn : 1 / 4 ≤ neckScale c := critical_neck_lower hd hd1
  set ρ := Real.sqrt τ with eρ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have s1 : ρ ≤ δ₁ := hs.trans (min_le_left _ _)
  have s2 : ρ ≤ ε / 400 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : ρ ≤ 1 / 1000 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have pi3 := Real.pi_gt_three
  let s : ℝ := if k = 0 then -1 else 1
  let H : LiftedData U V × ℝ × ℝ → ℝ × ℝ := fun y => horizontal (rimChart (halfArg c τ d s j y))
  let C : Set (LiftedData U V × ℝ × ℝ) := {y | y.2 ∈ markShell c ρ}
  have hC : IsClosed C := (markShell_closed c ρ).preimage continuous_snd
  have wide {w : ℝ × ℝ} (hw : w ∈ markShell c ρ) : ‖w‖ ≤ 10 * ρ := by nlinarith [hw.2.2, norm_nonneg w]
  -- increments and points
  have back {A : FiniteDoublingData c U V} {P : LiftedData U V} (G : HalfGood A P τ d) {w : ℝ × ℝ} (hw : w ∈ markShell c ρ) :
      ∃ q ∈ collarSet A ρ, collarLift (A.boundaryAngle j) q = w := by
    have nx : ‖c • w‖ = c * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
    have h1 : 0 ≤ (c • w).1 := mul_nonneg hc0.le hw.1
    obtain ⟨-, b2, b3, b4⟩ := box hc2 hc1 hρ s1 (A.boundaryAngle j) (c • w) h1 (by rw [nx]; exact hw.2.1) (by rw [nx]; exact hw.2.2)
    refine ⟨collarSource c (A.boundaryAngle j) (c • w), ⟨fun e => ?_, b2⟩, ?_⟩
    · by_cases he : e = .inr j
      · subst he; exact b3
      · by_contra! h
        exact disjoint_left.mp (G.shells he) (show centreDistance (seamPole A e) _ ≤ 16 * ρ by linarith) (show centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) _ ≤ 16 * ρ by linarith)
    · rw [collarSource_lift hc0 _ _ h1 (by rw [nx]; linarith [hw.2.2]), inv_smul_smul₀ hc0.ne']
  have value {A : FiniteDoublingData c U V} {P : LiftedData U V} (G : HalfGood A P τ d) {q : HalfCylinder (Real.artanh c)} (hq : q ∈ collarSet A ρ) :
      collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A k) q) = H (P, collarLift (A.boundaryAngle j) q) ∧
        rimHeight c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A k) q) = (rimChart (halfArg c τ d s j (P, collarLift (A.boundaryAngle j) q))).ofLp 2 := by
    have r := rim_components (a := A.boundaryAngle j) (G.lift.boundary j) q (doublingSheets τ d A k)
    have e := (collar_field hc0 hc1 hcrit hρ G k j hq).1
    change _ = horizontal (rimChart (halfArg c τ d s j _)) ∧ _ = (rimChart (halfArg c τ d s j _)).ofLp 2
    rw [e]
    exact r
  have fwd {A : FiniteDoublingData c U V} {P : LiftedData U V} (G : HalfGood A P τ d) {x : ℝ × ℝ} (x1 : 19 / 10 * ρ < ‖x‖) (x2 : ‖x‖ < 22 / 5 * ρ) {q : HalfCylinder (Real.artanh c)} (hq : q ∈ collarSet A ρ)
      (hd' : centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q ≤ 15 * ρ) (e : collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A k) q) = x) :
      let w := collarLift (A.boundaryAngle j) q
      0 ≤ w.1 ∧ 3 * ρ / 2 < c * ‖w‖ ∧ c * ‖w‖ < 5 * ρ := by
    intro w
    have w0 : 0 ≤ w.1 := sub_nonneg.mpr q.1.2
    have w1 : ‖w‖ ≤ 360 * ρ := (collarLift_le_distance hn _ q).trans (by linarith)
    have f1 : |doublingSheets τ d A k q| ≤ ρ := G.small k q hq
    have nb : ‖((w, doublingSheets τ d A k q) : (ℝ × ℝ) × ℝ)‖ ≤ ‖w‖ + ρ := norm_prod_le_iff.mpr ⟨by linarith, by change |_| ≤ _; linarith [norm_nonneg w]⟩
    obtain ⟨-, z, lin⟩ := chart hd hd1.le (P.2.1 j)
    have h := lin 0 (w, doublingSheets τ d A k q) (by simpa using hε) (by linarith)
    rw [z, ← (rim_components (a := A.boundaryAngle j) (G.lift.boundary j) q (doublingSheets τ d A k)).1, e, sub_zero, sub_zero] at h
    change ‖x - c • (w - 0)‖ ≤ _ at h
    rw [sub_zero] at h
    have nx : ‖c • w‖ = c * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
    have t1 := norm_sub_norm_le x (c • w)
    have t2 := norm_sub_norm_le (c • w) x
    rw [norm_sub_rev] at t2
    rw [nx] at t1 t2
    have cw : ‖w‖ / 2 ≤ c * ‖w‖ := by nlinarith [norm_nonneg w]
    exact ⟨w0, by linarith, by linarith⟩
  -- the map is close to `c w` on the shell
  have close {w w' : ℝ × ℝ} (hw : w ∈ markShell c ρ) (hw' : w' ∈ markShell c ρ) : ‖H (P₀, w') - H (P₀, w) - c • (w' - w)‖ ≤ 1 / 20 * ‖w' - w‖ := by
    obtain ⟨q, hq, rfl⟩ := back G₀ hw
    obtain ⟨q', hq', rfl⟩ := back G₀ hw'
    have n1 := wide hw
    have n2 := wide hw'
    have f1 : |doublingSheets τ d A₀ k q| ≤ ρ := G₀.small k q hq
    have f2 : |doublingSheets τ d A₀ k q'| ≤ ρ := G₀.small k q' hq'
    have l1 := G₀.bound k q hq q' hq'
    have l2 := collarLift_difference (A₀.boundaryAngle j) q q' (by linarith) (by linarith)
    have h := (chart hd hd1.le (P₀.2.1 j)).2.2 (collarLift (A₀.boundaryAngle j) q, doublingSheets τ d A₀ k q) (collarLift (A₀.boundaryAngle j) q', doublingSheets τ d A₀ k q')
      (pair_lt ⟨by linarith, by change |_| < _; linarith⟩) (pair_lt ⟨by linarith, by change |_| < _; linarith⟩)
    have e1 := (collar_field hc0 hc1 hcrit hρ G₀ k j hq).1
    have e2 := (collar_field hc0 hc1 hcrit hρ G₀ k j hq').1
    change ‖horizontal (rimChart (halfArg c τ d s j _)) - horizontal (rimChart (halfArg c τ d s j _)) - _‖ ≤ _
    rw [e1, e2]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine norm_prod_le_iff.mpr ⟨le_rfl, ?_⟩
    change |doublingSheets τ d A₀ k q' - doublingSheets τ d A₀ k q| ≤ ‖collarLift (A₀.boundaryAngle j) q' - collarLift (A₀.boundaryAngle j) q‖
    linarith
  -- a smooth extension at every point of the shell
  have germ {w : ℝ × ℝ} (hw : w ∈ markShell c ρ) : ∃ E : LiftedData U V × ℝ × ℝ → ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ, ContDiffAt ℝ 6 (fun y => rimChart (E y)) (P₀, w) ∧
      ∀ᶠ y in 𝓝 (P₀, w), 0 ≤ y.2.1 → halfArg c τ d s j y = E y := by
    obtain ⟨q, hq, rfl⟩ := back G₀ hw
    obtain ⟨e, Φ, cΦ, eΦ⟩ := collar_field hc0 hc1 hcrit hρ G₀ k j hq
    set w := collarLift (A₀.boundaryAngle j) q
    let m : LiftedData U V × ℝ × ℝ → LiftedData U V × ℝ × ℝ := fun y => (y.1, (Real.artanh c + y.2.1, y.1.2.1 j + y.2.2))
    have cm : ContDiff ℝ ∞ m := by unfold m; fun_prop
    let E : LiftedData U V × ℝ × ℝ → ((ℝ × ℝ) × ℝ × ℝ) × (ℝ × ℝ) × ℝ := fun y => (edgeMark c (y.1.2.1 j), (y.2, s * (τ * Φ (m y))))
    have eE : ∀ᶠ y in 𝓝 (P₀, w), 0 ≤ y.2.1 → halfArg c τ d s j y = E y := by
      filter_upwards [(cm.continuous.tendsto (P₀, w)).eventually eΦ] with y h hy
      have := h (show Real.artanh c ≤ Real.artanh c + y.2.1 by linarith)
      change (_, (_, s * (τ * liftedField c d (m y)))) = _
      rw [this]
    have E0 : E (P₀, w) = (edgeMark c (P₀.2.1 j), (w, doublingSheets τ d A₀ k q)) := (eE.self_of_nhds hw.1).symm.trans e
    have cE : ContDiffAt ℝ ∞ E (P₀, w) := by
      have a : ContDiffAt ℝ ∞ (fun y => Φ (m y)) (P₀, w) := ContDiffAt.comp (P₀, w) (g := Φ) (f := m) cΦ cm.contDiffAt
      have b : ContDiff ℝ ∞ fun y : LiftedData U V × ℝ × ℝ => edgeMark c (y.1.2.1 j) := by unfold edgeMark; fun_prop
      exact b.contDiffAt.prodMk (contDiffAt_snd.prodMk (contDiffAt_const.mul (contDiffAt_const.mul a)))
    have r := (chart hd hd1.le (P₀.2.1 j)).1 (w, doublingSheets τ d A₀ k q) (pair_lt ⟨by linarith [wide hw], by change |_| < _; linarith [G₀.small k q hq]⟩)
    exact ⟨E, ContDiffAt.comp (P₀, w) (g := rimChart) (f := E) (by rw [E0]; exact r) (cE.of_le (by simp)), eE⟩
  have cont (w : ℝ × ℝ) (hw : (P₀, w) ∈ C) : ContinuousWithinAt H C (P₀, w) := by
    obtain ⟨E, cE, eE⟩ := germ hw
    have a : ContinuousAt (fun y => horizontal (rimChart (E y))) (P₀, w) := horizontal_contDiff.continuous.continuousAt.comp cE.continuousAt
    refine a.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds eE, self_mem_nhdsWithin] with y h hy
      change horizontal (rimChart (halfArg c τ d s j y)) = _
      rw [h hy.1]
    · change horizontal (rimChart (halfArg c τ d s j _)) = _
      rw [eE.self_of_nhds hw.1]
  let w₀ := collarLift (A₀.boundaryAngle j) q₀
  obtain ⟨p1, p2, p3⟩ := fwd G₀ n1 n2 hq₀ dist₀ sol₀
  have m₀ : w₀ ∈ markShell c ρ := ⟨p1, p2.le, p3.le⟩
  have H₀ : H (P₀, w₀) = x₀ := (value G₀ hq₀).1.symm.trans sol₀
  have uniq (v : ℝ × ℝ) (hv : (P₀, v) ∈ C) (e : H (P₀, v) = x₀) : v = w₀ := by
    have h := close m₀ hv
    rw [e, H₀, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hc0] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (v - w₀)]) (norm_nonneg _)))
  obtain ⟨E, cE, eE⟩ := germ m₀
  let Ht : LiftedData U V × ℝ × ℝ → ℝ × ℝ := fun y => horizontal (rimChart (E y))
  have cHt : ContDiffAt ℝ 6 Ht (P₀, w₀) := ContDiffAt.comp (P₀, w₀) (g := horizontal) (horizontal_contDiff.of_le (by simp)).contDiffAt cE
  have eH : ∀ᶠ y in 𝓝 (P₀, w₀), 0 ≤ y.2.1 → H y = Ht y := eE.mono fun y h hy => by
    change horizontal (rimChart (halfArg c τ d s j y)) = _
    rw [h hy]
  have Ht₀ : Ht (P₀, w₀) = x₀ := (eH.self_of_nhds p1).symm.trans H₀
  have inc : Tendsto (fun w : ℝ × ℝ => (P₀, w)) (𝓝 w₀) (𝓝 (P₀, w₀)) := (Continuous.prodMk_right P₀).tendsto w₀
  obtain ⟨D, hD⟩ := halfPlane_derivative (G := fun w => Ht (P₀, w)) (w₀ := w₀) hc2
    ((cHt.comp w₀ (f := fun w : ℝ × ℝ => (P₀, w)) (by fun_prop : ContDiff ℝ 6 fun w : ℝ × ℝ => (P₀, w)).contDiffAt).differentiableAt (by norm_num)) p1 (by
      have cn : Continuous fun w : ℝ × ℝ => c * ‖w‖ := continuous_const.mul continuous_norm
      filter_upwards [inc.eventually eH, cn.continuousAt.eventually_const_lt p2, cn.continuousAt.eventually_lt_const p3] with w h1 h2 h3 hw
      rw [← h1 hw, ← eH.self_of_nhds p1]
      exact close m₀ ⟨hw, h2.le, h3.le⟩)
  obtain ⟨W, cW, eW, near⟩ := exists_local_solution (H := Ht) (p₀ := P₀) (w₀ := w₀) (n := 6) (by norm_num) cHt hD
  rw [Ht₀] at cW eW
  -- the solutions over all nearby data
  let S : Set ((LiftedData U V × ℝ × ℝ) × ℝ × ℝ) := {a | (a.1.1, a.2) ∈ C ∧ H (a.1.1, a.2) = a.1.2}
  let l : Filter ((LiftedData U V × ℝ × ℝ) × ℝ × ℝ) := comap Prod.fst (𝓝 (P₀, x₀)) ⊓ 𝓟 S
  have tl : Tendsto (Prod.fst : (LiftedData U V × ℝ × ℝ) × ℝ × ℝ → _) l (𝓝 (P₀, x₀)) := tendsto_comap.mono_left inf_le_left
  have hS : ∀ᶠ a in l, a ∈ S := mem_inf_of_right (mem_principal_self S)
  have tp : Tendsto (fun a : (LiftedData U V × ℝ × ℝ) × ℝ × ℝ => a.1.1) l (𝓝 P₀) := (continuous_fst.tendsto _).comp tl
  have t := solutions_tendsto_within (l := l) (H := H) (p := fun a => a.1.1) (w := fun a => a.2) (x := fun a => a.1.2) (K := closedBall 0 (10 * ρ)) (isCompact_closedBall _ _) hC tp
    ((continuous_snd.tendsto _).comp tl) (hS.mono fun a h => mem_closedBall_zero_iff.mpr (wide h.1)) (hS.mono fun a h => h.1) (hS.mono fun a h => h.2) cont uniq
  have good : ∀ᶠ a in l, a.2 = W a.1 := by
    filter_upwards [(tp.prodMk_nhds t).eventually near, (tp.prodMk_nhds t).eventually eH, hS] with a h1 h2 h3
    have e : Ht (a.1.1, a.2) = a.1.2 := (h2 h3.1.1).symm.trans h3.2
    change W (a.1.1, Ht (a.1.1, a.2)) = a.2 at h1
    rw [e] at h1
    exact h1.symm
  have tW : Tendsto (fun y : LiftedData U V × ℝ × ℝ => (y.1, W y)) (𝓝 (P₀, x₀)) (𝓝 (P₀, w₀)) := by
    have := cW.continuousAt.tendsto
    rw [eW] at this
    exact (continuous_fst.tendsto _).prodMk_nhds this
  refine ⟨W, fun y => (rimChart (E (y.1, W y))).ofLp 2, cW, ?_, ?_⟩
  · have a : ContDiffAt ℝ 6 (fun y : LiftedData U V × ℝ × ℝ => (y.1, W y)) (P₀, x₀) := contDiffAt_fst.prodMk cW
    have b : ContDiffAt ℝ 6 (fun y : LiftedData U V × ℝ × ℝ => (rimChart (E y)).ofLp 2) (P₀, W (P₀, x₀)) := by
      rw [eW]
      exact ContDiffAt.comp (P₀, w₀) (g := fun X : ExteriorAmbient => X.ofLp 2) (by fun_prop : ContDiff ℝ 6 fun X : ExteriorAmbient => X.ofLp 2).contDiffAt cE
    exact ContDiffAt.comp (P₀, x₀) (g := fun y : LiftedData U V × ℝ × ℝ => (rimChart (E y)).ofLp 2) b a
  · filter_upwards [eventually_comap.mp (eventually_inf_principal.mp good), tW.eventually eE, (continuousAt_snd (p := (P₀, x₀))).norm.eventually (lt_mem_nhds n1),
      (continuousAt_snd (p := (P₀, x₀))).norm.eventually (gt_mem_nhds n2)] with y hy hE x1 x2 A G q hq dq sol
    obtain ⟨r1, r2, r3⟩ := fwd G x1 x2 hq dq sol
    have v := value G hq
    have e : collarLift (A.boundaryAngle j) q = W y := hy (y, collarLift (A.boundaryAngle j) q) rfl ⟨⟨r1, r2.le, r3.le⟩, v.1.symm.trans sol⟩
    refine ⟨e, ?_⟩
    rw [v.2, e, hE (by rw [← e]; exact r1)]


end Steklov.Realization.Analytic

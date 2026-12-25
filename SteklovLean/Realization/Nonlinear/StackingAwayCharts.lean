module

public import SteklovLean.Realization.Analytic.CatenoidConormal
public import SteklovLean.Realization.Nonlinear.DoublingAwayCharts
public import SteklovLean.Realization.Nonlinear.StackRadiusLower

@[expose] public section

/-! **lem:nonlinear, first assertion: the sheets of the stacking away from the collars are charts with edge.** At every point with the flat distance at least `1.73 R` from all marks, `R = (5/2) √τ`, the sheet is an `EdgeChart` of the surface on `t ≥ artanh (4/5)`,
with the edge direction `∂_t` and the derivative bound `m λ(t)`; `m` does not depend on `τ` and the data. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter hiding planeC
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar SteklovLean.Realization.Finite.ForceBallField
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3000000
local instance localInstance_fab19d69_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- The sheet `O` belongs to the surface `M` where it is at least `4√τ` from the axes of the marks; `rad` are the horizontal radii of the half bridges. -/
def StackRetained {J : Type} (τ : ℝ) (θ : J → ℝ) (rad : J → ExteriorAmbient → ℝ) (O : ℝ × ℝ → ExteriorAmbient) (M : Set ExteriorAmbient) : Prop :=
  ∀ y : ℝ × ℝ, T₀ ≤ y.1 → (∀ j, 37 / 10 * Real.sqrt τ < ‖markCoord (θ j) y‖) → (∀ j, 43 / 10 * Real.sqrt τ < ‖markCoord (θ j) y‖ ∨ 4 * Real.sqrt τ ≤ rad j (O y)) → O y ∈ M

theorem stacking_sheets_away (n : ℕ → ℕ) (m : ℕ) {C d : ℝ} (hd : 0 < d) {q₀ : ℝ} (hq : 0 < q₀) (hq1 : q₀ ≤ 1) :
    ∃ ζ μ : ℝ, 0 < ζ ∧ 0 < μ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated n m v z.2.1 d → stackingPhysicalNormalizedEndData n m v q₀ τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q₀ ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let s := stackingPhysicalWaist n m v q₀ τ z
      let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount n i) → StackHalfBridge, ∀ k, sheetSetting a o p (m + 2) (Real.sqrt τ) ζ u D k →
        let θ := markAngle (ell := m + 2) (k := k) a
        let O := fun y => outerSheet (4 / 5) (u k) (StackOuter.cylinderPoint T₀ y)
        let M := stackSurface a o p (m + 2) (Real.sqrt τ) u D
        StackRetained τ θ (fun j => stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)) O M ∧
        ∀ x : ℝ × ℝ, T₀ ≤ x.1 → (∀ j, 173 / 100 * (5 / 2 * Real.sqrt τ) ≤ ‖markCoord (θ j) x‖) →
          EdgeChart M {y | T₀ ≤ y.1} (1, 0) (μ * annulusRadius (4 / 5) x.1) O x := by
  let KK := ∑ k ∈ Finset.Icc 1 (m + 2), (Fintype.card (stackMarks (m + 2) (stackingHeightSourceCount n) k) : ℝ)
  have hKK : 0 ≤ KK := Finset.sum_nonneg fun _ _ => by positivity
  let L := 8 * ((m + 2 : ℕ) : ℝ) + KK * (stackSize n m * Real.exp 1)
  have hN := stackSize_pos n m
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨ε, μ, hε, hμ, lower⟩ := stacking_sheet_lower hL
  obtain ⟨K, r, δ, hK, hr, hδ, radius⟩ := stackRadius_flat_lower
  obtain ⟨ε₁, hε₁, position⟩ := stack_sheet_position
  let κ := 1 / (20 * K)
  have hκ : 0 < κ := by positivity
  refine ⟨min κ (1 / 4), μ, by positivity, hμ, ?_⟩
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stackFactor_small n m hκ, stack_middle_slope n m hd hκ, stacking_base_extends n m (C := C) (d := d) hq hq1, stack_sheet_size n m (show 0 < ε₁ / 2 by positivity), stack_physical_exterior n m,
    Analytic.root_log_sq_small (show 0 < ε / 2 by positivity), self_mem_nhdsWithin, ht0.eventually_lt_const (show 0 < d / 3 by positivity),
    hrt.eventually_lt_const (show 0 < min (min (1 / 40000) (δ / 41)) (r / κ) by positivity), Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 1 C))]
    with τ f1 slope ext size sphere sm2 ht hτd hρ hlog
  change 0 < τ at ht
  intro v z hz sep data β a s u o p D k set θ O M
  have hr0 : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  obtain ⟨hρ', hρ3⟩ := lt_min_iff.mp hρ
  obtain ⟨hρ1, hρ2⟩ := lt_min_iff.mp hρ'
  have lC : max 1 C ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have lg : 1 ≤ |Real.log τ| := (le_max_left _ _).trans lC
  have hz' : ‖z.2.2‖ < |Real.log τ| := hz.trans_le ((le_max_right _ _).trans lC)
  have log0 : Real.log τ ≤ -1 := hlog.trans (neg_le_neg (le_max_left _ _))
  have ht1 : τ ≤ Real.exp (-1) := (Real.log_le_iff_le_exp ht).mp log0
  have ht2 : τ < 1 := ht1.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hk := set.mem
  have et : Real.exp (-|Real.log τ|) = τ := by rw [abs_of_nonpos (by linarith), neg_neg, Real.exp_log ht]
  obtain ⟨mass, growth⟩ := stack_physical_bounds hq hq1 ht hz' et data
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
  have hsmall : τ * |Real.log τ| * (1 + |Real.log (Real.sqrt τ)|) ≤ ε * Real.sqrt τ := by
    have e1 : |Real.log (Real.sqrt τ)| = |Real.log τ| / 2 := by rw [Real.log_sqrt ht.le, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e2 : 1 + |Real.log τ| / 2 ≤ 2 * |Real.log τ| := by linarith
    calc τ * |Real.log τ| * (1 + |Real.log (Real.sqrt τ)|) ≤ τ * |Real.log τ| * (2 * |Real.log τ|) := by rw [e1]; gcongr
      _ = 2 * (Real.sqrt τ * |Real.log τ| ^ 2) * Real.sqrt τ := by linear_combination (-2 * |Real.log τ| ^ 2) * Real.mul_self_sqrt ht.le
      _ ≤ 2 * (ε / 2) * Real.sqrt τ := by gcongr
      _ = _ := by ring
  let pt : ℝ × ℝ → stackCylinder := StackOuter.cylinderPoint T₀
  -- the base region
  have cd (j : stackMarks (m + 2) (stackingHeightSourceCount n) k) (y : ℝ × ℝ) (hT : T₀ ≤ y.1) (h : centreDistance (stackCentre a j) (pt y) ≤ 1 / 2000) :
      ‖markCoord (θ j) y‖ ≤ 101 / 100 * centreDistance (stackCentre a j) (pt y) := by
    have := chord_flat_lower (c := 4 / 5) (by rw [stack_scale]; norm_num) (stackCentre a j) (t := T₀) (θ := θ j) rfl (Real.Angle.coe_toReal _) hT h
    rwa [annulusRadius_side, ← norm_markCoord] at this
  have base (y : ℝ × ℝ) (hT : T₀ ≤ y.1) (hy : ∀ j, 37 / 10 * Real.sqrt τ < ‖markCoord (θ j) y‖) : pt y ∈ stackBase a (m + 2) (Real.sqrt τ) k := by
    intro j
    by_contra! h
    linarith [hy j, cd j y hT (by linarith)]
  -- membership in the cut sheet
  have cut (y : ℝ × ℝ) (hT : T₀ ≤ y.1) (hy : ∀ j, 37 / 10 * Real.sqrt τ < ‖markCoord (θ j) y‖)
      (hy' : ∀ j, 43 / 10 * Real.sqrt τ < ‖markCoord (θ j) y‖ ∨ 4 * Real.sqrt τ ≤ stackRadius (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (O y)) : pt y ∈ stackCut a o p (m + 2) (Real.sqrt τ) k (u k) := by
    refine set.cut_mem hr0 (base y hT hy) fun j hj => ?_
    rcases hy' j with h | h
    swap
    · exact h
    have h1 := cd j y hT (by linarith)
    rw [norm_markCoord] at h1 h
    have hi : 0 < j.1.val.val ∧ j.1.val.val < m + 2 := ⟨j.1.2.1, j.1.val.2⟩
    have ho : |o j.1.val.val j.2| ≤ κ * Real.sqrt τ := (stack_middle_bound hq hq1 ht ht2 hz' sep (by linarith) data _ hi j.2).1.trans f1
    have hp : |p j.1.val.val j.2| ≤ κ * Real.sqrt τ := (slope v q₀ z hq hq1 hz' sep data _ hi j.2).2
    have hη : κ * Real.sqrt τ < r := by rw [lt_div_iff₀ hκ] at hρ3; linarith
    have n1 : ‖annulusCylinderPosition (4 / 5) (stackCentre a j)‖ = 1 := (annulusCylinderPosition_sphere_iff (by norm_num) (by norm_num) _).mpr rfl
    have n4 : ‖annulusCylinderPosition (4 / 5) (pt y)‖ ≤ 4 := by
      have h2 := norm_le_norm_sub_add (annulusCylinderPosition (4 / 5) (pt y)) (annulusCylinderPosition (4 / 5) (stackCentre a j))
      rw [← dist_eq_norm, dist_comm] at h2
      change _ ≤ centreDistance (stackCentre a j) (pt y) + _ at h2
      linarith
    have sh := set.shift _ (base y hT hy) n4
    have sh' : ‖O y - annulusCylinderPosition (4 / 5) (pt y)‖ ≤ κ * Real.sqrt τ := sh.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr0.le)
    have sh4 : ‖O y - annulusCylinderPosition (4 / 5) (pt y)‖ ≤ 1 / 4 * Real.sqrt τ := sh.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr0.le)
    have fin := radius (a j.1.val.val j.2) _ _ _ ho hp hη y (O y) hT (by change holeDist T₀ (θ j) y ≤ δ; linarith) (by change ‖O y - annulusCylinderPosition (4 / 5) (pt y)‖ ≤ _; linarith)
    change 98 / 100 * (4 / 5 * holeDist T₀ (θ j) y) ≤ _ + K * (κ * Real.sqrt τ + ‖O y - annulusCylinderPosition (4 / 5) (pt y)‖) at fin
    have e : K * (κ * Real.sqrt τ + κ * Real.sqrt τ) = Real.sqrt τ / 10 := by simp only [κ]; field_simp; norm_num
    have k1 := mul_le_mul_of_nonneg_left (add_le_add_right sh' (κ * Real.sqrt τ)) hK.le
    rw [e] at k1
    linarith
  have mem (y : ℝ × ℝ) (h : pt y ∈ stackCut a o p (m + 2) (Real.sqrt τ) k (u k)) : O y ∈ M := .inl (mem_iUnion.mpr ⟨⟨k, hk⟩, mem_image_of_mem _ h⟩)
  refine ⟨fun y hT h1 h2 => mem y (cut y hT h1 h2), fun x hx far => ?_⟩
  -- the points outside the collars
  let U : Set (ℝ × ℝ) := {y | ∀ j, 43 / 10 * Real.sqrt τ < ‖markCoord (θ j) y‖}
  have hU : IsOpen U := by
    simp only [U, setOf_forall, norm_markCoord]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_const.mul (holeDist_continuous _ _))
  have hxU : x ∈ U := fun j => by linarith [far j]
  have into : ∀ᶠ y in 𝓝[{y | T₀ ≤ y.1}] x, O y ∈ M := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with y h1 h2
    exact mem y (cut y h2 (fun j => by linarith [h1 j]) fun j => .inl (h1 j))
  have low (y : ℝ × ℝ) (hy : y ∈ U) (hT : T₀ < y.1) : LowerAt O (μ * annulusRadius (4 / 5) y.1) y := by
    refine lower τ ht ht1 (β k) θ (markWeight s) (u k) hb hw (fun r hr x hx => sheet_wallField a s β hr hx) (Real.sqrt τ) hr0 (by linarith) hsmall y ?_
    refine mem_interior.mpr ⟨U ∩ {y | T₀ < y.1}, fun w hw' => ⟨hw'.2.le, fun j => ?_⟩, hU.inter (isOpen_lt continuous_const continuous_fst), ⟨hy, hT⟩⟩
    have h1 := hw'.1 j
    have h2 := holeDist_le_wall (θ j) hw'.2.le
    rw [norm_markCoord] at h1
    linarith
  have ep : ((pt x).1 : ℝ) = x.1 := max_eq_right hx
  have bx := base x hx fun j => by linarith [hxU j]
  rcases hx.eq_or_lt with h0 | h0
  · -- a point of the edge
    obtain ⟨Φ, hΦ, -⟩ := ext v z hz sep data k hk (pt x) bx
    let b := cylinderLift (pt x) (pt x)
    let c := x.2 - b.2
    have b1 : b.1 = x.1 := ep
    have eb : (b.2 : AddCircle (2 * Real.pi)) = (x.2 : AddCircle (2 * Real.pi)) := congrArg Prod.snd (cylinderLift_coe (pt x) (pt x))
    have ec : (c : AddCircle (2 * Real.pi)) = 0 := by
      change ((x.2 - b.2 : ℝ) : AddCircle (2 * Real.pi)) = 0
      rw [AddCircle.coe_sub, eb, sub_self]
    let g : ℝ × ℝ → ℝ × ℝ := fun y => y - (0, c)
    have gx : g x = b := Prod.ext (by simp [g, b1]) (by simp [g, c])
    have dg : HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const (0, c)
    have sE : ContDiffAt ℝ 2 (Φ ∘ g) x := ContDiffAt.comp x (by rw [gx]; exact hΦ.smooth.of_le (by norm_num)) (contDiff_id.sub contDiff_const).contDiffAt
    have eqE : O =ᶠ[𝓝[{y | T₀ ≤ y.1}] x] Φ ∘ g := by
      have tg : Tendsto g (𝓝 x) (𝓝 b) := by rw [← gx]; exact dg.continuousAt
      filter_upwards [(tg.eventually hΦ.extends_).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyT
      have k : T₀ ≤ (g y).1 := by simpa [g] using hyT
      change _ = Φ (g y)
      rw [← hy k]
      change outerSheet (4 / 5) (u _) (StackOuter.cylinderPoint T₀ y) = _
      rw [StackOuter.cylinderPoint_eq hyT]
      congr 1
      refine Prod.ext (Subtype.ext (by simp [g])) ?_
      change (y.2 : AddCircle (2 * Real.pi)) = ((y.2 - c : ℝ) : AddCircle (2 * Real.pi))
      rw [AddCircle.coe_sub, ec, sub_zero]
    have dE : fderiv ℝ (Φ ∘ g) x = fderiv ℝ Φ b := by
      have h := HasFDerivAt.comp x (g := Φ) (f := g) (by rw [gx]; exact (hΦ.smooth.differentiableAt (by norm_num)).hasFDerivAt) dg
      rw [h.fderiv]; exact ContinuousLinearMap.comp_id _
    refine ⟨hx, into, Φ ∘ g, sE, eqE, lower_of_interior (Y := O) (g := annulusRadius (4 / 5)) (by unfold annulusRadius; fun_prop) hx sE eqE ?_, fun _ => ?_⟩
    · filter_upwards [hU.mem_nhds hxU] with y h1 h2 using low y h1 h2
    · have rim : ((pt x).1 : ℝ) = T₀ := ep.trans h0.symm
      have sz := size v q₀ z hq hq1 hz' data k hk (pt x) bx
      rw [(annulusCylinderPosition_sphere_iff (by norm_num) (by norm_num) _).mpr rim, mul_one] at sz
      obtain ⟨l, h1, h2⟩ := position s β hr0 bx rim (sz.trans_lt (half_lt_self hε₁)) hΦ
      refine ⟨l, by linarith, ?_⟩
      rw [dE, Function.comp_apply, gx]
      exact h2
  · -- an interior point
    have k' := low x hxU h0
    refine ⟨hx, into, O, k'.1, EventuallyEq.rfl, k'.2, fun nx => ?_⟩
    have := (sphere v q₀ z hq hq1 hz' data k hk (pt x) bx).2.mp nx
    rw [ep] at this
    exact absurd this h0.ne'


end Steklov.Realization.Nonlinear

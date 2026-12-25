module

public import SteklovLean.Realization.Analytic.DoublingSheetComparison
public import SteklovLean.Realization.Nonlinear.CentreRadiusLower
public import SteklovLean.Realization.Nonlinear.EdgeChart
public import SteklovLean.Realization.Nonlinear.SheetLower

@[expose] public section

/-! **lem:nonlinear, first assertion: the sheets of the doublings away from the collars are charts with edge.** At every point with the flat distance at least `1.73 R` from all centres, `R = (5/2) √τ`, the sheet is an `EdgeChart` of the surface on `t ≥ artanh c`,
with the edge direction `∂_t` and the derivative bound `m λ(t)`. The number `m` does not depend on `d` and the data. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FieldChord
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets Analytic.Collar SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem holeDist_continuous (t θ : ℝ) : Continuous (holeDist t θ) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Real.dist_eq, abs_le]
  have h1 := holeDist_sub_le t θ p q
  have h2 := holeDist_sub_le t θ q p
  rw [dist_comm q p] at h2
  constructor <;> simp only [NNReal.coe_ofNat] <;> linarith

/-- **The bound of the derivative passes to the edge.** -/
theorem lower_of_interior {Y E : ℝ × ℝ → ExteriorAmbient} {a m : ℝ} {g : ℝ → ℝ} (hg : Continuous g) {x : ℝ × ℝ} (hx : a ≤ x.1) (hE : ContDiffAt ℝ 2 E x) (eq : Y =ᶠ[𝓝[{q | a ≤ q.1}] x] E)
    (low : ∀ᶠ y in 𝓝 x, a < y.1 → LowerAt Y (m * g y.1) y) (w : ℝ × ℝ) : m * g x.1 * ‖w‖ ≤ ‖fderiv ℝ E x w‖ := by
  let D : Set (ℝ × ℝ) := {q | a < q.1}
  have hD : IsOpen D := isOpen_lt continuous_const continuous_fst
  have cl : x ∈ closure D := by
    refine mem_closure_iff_seq_limit.mpr ⟨fun n => (x.1 + 1 / ((n : ℝ) + 1), x.2), fun n => ?_, ?_⟩
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change a < x.1 + _
      linarith
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x.1
      rw [add_zero] at this
      exact this.prodMk_nhds tendsto_const_nhds
  haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp cl
  have c1 : ContinuousAt (fun y => ‖fderiv ℝ E y w‖) x := (((hE.fderiv_right (m := 0) (by norm_num)).continuousAt).clm_apply continuousAt_const).norm
  have c2 : ContinuousAt (fun y : ℝ × ℝ => m * g y.1 * ‖w‖) x := by fun_prop
  refine le_of_tendsto_of_tendsto (c2.tendsto.mono_left nhdsWithin_le_nhds) (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := D))) ?_
  filter_upwards [low.filter_mono nhdsWithin_le_nhds, (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp eq)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h1 h2 h3
  have e : Y =ᶠ[𝓝 y] E := by filter_upwards [h2, hD.mem_nhds h3] with z k1 k2 using k1 (le_of_lt k2)
  rw [← e.fderiv_eq]
  exact (h1 h3).2 w

theorem doubling_sheets_away_bounds {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) :
    ∃ m K : ℝ, 0 < m ∧ 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ P : U ⊕ W → Set ExteriorAmbient, doublingSetting A τ d P → nearCentres A τ d → sheetExterior A τ d →
      ∀ (i : Fin 2) {J : Type} (e : J ≃ U ⊕ W) (t θ : J → ℝ), DoublingMarks A e t θ →
        (∀ y : ℝ × ℝ, Real.artanh c ≤ y.1 → (∀ j, 37 / 10 * Real.sqrt τ < annulusRadius c (t j) * holeDist (t j) (θ j) y) →
          (∀ j, 43 / 10 * Real.sqrt τ < annulusRadius c (t j) * holeDist (t j) (θ j) y ∨ 4 * Real.sqrt τ ≤ centreRadius A (e j) (doublingOuter d τ A i y)) → StackOuter.cylinderPoint (Real.artanh c) y ∈ verticalSheets A τ d i) ∧
        (∀ q : ℝ × ℝ, Real.artanh c < q.1 → (∀ j, 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) → ∀ w, ‖fderiv ℝ (doublingOuter d τ A i) q w‖ ≤ K * annulusRadius c q.1 * ‖w‖) ∧
        ∀ q : ℝ × ℝ, Real.artanh c ≤ q.1 → (∀ j, 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) →
        EdgeChart (doublingSurface A τ d P) {q | Real.artanh c ≤ q.1} (1, 0) (m * annulusRadius c q.1) (doublingOuter d τ A i) q := by
  obtain ⟨L, hL, weights⟩ := DF.weights
  obtain ⟨ε₁, m₁, K₁, hε₁, hm₁, hK₁, mid⟩ := doubling_sheet_bounds (I := U) (J := W) (show 0 < 3 * L by positivity)
  obtain ⟨ε₂, m₂, K₂, hε₂, hm₂, hK₂, fin⟩ := doubling_end_bounds (I := U) (J := W) (show 0 < 3 * L by positivity)
  obtain ⟨H, hH, bound⟩ := doubling_height_bound_four (I := U) (J := W)
  obtain ⟨δ, hδ, radius⟩ := centreRadius_flat_lower (U := U) (V := W)
  obtain ⟨Λ, hΛ, lip⟩ := centreRadius_lipschitz (U := U) (V := W)
  obtain ⟨δs, κ, hδs, hκ, shift⟩ := outer_sheet_shift
  obtain ⟨ε₃, hε₃, position⟩ := sheet_position
  obtain ⟨ε, hε, seam⟩ := DF.seam
  have gp := DF.pos
  let μ := 1 / (2 * (Λ + 1))
  have hμ : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 := by simp only [μ]; rw [div_le_one (by positivity)]; linarith
  let ε₀ := min ε₁ (κ * μ / (H * (1 + 3 * L)))
  have hε₀ : 0 < ε₀ := by positivity
  let M := 19 * (8 / 35 * Real.exp 3)
  have hM : 0 < M := by positivity
  let m := min m₁ m₂
  refine ⟨m, max K₁ K₂, lt_min hm₁ hm₂, lt_max_of_lt_left hK₁, ?_⟩
  filter_upwards [weights, mid, fin, bound, waist_power gp (show 0 < min ε₂ 1 by positivity) 0 1, DF.waist, seam, DF.centres, DF.above, full_centres_far 1,
    waist_eventually gp (InitialError.root_log_small (show 0 < min (min (1 / 10000000) (ε / 8)) (min (min (δ / 40) δs) (ε₃ / (2 * (κ * μ)))) by positivity)),
    waist_power gp (show 0 < ε₀ / 40 / M by positivity) 1 11, doubling_sheets_immersed (U := U) (V := W) gp hL, baseAway_separated (U := U) (V := W) gp, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d weights mid fin bound power1 waist seam cen above far small power imm away hd hd1 A v₀ hA c τ R P set N ext i J e t θ marks
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hv := waist A v₀ hA
  obtain ⟨sm, _, lg⟩ := small _ hv
  change Real.sqrt τ ≤ _ at sm
  change 1 ≤ |Real.log τ| at lg
  simp only [le_min_iff] at sm
  obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, r5⟩ := sm
  have pw : Real.sqrt τ * ((d⁻¹ + |Real.log τ|) ^ 1 * d⁻¹ ^ 11) ≤ ε₀ / 40 / M := power _ hv
  have eR : R = 5 / 2 * Real.sqrt τ := rfl
  have hR : 0 < R := by positivity
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have di0 : 0 < d⁻¹ := by linarith
  have hc : c ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have c2 : 1 / 2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.1.le
  have hW : Real.artanh c ≤ realizationCriticalHeight d := by
    unfold realizationCriticalHeight
    have : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [one_div]; exact di)
    linarith
  have gap := seam A v₀ hA
  let l := fun j => annulusRadius c (t j)
  have top (j) : t j ≤ realizationCriticalHeight d + 1 := by rw [marks.height]; exact gap.1 _
  have t0 (j) : 0 ≤ t j := by rw [marks.height]; exact a0.trans (seamPole A (e j)).1.2
  have lE (j) : l j ≤ Real.exp 3 * d⁻¹ ^ 10 := full_radius_power hd hd1 (t0 j) (top j)
  have l0 (j) : 0 < l j := annulusRadius_pos hc.1 hc.2 _
  have hn : 1 / 4 ≤ neckScale c := critical_neck_lower hd hd1
  let s := 35 / 8 * Real.exp (-3) * Real.sqrt τ * d ^ 10
  have hs : 0 < s := by positivity
  have es : s * (Real.exp 3 * d⁻¹ ^ 10) = 35 / 8 * Real.sqrt τ := by
    calc s * (Real.exp 3 * d⁻¹ ^ 10) = 35 / 8 * Real.sqrt τ * (Real.exp (-3) * Real.exp 3) * (d * d⁻¹) ^ 10 := by simp only [s]; ring
      _ = 35 / 8 * Real.sqrt τ := by rw [← Real.exp_add, mul_inv_cancel₀ hd.ne']; norm_num
  have sr : s ≤ 35 / 8 * Real.sqrt τ := by
    have h1 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h2 : d ^ 10 ≤ 1 := pow_le_one₀ hd.le (by linarith)
    calc s ≤ 35 / 8 * 1 * Real.sqrt τ * 1 := by simp only [s]; gcongr
      _ = _ := by ring
  have err : τ * (d⁻¹ + |Real.log (s / 40)|) / s ≤ M * (Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 11) := by
    rw [div_le_iff₀ hs]
    calc τ * (d⁻¹ + |Real.log (s / 40)|) ≤ τ * (19 * (|Real.log τ| * d⁻¹)) := mul_le_mul_of_nonneg_left (doubling_log_bound hd hd1 ht lg) ht.le
      _ = 19 * (Real.sqrt τ * Real.sqrt τ) * (|Real.log τ| * d⁻¹) * (Real.exp 3 * Real.exp (-3)) * (d * d⁻¹) ^ 10 := by
          rw [← Real.exp_add, mul_inv_cancel₀ hd.ne', Real.mul_self_sqrt ht.le]; norm_num; ring
      _ = _ := by simp only [s, M]; ring
  have hsmall : τ * (d⁻¹ + |Real.log (s / 40)|) ≤ ε₀ * (s / 40) := by
    have h2 : Real.sqrt τ * |Real.log τ| * d⁻¹ ^ 11 ≤ ε₀ / 40 / M := by
      refine le_trans ?_ pw
      rw [pow_one, mul_assoc]
      gcongr
      linarith
    rw [le_div_iff₀ hM] at h2
    have h3 := err.trans ((mul_comm _ _).trans_le h2)
    rw [div_le_iff₀ hs] at h3
    linarith
  obtain ⟨w1, w2, w3⟩ := weights A v₀ hA
  have hm : FieldChord.mass A ≤ 3 * L := by unfold FieldChord.mass; linarith
  have hτd : τ / d ≤ ε₂ := by
    have p1 : Real.sqrt τ * d⁻¹ ≤ min ε₂ 1 := by simpa using power1 _ hv
    calc τ / d = Real.sqrt τ * (Real.sqrt τ * d⁻¹) := by rw [← mul_assoc, Real.mul_self_sqrt ht.le]; rfl
      _ ≤ 1 * (Real.sqrt τ * d⁻¹) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ ε₂ := by rw [one_mul]; exact p1.trans (min_le_left _ _)
  let T := Real.artanh c
  let pt : ℝ × ℝ → HalfCylinder T := StackOuter.cylinderPoint T
  let f := doublingSheets τ d A i
  let X := doublingOuter d τ A i
  -- the open set of the points outside the collars
  let O : Set (ℝ × ℝ) := {y | ∀ j, 43 / 10 * Real.sqrt τ < l j * holeDist (t j) (θ j) y}
  haveI : Finite J := Finite.of_equiv _ e.symm
  have hO : IsOpen O := by
    simp only [O, setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_const.mul (holeDist_continuous _ _))
  let O' : Set (ℝ × ℝ) := {y | ∀ j, 37 / 10 * Real.sqrt τ < l j * holeDist (t j) (θ j) y}
  have OO (y) (hy : y ∈ O) : y ∈ O' := fun j => by have := hy j; linarith
  have hole (y) (hy : y ∈ O') (j) : 4 / 5 * s ≤ holeDist (t j) (θ j) y := by
    have h0 : 0 ≤ holeDist (t j) (θ j) y := Real.sqrt_nonneg _
    have h1 := (hy j).le.trans (mul_le_mul_of_nonneg_right (lE j) h0)
    have h2 : 0 < Real.exp 3 * d⁻¹ ^ 10 := by positivity
    by_contra! h3
    have h4 := mul_lt_mul_of_pos_left h3 h2
    nlinarith
  have chord (y) (hy : y ∈ O') (hT : T ≤ y.1) (x) : s / 40 < cylinderPoleChordSeparation (seamPole A x) (pt y) := by
    have h1 := hole y hy (e.symm x)
    have h2 := holeDist_le_chord (seamPole A x) (t := t (e.symm x)) (θ := θ (e.symm x)) (by rw [marks.height, e.apply_symm_apply]) (by rw [marks.angle, e.apply_symm_apply]) hT
    linarith
  -- the derivative at the interior points
  have both (y) (hy : y ∈ O) (hT : T < y.1) : BoundedAt X (m * annulusRadius c y.1) (max K₁ K₂ * annulusRadius c y.1) y := by
    have r0 := annulusRadius_pos hc.1 hc.2 y.1
    have weak {m' K' : ℝ} (h : m ≤ m') (h' : K' ≤ max K₁ K₂) (k : BoundedAt X (m' * annulusRadius c y.1) (K' * annulusRadius c y.1) y) : BoundedAt X (m * annulusRadius c y.1) (max K₁ K₂ * annulusRadius c y.1) y :=
      ⟨⟨k.1.1, fun w => (by gcongr : m * annulusRadius c y.1 * ‖w‖ ≤ m' * annulusRadius c y.1 * ‖w‖).trans (k.1.2 w)⟩, fun w => (k.2 w).trans (by gcongr)⟩
    rcases lt_or_ge y.1 (realizationCriticalHeight d + 5 / 2) with h | h
    · refine weak (min_le_left _ _) (le_max_left _ _) (mid A hm (cen A v₀ hA) τ (s / 40) i ht (by positivity) (by linarith) (hsmall.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) y ?_)
      refine mem_interior.mpr ⟨O ∩ {y | T < y.1} ∩ {y | y.1 < realizationCriticalHeight d + 5 / 2}, fun z hz => ⟨hz.1.2.le, ?_, fun x => (chord z (OO z hz.1.1) hz.1.2.le x).le⟩,
        (hO.inter (isOpen_lt continuous_const continuous_fst)).inter (isOpen_lt continuous_fst continuous_const), ⟨hy, hT⟩, h⟩
      have : z.1 < realizationCriticalHeight d + 5 / 2 := hz.2
      linarith
    · exact weak (min_le_right _ _) (le_max_right _ _) (fin A hm (cen A v₀ hA) gap.1 τ i ht hτd y (by linarith))
  have low (y) (hy : y ∈ O) (hT : T < y.1) : LowerAt X (m * annulusRadius c y.1) y := (both y hy hT).1
  -- the height is small
  have height (y) (hy : y ∈ O') (hT : T ≤ y.1) (hy3 : y.1 ≤ realizationCriticalHeight d + 3) : |f (pt y)| ≤ κ * (μ * Real.sqrt τ) := by
    obtain ⟨b1, b2⟩ := bound A (cen A v₀ hA) τ (s / 40) (s / 40) y.1 y.2 i {0} ht (by positivity) (by linarith) (by positivity) le_rfl
      (fun v hv => by
        have k : y ∈ chordRegion A (s / 40) := ⟨hT, hy3, fun x => (chord y hy hT x).le⟩
        rw [mem_singleton_iff.mp hv]
        have e0 : (y.1 + s / 40 * (0 : ℝ × ℝ).1, y.2 + s / 40 * (0 : ℝ × ℝ).2) = y := by simp
        rw [e0]; exact k)
    have h1 := b1.bound 0 (by norm_num) 0 rfl
    have h2 := b2 0 rfl
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Prod.mk.eta] at h2
    rw [norm_iteratedFDeriv_zero, ← h2, Real.norm_eq_abs] at h1
    refine h1.trans ?_
    have e1 : heightBound τ d (s / 40) A = (1 + mass A) * (τ * (d⁻¹ + |Real.log (s / 40)|)) := by simp only [heightBound]; ring
    have n0 : 0 ≤ τ * (d⁻¹ + |Real.log (s / 40)|) := by positivity
    calc H * heightBound τ d (s / 40) A ≤ H * ((1 + 3 * L) * (κ * μ / (H * (1 + 3 * L)) * (s / 40))) := by
          rw [e1]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (hsmall.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))) n0 (by positivity)) hH.le
      _ = κ * μ * (s / 40) := by field_simp
      _ ≤ κ * μ * Real.sqrt τ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  -- membership in the sheet
  have sheet (y) (hy : y ∈ O') (hr' : ∀ j, 43 / 10 * Real.sqrt τ < l j * holeDist (t j) (θ j) y ∨ 4 * Real.sqrt τ ≤ centreRadius A (e j) (X y)) (hT : T ≤ y.1) : pt y ∈ verticalSheets A τ d i := by
    have e1 : ((pt y).1 : ℝ) = y.1 := max_eq_right hT
    rcases le_or_gt (realizationCriticalHeight d + 2) y.1 with h | h
    · exact mem_of_mem_nhds (set.end_nhds N hc.1 hc.2 hn (by linarith) i (by rw [e1]; exact h)).1
    have sh : ‖outerSheet c f (pt y) - annulusCylinderPosition c (pt y)‖ ≤ μ * Real.sqrt τ / 4 :=
      shift hc.1 hc.2 (by positivity) ((mul_le_of_le_one_left hr.le hμ1).trans r4) f (pt y) (height y hy hT (by linarith))
    have near (x) (hx : centreDistance (seamPole A x) (pt y) ≤ 40 * Real.sqrt τ) : 36 / 10 * Real.sqrt τ ≤ centreDistance (seamPole A x) (pt y) ∧ 4 * Real.sqrt τ ≤ centreRadius A x (outerSheet c f (pt y)) := by
      have k := hy (e.symm x)
      obtain ⟨f1, f2⟩ := radius d hd hd1 A x (t (e.symm x)) (θ (e.symm x)) (by rw [marks.height, e.apply_symm_apply]) (by rw [marks.angle, e.apply_symm_apply]) y hT (hx.trans (by linarith))
      have nx : ‖annulusCylinderPosition c (pt y) - centrePoint A x‖ ≤ 40 * Real.sqrt τ := by rw [← centreDistance_norm]; exact hx
      have μr : μ * Real.sqrt τ ≤ Real.sqrt τ := mul_le_of_le_one_left hr.le hμ1
      have nX : ‖outerSheet c f (pt y) - centrePoint A x‖ ≤ 1 / 4 := by
        have := norm_add_le (outerSheet c f (pt y) - annulusCylinderPosition c (pt y)) (annulusCylinderPosition c (pt y) - centrePoint A x)
        rw [sub_add_sub_cancel] at this
        linarith
      have k2 := (abs_le.mp (lip hc.1 hc.2 A x _ _ nX (nx.trans (by linarith))).2).1
      have k3 : Λ * ‖outerSheet c f (pt y) - annulusCylinderPosition c (pt y)‖ ≤ Real.sqrt τ / 8 := by
        have e2 : Λ * μ ≤ 1 / 2 := by simp only [μ]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
        nlinarith [mul_le_mul_of_nonneg_left sh hΛ]
      change 37 / 10 * Real.sqrt τ < annulusRadius c (t (e.symm x)) * _ at k
      refine ⟨by linarith, ?_⟩
      rcases hr' (e.symm x) with g | g
      · change 43 / 10 * Real.sqrt τ < annulusRadius c (t (e.symm x)) * _ at g
        linarith
      · rw [e.apply_symm_apply] at g; exact g
    refine set.mem hc.1 hc.2 (by linarith) (fun x => ?_) (by rw [e1]; linarith) fun x hx => (near x (by linarith)).2
    rcases le_or_gt (centreDistance (seamPole A x) (pt y)) (40 * Real.sqrt τ) with h' | h'
    · linarith [(near x h').1]
    · linarith
  have inO (q : ℝ × ℝ) (hfar : ∀ j, 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (l j) q‖) : q ∈ O := fun j => by
    have h := hfar j
    rw [norm_centreCoord (l0 j), eR] at h
    change _ ≤ l j * _ at h
    linarith
  refine ⟨fun y hT hy hr' => sheet y hy hr' hT, fun q hq hfar => (both q (inO q hfar) hq).2, fun q hq hfar => ?_⟩
  have hqO : q ∈ O := inO q hfar
  have sh (y) (hy : y ∈ O) (hT : T ≤ y.1) := sheet y (OO y hy) (fun j => .inl (hy j)) hT
  have into : ∀ᶠ y in 𝓝[{q | T ≤ q.1}] q, X y ∈ doublingSurface A τ d P := by
    filter_upwards [(hO.mem_nhds hqO |> mem_nhdsWithin_of_mem_nhds), self_mem_nhdsWithin] with y h1 h2
    exact .inl (mem_iUnion.mpr ⟨i, mem_image_of_mem _ (sh y h1 h2)⟩)
  have ep : ((pt q).1 : ℝ) = q.1 := max_eq_right hq
  have ex := ext i _ (sh q hqO hq)
  rw [ep] at ex
  rcases (show T ≤ q.1 from hq).eq_or_lt with h0 | h0
  · -- a point of the edge
    have base := (sh q hqO hq).1
    obtain ⟨Φ, hΦ, -⟩ := imm _ hv A w1 w2 w3 (above A v₀ hA) (pt q) (away _ hv A (fun k => by linarith [(abs_le.mp (cen A v₀ hA k)).2]) (pt q) base) i
    let b := cylinderLift (pt q) (pt q)
    let a := q.2 - b.2
    have b1 : b.1 = q.1 := ep
    have eb : (b.2 : AddCircle (2 * Real.pi)) = (q.2 : AddCircle (2 * Real.pi)) := congrArg Prod.snd (cylinderLift_coe (pt q) (pt q))
    have ea : (a : AddCircle (2 * Real.pi)) = 0 := by
      change ((q.2 - b.2 : ℝ) : AddCircle (2 * Real.pi)) = 0
      rw [AddCircle.coe_sub, eb, sub_self]
    let g : ℝ × ℝ → ℝ × ℝ := fun z => z - (0, a)
    have gq : g q = b := Prod.ext (by simp [g, b1]) (by simp [g, a])
    have dg : HasFDerivAt g (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := (hasFDerivAt_id (𝕜 := ℝ) q).sub_const (0, a)
    have sE : ContDiffAt ℝ 2 (Φ ∘ g) q := ContDiffAt.comp q (by rw [gq]; exact hΦ.smooth.of_le (by norm_num)) (contDiff_id.sub contDiff_const).contDiffAt
    have eqE : X =ᶠ[𝓝[{q | T ≤ q.1}] q] Φ ∘ g := by
      have tg : Tendsto g (𝓝 q) (𝓝 b) := by rw [← gq]; exact dg.continuousAt
      filter_upwards [(tg.eventually hΦ.extends_).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzT
      have k : T ≤ (g z).1 := by simpa [g] using hzT
      change _ = Φ (g z)
      rw [← hz k]
      change outerSheet c f (StackOuter.cylinderPoint T z) = _
      rw [StackOuter.cylinderPoint_eq hzT]
      congr 1
      refine Prod.ext (Subtype.ext (by simp [g])) ?_
      change (z.2 : AddCircle (2 * Real.pi)) = ((z.2 - a : ℝ) : AddCircle (2 * Real.pi))
      rw [AddCircle.coe_sub, ea, sub_zero]
    have dE : fderiv ℝ (Φ ∘ g) q = fderiv ℝ Φ b := by
      have h := HasFDerivAt.comp q (g := Φ) (f := g) (by rw [gq]; exact (hΦ.smooth.differentiableAt (by norm_num)).hasFDerivAt) dg
      rw [h.fderiv]; exact ContinuousLinearMap.comp_id _
    refine ⟨hq, into, Φ ∘ g, sE, eqE, lower_of_interior (Y := X) (g := annulusRadius c) (by unfold annulusRadius; fun_prop) hq sE eqE ?_, fun _ => ?_⟩
    · filter_upwards [hO.mem_nhds hqO] with y h1 h2 using low y h1 h2
    · have h₀ : ((pt q).1 : ℝ) = T := ep.trans h0.symm
      have q0 : StackOuter.cylinderPoint T (T, b.2) = pt q := by
        rw [StackOuter.cylinderPoint_eq (y := (T, b.2)) (le_refl T)]
        refine Prod.ext (Subtype.ext h₀.symm) ?_
        have h := congrArg Prod.snd (cylinderLift_coe (pt q) (pt q))
        exact h
      have rob := sheet_robin (τ := τ) (φ := b.2) hd hd1.le A i (fun k hk => by
        have h₁ : pt q = boundaryCylinderPoint c (A.boundaryAngle k) := (cylinderLift_coe (pt q) (pt q)).symm.trans (Prod.ext (Subtype.ext h₀) hk)
        have h₂ : Real.sqrt τ ≤ centreDistance (seamPole A (.inr k)) (pt q) := base (.inr k)
        have h₃ : centreDistance (seamPole A (.inr k)) (pt q) = 0 := by rw [h₁]; exact dist_self _
        linarith)
      dsimp only at rob
      change HasDerivWithinAt _ (c * f (StackOuter.cylinderPoint T (T, b.2))) _ _ at rob
      rw [q0] at rob
      have sz : |f (pt q)| < ε₃ := by
        have k := height q (OO q hqO) hq (by linarith [show q.1 = T from h0.symm])
        have k2 := mul_le_mul_of_nonneg_left r5 (by positivity : 0 ≤ κ * μ)
        have k3 : κ * μ * (ε₃ / (2 * (κ * μ))) = ε₃ / 2 := by field_simp
        rw [k3] at k2
        linarith
      obtain ⟨lam, h1, h2⟩ := position c2 hc.2 h₀ sz rob (hΦ.smooth.differentiableAt (by norm_num)) hΦ.extends_
      refine ⟨lam, by linarith, ?_⟩
      rw [dE, Function.comp_apply, gq]
      exact h2
  · -- an interior point
    have k := low q hqO h0
    refine ⟨hq, into, X, k.1, EventuallyEq.rfl, k.2, fun n => ?_⟩
    exact absurd (ex.2.mp n) h0.ne'

theorem doubling_sheets_away {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      let R := 5 / 2 * Real.sqrt τ
      ∀ P : U ⊕ W → Set ExteriorAmbient, doublingSetting A τ d P → nearCentres A τ d → sheetExterior A τ d →
      ∀ (i : Fin 2) {J : Type} (e : J ≃ U ⊕ W) (t θ : J → ℝ), DoublingMarks A e t θ →
        (∀ y : ℝ × ℝ, Real.artanh c ≤ y.1 → (∀ j, 37 / 10 * Real.sqrt τ < annulusRadius c (t j) * holeDist (t j) (θ j) y) →
          (∀ j, 43 / 10 * Real.sqrt τ < annulusRadius c (t j) * holeDist (t j) (θ j) y ∨ 4 * Real.sqrt τ ≤ centreRadius A (e j) (doublingOuter d τ A i y)) → doublingOuter d τ A i y ∈ doublingSurface A τ d P) ∧
        ∀ q : ℝ × ℝ, Real.artanh c ≤ q.1 → (∀ j, 173 / 100 * R ≤ ‖centreCoord (t j) (θ j) (annulusRadius c (t j)) q‖) →
        EdgeChart (doublingSurface A τ d P) {q | Real.artanh c ≤ q.1} (1, 0) (m * annulusRadius c q.1) (doublingOuter d τ A i) q := by
  obtain ⟨m, K, hm, -, h⟩ := doubling_sheets_away_bounds DF
  refine ⟨m, hm, ?_⟩
  filter_upwards [h] with d h A v₀ hA c τ R P set N ext i J e t θ marks
  obtain ⟨h1, -, h3⟩ := h A v₀ hA P set N ext i e t θ marks
  exact ⟨fun y a1 a2 a3 => .inl (mem_iUnion.mpr ⟨i, mem_image_of_mem _ (h1 y a1 a2 a3)⟩), h3⟩


end Steklov.Realization.Nonlinear

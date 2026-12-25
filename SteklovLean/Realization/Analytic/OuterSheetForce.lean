module

public import SteklovLean.Realization.Analytic.HalfTubeForce

@[expose] public section

/-! **lem:continuity: the outer sheets of the doubling and the force.** Outside the collars the chart of a sheet is the point at the distance `± τ q` on the normal of the catenoid. It is locally one smooth
function of the lifted finite data and the point, also at the boundary circle. -/
noncomputable section
open scoped Topology ContDiff
open Set Filter Metric Function
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open Collar
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The endpoint map is smooth where the length is small relative to the norm of the point. -/
theorem endpoint_relative_smooth : ∃ ε : ℝ, 0 < ε ∧ ∀ (p N : ExteriorAmbient) (t : ℝ), 1 ≤ ‖p‖ → ‖N‖ = 1 → |t| ≤ ε * ‖p‖ → ContDiffAt ℝ ∞ endpoint ((p, N), t) := by
  obtain ⟨η, hη, V, hV, hK, β, hβ, _, _, he⟩ := AnnulusGraph.compact_flow
  refine ⟨min (η / 10) (1 / 10), by positivity, fun p N t hp hn ht => ?_⟩
  rcases le_total ‖p‖ 4 with h | h
  · have hq : (p, N) ∈ V := hK (AnnulusGraph.phase_ball (p := (p, N)) hp h hn.le (subset_closure (mem_ball_self (by norm_num))))
    have ht' : |t| < η / 2 := by
      have hu := ht.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg p))
      linarith [mul_le_mul_of_nonneg_left h hη.le]
    have E : endpoint =ᶠ[𝓝 ((p, N), t)] fun z => (β z).1 := by
      filter_upwards [(hV.prod isOpen_ball).mem_nhds (show ((p, N), t) ∈ V ×ˢ ball 0 (η / 2) from ⟨hq, by simpa [mem_ball] using ht'⟩)] with z hz
      exact (he _ hz.1 z.2 (by simpa [mem_ball] using hz.2)).1
    have cβ : ContDiffAt ℝ ∞ β ((p, N), t) := hβ.contDiffAt ((hV.prod isOpen_ball).mem_nhds (show ((p, N), t) ∈ V ×ˢ ball 0 η from ⟨hq, by simpa [mem_ball] using (show |t| < η by linarith)⟩))
    exact cβ.fst.congr_of_eventuallyEq E
  · have hu := ht.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg p))
    have hflat : 3 + 2 * |t| * ‖N‖ < ‖p‖ := by rw [hn]; linarith
    have G : Continuous (fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => 3 + 2 * |z.2| * ‖z.1.2‖) := by fun_prop
    have E : endpoint =ᶠ[𝓝 ((p, N), t)] fun z => z.1.1 + z.2 • z.1.2 := by
      filter_upwards [G.continuousAt.eventually_lt (continuous_fst.fst.norm.continuousAt) hflat] with z hz
      exact (AnnulusGraph.relative_flat hz).1
    exact (by fun_prop : ContDiff ℝ ∞ fun z : (ExteriorAmbient × ExteriorAmbient) × ℝ => z.1.1 + z.2 • z.1.2).contDiffAt.congr_of_eventuallyEq E

/-- The flat coordinate depends on the angle of the centre modulo `2π` only. -/
theorem centreCoord_angle {t l θ θ' : ℝ} (h : (θ : Real.Angle) = θ') (q : ℝ × ℝ) : centreCoord t θ l q = centreCoord t θ' l q := by
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp h
  have e : q.2 - θ' = q.2 - θ + 2 * Real.pi * n := by linarith
  unfold centreCoord
  rw [e, wrap_add_int]

/-- The distance to a centre is continuous in the centre and the point. -/
theorem holeDist_continuous : Continuous fun y : (ℝ × ℝ) × ℝ × ℝ => holeDist y.1.1 y.1.2 y.2 := by
  have e (y : (ℝ × ℝ) × ℝ × ℝ) : holeDist y.1.1 y.1.2 y.2 = holeDist 0 0 (y.2 - y.1) := by simp [holeDist]
  have c : LipschitzWith 2 (holeDist 0 0) := LipschitzWith.of_dist_le_mul fun p q => by
    have h1 := holeDist_sub_le 0 0 p q
    have h2 := holeDist_sub_le 0 0 q p
    rw [dist_comm] at h2
    rw [Real.dist_eq, abs_le]
    constructor <;> · push_cast; linarith
  simp only [e]
  exact c.continuous.comp (by fun_prop)

/-- A point at positive distance from a centre is off that pole. -/
theorem offPole_of_holeDist {q p : ℝ × ℝ} (h : 0 < holeDist p.1 p.2 q) : OffPole q p := by
  intro e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have re := congrArg Complex.re hn
  have im := congrArg Complex.im hn
  simp at re im
  have e : q.2 - p.2 = 0 + 2 * Real.pi * n := by rw [im]; ring
  have w : wrap (q.2 - p.2) = 0 := by rw [e, wrap_add_int, wrap_of_abs_lt (by simpa using Real.pi_pos)]
  have : holeDist p.1 p.2 q = 0 := by simp [holeDist, w, re]
  linarith

/-- The heights of the centres of the lifted data : `artanh c` at the boundary marks. -/
def markHeight {U W : Type} (c : ℝ) (P : LiftedData U W) : U ⊕ W → ℝ := Sum.elim (fun i => (P.1 i).1) fun _ => Real.artanh c
/-- The angles of the centres of the lifted data. -/
def markAngle {U W : Type} (P : LiftedData U W) : U ⊕ W → ℝ := Sum.elim (fun i => (P.1 i).2) P.2.1
/-- The flat coordinate at a centre, with the scale `λ(t)`, as a function of the lifted data and the point. -/
def centreFlat {U W : Type} (c : ℝ) (e : U ⊕ W) (y : LiftedData U W × ℝ × ℝ) : ℂ := centreCoord (markHeight c y.1 e) (markAngle y.1 e) (annulusRadius c (markHeight c y.1 e)) y.2

/-- The lifted centres are the poles of the construction. -/
theorem lift_seamPole {U W : Type} [Fintype U] [Fintype W] {d : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} {P : LiftedData U W} (L : IsLift A P) (e : U ⊕ W) :
    markHeight (realizationCriticalParameter d) P e = (seamPole A e).1 ∧ ((markAngle P e : ℝ) : Real.Angle) = (seamPole A e).2 := by
  rcases e with i | j
  · exact ⟨(L.height i).symm, (L.angle i).symm⟩
  · exact ⟨rfl, (L.boundary j).symm⟩

theorem centreFlat_continuousAt {U W : Type} [Fintype U] [Fintype W] {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (e : U ⊕ W) : Continuous fun y : LiftedData U W × ℝ × ℝ => ‖centreFlat c e y‖ := by
  have h1 : Continuous fun y : LiftedData U W × ℝ × ℝ => markHeight c y.1 e := by
    rcases e with i | j
    · exact (by fun_prop : Continuous fun y : LiftedData U W × ℝ × ℝ => (y.1.1 i).1)
    · exact continuous_const
  have h2 : Continuous fun y : LiftedData U W × ℝ × ℝ => markAngle y.1 e := by
    rcases e with i | j
    · exact (by fun_prop : Continuous fun y : LiftedData U W × ℝ × ℝ => (y.1.1 i).2)
    · exact (by fun_prop : Continuous fun y : LiftedData U W × ℝ × ℝ => y.1.2.1 j)
  have e (y : LiftedData U W × ℝ × ℝ) : ‖centreFlat c e y‖ = annulusRadius c (markHeight c y.1 e) * holeDist (markHeight c y.1 e) (markAngle y.1 e) y.2 := norm_centreCoord (annulusRadius_pos hc hc1 _) _ _ _
  simp only [e]
  exact ((continuous_const.mul Real.continuous_cosh : Continuous (annulusRadius c)).comp h1).mul (holeDist_continuous.comp ((h1.prodMk h2).prodMk continuous_snd))

/-- **The outer sheets of the doubling depend on the force through `referenceLift` only**, at every point `q₀` of the closed sheet at flat distance at least `R = 5/2 √τ` from all centres. -/
theorem doubling_outer_and_force (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    let u := realizationCriticalParameter d
    ∀ F₀ ∈ closedBall (0 : IndependentDoublingForces γ b) (d ^ 2), ∀ (k : Fin 2) (q₀ : ℝ × ℝ), Real.artanh u ≤ q₀.1 → (∀ e, 5 / 2 * Real.sqrt τ ≤ ‖centreFlat u e (referenceLift γ b d F₀, q₀)‖) →
      ∃ 𝒪 : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ → ExteriorAmbient, ContDiffAt ℝ ∞ 𝒪 (referenceLift γ b d F₀, q₀) ∧
        ∀ᶠ y : IndependentDoublingForces γ b × ℝ × ℝ in 𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, q₀),
          ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d y.1 → doublingOuter d τ (ForceBallField.referenceData γ b d z) k y.2 = 𝒪 (referenceLift γ b d y.1, y.2) := by
  obtain ⟨ε, hε, smooth⟩ := endpoint_relative_smooth
  obtain ⟨Lw, hL, win⟩ := matched_normal_window γ b one_pos one_pos
  obtain ⟨_, exist⟩ := doubling_half_profile_exists γ b
  obtain ⟨ε', hε', seam⟩ := (matched_doublingFamily γ b).seam
  have gp := half_pos (doublingSourceGamma_pos γ b)
  have hm := modeConstant_nonneg
  filter_upwards [win, seam, exist, doubling_half_height_and_force γ b, matched_centres γ b, criticalHeight_atTop.eventually_ge_atTop 100, waist_eventually gp (root_log_small one_pos),
    StackOuter.waist_power gp (show 0 < ε / (Lw * (91 + 3 * modeConstant)) by positivity) 1 1, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d win seam exist cont cen top small power hd hd1
  change 0 < d at hd
  replace cont := cont.1
  intro τ u F₀ hF₀ k q₀ hq₀ away
  have ht : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s := Real.sqrt_pos.mpr ht
  obtain ⟨c0, c1⟩ : u ∈ Ioo (0 : ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd, by linarith⟩
  have c2 : 1 / 2 ≤ u := realizationCriticalParameter_ge_half hd1.le
  have hcr : criticality u = d := realizationCriticalParameter_criticality (by linarith)
  have hcrit : criticality u ≠ 0 := by rw [hcr]; exact hd.ne'
  have hF₀' := mem_closedBall_zero_iff.mp hF₀
  obtain ⟨z₀, hz₀, -⟩ := exist F₀ hF₀'
  let L := referenceLift γ b d
  let A₀ := ForceBallField.referenceData γ b d z₀
  have Lz : IsLift A₀ (L F₀) := referenceLift_isLift γ b hz₀
  obtain ⟨hv, w1, w2, w3, -⟩ := win F₀ hF₀' z₀ hz₀
  obtain ⟨sm, -, lg⟩ := small _ hv
  change Real.sqrt τ ≤ 1 at sm
  change 1 ≤ |Real.log τ| at lg
  have pw := power _ hv
  simp only [pow_one] at pw
  change Real.sqrt τ * ((d⁻¹ + |Real.log τ|) * d⁻¹) ≤ _ at pw
  have gap := seam A₀ _ ⟨⟨F₀, z₀, hF₀', hz₀, rfl⟩, rfl⟩
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have a0 : 0 ≤ Real.artanh u := Real.artanh_nonneg c0.le
  -- the distance to the centres
  have l0 (e) : 0 < annulusRadius u (markHeight u (L F₀) e) := annulusRadius_pos c0 c1 _
  have dist0 (e) : 0 < holeDist (markHeight u (L F₀) e) (markAngle (L F₀) e) q₀ := by
    have h : 5 / 2 * Real.sqrt τ ≤ ‖centreCoord _ _ _ q₀‖ := away e
    rw [norm_centreCoord (l0 e)] at h
    exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (l0 e).le
  let s₀ := 35 / 8 * Real.exp (-3) * Real.sqrt τ * d ^ 10 / 40
  have hs₀ : 0 < s₀ := by positivity
  have hs1 : s₀ ≤ 1 := by
    have h1 : Real.exp (-3) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have h2 : d ^ 10 ≤ 1 := pow_le_one₀ hd.le (by linarith)
    calc s₀ ≤ 35 / 8 * 1 * 1 * 1 / 40 := by simp only [s₀]; gcongr
      _ ≤ 1 := by norm_num
  have chord (e) : s₀ ≤ cylinderPoleChordSeparation (seamPole A₀ e) (StackOuter.cylinderPoint (Real.artanh u) q₀) := by
    obtain ⟨e1, e2⟩ := lift_seamPole Lz e
    have h : 5 / 2 * Real.sqrt τ ≤ ‖centreCoord _ _ _ q₀‖ := away e
    rw [norm_centreCoord (l0 e)] at h
    have h2 := holeDist_le_chord (seamPole A₀ e) e1 e2 hq₀
    have h3 : annulusRadius u (markHeight u (L F₀) e) ≤ Real.exp 3 * d⁻¹ ^ 10 := full_radius_power hd hd1 (by rw [e1]; exact a0.trans (seamPole A₀ e).1.2) (by rw [e1]; exact gap.1 e)
    have h4 : s₀ * annulusRadius u (markHeight u (L F₀) e) ≤ 7 / 64 * Real.sqrt τ := by
      calc _ ≤ s₀ * (Real.exp 3 * d⁻¹ ^ 10) := mul_le_mul_of_nonneg_left h3 hs₀.le
        _ = 7 / 64 * Real.sqrt τ * (Real.exp (-3) * Real.exp 3) * (d * d⁻¹) ^ 10 := by simp only [s₀]; ring
        _ = _ := by rw [← Real.exp_add, mul_inv_cancel₀ hd.ne']; norm_num
    refine le_of_mul_le_mul_right ?_ (l0 e)
    have h5 := mul_le_mul_of_nonneg_left h2 (l0 e).le
    nlinarith
  have sep : poleSeparated A₀ s₀ (StackOuter.cylinderPoint (Real.artanh u) q₀) := ⟨fun i => chord (.inl i), fun j => chord (.inr j)⟩
  -- the height at `q₀` is small relative to the norm of the point
  have pos : annulusCylinderPosition u (StackOuter.cylinderPoint (Real.artanh u) q₀) = annulusPosition u q₀.1 q₀.2 := by
    rw [StackOuter.cylinderPoint_eq hq₀]; exact annulusCylinderPosition_coe u ⟨q₀.1, hq₀⟩ q₀.2
  have norm1 : 1 ≤ ‖annulusPosition u q₀.1 q₀.2‖ := by rw [← pos]; exact annulusCylinderPosition_exterior c0 c1 _
  have rel : |finiteDoublingField τ d A₀ (StackOuter.cylinderPoint (Real.artanh u) q₀)| ≤ ε * ‖annulusPosition u q₀.1 q₀.2‖ := by
    have h := doubling_relative c2 c1 (critical_neck_lower hd hd1) hs₀ hs1 (StackOuter.cylinderPoint (Real.artanh u) q₀) τ hd hcr A₀ (L := Lw) w1 w2 w3 sep
    rw [pos] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [abs_of_pos ht]
    have lb : d⁻¹ + |Real.log s₀| ≤ 19 * (|Real.log τ| * d⁻¹) := doubling_log_bound hd hd1 ht lg
    set X := (d⁻¹ + |Real.log τ|) * d⁻¹ with hX
    have x1 : |Real.log τ| * d⁻¹ ≤ X := by rw [hX]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have x2 : d⁻¹ ≤ X := by rw [hX]; nlinarith
    have x3 : 1 ≤ X := di.trans x2
    have x4 : 34 / d + 3 * (|Real.log s₀| + modeConstant) ≤ (91 + 3 * modeConstant) * X := by
      rw [div_eq_mul_inv]
      nlinarith [mul_le_mul_of_nonneg_left x3 hm]
    have M0 : 0 < Lw * (91 + 3 * modeConstant) := by positivity
    rw [le_div_iff₀ M0] at pw
    have X0 : 0 ≤ X := by linarith
    calc τ * (Lw * (34 / d + 3 * (|Real.log s₀| + modeConstant))) ≤ τ * (Lw * ((91 + 3 * modeConstant) * X)) := by gcongr
      _ = Real.sqrt τ * (Real.sqrt τ * X * (Lw * (91 + 3 * modeConstant))) := by nth_rw 1 [← Real.mul_self_sqrt ht.le]; ring
      _ ≤ 1 * ε := mul_le_mul sm pw (by positivity) zero_le_one
      _ = ε := one_mul ε
  -- the field
  have off (i) : OffPole q₀ ((L F₀).1 i) := offPole_of_holeDist (dist0 (.inl i))
  have off' (j) : Real.artanh u < q₀.1 ∨ ((q₀.2 - (L F₀).2.1 j : ℝ) : Real.Angle) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (h.2.trans Real.Angle.coe_zero.symm)
    have w : wrap (q₀.2 - (L F₀).2.1 j) = 0 := by
      rw [show q₀.2 - (L F₀).2.1 j = 0 + 2 * Real.pi * n by linarith, wrap_add_int, wrap_of_abs_lt (by simpa using Real.pi_pos)]
    have h2 : 0 < holeDist (Real.artanh u) ((L F₀).2.1 j) q₀ := dist0 (.inr j)
    have h3 : holeDist (Real.artanh u) ((L F₀).2.1 j) q₀ = 0 := by simp [holeDist, w, le_antisymm h.1 hq₀]
    linarith
  have hs (i) : Real.artanh u + 1 < ((L F₀).1 i).1 := by
    have h1 := (abs_le.mp (cen F₀ hF₀' z₀ hz₀ i)).1
    have h2 : ((A₀.fullPole i).val.1 : ℝ) = ((L F₀).1 i).1 := Lz.height i
    have h3 : u ≤ 3 / 4 := by
      have : u ^ 2 = (1 - d) / 2 := Real.sq_sqrt (by linarith)
      nlinarith
    have h4 : Real.artanh u ≤ 2 := by
      unfold Real.artanh
      have hq : (1 + u) / (1 - u) ≤ 9 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hq0 : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
      have hs : Real.sqrt ((1 + u) / (1 - u)) ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq0)]
    change -1 ≤ ((A₀.fullPole i).val.1 : ℝ) - realizationCriticalHeight d at h1
    linarith
  obtain ⟨G, cG, eG⟩ := liftedField_germ (U := ZMod γ) (V := ZMod b) d c0 c1 hcrit (L F₀, q₀) hq₀ hs off off'
  let σ : ℝ := if k = 0 then -1 else 1
  have val₀ : liftedField u d (L F₀, q₀) = G (L F₀, q₀) := eG.self_of_nhds hq₀
  have small₀ : |σ * (τ * G (L F₀, q₀))| ≤ ε * ‖annulusPosition u q₀.1 q₀.2‖ := by
    refine le_trans (le_of_eq ?_) rel
    rw [← val₀, ← field_eq_liftedField Lz hq₀ off, abs_mul]
    have : |σ| = 1 := by simp only [σ]; split <;> simp
    rw [this, one_mul]
    rfl
  obtain ⟨p1, p2⟩ := annulusVectors_contDiff u
  have nN : ‖annulusNormal q₀.1 q₀.2‖ = 1 := by
    have h := annulusNormal_unit q₀.1 q₀.2
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (annulusNormal q₀.1 q₀.2)]
  refine ⟨fun y => endpoint (normalPhase u y.2, σ * (τ * G y)), ?_, ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => (normalPhase u y.2, σ * (τ * G y))) (L F₀, q₀) :=
      ((p1.comp contDiff_snd).prodMk (p2.comp contDiff_snd)).contDiffAt.prodMk (contDiffAt_const.mul (contDiffAt_const.mul cG))
    exact ContDiffAt.comp (L F₀, q₀) (g := endpoint) (f := fun y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ => (normalPhase u y.2, σ * (τ * G y))) (smooth _ _ _ norm1 nN small₀) h1
  · have t : Tendsto (fun y : IndependentDoublingForces γ b × ℝ × ℝ => (L y.1, y.2)) (𝓝[closedBall 0 (d ^ 2) ×ˢ {q | Real.artanh u ≤ q.1}] (F₀, q₀)) (𝓝 (L F₀, q₀)) :=
      ((ContinuousWithinAt.comp (g := L) (f := fun y : IndependentDoublingForces γ b × ℝ × ℝ => y.1) (t := closedBall 0 (d ^ 2)) (cont F₀ hF₀) continuousWithinAt_fst fun v hv => hv.1).prodMk continuousWithinAt_snd).tendsto
    have pos' : ∀ᶠ y : LiftedData (ZMod γ) (ZMod b) × ℝ × ℝ in 𝓝 (L F₀, q₀), ∀ i, 0 < ‖centreFlat u (.inl i) y‖ :=
      eventually_all.mpr fun i => (centreFlat_continuousAt c0 c1 _).continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le (by positivity) (away (.inl i))))
    filter_upwards [t.eventually eG, t.eventually pos', eventually_mem_nhdsWithin] with y h1 h2 hy z hz
    have hy2 : Real.artanh u ≤ y.2.1 := hy.2
    have o (i) : OffPole y.2 ((L y.1).1 i) := by
      refine offPole_of_holeDist ?_
      have h : 0 < ‖centreCoord ((L y.1).1 i).1 ((L y.1).1 i).2 (annulusRadius u ((L y.1).1 i).1) y.2‖ := h2 i
      rw [norm_centreCoord (annulusRadius_pos c0 c1 _)] at h
      exact pos_of_mul_pos_right h (annulusRadius_pos c0 c1 _).le
    refine (doublingOuter_eq _ k hy2).trans (congrArg (fun t => endpoint (normalPhase u y.2, t)) ?_)
    refine (sheet_value τ d _ k _).trans (congrArg (fun t => σ * (τ * t)) ?_)
    exact (field_eq_liftedField (referenceLift_isLift γ b hz) hy2 o).trans (h1 hy2)


end Steklov.Realization.Analytic

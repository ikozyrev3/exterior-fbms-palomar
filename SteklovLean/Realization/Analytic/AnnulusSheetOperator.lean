module

public import SteklovLean.Realization.Analytic.AnnulusJets
public import SteklovLean.Realization.Analytic.ChartPerturbation
public import SteklovLean.Realization.Analytic.GraphNeck

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section

/-! **prop:operator on the sheets over the critical catenoid, uniformly in `c` and in the position of the patch.** The normalizing scale of a patch of size `r` in the
coordinates `(t, θ)` is `λ(t₀) r`. Unlike in `sheet_operator`, the base is not fixed and not compact: in the doubling `c` depends on `d`, and the sheets are considered up to
the height `artanh c + 10 log(1/d)`. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph
namespace Steklov.Realization.Analytic.Jets
set_option backward.isDefEq.respectTransparency false

theorem dilate_jet_apply {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] (g : X → H) {r : ℝ} (v : X) (hr : 0 < r) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun v => g (r • v)) v‖ ≤ r ^ j * ‖iteratedFDeriv ℝ j g (r • v)‖ := by
  let L : X ≃L[ℝ] X := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne')
  have h := L.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (x := v) (mem_univ _) j
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  change iteratedFDeriv ℝ j (fun v => g (r • v)) v = (iteratedFDeriv ℝ j g (r • v)).compContinuousLinearMap fun _ => (L : X →L[ℝ] X) at h
  have nL : ‖(L : X →L[ℝ] X)‖ ≤ r := ContinuousLinearMap.opNorm_le_bound _ hr.le fun x => by
    change ‖r • x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) nL j) (norm_nonneg _)

/-- Composition with a dilation: a derivative of order `j` gains `r ^ j`. -/
theorem dilate_jet {X H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] {g : X → H} {r A : ℝ} {v : X} (hr : 0 < r)
    (hg : ContDiffAt ℝ 3 g (r • v)) (gb : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j g (r • v)‖ ≤ A) :
    ContDiffAt ℝ 3 (fun v => g (r • v)) v ∧ ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun v => g (r • v)) v‖ ≤ r ^ j * A :=
  ⟨hg.comp v (contDiffAt_id.const_smul r), fun j hj => (dilate_jet_apply g v hr j).trans (mul_le_mul_of_nonneg_left (gb j hj) (by positivity))⟩

theorem radius_half {c t : ℝ} (hc : 1 / 2 ≤ c) (hc1 : c < 1) (ht : Real.artanh c ≤ t) : 1 / 2 ≤ annulusRadius c t := by
  have c0 : 0 < c := by linarith
  have s0 : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have a0 : 0 ≤ Real.artanh c := Real.artanh_nonneg c0.le
  have h1 : Real.cosh (Real.artanh c) ≤ Real.cosh t := Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg a0, abs_of_nonneg (a0.trans ht)])
  rw [Real.cosh_artanh ⟨by linarith, hc1⟩] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos c0 s0).le
  have h3 : c * Real.sqrt (1 - c ^ 2) * (1 / Real.sqrt (1 - c ^ 2)) = c := by field_simp
  unfold annulusRadius neckScale
  simp only [one_div] at h2 h3
  linarith

/-- `λ` changes by a bounded factor over a patch. -/
theorem radius_ratio {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {t s : ℝ} (hs : |s| ≤ 1) : annulusRadius c t ≤ 3 * annulusRadius c (t + s) := by
  have e : Real.cosh t = Real.cosh (t + s) * Real.cosh s - Real.sinh (t + s) * Real.sinh s := by rw [← Real.cosh_sub, add_sub_cancel_right]
  have h1 : |Real.sinh (t + s)| ≤ Real.cosh (t + s) := by rw [Real.abs_sinh, ← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
  have h2 : Real.cosh s + |Real.sinh s| = Real.exp |s| := by rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_add_sinh]
  have h3 : Real.exp |s| ≤ 3 := (Real.exp_le_exp.mpr hs).trans (by linarith [Real.exp_one_lt_d9])
  have h4 : -(Real.sinh (t + s) * Real.sinh s) ≤ Real.cosh (t + s) * |Real.sinh s| :=
    (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
  have h5 : Real.cosh t ≤ 3 * Real.cosh (t + s) := by
    have := mul_le_mul_of_nonneg_left h3 (Real.cosh_pos (t + s)).le
    rw [← h2] at this
    linarith
  have := mul_le_mul_of_nonneg_left h5 (neckScale_pos hc hc1).le
  unfold annulusRadius
  linarith

theorem radius_le_norm (c t θ : ℝ) : annulusRadius c t ≤ ‖annulusPosition c t θ‖ := by
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have e0 : (annulusPosition c t θ) 0 = annulusRadius c t * Real.cos θ := rfl
  have e1 : (annulusPosition c t θ) 1 = annulusRadius c t * Real.sin θ := rfl
  rw [e0, e1]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ((annulusPosition c t θ) 2), Real.sin_sq_add_cos_sq θ, sq_nonneg (annulusRadius c t)]

/-- The patch of the critical catenoid with its unit normal. -/
def patchPhase (c t θ r : ℝ) (v : ℝ × ℝ) : ExteriorAmbient × ExteriorAmbient := normalPhase c (t + r * v.1, θ + r * v.2)

/-- The metric determinant of a patch of size `r` is `(r λ)⁴`. -/
theorem patch_det {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t θ r : ℝ) (w : Fin 6 → ℝ × ℝ → ℝ) (v : ℝ × ℝ) (hd : DifferentiableAt ℝ (fun v => (patchPhase c t θ r v).1) v) :
    gdet (entries (jetOf fun v => (patchPhase c t θ r v).1) w v) = (r * annulusRadius c (t + r * v.1)) ^ 4 := by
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
  have m3 := annulus_metric_orthogonal hc hc1 T Θ
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at m1 m2 m3
  simp only [gdet, dot, entries, Sum.elim_inl, jetOf]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val, d1, d2, PiLp.smul_apply, smul_eq_mul]
  generalize annulusRadius c (t + r * v.1) = l at *
  generalize annulusTimeVector c T Θ = a at *
  generalize annulusAngleVector c T Θ = b at *
  change a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = l ^ 2 at m1
  change b 0 * b 0 + b 1 * b 1 + b 2 * b 2 = l ^ 2 at m2
  have m3' : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by linarith
  calc _ = r ^ 4 * ((a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) - (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2) := by ring
    _ = _ := by rw [m1, m2, m3']; ring

/-- **The geometry of a patch**, with one constant for all `c`, all patches and all `r ≤ 1`. -/
theorem patch_geometry : ∃ K : ℝ, 1 ≤ K ∧ ∀ (c t θ r : ℝ), 0 < c → c < 1 → 0 < r → r ≤ 1 → ∀ v ∈ ball (0 : ℝ × ℝ) 1,
    ContDiffAt ℝ 3 (patchPhase c t θ r) v ∧ (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun v => (patchPhase c t θ r v).2) v‖ ≤ K) ∧
    (∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun v => (patchPhase c t θ r v).1) v‖ ≤ K * (annulusRadius c t * r)) ∧
    (‖(patchPhase c t θ r v).1‖ ≤ 5 → ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun v => (patchPhase c t θ r v).1) v‖ ≤ K) := by
  obtain ⟨K, hK, main⟩ := annulus_bounds
  refine ⟨15 * K, by linarith, fun c t θ r hc hc1 hr hr1 v hv => ?_⟩
  have hv1 := mem_ball_zero_iff.mp hv
  have rv : r • v ∈ closedBall (0 : ℝ × ℝ) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]; exact mul_le_one₀ hr1 (norm_nonneg _) hv1.le
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := main c t θ hc hc1 _ rv
  have l0 := annulusRadius_pos hc hc1 t
  let G := fun y : ℝ × ℝ => (annulusRadius c t)⁻¹ • (annulusPosition c (t + y.1) (θ + y.2) - WithLp.toLp 2 ![0, 0, annulusHeight c t])
  have cG : ContDiffAt ℝ 3 G (r • v) := (a1.sub contDiffAt_const).const_smul _
  obtain ⟨g1, g2⟩ := dilate_jet hr cG a2
  obtain ⟨n1, n2⟩ := dilate_jet hr a3 a4
  have rj (j : ℕ) (hj : 1 ≤ j) : r ^ j ≤ r := pow_le_of_le_one hr.le hr1 (by omega)
  have pos (j) (h1 : 1 ≤ j) (hj : j ≤ 3) : ‖iteratedFDeriv ℝ j (fun v => (patchPhase c t θ r v).1) v‖ ≤ K * (annulusRadius c t * r) := by
    have e : (fun v => (patchPhase c t θ r v).1) = fun v => annulusRadius c t • G (r • v) + WithLp.toLp 2 ![0, 0, annulusHeight c t] := by
      funext v
      simp only [G, smul_smul, mul_inv_cancel₀ l0.ne', one_smul, sub_add_cancel]; rfl
    have cj : (j : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hj
    have e1 : iteratedFDeriv ℝ j (fun v => annulusRadius c t • G (r • v) + WithLp.toLp 2 ![0, 0, annulusHeight c t]) v = _ :=
      iteratedFDeriv_add_apply ((g1.of_le cj).const_smul (annulusRadius c t)) contDiffAt_const
    have e2 : iteratedFDeriv ℝ j (fun v => annulusRadius c t • G (r • v)) v = _ := iteratedFDeriv_const_smul_apply (a := annulusRadius c t) (g1.of_le cj)
    rw [e, e1, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero, e2, norm_smul, Real.norm_of_nonneg l0.le]
    calc annulusRadius c t * _ ≤ annulusRadius c t * (r ^ j * K) := mul_le_mul_of_nonneg_left (g2 j hj) l0.le
      _ ≤ annulusRadius c t * (r * K) := by gcongr; exact rj j h1
      _ = _ := by ring
  refine ⟨(((g1.const_smul (annulusRadius c t)).add (contDiffAt_const (c := WithLp.toLp 2 ![0, 0, annulusHeight c t]))).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)).prodMk n1, fun j h1 hj => ?_, fun j h1 hj => ?_,
    fun h5 j h1 hj => ?_⟩
  · change annulusPosition c (t + r * v.1) (θ + r * v.2) = annulusRadius c t • G (r • v) + WithLp.toLp 2 ![0, 0, annulusHeight c t]
    simp only [G, smul_smul, mul_inv_cancel₀ l0.ne', one_smul, sub_add_cancel]; rfl
  · refine (n2 j hj).trans ((mul_le_of_le_one_left (by linarith) ((rj j h1).trans hr1)).trans (by linarith))
  · refine (pos j h1 hj).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have s1 : |r * v.1| ≤ 1 := (norm_fst_le (r • v)).trans (mem_closedBall_zero_iff.mp rv)
    have l15 : annulusRadius c t ≤ 15 := by
      have h1 := radius_ratio hc hc1 (t := t) s1
      have h2 : annulusRadius c (t + r * v.1) ≤ 5 := (radius_le_norm c _ (θ + r * v.2)).trans h5
      linarith
    refine (pos j h1 hj).trans ?_
    have := mul_le_mul l15 hr1 hr.le (by norm_num)
    nlinarith


/-- **The factor `Ω` on a patch** with `|p| ≥ 1`. -/
theorem patch_factor : ∃ K : ℝ, 1 ≤ K ∧ ∀ (c t θ r : ℝ), 0 < c → c < 1 → 0 < r → r ≤ 1 → ∀ v ∈ ball (0 : ℝ × ℝ) 1, 1 ≤ ‖(patchPhase c t θ r v).1‖ →
    let w := fun v => articleAuxiliaryRadialOmegaAmbient (patchPhase c t θ r v).1
    ContDiffAt ℝ 3 w v ∧ (∀ j ≤ 3, ‖iteratedFDeriv ℝ j w v‖ ≤ K) ∧ 1 ≤ K * w v := by
  obtain ⟨K₁, h1, geo⟩ := patch_geometry
  obtain ⟨K₂, h2, om⟩ := omega_exterior
  have pw : 1 ≤ 6 * K₂ * K₁ ^ 3 := by
    have := one_le_pow₀ h1 (n := 3)
    nlinarith
  refine ⟨6 * K₂ * K₁ ^ 3, pw, ?_⟩
  intro c t θ r hc hc1 hr hr1 v hv p1 w
  obtain ⟨g1, -, -, g4⟩ := geo c t θ r hc hc1 hr hr1 v hv
  let X := (patchPhase c t θ r v).1
  obtain ⟨o1, o2, o3⟩ := om 0 X (LinearIsometryEquiv.refl ℝ _) (by simpa using p1)
  simp only [LinearIsometryEquiv.coe_refl, id, zero_add] at o1 o2 o3
  have mX : X ∈ ball X (1 / 2) := mem_ball_self (by norm_num)
  have cX : ContDiffAt ℝ 3 (fun v => (patchPhase c t θ r v).1) v := contDiffAt_fst.comp v g1
  have cO : ContDiffAt ℝ 3 articleAuxiliaryRadialOmegaAmbient X := o1.contDiffAt (isOpen_ball.mem_nhds mX)
  have low : 1 ≤ 6 * K₂ * K₁ ^ 3 * w v := by
    have w0 : 0 < w v := articleAuxiliaryRadialOmegaProfile_pos _
    refine o3.trans (mul_le_mul_of_nonneg_right ?_ w0.le)
    have := one_le_pow₀ h1 (n := 3)
    nlinarith
  refine ⟨ContDiffAt.comp v (g := articleAuxiliaryRadialOmegaAmbient) (f := fun v => (patchPhase c t θ r v).1) cO cX, ?_, low⟩
  rcases le_or_gt ‖X‖ 5 with h5 | h5
  · exact (comp_jet (g := articleAuxiliaryRadialOmegaAmbient) (f := fun v => (patchPhase c t θ r v).1) cO cX h1 (fun j hj => o2 j hj X mX) (g4 h5)).2
  · have ev : w =ᶠ[𝓝 v] fun _ => 1 := by
      filter_upwards [cX.continuousAt.norm.eventually (lt_mem_nhds (by linarith : (3 : ℝ) < ‖X‖))] with y hy using omega_eq_one hy.le
    intro j hj
    rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · rw [norm_iteratedFDeriv_zero, norm_one]; exact pw
    · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; linarith

theorem patchPhase_unit (c t θ r : ℝ) (v : ℝ × ℝ) : ‖(patchPhase c t θ r v).2‖ = 1 := by
  have e := annulusNormal_unit (t + r * v.1) (θ + r * v.2)
  rw [real_inner_self_eq_norm_sq] at e
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp e

/-- **Charts close to a patch of the critical catenoid.** If a chart `Y'` differs from the patch `Y` of size `r ≤ 1` at `(t, θ)` by `ε λ(t) r` in `C³`, and `Ω` along `Y'` from `Ω`
along `Y` by `ε`, then the operators at the scale `λ(t) r`, and the normalized conormals, differ by `C ε`. The constants do not depend on `c`, `t`, `θ`, `r`. -/
theorem patch_perturbation : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (α c t θ r ε M : ℝ) (Y' : ℝ × ℝ → ExteriorAmbient) (D : Set (ℝ × ℝ)) (u : Fin 6 → ℝ × ℝ → ℝ), IsOpen D →
    Convex ℝ D → D ⊆ ball 0 1 → 0 < c → c < 1 → (∀ v ∈ D, Real.artanh c ≤ t + r * v.1) → 0 ≤ α → α ≤ 1 → 0 < r → r ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → 0 ≤ M →
    C3Bound D (ε * (annulusRadius c t * r)) (fun v => Y' v - (patchPhase c t θ r v).1) →
    C3Bound D ε (fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y' v)) - scalarEmb (articleAuxiliaryRadialOmegaAmbient (patchPhase c t θ r v).1)) →
    (∀ m, HB D (hd α) M (u m)) →
    let Y := fun v => (patchPhase c t θ r v).1
    let w := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)
    let w' := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y' v)
    let R := annulusRadius c t * r
    (∀ k, IsJet D (jetOf Y' k)) ∧ IsJet D w' ∧ (∀ p ∈ D, 0 < gdet (entries (jetOf Y') w' p)) ∧ (∀ p ∈ D, 0 < w' 0 p) ∧
    (HB D (hd α) (C * ε * M) fun p =>
      R ^ 2 * conjJacobi (entries (jetOf Y) w p) (fun m => u m p) - R ^ 2 * conjJacobi (entries (jetOf Y') w' p) fun m => u m p) ∧
    (IsJet D u → ∀ v₀ : ℝ, HB1 {s | (v₀, s) ∈ D} α (C * ε * M) fun s =>
      R * conormal (entries (jetOf Y) w (v₀, s)) (fun m => u m (v₀, s)) - R * conormal (entries (jetOf Y') w' (v₀, s)) fun m => u m (v₀, s)) := by
  obtain ⟨B₁, hB₁, geo⟩ := patch_geometry
  obtain ⟨B₂, hB₂, fac⟩ := patch_factor
  obtain ⟨C, N, hC, main⟩ := chart_perturbation
  let K₀ := 81 + 2 * B₁ + 2 * B₂
  have hK₀ : 1 ≤ K₀ := by simp only [K₀]; linarith
  have P0 : 0 < C * K₀ ^ N * 2 := by positivity
  refine ⟨(C * K₀ ^ N * 2)⁻¹, C * K₀ ^ N * 2, by positivity, P0.le, ?_⟩
  intro α c t θ r ε M Y' D u hD hDc hDb c0 hc1 htD hα hα1 hr hr1 hε hεε hM cl₁ cl₂ hu Y w w' R
  have l0 := annulusRadius_pos c0 hc1 t
  have R0 : 0 < R := by positivity
  have hhd := hd_nonneg (Y := ℝ × ℝ) α
  have two : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have far (v) (hv : v ∈ D) : 1 ≤ ‖(patchPhase c t θ r v).1‖ := annulusPosition_norm_ge_one_of_boundary c0 hc1 (htD v hv)
  have g (v) (hv : v ∈ D) := geo c t θ r c0 hc1 hr hr1 v (hDb hv)
  have f (v) (hv : v ∈ D) := fac c t θ r c0 hc1 hr hr1 v (hDb hv) (far v hv)
  have cY (v) (hv : v ∈ D) : ContDiffAt ℝ 3 Y v := contDiffAt_fst.comp v (g v hv).1
  have sY : ContDiffOn ℝ 3 Y D := fun v hv => (cY v hv).contDiffWithinAt
  have cw : C3Bound D B₂ fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v)) :=
    (⟨fun v hv => (f v hv).1.contDiffWithinAt, fun j hj v hv => (f v hv).2.1 j hj⟩ : C3Bound D B₂ fun v => articleAuxiliaryRadialOmegaAmbient (Y v)).clm hD
      scalarEmb.toContinuousLinearMap scalarEmb.norm_toContinuousLinearMap_le
  have sY' : ContDiffOn ℝ 3 Y' D := (cl₁.smooth.add sY).congr fun v _ => (sub_add_cancel (Y' v) (Y v)).symm
  have sw' : ContDiffOn ℝ 3 (fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y' v))) D := (cl₂.smooth.add cw.smooth).congr fun v _ => (sub_add_cancel _ _).symm
  -- the base chart, up to a translation
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, ∀ v ∈ D, ‖Y v - c₀‖ ≤ 2 * B₁ * R := by
    rcases D.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · exact ⟨0, fun v hv => absurd hv (notMem_empty v)⟩
    · refine ⟨Y v₀, fun v hv => ?_⟩
      have := hDc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := Y) (C := B₁ * R) (fun x hx => (cY x hx).differentiableAt (by norm_num))
        (fun x hx => by rw [← norm_iteratedFDeriv_one]; exact (g x hx).2.2.1 1 le_rfl (by norm_num)) hv₀ hv
      have d : ‖v - v₀‖ ≤ 2 := by
        have a := mem_ball_zero_iff.mp (hDb hv)
        have b := mem_ball_zero_iff.mp (hDb hv₀)
        linarith [norm_sub_le v v₀]
      have := this.trans (mul_le_mul_of_nonneg_left d (by positivity))
      linarith
  have ri : 0 ≤ R⁻¹ := by positivity
  have hY : C3Bound D K₀ fun x => R⁻¹ • (Y x - c₀) := by
    have : C3Bound D (2 * B₁ * R) fun x => Y x - c₀ := by
      refine ⟨sY.sub contDiffOn_const, fun j hj p hp => ?_⟩
      rcases Nat.eq_zero_or_pos j with rfl | h1
      · rw [norm_iteratedFDeriv_zero]; exact hc₀ p hp
      · have e : iteratedFDeriv ℝ j (fun x => Y x - c₀) p = iteratedFDeriv ℝ j Y p - iteratedFDeriv ℝ j (fun _ => c₀) p :=
          iteratedFDeriv_sub_apply ((cY p hp).of_le (by exact_mod_cast hj)) contDiffAt_const
        rw [e, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]
        refine ((g p hp).2.2.1 j h1 hj).trans ?_
        have : 0 ≤ B₁ * R := by positivity
        change B₁ * R ≤ _
        linarith
    refine (this.smul hD ri).mono ?_
    have : R⁻¹ * (2 * B₁ * R) = 2 * B₁ := by field_simp
    rw [this]; simp only [K₀]; linarith
  have hd' : C3Bound D (2 * ε) fun x => R⁻¹ • ((Y' x - c₀) - (Y x - c₀)) := by
    refine ((cl₁.smul hD ri).congr hD fun x _ => by rw [sub_sub_sub_cancel_right]).mono ?_
    have : R⁻¹ * (ε * (annulusRadius c t * r)) = ε := by
      change R⁻¹ * (ε * R) = ε
      field_simp
    rw [this]; linarith
  have hdet (p) (hp : p ∈ D) : R ^ 4 ≤ K₀ * gdet (entries (jetOf Y) w p) := by
    rw [patch_det c0 hc1 t θ r w p ((cY p hp).differentiableAt (by norm_num))]
    have s1 : |r * p.1| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr]
      exact (mul_le_mul hr1 ((norm_fst_le p).trans (mem_ball_zero_iff.mp (hDb hp)).le) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h1 : R ≤ 3 * (r * annulusRadius c (t + r * p.1)) := by
      have := mul_le_mul_of_nonneg_left (radius_ratio c0 hc1 (t := t) s1) hr.le
      simp only [R]; linarith
    have h2 := pow_le_pow_left₀ R0.le h1 4
    rw [mul_pow (3 : ℝ)] at h2
    have k81 : (3 : ℝ) ^ 4 ≤ K₀ := by simp only [K₀]; linarith
    exact h2.trans (mul_le_mul_of_nonneg_right k81 (pow_nonneg (mul_nonneg hr.le (annulusRadius_pos c0 hc1 _).le) 4))
  have w0 (p) : w 0 p = articleAuxiliaryRadialOmegaAmbient (Y p) := by simp [w, scalarJet, jetOf, scalarEmb]
  have hw (j) : HB D (hd α) K₀ (w j) :=
    (HB_jetOf hα hα1 (by linarith) hDc hD cw.smooth cw.bound 0 j).mono hhd (by simp only [K₀]; linarith)
  have hw0 (p) (hp : p ∈ D) : 1 ≤ K₀ * w 0 p := by
    rw [w0]
    exact (f p hp).2.2.trans (mul_le_mul_of_nonneg_right (by simp only [K₀]; linarith) (articleAuxiliaryRadialOmegaProfile_pos _).le)
  have hww (j) : HB D (hd α) (2 * ε) fun p => w j p - w' j p := by
    refine ((HB_jetOf hα hα1 hε hDc hD cl₂.smooth cl₂.bound 0 j).neg.congr fun p hp => ?_)
    rw [jetOf_sub hD (sw'.of_le two) (cw.smooth.of_le two) 0 j hp, neg_sub]
    rfl
  have small : C * K₀ ^ N * (2 * ε) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hεε P0.le
    rw [mul_inv_cancel₀ P0.ne'] at this
    linarith
  obtain ⟨_, a2, a3, a4, a5⟩ := main α R K₀ (2 * ε) M D (fun x => Y x - c₀) (fun x => Y' x - c₀) w w' u hD hDc hα hα1 R0 hK₀ (by positivity) small hM hY hd'
    (fun p hp => by rw [entries_sub_const]; exact hdet p hp) hw hw0 hww hu
  rw [entries_sub_const] at a2 a4 a5
  rw [entries_sub_const] at a4 a5
  rw [← mul_assoc (C * K₀ ^ N) 2 ε] at a4 a5
  exact ⟨isJet_jetOf hD (sY'.of_le two), isJet_jetOf hD (sw'.of_le two) 0, a2, a3, a4, a5⟩

/-- **prop:operator on the sheets over the critical catenoid.** For `1/2 ≤ c < 1` let `Y` be a patch of size `r ≤ 1` of the critical catenoid at `(t, θ)`, `t ≥ artanh c`,
and `Y'` the auxiliary normal exponential graph of a height `h` over it, bounded by `κ ≤ ε₀ r` with three derivatives. Then `Y'` is an immersion, and the operators
`(λ(t) r)² Ω J Ω⁻¹` of `Y` and `Y'`, and their normalized conormals, differ by `C κ/r`. The constants do not depend on `c`, `t`, `θ`, `r`. -/
theorem annulus_sheet_operator : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ ∀ (α c t θ r κ M : ℝ) (h : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) (u : Fin 6 → ℝ × ℝ → ℝ), IsOpen D → Convex ℝ D →
    D ⊆ ball 0 1 → 1 / 2 ≤ c → c < 1 → Real.artanh c ≤ t → (∀ v ∈ D, Real.artanh c ≤ t + r * v.1) → 0 ≤ α → α ≤ 1 → 0 < r → r ≤ 1 → 0 < κ → κ ≤ ε₀ * r → 0 ≤ M →
    C3Bound D κ h → (∀ m, HB D (hd α) M (u m)) →
    let Y := fun v => (patchPhase c t θ r v).1
    let Y' := fun v => endpoint (patchPhase c t θ r v, h v)
    let w := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y v)
    let w' := scalarJet fun v => articleAuxiliaryRadialOmegaAmbient (Y' v)
    let R := annulusRadius c t * r
    (∀ k, IsJet D (jetOf Y' k)) ∧ IsJet D w' ∧ (∀ p ∈ D, 0 < gdet (entries (jetOf Y') w' p)) ∧ (∀ p ∈ D, 0 < w' 0 p) ∧
    (HB D (hd α) (C * (κ / r) * M) fun p =>
      R ^ 2 * conjJacobi (entries (jetOf Y) w p) (fun m => u m p) - R ^ 2 * conjJacobi (entries (jetOf Y') w' p) fun m => u m p) ∧
    (IsJet D u → ∀ v₀ : ℝ, HB1 {s | (v₀, s) ∈ D} α (C * (κ / r) * M) fun s =>
      R * conormal (entries (jetOf Y) w (v₀, s)) (fun m => u m (v₀, s)) - R * conormal (entries (jetOf Y') w' (v₀, s)) fun m => u m (v₀, s)) := by
  obtain ⟨B₁, hB₁, geo⟩ := patch_geometry
  obtain ⟨η, C₁, hη, hC₁, disp⟩ := sheet_displacement (X := ℝ × ℝ) hB₁
  obtain ⟨ε₁, C, hε₁, hC, main⟩ := patch_perturbation
  let E := 1 + 2 * C₁
  have hE : 1 ≤ E := by simp only [E]; linarith
  refine ⟨min η (ε₁ / E), C * E, by positivity, by positivity, ?_⟩
  intro α c t θ r κ M h D u hD hDc hDb hc hc1 ht htD hα hα1 hr hr1 hκ hκr hM hh hu Y Y' w w' R
  have c0 : 0 < c := by linarith
  have l1 := radius_half hc hc1 ht
  have κr : κ / r ≤ min η (ε₁ / E) := by rwa [div_le_iff₀ hr]
  have κ0 : 0 < κ / r := by positivity
  have κκ : κ ≤ κ / r := by rw [le_div_iff₀ hr]; exact mul_le_of_le_one_right hκ.le hr1
  have κη : κ ≤ η := κκ.trans (κr.trans (min_le_left _ _))
  have far (v) (hv : v ∈ D) : 1 ≤ ‖(patchPhase c t θ r v).1‖ := annulusPosition_norm_ge_one_of_boundary c0 hc1 (htD v hv)
  have g (v) (hv : v ∈ D) := geo c t θ r c0 hc1 hr hr1 v (hDb hv)
  have unit (v) : ‖(patchPhase c t θ r v).2‖ = 1 := patchPhase_unit c t θ r v
  -- the displacement
  let F := fun v => (Y' v - Y v, articleAuxiliaryRadialOmegaAmbient (Y' v) - articleAuxiliaryRadialOmegaAmbient (Y v))
  have cF : C3Bound D (C₁ * κ) F := by
    have k (v) (hv : v ∈ D) := disp (patchPhase c t θ r) h v κ hκ κη unit (far v hv) (g v hv).1 (hh.smooth.contDiffAt (hD.mem_nhds hv)) (g v hv).2.1 (g v hv).2.2.2
      (fun j hj => hh.bound j hj v hv)
    exact ⟨fun v hv => (k v hv).1.contDiffWithinAt, fun j hj v hv => (k v hv).2 j hj⟩
  have cl₁ : C3Bound D (C₁ * κ) fun v => Y' v - Y v := cF.clm hD (ContinuousLinearMap.fst ℝ ExteriorAmbient ℝ) (ContinuousLinearMap.norm_fst_le _ _ _)
  have cl₂ : C3Bound D (C₁ * κ) fun v => scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y' v)) - scalarEmb (articleAuxiliaryRadialOmegaAmbient (Y v)) := by
    refine ((cF.clm hD (ContinuousLinearMap.snd ℝ ExteriorAmbient ℝ) (ContinuousLinearMap.norm_snd_le _ _ _)).clm hD scalarEmb.toContinuousLinearMap
      scalarEmb.norm_toContinuousLinearMap_le).congr hD fun v _ => ?_
    exact (map_sub scalarEmb _ _).symm
  have e1 : C₁ * κ ≤ E * (κ / r) * (annulusRadius c t * r) := by
    have e : E * (κ / r) * (annulusRadius c t * r) = E * κ * annulusRadius c t := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left l1 (by positivity : 0 ≤ E * κ)
    have : C₁ * κ ≤ E * κ * (1 / 2) := by simp only [E]; nlinarith
    linarith
  have e2 : C₁ * κ ≤ E * (κ / r) := mul_le_mul (by simp only [E]; linarith) κκ hκ.le (by linarith)
  have small : E * (κ / r) ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_left (κr.trans (min_le_right _ _)) (by linarith : 0 ≤ E)
    rwa [mul_div_cancel₀ _ (by linarith : E ≠ 0)] at this
  have res := main α c t θ r (E * (κ / r)) M Y' D u hD hDc hDb c0 hc1 htD hα hα1 hr hr1 (by positivity) small hM (cl₁.mono e1) (cl₂.mono e2) hu
  rw [← mul_assoc C E] at res
  exact res


end Steklov.Realization.Analytic.Jets

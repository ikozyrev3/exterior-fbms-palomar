module

public import SteklovLean.Realization.Analytic.BlendHeight
public import SteklovLean.Realization.Finite.BridgeFullCurvature

@[expose] public section

/-! **Four derivatives of the graph near the cut of a neck**, for lem:nonlinear. The bounds of `ring_height`, `blend_height` and `graph_close` are stated there for three derivatives. The inputs have order four, and the same proofs give four derivatives. The statements below are the order four versions; the last two are for the actual tail of the bridge. -/
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology ENNReal
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false

/-- `f` is `C⁴` on `D` and its derivatives through order four are bounded by `M`. -/
structure C4Bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (D : Set (ℝ × ℝ)) (M : ℝ) (f : ℝ × ℝ → G) : Prop where
  smooth : ContDiffOn ℝ 4 f D
  bound : ∀ j ≤ 4, ∀ p ∈ D, ‖iteratedFDeriv ℝ j f p‖ ≤ M

section Bounds
variable {G G' : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {D : Set (ℝ × ℝ)} {M M' : ℝ}

theorem C4Bound.mono {f : ℝ × ℝ → G} (h : C4Bound D M f) (hM : M ≤ M') : C4Bound D M' f := ⟨h.smooth, fun j hj p hp => (h.bound j hj p hp).trans hM⟩

theorem C4Bound.congr (hD : IsOpen D) {f g : ℝ × ℝ → G} (h : C4Bound D M f) (e : ∀ p ∈ D, g p = f p) : C4Bound D M g :=
  ⟨h.smooth.congr e, fun j hj p hp => by
    rw [((Filter.eventuallyEq_of_mem (hD.mem_nhds hp) e).iteratedFDeriv ℝ j).eq_of_nhds]; exact h.bound j hj p hp⟩

theorem C4Bound.at (hD : IsOpen D) {f : ℝ × ℝ → G} (h : C4Bound D M f) {j : ℕ} (hj : j ≤ 4) {p : ℝ × ℝ} (hp : p ∈ D) : ContDiffAt ℝ j f p :=
  (h.smooth.contDiffAt (hD.mem_nhds hp)).of_le (by exact_mod_cast hj)

theorem C4Bound.add (hD : IsOpen D) {f g : ℝ × ℝ → G} (hf : C4Bound D M f) (hg : C4Bound D M' g) : C4Bound D (M + M') fun p => f p + g p :=
  ⟨hf.smooth.add hg.smooth, fun j hj p hp => by
    have e : iteratedFDeriv ℝ j (fun p => f p + g p) p = _ := iteratedFDeriv_add_apply (hf.at hD hj hp) (hg.at hD hj hp)
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hf.bound j hj p hp) (hg.bound j hj p hp))⟩

theorem C4Bound.smul (hD : IsOpen D) {f : ℝ × ℝ → G} (hf : C4Bound D M f) {r : ℝ} (hr : 0 ≤ r) : C4Bound D (r * M) fun p => r • f p :=
  ⟨hf.smooth.const_smul r, fun j hj p hp => by
    have e : iteratedFDeriv ℝ j (fun p => r • f p) p = _ := iteratedFDeriv_const_smul_apply (hf.at hD hj hp)
    rw [e, norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (hf.bound j hj p hp) hr⟩

theorem C4Bound.clm (hD : IsOpen D) {f : ℝ × ℝ → G} (hf : C4Bound D M f) (L : G →L[ℝ] G') (hL : ‖L‖ ≤ 1) : C4Bound D M fun p => L (f p) :=
  ⟨L.contDiff.comp_contDiffOn hf.smooth, fun j hj p hp =>
    ((L.norm_iteratedFDeriv_comp_left (hf.at hD hj hp) le_rfl).trans (mul_le_of_le_one_left (norm_nonneg _) hL)).trans (hf.bound j hj p hp)⟩

theorem C4Bound.of_jet (_hD : IsOpen D) {f : ℝ × ℝ → G} (h : JetBound D M f) : C4Bound D M f :=
  ⟨fun p hp => (((h p hp).1.of_le (by simp)) : ContDiffAt ℝ 4 f p).contDiffWithinAt, fun j hj p hp => (h p hp).2 j (by omega)⟩

/-- **Composition with a dilated chart.** If `ρ^j ‖D^j g‖ ≤ B` on `U` for `j ≤ 4` and `z` is bounded by `M ≥ 1` through order four, then `g (ρ z)` is bounded
by `24 B M⁴`. -/
theorem C4Bound.dilation {g : G → G'} {U : Set G} {z : ℝ × ℝ → G} {ρ B : ℝ} (hD : IsOpen D) (hU : IsOpen U) (hρ : 0 < ρ) (hg : ContDiffOn ℝ 4 g U)
    (hB0 : 0 ≤ B) (hz : C4Bound D M z) (hM : 1 ≤ M) (hzU : ∀ p ∈ D, ρ • z p ∈ U) (hB : ∀ j ≤ 4, ∀ p ∈ D, ρ ^ j * ‖iteratedFDeriv ℝ j g (ρ • z p)‖ ≤ B) :
    C4Bound D (24 * B * M ^ 4) fun p => g (ρ • z p) := by
  let T := (fun y : G => ρ • y) ⁻¹' U
  have hT : IsOpen T := hU.preimage (continuous_const_smul ρ)
  have cg : ContDiffOn ℝ 4 (fun y => g (ρ • y)) T := hg.comp (contDiff_const_smul ρ).contDiffOn fun _ h => h
  refine ⟨cg.comp hz.smooth hzU, fun j hj p hp => ?_⟩
  have h1 := norm_iteratedFDerivWithin_comp_le (n := j) (x := p) (C := B) (D := M) cg hz.smooth (by exact_mod_cast hj) hT.uniqueDiffOn hD.uniqueDiffOn hzU hp
    (fun i hi => by
      have h2 := iteratedFDerivWithin_dilation U hU.uniqueDiffOn g hρ.ne' i (hzU p hp)
      rw [show (fun y => g (ρ • y)) = fun y => g (ρ • y) from rfl, h2, norm_smul, Real.norm_of_nonneg (by positivity), iteratedFDerivWithin_of_isOpen i hU (hzU p hp)]
      exact hB i (hi.trans hj) p hp)
    fun i hi1 hi => by
      rw [iteratedFDerivWithin_of_isOpen i hD hp]
      exact (hz.bound i (hi.trans hj) p hp).trans (le_self_pow₀ hM (by omega))
  rw [iteratedFDerivWithin_of_isOpen j hD hp] at h1
  have h2 : (j.factorial : ℝ) ≤ 24 := by exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ Nat.factorial 4)
  exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 hB0) (pow_le_pow_right₀ hM hj) (by positivity) (by positivity))

/-- **A quadratic remainder along a small chart.** -/
theorem C4Bound.quadratic {g : G → G'} {r K ρ : ℝ} {z : ℝ × ℝ → G} (hD : IsOpen D) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hg : ContDiffOn ℝ 4 g (ball 0 r))
    (hK : ∀ j ≤ 4, ∀ x ∈ ball 0 r, ‖iteratedFDeriv ℝ j g x‖ ≤ K) (g0 : g 0 = 0) (g1 : fderiv ℝ g 0 = 0) (hz : C4Bound D M z) (hM : 1 ≤ M) (hr : ρ * M < r) :
    C4Bound D (24 * (K * M ^ 2 * ρ ^ 2) * M ^ 4) fun p => g (ρ • z p) := by
  have r0 : 0 < r := (by positivity : 0 < ρ * M).trans hr
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by norm_num) 0 (mem_ball_self r0))
  have cg (x) (hx : x ∈ ball (0 : G) r) : ContDiffAt ℝ 4 g x := hg.contDiffAt (isOpen_ball.mem_nhds hx)
  have sub {x : G} (hx : x ∈ ball (0 : G) r) : closedBall (0 : G) ‖x‖ ⊆ ball 0 r := closedBall_subset_ball (mem_ball_zero_iff.mp hx)
  have b1 (x) (hx : x ∈ ball (0 : G) r) : ‖fderiv ℝ g x‖ ≤ K * ‖x‖ := by
    have h := (convex_ball (0 : G) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fderiv ℝ g) (f' := fderiv ℝ (fderiv ℝ g)) (C := K)
      (fun y hy => (((cg y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]; exact hK 2 (by norm_num) y hy) (mem_ball_self r0) hx
    rwa [g1, sub_zero, sub_zero] at h
  have b0 (x) (hx : x ∈ ball (0 : G) r) : ‖g x‖ ≤ K * ‖x‖ * ‖x‖ := by
    have h := (convex_closedBall (0 : G) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := g) (f' := fderiv ℝ g) (C := K * ‖x‖)
      (fun y hy => ((cg y (sub hx hy)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => (b1 y (sub hx hy)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) K0))
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    rwa [g0, sub_zero, sub_zero] at h
  have nz (p) (hp : p ∈ D) : ‖ρ • z p‖ ≤ ρ * M := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := z)]
    exact hz.bound 0 (by norm_num) p hp
  have mb (p) (hp : p ∈ D) : ρ • z p ∈ ball (0 : G) r := mem_ball_zero_iff.mpr ((nz p hp).trans_lt hr)
  refine C4Bound.dilation hD isOpen_ball hρ hg (by positivity) hz hM mb fun j hj p hp => ?_
  have n := nz p hp
  have n0 := norm_nonneg (ρ • z p)
  have M2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
  have hM0 : 0 ≤ M := by linarith
  interval_cases j
  · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    refine (b0 _ (mb p hp)).trans ?_
    calc K * ‖ρ • z p‖ * ‖ρ • z p‖ ≤ K * (ρ * M) * (ρ * M) := by gcongr
      _ = _ := by ring
  · rw [norm_iteratedFDeriv_one, pow_one]
    calc ρ * ‖fderiv ℝ g (ρ • z p)‖ ≤ ρ * (K * (ρ * M)) := mul_le_mul_of_nonneg_left ((b1 _ (mb p hp)).trans (by gcongr)) hρ.le
      _ = K * M * ρ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_self_pow₀ hM (by norm_num)
  · calc ρ ^ 2 * _ ≤ ρ ^ 2 * K := mul_le_mul_of_nonneg_left (hK 2 (by norm_num) _ (mb p hp)) (by positivity)
      _ = K * 1 * ρ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · calc ρ ^ 3 * _ ≤ ρ ^ 2 * K := mul_le_mul (pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)) (hK 3 (by norm_num) _ (mb p hp)) (norm_nonneg _) (by positivity)
      _ = K * 1 * ρ ^ 2 := by ring
      _ ≤ _ := by gcongr
  · calc ρ ^ 4 * _ ≤ ρ ^ 2 * K := mul_le_mul (pow_le_pow_of_le_one hρ.le hρ1 (by norm_num)) (hK 4 le_rfl _ (mb p hp)) (norm_nonneg _) (by positivity)
      _ = K * 1 * ρ ^ 2 := by ring
      _ ≤ _ := by gcongr
end Bounds

theorem chartRemainder_bounds_four : ∃ K : ℝ, ContDiffOn ℝ 4 Analytic.Jets.chartRemainder (ball 0 (1 / 2)) ∧
    (∀ j ≤ 4, ∀ x ∈ ball 0 (1 / 2), ‖iteratedFDeriv ℝ j Analytic.Jets.chartRemainder x‖ ≤ K) ∧ Analytic.Jets.chartRemainder 0 = 0 ∧ fderiv ℝ Analytic.Jets.chartRemainder 0 = 0 := by
  have c (x) (hx : x ∈ closedBall (0 : ExteriorAmbient) (1 / 2)) : ContDiffAt ℝ 4 Analytic.Jets.chartRemainder x := by
    have h : ‖x‖ < 1 := (mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num)
    exact ((sphereChart_contDiffAt_of_denom_ne x (sphereChartDenom_pos_of_norm_lt_one x h).ne').of_le le_top).sub (contDiffAt_const.add contDiffAt_id)
  have bd (j : Fin 5) : ∃ B, ∀ x ∈ closedBall (0 : ExteriorAmbient) (1 / 2), ‖iteratedFDeriv ℝ (j : ℕ) Analytic.Jets.chartRemainder x‖ ≤ B :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn fun x hx =>
      ((c x hx).continuousAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_iff.mp j.2)).continuousWithinAt
  choose B hB using bd
  refine ⟨∑ j, |B j|, fun x hx => (c x (ball_subset_closedBall hx)).contDiffWithinAt, fun j hj x hx => ?_, ?_, ?_⟩
  · exact ((hB ⟨j, by omega⟩ x (ball_subset_closedBall hx)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (⟨j, by omega⟩ : Fin 5)))
  · simp [Analytic.Jets.chartRemainder, sphereChart, sphereChartNumerator]
  · have h1 : HasFDerivAt sphereChart (ContinuousLinearMap.id ℝ ExteriorAmbient) 0 := by
      rw [← sphereChart_fderiv_zero]
      exact ((sphereChart_contDiffAt_of_denom_ne 0 (sphereChartDenom_pos_of_norm_lt_one 0 (by simp)).ne').differentiableAt (by simp)).hasFDerivAt
    have h2 := (h1.sub ((hasFDerivAt_id (𝕜 := ℝ) (0 : ExteriorAmbient)).const_add sphereChartXAxis)).fderiv
    rw [sub_self] at h2
    exact h2

/-- Derivative bounds in the open ring from the scaled norm on the closed ring. -/
theorem ring_derivatives_four {half : Bool} {R α e : ℝ} (hR : 0 < R) {g : ℂ → ℝ} (m : MemScaledHolder (matchingRing half R) 4 α R g)
    (n : scaledHolderNorm (matchingRing half R) 4 α R g ≤ e) : ContDiffOn ℝ 4 g (ringP half R) ∧ IsOpen (ringP half R) ∧
      ∀ j ≤ 4, ∀ y ∈ ringP half R, R ^ j * ‖iteratedFDeriv ℝ j g y‖ ≤ e := by
  have op : IsOpen (ringP half R) := by
    cases half
    · have : ringP false R = {x : ℂ | R < ‖x‖} ∩ {x | ‖x‖ < 4 * R} := by ext; simp [ringP]
      rw [this]
      exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    · have : ringP true R = ({x : ℂ | R < ‖x‖} ∩ {x | ‖x‖ < 4 * R}) ∩ {x | 0 < x.re} := by ext; simp [ringP, and_assoc]
      rw [this]
      exact ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).inter (isOpen_lt continuous_const Complex.continuous_re)
  have sub : ringP half R ⊆ matchingRing half R := by
    intro y hy
    have h1 : y ∈ closedAnnulus R (4 * R) := ⟨hy.1.le, hy.2.1.le⟩
    cases half
    · exact h1
    · exact ⟨h1, (hy.2.2 rfl).le⟩
  refine ⟨(m.2.2.2.1.mono sub).of_le (by norm_num), op, fun j hj y hy => ?_⟩
  have nh : matchingRing half R ∈ nhds y := Filter.mem_of_superset (op.mem_nhds hy) sub
  have e1 : iteratedFDerivWithin ℝ j g (matchingRing half R) y = iteratedFDeriv ℝ j g y :=
    iteratedFDerivWithin_eq_iteratedFDeriv (matching_unique half hR) ((m.2.2.2.1.contDiffAt nh).of_le (by exact_mod_cast (by omega : j ≤ 4))) (sub hy)
  have h1 : ENNReal.ofReal (R ^ j) * ENNReal.ofReal ‖iteratedFDerivWithin ℝ j g (matchingRing half R) y‖ ≤ eScaledHolderNorm (matchingRing half R) 4 α R g := by
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ENNReal.ofReal (R ^ j) * eSupNormOn (matchingRing half R)
      (iteratedFDerivWithin ℝ j g (matchingRing half R))) (fun _ _ => zero_le) (Finset.mem_range.mpr (by omega : j < 4 + 1)))
    exact mul_le_mul_right (le_iSup (fun x : matchingRing half R => ENNReal.ofReal ‖iteratedFDerivWithin ℝ j g (matchingRing half R) x‖) ⟨y, sub hy⟩) _
  rw [← ENNReal.ofReal_mul (by positivity), e1] at h1
  exact ((ENNReal.ofReal_le_iff_le_toReal m.2.2.2.2.ne).mp h1).trans n

/-- **The height over the catenoid.** The vertical distance from the catenoid of a graph that is `U R²`-close to the model tail is at most `C 𝔯²`, with four
derivatives in the neck coordinates. -/
theorem ring_height_four (half : Bool) {K r₀ U : ℝ} (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 0 < U) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (α k t η a b c sign R : ℝ) (B : ℝ × ℝ → ℝ) (X : ℂ → ℝ), MiddleGraph half α K r₀ k t η B → 0 < R → 0 < a → a ≤ U * R ^ 2 →
      |b| + |c| ≤ U * R → |sign| = 1 → MemScaledHolder (matchingRing half R) 4 α R (fun x => X x - forcedTail half a b c sign B x) →
      scaledHolderNorm (matchingRing half R) 4 α R (fun x => X x - forcedTail half a b c sign B x) ≤ U * R ^ 2 →
      ∀ (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)), |x₀.2| ≤ 4 → IsOpen D → D ⊆ ball x₀ 1 → a * Real.cosh x₀.1 ≤ ε →
      (∀ x ∈ D, R < a * Real.cosh x.1 ∧ a * Real.cosh x.1 < 4 * R ∧ 0 < sign * x.1 ∧ (half = true → |x.2| < Real.pi / 2)) →
      C4Bound D (C * (a * Real.cosh x₀.1) ^ 2) fun x => X (ringC a x) - a * x.1 := by
  obtain ⟨M₁, hM₁, hf⟩ := foot_jets
  have ha (z : Param × (ℝ × ℝ)) : ContDiffAt ℝ ∞ BridgeCurvature.angle z := by unfold BridgeCurvature.angle; fun_prop
  have hg (z : Param × (ℝ × ℝ)) : ContDiffAt ℝ ∞ growth z := by unfold growth; fun_prop
  have hc (z : Param × (ℝ × ℝ)) := Real.contDiff_cos.contDiffAt.comp z (ha z)
  have hs (z : Param × (ℝ × ℝ)) := Real.contDiff_sin.contDiffAt.comp z (ha z)
  obtain ⟨M₂, hM₂, h₂⟩ := family_jets (f := fun z => growth z * articleBridgeHalfA (BridgeCurvature.angle z)) fun z _ =>
    (hg z).mul (((hc z).neg).sub ((ha z).mul (hs z)))
  obtain ⟨M₃, hM₃, h₃⟩ := family_jets (f := fun z => growth z * Real.cos (BridgeCurvature.angle z)) fun z _ => (hg z).mul (hc z)
  obtain ⟨M₄, hM₄, h₄⟩ := family_jets (f := fun z => growth z * Real.sin (BridgeCurvature.angle z)) fun z _ => (hg z).mul (hs z)
  obtain ⟨M₅, hM₅, h₅⟩ := family_jets (f := fun z => (⟨growth z * Real.cos (BridgeCurvature.angle z), growth z * Real.sin (BridgeCurvature.angle z)⟩ : ℂ))
    fun z _ => Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z (((hg z).mul (hc z)).prodMk ((hg z).mul (hs z)))
  refine ⟨min 1 (r₀ / (2 * M₁)), 24 * (K * M₁ ^ 2) * M₁ ^ 4 + 9 * U * M₂ + 3 * U * (M₃ + M₄) + 24 * (20736 * (9 * U)) * M₅ ^ 4, by positivity, by positivity, ?_⟩
  intro α k t η a b c sign R B X hB hR ha0 haR hbc hsg mX nX x₀ D hx₀ hD hDb hρ hDR
  rcases D.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · exact ⟨contDiffOn_empty, fun _ _ p hp => absurd hp (notMem_empty p)⟩
  set ρ := a * Real.cosh x₀.1 with hρd
  have hch := Real.cosh_pos x₀.1
  have ρ0 : 0 < ρ := mul_pos ha0 hch
  obtain ⟨r1, r2⟩ := le_min_iff.mp hρ
  rw [le_div_iff₀ (by positivity)] at r2
  -- `ρ` and `R` are comparable
  have d0 : |y₀.1 - x₀.1| ≤ 1 := ((le_max_left _ _).trans_lt (mem_ball.mp (hDb hy₀))).le
  have R3 : R ≤ 3 * ρ := by
    have := mul_le_mul_of_nonneg_left (cosh_le_three d0) ha0.le
    linarith [(hDR y₀ hy₀).1]
  have ρR : ρ ≤ 12 * R := by
    have := mul_le_mul_of_nonneg_left (cosh_le_three (by rwa [abs_sub_comm] : |x₀.1 - y₀.1| ≤ 1)) ha0.le
    linarith [(hDR y₀ hy₀).2.1]
  have R2 : R ^ 2 ≤ 9 * ρ ^ 2 := by nlinarith
  let q := (Real.cosh x₀.1)⁻¹
  have hq : ρ * q = a := by simp only [hρd, q]; field_simp
  have res {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ × ℝ → G} {M : ℝ} (h : JetBound (ball x₀ 1) M f) : C4Bound D M f :=
    C4Bound.of_jet hD fun x hx => h x (hDb hx)
  -- the middle graph
  have pB : C4Bound D (24 * (K * M₁ ^ 2 * ρ ^ 2) * M₁ ^ 4) fun x => B (ρ • foot q x) :=
    C4Bound.quadratic hD ρ0 r1 (hB.smooth.of_le (by simp)) (fun j hj x hx => (hB.jets (by omega) hx)) hB.value hB.slope (res (hf x₀ hx₀)) hM₁ (by linarith)
  let i : ℝ := if half then 1 else 0
  have hi : |i| ≤ 1 := by cases half <;> simp [i]
  -- the spherical correction and the linear terms
  have j₂ := res ((h₂ x₀ hx₀ (fun x => q * Real.cosh x.1 * articleBridgeHalfA x.2) fun y => by rw [growth_eq]; rfl).smul (i * (sign * a * ρ)))
  have j₃ := res ((h₃ x₀ hx₀ (fun x => q * Real.cosh x.1 * Real.cos x.2) fun y => by rw [growth_eq]; rfl).smul (sign * b * ρ))
  have j₄ := res ((h₄ x₀ hx₀ (fun x => q * Real.cosh x.1 * Real.sin x.2) fun y => by rw [growth_eq]; rfl).smul (sign * c * ρ))
  -- the remainder
  obtain ⟨cE, oE, bE⟩ := ring_derivatives_four hR mX nX
  let z := fun x : ℝ × ℝ => (⟨q * Real.cosh x.1 * Real.cos x.2, q * Real.cosh x.1 * Real.sin x.2⟩ : ℂ)
  have hz : C4Bound D M₅ z := res (h₅ x₀ hx₀ z fun y => by rw [growth_eq]; rfl)
  have ez (x : ℝ × ℝ) : ρ • z x = ringC a x := by
    apply Complex.ext <;> simp only [z, ringC, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> rw [← hq] <;> ring
  have mz (x) (hx : x ∈ D) : ringC a x ∈ ringP half R := by
    obtain ⟨g1, g2, _, g4⟩ := hDR x hx
    refine ⟨by rwa [norm_ringC ha0], by rwa [norm_ringC ha0], fun hh => ?_⟩
    have := abs_lt.mp (g4 hh)
    exact mul_pos ha0 (mul_pos (Real.cosh_pos _) (Real.cos_pos_of_mem_Ioo ⟨this.1, this.2⟩))
  have pE := C4Bound.dilation (B := 20736 * (9 * U) * ρ ^ 2) hD oE ρ0 cE (by positivity) hz hM₅ (fun x hx => by rw [ez]; exact mz x hx) fun j hj x hx => by
    rw [ez]
    have h1 := bE j hj _ (mz x hx)
    have h2 : ρ ^ j ≤ 20736 * R ^ j := by
      refine (pow_le_pow_left₀ ρ0.le ρR j).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (pow_le_pow_right₀ (by norm_num) hj).trans (by norm_num)
    refine (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    calc 20736 * (U * R ^ 2) ≤ 20736 * (U * (9 * ρ ^ 2)) := by gcongr
      _ = _ := by ring
  have total := ((pB.add hD j₂).add hD (j₃.add hD j₄)).add hD pE
  refine (total.mono ?_).congr hD fun x hx => ?_
  · have s1 : |i * (sign * a * ρ)| ≤ 9 * U * ρ ^ 2 := by
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hi).trans ?_
      rw [abs_mul, abs_mul, hsg, one_mul, abs_of_pos ha0, abs_of_pos ρ0]
      calc a * ρ ≤ U * R ^ 2 * 1 := mul_le_mul haR r1 ρ0.le (by positivity)
        _ ≤ U * (9 * ρ ^ 2) := by rw [mul_one]; gcongr
        _ = _ := by ring
    have bcR : (|b| + |c|) * ρ ≤ 3 * U * ρ ^ 2 := by
      calc (|b| + |c|) * ρ ≤ U * (3 * ρ) * ρ := mul_le_mul_of_nonneg_right (hbc.trans (by gcongr)) ρ0.le
        _ = _ := by ring
    have s2 : |sign * b * ρ| ≤ 3 * U * ρ ^ 2 := by
      rw [abs_mul, abs_mul, hsg, one_mul, abs_of_pos ρ0]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg c)) ρ0.le).trans bcR
    have s3 : |sign * c * ρ| ≤ 3 * U * ρ ^ 2 := by
      rw [abs_mul, abs_mul, hsg, one_mul, abs_of_pos ρ0]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg b)) ρ0.le).trans bcR
    have t1 := mul_le_mul_of_nonneg_right s1 (by linarith : 0 ≤ M₂)
    have t2 := mul_le_mul_of_nonneg_right s2 (by linarith : 0 ≤ M₃)
    have t3 := mul_le_mul_of_nonneg_right s3 (by linarith : 0 ≤ M₄)
    refine (add_le_add (add_le_add (add_le_add le_rfl t1) (add_le_add t2 t3)) le_rfl).trans (le_of_eq (by ring))
  · obtain ⟨_, _, g3, g4⟩ := hDR x hx
    have eB : ρ • foot q x = ((ringC a x).re, (ringC a x).im) := by
      simp only [foot, ringC, Prod.smul_mk, smul_eq_mul, ← hq]
      congr 1 <;> ring
    have arc : a * Real.arcosh (‖ringC a x‖ / a) = sign * (a * x.1) := by
      rw [norm_ringC ha0, mul_div_cancel_left₀ _ ha0.ne']
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hsg with rfl | rfl
      · rw [Real.arcosh_cosh (by linarith)]; ring
      · rw [← Real.cosh_neg, Real.arcosh_cosh (by linarith)]; ring
    have sg2 : sign * sign = 1 := by rw [← abs_mul_abs_self, hsg, one_mul]
    have sp : sphericalTail half a (ringC a x) = i * (a * (a * Real.cosh x.1) * articleBridgeHalfA x.2) := by
      cases half
      · simp [sphericalTail, i]
      · simp only [sphericalTail, ite_true, norm_ringC ha0, arg_ringC ha0 (g4 rfl), i, one_mul]
    rw [eB, ez]
    simp only [forcedTail, arc, sp, smul_eq_mul]
    simp only [ringC]
    linear_combination (a * x.1) * sg2 - sign * (i * a * Real.cosh x.1 * articleBridgeHalfA x.2 + b * (Real.cosh x.1 * Real.cos x.2) +
      c * (Real.cosh x.1 * Real.sin x.2)) * hq

/-- **The height of the interpolated graph over the catenoid**, on the whole ring `√t/2 < r < 4 √t`: it is `C 𝔯²` with four derivatives. `F` is the tail of the forced bridge
over both rings `√t/2 ≤ r ≤ 2 √t` and `√t ≤ r ≤ 4 √t`. -/
theorem blend_height_four {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c sign k s η : ℝ) (B : ℝ × ℝ → ℝ) (v : ℂ → ℝ), 0 < a → a ≤ K * t → |b| + |c| ≤ K * a → |sign| = 1 →
      MiddleGraph half α K r₀ k s η B →
      MemScaledHolder (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) ≤ K * (a * |Real.log t| ^ 2 * t) →
      ∃ F : ℂ → ℝ, IsBridgeTail half χ (Real.sqrt t) a k b c sign B F ∧ IsBridgeTail half χ (Real.sqrt t / 2) a k b c sign B F ∧
        ∀ (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)), |x₀.2| ≤ 4 → IsOpen D → D ⊆ ball x₀ 1 → a * Real.cosh x₀.1 ≤ 12 * Real.sqrt t →
          (∀ x ∈ D, Real.sqrt t / 2 < a * Real.cosh x.1 ∧ a * Real.cosh x.1 < 4 * Real.sqrt t ∧ 0 < sign * x.1 ∧ (half = true → |x.2| < Real.pi / 2)) →
          C4Bound D (C * (a * Real.cosh x₀.1) ^ 2) fun x =>
            physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B x + sign * v x) (ringC a x) - a * x.1 := by
  have K0 : 0 < K := by linarith
  have hK4 : 1 ≤ 4 * K := by linarith
  obtain ⟨U₁, hU₁, close₁⟩ := matching_close hc he hs hn hm hK hr₀ half ha ha1 1 2
  obtain ⟨U₂, hU₂, close₂⟩ := matching_close hc he hs hn hm hK4 hr₀ half ha ha1 1 2
  have U₁0 : 0 < U₁ := (by positivity : 0 < K ^ 2).trans_le hU₁
  have U₂0 : 0 < U₂ := (by positivity : 0 < (4 * K) ^ 2).trans_le hU₂
  have KU₁ : K ≤ U₁ := (le_self_pow₀ hK (by norm_num)).trans hU₁
  have KU₂ : 4 * K ≤ U₂ := (le_self_pow₀ hK4 (by norm_num)).trans hU₂
  obtain ⟨ε₁, C₁, hε₁, hC₁, h₁⟩ := ring_height_four half K0 hr₀ U₁0
  obtain ⟨ε₂, C₂, hε₂, hC₂, h₂⟩ := ring_height_four half (show 0 < 4 * K by linarith) hr₀ U₂0
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have quarter : Tendsto (fun t : ℝ => t / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((continuous_id.div_const (4 : ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_pos (show (0 : ℝ) < t from ht) (by norm_num)
  filter_upwards [close₁, quarter.eventually close₂, self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (show 0 < min 1 (min (ε₁ / 12) (ε₂ / 12)) by positivity))] with t close₁ close₂ ht small
  intro a b c sign k s η B v hp hat hbc hsg mid mQ nQ
  change 0 < t at ht
  obtain ⟨s1, s2, s3⟩ : Real.sqrt t < 1 ∧ Real.sqrt t < ε₁ / 12 ∧ Real.sqrt t < ε₂ / 12 := by simpa only [lt_min_iff] using small
  have q4 : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
    rw [Real.sqrt_div ht.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [q4] at close₂
  have R2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  generalize Real.sqrt t = R at *
  have hR2 : 0 < R / 2 := by positivity
  obtain ⟨F₁, tail₁, cF₁, cG₁, cB₁⟩ := close₁ a b c sign k s η B v hp hat hbc hsg mid mQ nQ
  let v₀ := fun x : ℂ => articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im)
  have z0 : (fun x : ℂ => v₀ x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) = 0 := by funext x; exact sub_self _
  obtain ⟨F₂, tail₂, cF₂, -⟩ := close₂ a b c sign k s η B v₀ hp (by linarith) (hbc.trans (by nlinarith)) hsg (middleGraph_mono (by linarith) mid)
    (by rw [z0]; exact memScaledHolder_zero _ (matching_unique half hR2) 4 ha ha1 hR2)
    (by rw [z0, (scaledHolderNorm_eq_zero_iff _ (matching_unique half hR2) (memScaledHolder_zero _ (matching_unique half hR2) 4 ha ha1 hR2)).mpr fun _ _ => rfl]; positivity)
  classical
  let F : ℂ → ℝ := fun x => if x ∈ matchingRing half (R / 2) then F₂ x else F₁ x
  have eF₂ : EqOn F F₂ (matchingRing half (R / 2)) := fun x hx => ite_eq_left hx
  have eF₁ : EqOn F F₁ (matchingRing half R) := by
    intro x hx
    by_cases h : x ∈ matchingRing half (R / 2)
    · rw [eF₂ h]
      obtain ⟨σ, _, _, u, _, _, e⟩ := tail₁ x hx
      obtain ⟨σ', g', r', _, _, _, e'⟩ := tail₂ x h
      obtain rfl := u σ' (by linarith) r'
      exact e'.symm.trans e
    · exact ite_eq_right h
  have tl {R' : ℝ} {F' : ℂ → ℝ} (T : IsBridgeTail half χ R' a k b c sign B F') (e : EqOn F F' (matchingRing half R')) : IsBridgeTail half χ R' a k b c sign B F := by
    intro x hx
    obtain ⟨σ, e1, e2, e3, e4, e5, e6⟩ := T x hx
    exact ⟨σ, e1, e2, e3, e4, e5, e6.trans (e hx).symm⟩
  refine ⟨F, tl tail₁ eF₁, tl tail₂ eF₂, fun x₀ D hx₀ hD hDb hρ hDR => ?_⟩
  let G := fun x : ℂ => pull B x + sign * v x
  let X := physicalPregluingBlend R (2 * R) F G
  let H := fun x : ℝ × ℝ => X (ringC a x) - a * x.1
  let r := fun x : ℝ × ℝ => a * Real.cosh x.1
  have cr : Continuous r := by fun_prop
  -- the part of the bridge tail
  have cF₂' : TailClose half α U₂ (R / 2) a b c sign B F := cF₂.congr eF₂
  have b₂ : C4Bound (D ∩ {x | r x < 2 * R}) (C₂ * (a * Real.cosh x₀.1) ^ 2) fun x => F (ringC a x) - a * x.1 := by
    refine h₂ α k s η a b c sign (R / 2) B F (middleGraph_mono (by linarith) mid) hR2 hp ?_ ?_ hsg cF₂'.1 cF₂'.2 x₀ _ hx₀ (hD.inter (isOpen_lt cr continuous_const))
      (inter_subset_left.trans hDb) (hρ.trans (by linarith)) fun x hx => ?_
    · calc a ≤ K * t := hat
        _ = 4 * K * (R / 2) ^ 2 := by rw [← R2]; ring
        _ ≤ _ := by gcongr
    · calc |b| + |c| ≤ K * (K * R ^ 2) := by rw [R2]; exact hbc.trans (by gcongr)
        _ = K * K * R * (2 * (R / 2)) := by ring
        _ ≤ K * K * 1 * (2 * (R / 2)) := by gcongr
        _ ≤ (4 * K) ^ 2 * (R / 2) := by nlinarith [mul_pos (mul_pos K0 K0) hR2]
        _ ≤ _ := by gcongr
    · obtain ⟨g1, g2, g3, g4⟩ := hDR x hx.1
      exact ⟨g1, by have : r x < 2 * R := hx.2
                    simp only [r] at this; linarith, g3, g4⟩
  -- the interpolated part
  have cB : TailClose half α U₁ R a b c sign B X := by
    rw [one_mul] at cB₁
    refine cB₁.congr fun x hx => ?_
    simp only [X, G, physicalPregluingBlend, eF₁ hx]
  have b₁ : C4Bound (D ∩ {x | R < r x}) (C₁ * (a * Real.cosh x₀.1) ^ 2) H := by
    refine h₁ α k s η a b c sign R B X mid hR hp ?_ ?_ hsg cB.1 cB.2 x₀ _ hx₀ (hD.inter (isOpen_lt continuous_const cr))
      (inter_subset_left.trans hDb) (hρ.trans (by linarith)) fun x hx => ?_
    · rw [R2]; exact hat.trans (by gcongr)
    · calc |b| + |c| ≤ K * (K * R ^ 2) := by rw [R2]; exact hbc.trans (by gcongr)
        _ = K ^ 2 * (R * R) := by ring
        _ ≤ U₁ * (1 * R) := by gcongr
        _ = _ := by ring
    · obtain ⟨g1, g2, g3, g4⟩ := hDR x hx.1
      exact ⟨hx.2, g2, g3, g4⟩
  -- smoothness across `r = R`
  let wt : ℂ → ℝ := fun x => 1 - physicalPregluingWeight R (2 * R) x
  have sw : ContDiff ℝ ∞ wt := contDiff_const.sub (physicalPregluingWeight_smooth _ _)
  have zw : ∀ x ∈ closedBall (0 : ℂ) R, wt x = 0 := fun x hx => by
    have hx : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have e : physicalPregluingWeight R (2 * R) x = 1 := by
      refine articlePregluingRadialWeight_eq_one_of_radiusSq_le hR.le (by linarith) _ ?_
      have : articlePregluingRadiusSq (x.re, x.im) = ‖x‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [articlePregluingRadiusSq, sq]
      rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    simp only [wt, e, sub_self]
  have eX (x : ℂ) : X x = F x + wt x • (G x - F x) := by simp only [X, wt, physicalPregluingBlend, smul_eq_mul]; ring
  have sE : ContDiffOn ℝ 4 (fun x => G x - F x) (matchingRing half R) := by
    have t1 := cG₁.1.2.2.2.1
    have t2 := (cF₁.congr eF₁).1.2.2.2.1
    refine ((t1.sub t2).of_le (by norm_num)).congr fun x _ => ?_
    simp only [G]; ring
  have flat := flat_extend (n := 4) (matchingRing_closed half R) isClosed_closedBall (matching_unique half hR) (sw.of_le (by simp)) sE
    fun x hx j _ => flat_on_ball sw hR.ne' zw j x hx
  have near (x) (hx : x ∈ D) (h : r x < 2 * R) : ContDiffAt ℝ 4 H x := by
    obtain ⟨g1, g2, g3, g4⟩ := hDR x hx
    have nr : ‖ringC a x‖ = r x := norm_ringC hp x
    have hO : IsOpen {y : ℂ | ‖y‖ < 4 * R ∧ (half = true → 0 < y.re)} := by
      refine (isOpen_lt continuous_norm continuous_const).inter (side_open half)
    have mO : ringC a x ∈ {y : ℂ | ‖y‖ < 4 * R ∧ (half = true → 0 < y.re)} := by
      refine ⟨by rw [nr]; exact g2, fun hh => ?_⟩
      have := Real.cos_pos_of_mem_Ioo (abs_lt.mp (g4 hh))
      exact mul_pos hp (mul_pos (Real.cosh_pos _) this)
    have hN : matchingRing half R ∪ closedBall (0 : ℂ) R ∈ 𝓝 (ringC a x) := by
      refine mem_of_superset (hO.mem_nhds mO) fun y hy => ?_
      rcases le_total ‖y‖ R with q | q
      · exact Or.inr (mem_closedBall_zero_iff.mpr q)
      · left
        cases half
        · exact ⟨q, hy.1.le⟩
        · exact ⟨⟨q, hy.1.le⟩, (hy.2 rfl).le⟩
    have f1 := ContDiffAt.comp x (flat.contDiffAt hN) ((ringC_smooth a).contDiffAt.of_le (by simp))
    have f2 := b₂.smooth.contDiffAt ((hD.inter (isOpen_lt cr continuous_const)).mem_nhds ⟨hx, h⟩)
    refine (f2.add f1).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [H, eX, Function.comp]; ring
  have sm : ContDiffOn ℝ 4 H D := fun x hx => by
    rcases lt_or_ge (r x) (2 * R) with h | h
    · exact (near x hx h).contDiffWithinAt
    · exact (b₁.smooth.contDiffAt ((hD.inter (isOpen_lt continuous_const cr)).mem_nhds ⟨hx, show R < r x by linarith⟩)).contDiffWithinAt
  have sq : 0 ≤ (a * Real.cosh x₀.1) ^ 2 := sq_nonneg _
  have up₁ : C₁ * (a * Real.cosh x₀.1) ^ 2 ≤ (C₁ + C₂) * (a * Real.cosh x₀.1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) sq
  have up₂ : C₂ * (a * Real.cosh x₀.1) ^ 2 ≤ (C₁ + C₂) * (a * Real.cosh x₀.1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) sq
  refine ⟨sm, fun j hj x hx => ?_⟩
  rcases lt_trichotomy (r x) R with h | h | h
  · have e : H =ᶠ[𝓝 x] fun x => F (ringC a x) - a * x.1 := by
      filter_upwards [(isOpen_lt cr continuous_const).mem_nhds h] with y hy
      have : wt (ringC a y) = 0 := zw _ (mem_closedBall_zero_iff.mpr (by rw [norm_ringC hp]; exact le_of_lt hy))
      simp only [H, eX, this, zero_smul, add_zero]
    change ‖iteratedFDeriv ℝ j H x‖ ≤ _
    rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (b₂.bound j hj x ⟨hx, show r x < 2 * R by linarith⟩).trans up₂
  · have ct : ContinuousAt (iteratedFDeriv ℝ j H) x :=
      ((sm.contDiffAt (hD.mem_nhds hx)).continuousAt_iteratedFDeriv (by exact_mod_cast hj))
    have path : Tendsto (fun e : ℝ => x + e • ((sign, 0) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun e : ℝ => x + e • ((sign, 0) : ℝ × ℝ) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (ct.norm.tendsto.comp path) ?_
    filter_upwards [path.eventually (hD.mem_nhds hx), self_mem_nhdsWithin] with e h1 h2
    have h2 : 0 < e := h2
    refine (b₁.bound j hj _ ⟨h1, ?_⟩).trans up₁
    change R < a * Real.cosh (x + e • ((sign, 0) : ℝ × ℝ)).1
    rw [← h]
    refine mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.mpr ?_) hp
    have g3 := (hDR x hx).2.2.1
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hsg with rfl | rfl
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · exact (b₁.bound j hj x ⟨hx, h⟩).trans up₁

/-- A graph with height `O(𝔯²)` over the catenoid, divided by `𝔯`, differs from the translated catenoid by `O(𝔯)`. -/
theorem graph_close_four (half : Bool) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (a : ℝ) (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ), IsOpen D → D ⊆ ball x₀ 1 → 0 < a → |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε →
      C4Bound D (K₁ * (a * Real.cosh x₀.1) ^ 2) h →
      C4Bound D (C * (a * Real.cosh x₀.1)) fun x => (a * Real.cosh x₀.1)⁻¹ • (neckGraph half a h x - (BridgeTail.bridgeCentre half + a • cat x.1 x.2)) := by
  obtain ⟨M₀, hM₀, hp⟩ := piece_jets
  obtain ⟨K, cR, bR, R0, R1⟩ := chartRemainder_bounds_four
  have K0 : 0 ≤ K := (norm_nonneg _).trans (bR 0 (by norm_num) 0 (mem_ball_self (by norm_num)))
  let M₁ := M₀ + K₁
  have hM₁ : 1 ≤ M₁ := by simp only [M₁]; linarith
  let K₂ := K₁ + 24 * (K * M₁ ^ 2) * M₁ ^ 4
  refine ⟨min 1 (1 / (4 * M₁)), K₂, by positivity, by positivity, ?_⟩
  intro a x₀ D h hD hDb apos hx₀ hρ hh
  obtain ⟨r2, r3⟩ : a * Real.cosh x₀.1 ≤ 1 ∧ a * Real.cosh x₀.1 ≤ 1 / (4 * M₁) := by simpa only [le_min_iff] using hρ
  set ρ := a * Real.cosh x₀.1 with hρd
  have hcosh := Real.cosh_pos x₀.1
  have hρ0 : 0 < ρ := mul_pos apos hcosh
  rw [le_div_iff₀ (by positivity)] at r3
  let E3 : ℝ →L[ℝ] ExteriorAmbient := (ContinuousLinearMap.id ℝ ℝ).smulRight (BridgeCurvature.vec 0 0 1)
  have hE3 : ‖E3‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    have h : ‖(BridgeCurvature.vec 0 0 1 : ExteriorAmbient)‖ = 1 := by simp [BridgeCurvature.vec]
    change ‖y • (BridgeCurvature.vec 0 0 1 : ExteriorAmbient)‖ ≤ _
    rw [norm_smul, h, mul_one, one_mul]
  have h1 : C4Bound D (K₁ * ρ) fun x => ρ⁻¹ • (h x • (BridgeCurvature.vec 0 0 1 : ExteriorAmbient)) :=
    ((hh.clm hD E3 hE3).smul hD (inv_nonneg.mpr hρ0.le)).mono (le_of_eq (by field_simp))
  cases half
  · refine (h1.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hρ0.le)).congr hD fun x _ => ?_
    simp [neckGraph, BridgeTail.bridgeCentre]
  · let z := fun x : ℝ × ℝ => (Real.cosh x₀.1)⁻¹ • cat x.1 x.2 + ρ⁻¹ • (h x • (BridgeCurvature.vec 0 0 1 : ExteriorAmbient))
    have hz : C4Bound D M₁ z := (((C4Bound.of_jet hD fun q hq => (hp x₀ hx₀).1 q (hDb hq)).add hD h1)).mono
      (add_le_add le_rfl (mul_le_of_le_one_right hK₁ r2))
    have ez (x : ℝ × ℝ) : ρ • z x = a • cat x.1 x.2 + h x • BridgeCurvature.vec 0 0 1 := by
      have h2 : ρ * (Real.cosh x₀.1)⁻¹ = a := by rw [hρd]; field_simp
      simp only [z, smul_add, smul_smul, h2, mul_inv_cancel_left₀ hρ0.ne']
    have h2 := (C4Bound.quadratic hD hρ0 r2 cR bR R0 R1 hz hM₁ (by linarith)).smul hD (inv_nonneg.mpr hρ0.le)
    refine ((h1.add hD h2).mono (le_of_eq ?_)).congr hD fun x _ => ?_
    · simp only [K₂]
      field_simp
    · rw [ez x]
      simp only [neckGraph, BridgeTail.bridgeCentre, Analytic.Jets.chartRemainder, ite_true]
      rw [← smul_add]
      congr 1
      abel


end Steklov.Realization.Nonlinear

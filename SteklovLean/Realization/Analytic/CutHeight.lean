module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Analytic.AnnulusSheetOperator
public import SteklovLean.Realization.Analytic.CollarMap
public import SteklovLean.Realization.Finite.BridgeCurvatureLemma

@[expose] public section

/-! **prop:operator, the heights of the plateau cuts.** The cut lies at `R = (5/2) √τ`. The plateau graph `B ± v` read on the circle `|x| = R`, extended constantly along
the rays, has derivatives bounded by `C τ |log τ|` through order four. This is the input `h` of the identification at the cuts. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeScale
namespace Steklov.Realization.Analytic.Collar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Bounds of all derivatives through order `n` on the unit ring. -/
def RingJets (half : Bool) (n : ℕ) (μ : ℝ) (f : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ n f (unitRing half) ∧ ∀ j ≤ n, ∀ e ∈ unitRing half, ‖iteratedFDerivWithin ℝ j f (unitRing half) e‖ ≤ μ

theorem RingJets.mono {half : Bool} {n : ℕ} {μ ν : ℝ} {f : ℂ → ℝ} (h : RingJets half n μ f) (hν : μ ≤ ν) : RingJets half n ν f :=
  ⟨h.1, fun j hj e he => (h.2 j hj e he).trans hν⟩

theorem RingJets.add {half : Bool} {n : ℕ} {μ ν : ℝ} {f g : ℂ → ℝ} (h : RingJets half n μ f) (k : RingJets half n ν g) :
    RingJets half n (μ + ν) (fun e => f e + g e) := by
  refine ⟨h.1.add k.1, fun j hj e he => ?_⟩
  have : iteratedFDerivWithin ℝ j (fun e => f e + g e) (unitRing half) e = iteratedFDerivWithin ℝ j f (unitRing half) e + iteratedFDerivWithin ℝ j g (unitRing half) e :=
    iteratedFDerivWithin_add_apply (𝕜 := ℝ) (i := j) ((h.1 e he).of_le (by exact_mod_cast hj)) ((k.1 e he).of_le (by exact_mod_cast hj)) (unitRing_unique half) he
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add (h.2 j hj e he) (k.2 j hj e he))

theorem RingJets.smul {half : Bool} {n : ℕ} {μ : ℝ} {f : ℂ → ℝ} (h : RingJets half n μ f) (a : ℝ) : RingJets half n (|a| * μ) (fun e => a * f e) := by
  refine ⟨contDiffOn_const.mul h.1, fun j hj e he => ?_⟩
  have : iteratedFDerivWithin ℝ j (fun e => a * f e) (unitRing half) e = a • iteratedFDerivWithin ℝ j f (unitRing half) e :=
    iteratedFDerivWithin_const_smul_apply (a := a) ((h.1 e he).of_le (by exact_mod_cast hj)) (unitRing_unique half) he
  rw [this, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.2 j hj e he) (abs_nonneg _)

theorem compact_jets {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {K : Set E} (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ j ≤ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ D := by
  have (j : ℕ) : ∃ D : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ D :=
    hK.exists_bound_of_continuousOn fun x hx => (((hf x hx).iteratedFDeriv_right (m := 0) (i := j) (by exact_mod_cast le_top)).continuousAt).continuousWithinAt
  choose D hD using this
  refine ⟨1 + ∑ j ∈ Finset.range (n + 1), |D j|, le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun j hj x hx => ?_⟩
  have := Finset.single_le_sum (f := fun j => |D j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : j < n + 1))
  linarith [hD j x hx, le_abs_self (D j)]

theorem ring_ne {half : Bool} {w : ℂ} (hw : w ∈ unitRing half) : w ≠ 0 := by
  rintro rfl
  have := hw.2.1
  norm_num at this

/-- **Restriction to the circle.** Derivative bounds at the points of the unit circle bound the extension along the rays. -/
theorem circle_jets (half : Bool) (n : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ (t : Set ℂ) (g : ℂ → ℝ) (C : ℝ), UniqueDiffOn ℝ t → (∀ w ∈ side half, ‖w‖ = 1 → w ∈ t) →
    ContDiffOn ℝ n g t → (∀ j ≤ n, ∀ w ∈ side half, ‖w‖ = 1 → ‖iteratedFDerivWithin ℝ j g t w‖ ≤ C) → RingJets half n (D * C) (fun e => g (dir e)) := by
  have cK : IsCompact {w : ℂ | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2} := by
    refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun w hw => ?_
    exact mem_closedBall_zero_iff.mpr hw.2
  have nz {w : ℂ} (hw : w ∈ {w : ℂ | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 2}) : w ≠ 0 := by
    rintro rfl
    have := hw.1
    norm_num at this
  obtain ⟨D, hD, d⟩ := compact_jets cK (fun w hw => dir_smooth (nz hw)) n
  refine ⟨n.factorial * D ^ n, one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero) (one_le_pow₀ hD), fun t g C ht mt hg bg => ?_⟩
  have sd : ContDiffOn ℝ n dir (unitRing half) := fun w hw => ((dir_smooth (ring_ne hw)).of_le (by exact_mod_cast le_top)).contDiffWithinAt
  have maps : MapsTo dir (unitRing half) t := fun w hw => mt _ (dir_mem hw.1 (ring_ne hw)).1 (norm_dir (ring_ne hw))
  refine ⟨hg.comp sd maps, fun j hj e he => ?_⟩
  have hm := dir_mem he.1 (ring_ne he)
  have hC : 0 ≤ C := (norm_nonneg _).trans (bg 0 (Nat.zero_le _) _ hm.1 (norm_dir (ring_ne he)))
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := (n : ℕ∞ω)) (n := j) (g := g) (f := dir) (C := C) (D := D) hg sd (by exact_mod_cast hj) ht (unitRing_unique half) maps he
    (fun i hi => bg i (hi.trans hj) _ hm.1 (norm_dir (ring_ne he))) (fun i hi1 hi => by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique half) ((dir_smooth (ring_ne he)).of_le (by exact_mod_cast le_top)) he]
      exact (d i (hi.trans hj) e ⟨he.2.1.le, he.2.2.le⟩).trans (le_self_pow₀ hD (by omega)))
  refine h.trans ?_
  have f1 : (j.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  have f2 : D ^ j ≤ D ^ n := pow_le_pow_right₀ hD hj
  have D0 : 0 ≤ D := zero_le_one.trans hD
  calc (j.factorial : ℝ) * C * D ^ j ≤ n.factorial * C * D ^ n := by gcongr
    _ = _ := by ring

/-- A fixed function that is smooth on the closed side away from the centre. -/
theorem fixed_jets (half : Bool) (n : ℕ) {f : ℂ → ℝ} (hf : ∀ w ∈ side half, w ≠ 0 → ContDiffAt ℝ ∞ f w) : ∃ C : ℝ, 0 ≤ C ∧ RingJets half n C (fun e => f (dir e)) := by
  obtain ⟨D, hD, d⟩ := circle_jets half n
  have cK : IsCompact (side half ∩ sphere (0 : ℂ) 1) := by
    refine (isCompact_sphere (0 : ℂ) 1).inter_left ?_
    cases half
    · exact isClosed_univ
    · exact isClosed_le continuous_const Complex.continuous_re
  have nz {w : ℂ} (hw : ‖w‖ = 1) : w ≠ 0 := by rintro rfl; norm_num at hw
  obtain ⟨M, hM, m⟩ := compact_jets cK (fun w hw => hf w hw.1 (nz (mem_sphere_zero_iff_norm.mp hw.2))) n
  have onring {w : ℂ} (hw : w ∈ side half) (h1 : ‖w‖ = 1) : w ∈ unitRing half := ⟨hw, by rw [h1]; norm_num, by rw [h1]; norm_num⟩
  refine ⟨D * M, by positivity, d (unitRing half) f M (unitRing_unique half) (fun w => onring) (fun w hw => ((hf w hw.1 (ring_ne hw)).of_le (by exact_mod_cast le_top)).contDiffWithinAt) fun j hj w hw h1 => ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (unitRing_unique half) ((hf w hw (nz h1)).of_le (by exact_mod_cast le_top)) (onring hw h1)]
  exact m j hj w ⟨hw, mem_sphere_zero_iff_norm.mpr h1⟩

/-- **The middle graph on the circle** is quadratic in the radius. -/
theorem middle_circle (half : Bool) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α K r₀ k t η R : ℝ) (B : ℝ × ℝ → ℝ), 0 ≤ K → MiddleGraph half α K r₀ k t η B → 0 < R → R ≤ 1 → 2 * R ≤ r₀ →
    RingJets half 4 (C * (K * R ^ 2)) (fun e => pull B (R • dir e)) := by
  obtain ⟨D, hD, d⟩ := circle_jets half 4
  let L : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod Complex.imCLM
  have nL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
  refine ⟨D * 4, by positivity, fun α K r₀ k t η R B hK mid hR hR1 hr => ?_⟩
  have mem {z : ℂ} (hz : ‖z‖ < 2) : L (R • z) ∈ ball (0 : ℝ × ℝ) r₀ := by
    rw [mem_ball_zero_iff]
    calc ‖L (R • z)‖ ≤ ‖R • z‖ := (L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) nL)
      _ = R * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hR.le]
      _ < R * 2 := mul_lt_mul_of_pos_left hz hR
      _ ≤ r₀ := by linarith
  have sB {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) r₀) : ContDiffAt ℝ ∞ B x := mid.smooth.contDiffAt (isOpen_ball.mem_nhds hx)
  have sg (z : ℂ) (hz : z ∈ ball (0 : ℂ) 2) : ContDiffAt ℝ ∞ (fun z : ℂ => B (L (R • z))) z :=
    ContDiffAt.comp z (g := B) (f := fun z : ℂ => L (R • z)) (sB (mem (mem_ball_zero_iff.mp hz))) (L.contDiff.contDiffAt.comp z (contDiffAt_id.const_smul R))
  have r0 : 0 < r₀ := by linarith
  have slope {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) r₀) : ‖fderiv ℝ B x‖ ≤ K * ‖x‖ := by
    have h := (convex_ball (0 : ℝ × ℝ) r₀).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ B) (C := K)
      (fun y hy => ((sB hy).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))).differentiableAt (by simp))
      (fun y hy => by have := mid.jets (j := 2) (by norm_num) hy; rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this) (mem_ball_self r0) hx
    rwa [mid.slope, sub_zero, sub_zero] at h
  have value {x : ℝ × ℝ} (hx : x ∈ ball (0 : ℝ × ℝ) r₀) : ‖B x‖ ≤ K * ‖x‖ * ‖x‖ := by
    have sub : closedBall (0 : ℝ × ℝ) ‖x‖ ⊆ ball 0 r₀ := closedBall_subset_ball (mem_ball_zero_iff.mp hx)
    have h := (convex_closedBall (0 : ℝ × ℝ) ‖x‖).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := B) (C := K * ‖x‖)
      (fun y hy => (sB (sub hy)).differentiableAt (by simp)) (fun y hy => (slope (sub hy)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hK))
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    rwa [mid.value, sub_zero, sub_zero] at h
  have h := d (ball 0 2) (fun z : ℂ => B (L (R • z))) (4 * (K * R ^ 2)) isOpen_ball.uniqueDiffOn (fun w _ h1 => mem_ball_zero_iff.mpr (by rw [h1]; norm_num))
    (fun z hz => ((sg z hz).of_le (WithTop.coe_le_coe.mpr (le_top : ((4 : ℕ) : ℕ∞) ≤ ⊤))).contDiffWithinAt) fun j hj w _ h1 => ?_
  · exact h.mono (le_of_eq (by ring))
  have hw2 : w ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.mpr (by rw [h1]; norm_num)
  have hx := mem (z := w) (by rw [h1]; norm_num)
  have nx : ‖L (R • w)‖ ≤ R := by
    refine ((L.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) nL)).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hR.le, h1, mul_one]
  rw [iteratedFDerivWithin_of_isOpen j isOpen_ball hw2]
  have base : 0 ≤ K * R ^ 2 := by positivity
  -- the derivatives of the rescaled graph
  have step : ‖iteratedFDeriv ℝ j (fun z : ℂ => B (L (R • z))) w‖ ≤ R ^ j * ‖iteratedFDeriv ℝ j B (L (R • w))‖ := by
    refine (Jets.dilate_jet_apply (fun z : ℂ => B (L z)) w hR j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    let L' : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
    have e := L'.iteratedFDerivWithin_comp_right B uniqueDiffOn_univ (x := R • w) (mem_univ _) j
    rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at e
    change ‖iteratedFDeriv ℝ j (B ∘ L') (R • w)‖ ≤ _
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)
  refine step.trans ?_
  rcases j with _ | _ | j
  · rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    refine (value hx).trans ?_
    calc K * ‖L (R • w)‖ * ‖L (R • w)‖ ≤ K * R * R := by gcongr
      _ ≤ _ := by nlinarith
  · rw [zero_add, pow_one, norm_iteratedFDeriv_one]
    calc R * ‖fderiv ℝ B (L (R • w))‖ ≤ R * (K * R) := mul_le_mul_of_nonneg_left ((slope hx).trans (mul_le_mul_of_nonneg_left nx hK)) hR.le
      _ ≤ _ := by nlinarith
  · calc R ^ (j + 1 + 1) * ‖iteratedFDeriv ℝ (j + 1 + 1) B (L (R • w))‖ ≤ R ^ 2 * K :=
          mul_le_mul (pow_le_pow_of_le_one hR.le hR1 (by omega)) (mid.jets (by omega) hx) (norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith

/-- **The remainder of the gap on the circle** `|x| = (5/2) ρ`. -/
theorem remainder_circle (half : Bool) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (α ρ ε : ℝ) (Q : ℂ → ℝ), 0 < ρ → MemScaledHolder (matchingRing half ρ) 4 α ρ Q →
    scaledHolderNorm (matchingRing half ρ) 4 α ρ Q ≤ ε → RingJets half 4 (C * ε) (fun e => Q ((5 / 2 * ρ) • dir e)) := by
  obtain ⟨D, hD, d⟩ := circle_jets half 4
  refine ⟨D * (5 / 2) ^ 4, by positivity, fun α ρ ε Q hρ m n => ?_⟩
  let R := 5 / 2 * ρ
  have hR : 0 < R := by positivity
  let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne')
  have nL : ‖(L : ℂ →L[ℝ] ℂ)‖ ≤ R := ContinuousLinearMap.opNorm_le_bound _ hR.le fun x => by
    change ‖R • x‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hR.le]
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg.trans n
  let S := matchingRing half ρ
  have hu := matching_unique half hρ
  have mem {w : ℂ} (hw : w ∈ side half) (h1 : ‖w‖ = 1) : L w ∈ S := by
    have nw : ‖R • w‖ = 5 / 2 * ρ := by rw [norm_smul, Real.norm_of_nonneg hR.le, h1, mul_one]
    have c1 : R • w ∈ closedAnnulus ρ (4 * ρ) := ⟨by rw [nw]; linarith, by rw [nw]; linarith⟩
    cases half
    · exact c1
    · exact ⟨c1, by change 0 ≤ (R • w).re; rw [Complex.smul_re]; exact mul_nonneg hR.le hw⟩
  have hS : UniqueDiffOn ℝ (L ⁻¹' S) := L.uniqueDiffOn_preimage_iff.mpr hu
  have h := d (L ⁻¹' S) (Q ∘ L) ((5 / 2) ^ 4 * ε) hS (fun w hw h1 => mem hw h1) (m.2.2.2.1.comp L.contDiff.contDiffOn fun _ h => h) fun j hj w hw h1 => ?_
  · exact h.mono (le_of_eq (by ring))
  rw [L.iteratedFDerivWithin_comp_right Q hu (mem hw h1) j]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have q1 : ENNReal.ofReal (ρ ^ j) * ENNReal.ofReal ‖iteratedFDerivWithin ℝ j Q S (L w)‖ ≤ eScaledHolderNorm S 4 α ρ Q := by
    refine le_trans ?_ le_self_add
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ENNReal.ofReal (ρ ^ j) * eSupNormOn S (iteratedFDerivWithin ℝ j Q S)) (fun _ _ => zero_le)
      (Finset.mem_range.mpr (by omega : j < 4 + 1)))
    exact mul_le_mul_right (le_iSup (fun x : S => ENNReal.ofReal ‖iteratedFDerivWithin ℝ j Q S x‖) ⟨L w, mem hw h1⟩) _
  rw [← ENNReal.ofReal_mul (by positivity)] at q1
  have q2 := ((ENNReal.ofReal_le_iff_le_toReal m.2.2.2.2.ne).mp q1).trans n
  calc _ ≤ ‖iteratedFDerivWithin ℝ j Q S (L w)‖ * R ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) nL j) (norm_nonneg _)
    _ = (5 / 2) ^ j * (ρ ^ j * ‖iteratedFDerivWithin ℝ j Q S (L w)‖) := by simp only [R, mul_pow]; ring
    _ ≤ (5 / 2) ^ 4 * ε := mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) q2 (by positivity) (by positivity)

/-- **The heights of the plateau cuts.** For small `τ`, waists `a ≤ K τ` and gradients `|b| + |c| ≤ K a` the plateau graph `B ± v` on the circle `|x| = (5/2) √τ`,
extended along the rays, is bounded with four derivatives by `C τ |log τ|`. The hypotheses are those of `matching_close`. -/
theorem plateau_circle (half : Bool) {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a b c sign k s η : ℝ) (B : ℝ × ℝ → ℝ) (v : ℂ → ℝ), 0 < a → a ≤ K * τ → |b| + |c| ≤ K * a → |sign| = 1 →
      MiddleGraph half α K r₀ k s η B →
      MemScaledHolder (matchingRing half (Real.sqrt τ)) 4 α (Real.sqrt τ)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing half (Real.sqrt τ)) 4 α (Real.sqrt τ)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) ≤ K * (a * |Real.log τ| ^ 2 * τ) →
      RingJets half 4 (C * (τ * |Real.log τ|)) (fun e => pull B ((5 / 2 * Real.sqrt τ) • dir e) + sign * v ((5 / 2 * Real.sqrt τ) • dir e)) := by
  obtain ⟨C₁, hC₁, mB⟩ := middle_circle half
  obtain ⟨C₂, hC₂, mQ⟩ := remainder_circle half
  obtain ⟨C₃, hC₃, m1⟩ := fixed_jets half 4 (f := fun _ => 1) fun _ _ _ => contDiffAt_const
  obtain ⟨C₄, hC₄, mr⟩ := fixed_jets half 4 (f := Complex.re) fun _ _ _ => Complex.reCLM.contDiff.contDiffAt
  obtain ⟨C₅, hC₅, mi⟩ := fixed_jets half 4 (f := Complex.im) fun _ _ _ => Complex.imCLM.contDiff.contDiffAt
  obtain ⟨C₆, hC₆, mA⟩ : ∃ C : ℝ, 0 ≤ C ∧ RingJets half 4 C (fun e => sphericalTail half 1 (dir e)) := by
    refine fixed_jets half 4 fun w hw h0 => ?_
    cases half
    · exact contDiffAt_const
    · have hs : w ∈ Complex.slitPlane := by
        rcases (show 0 ≤ w.re from hw).lt_or_eq with h | h
        · exact Or.inl h
        · exact Or.inr fun hi => h0 (Complex.ext h.symm hi)
      have hA : ContDiff ℝ ∞ articleBridgeHalfA := by unfold articleBridgeHalfA; fun_prop
      have ar : ContDiffAt ℝ ∞ Complex.arg w :=
        (Complex.imCLM.contDiff.contDiffAt.comp w ((Complex.contDiffAt_log hs (n := ∞)).restrict_scalars ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun z => (Complex.log_im z).symm)
      exact (contDiffAt_const.mul (contDiffAt_norm ℝ h0)).mul (hA.contDiffAt.comp w ar)
  have K0 : 0 < K := by linarith
  refine ⟨C₁ * (K * 7) + (2 * K * C₃ + K * C₆ + K ^ 2 * C₄ + K ^ 2 * C₅ + C₂ * K ^ 2), by positivity, ?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hlog : Tendsto (fun t => Real.log t * t) (𝓝[>] 0) (𝓝 0) := by simpa using tendsto_log_mul_rpow_nhdsGT_zero one_pos
  have small (d : ℝ) (hd : 0 < d) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < d := hlim.eventually (gt_mem_nhds hd)
  filter_upwards [self_mem_nhdsWithin, small _ (show 0 < min (1 / K) (min 1 r₀) / 5 by positivity),
    (Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)), hlog.eventually (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)] with τ ht h₁ h₂ h₃
  intro a b c sign k s η B v ha haτ hbc hsg mid memQ nQ
  change 0 < τ at ht
  set ρ := Real.sqrt τ with hρd
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  have q1 : 5 * ρ ≤ 1 / K := by linarith [min_le_left (1 / K) (min 1 r₀)]
  have q2 : 5 * ρ ≤ 1 := by linarith [min_le_right (1 / K) (min 1 r₀), min_le_left 1 r₀]
  have q3 : 5 * ρ ≤ r₀ := by linarith [min_le_right (1 / K) (min 1 r₀), min_le_right 1 r₀]
  let R := 5 / 2 * ρ
  have hR : 0 < R := by positivity
  have R1 : R ≤ 1 := by simp only [R]; linarith
  let l := |Real.log τ|
  have el : l = -Real.log τ := abs_of_neg (by linarith)
  have l1 : 1 ≤ l := by rw [el]; linarith
  have tl : l * τ ≤ 1 := by rw [el]; linarith [h₃.1]
  -- the logarithm
  have qK : 1 ≤ 2 / (K * τ) * R := by
    have h : 5 * ρ * K ≤ 1 := by rwa [le_div_iff₀ K0] at q1
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    calc K * τ = K * ρ * ρ := by rw [← ρ2]; ring
      _ ≤ 1 * ρ := by gcongr; nlinarith [mul_pos hρ K0]
      _ ≤ 2 * R := by simp only [R]; linarith
  have logb : |a * Real.log (2 / a * R)| ≤ 2 * K * (τ * l) := by
    have e : 2 / a * R = (2 / (K * τ) * R) * (K * τ / a) := by field_simp
    have r1 : 1 ≤ K * τ / a := (one_le_div ha).mpr haτ
    have p1 := Real.log_nonneg qK
    have p2 := Real.log_nonneg r1
    rw [e, Real.log_mul (by positivity) (by positivity), abs_of_nonneg (by positivity)]
    have u1 : Real.log (2 / (K * τ) * R) ≤ l := by
      rw [el, ← Real.log_inv]
      refine Real.log_le_log (by positivity) ?_
      rw [div_mul_eq_mul_div, inv_eq_one_div]
      refine div_le_div₀ zero_le_one ?_ ht (le_mul_of_one_le_left ht.le hK)
      simp only [R]; linarith
    have u2 : a * Real.log (K * τ / a) ≤ K * τ := by
      calc a * Real.log (K * τ / a) ≤ a * (K * τ / a) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) ha.le
        _ = K * τ := by field_simp
    calc a * (Real.log (2 / (K * τ) * R) + Real.log (K * τ / a)) = a * Real.log (2 / (K * τ) * R) + a * Real.log (K * τ / a) := by ring
      _ ≤ K * τ * l + K * τ := add_le_add (mul_le_mul haτ u1 p1 (by positivity)) u2
      _ ≤ K * τ * l + K * τ * l := by linarith [le_mul_of_one_le_right (show 0 ≤ K * τ by positivity) l1]
      _ = _ := by ring
  have τl : τ ≤ τ * l := le_mul_of_one_le_right ht.le l1
  have aR : |a * R| ≤ K * (τ * l) := by
    rw [abs_of_pos (by positivity)]
    calc a * R ≤ K * τ * 1 := mul_le_mul haτ R1 hR.le (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left τl K0.le
  have lin {x : ℝ} (hx : |x| ≤ K * a) : |x * R| ≤ K ^ 2 * (τ * l) := by
    rw [abs_mul, abs_of_pos hR]
    calc |x| * R ≤ K * (K * τ) * 1 := mul_le_mul (hx.trans (by gcongr)) R1 hR.le (by positivity)
      _ = K ^ 2 * τ := by ring
      _ ≤ _ := by gcongr
  have rem : C₂ * (K * (a * l ^ 2 * τ)) ≤ C₂ * K ^ 2 * (τ * l) := by
    calc C₂ * (K * (a * l ^ 2 * τ)) ≤ C₂ * (K * (K * τ * l ^ 2 * τ)) := by gcongr
      _ = C₂ * K ^ 2 * (τ * l) * (l * τ) := by ring
      _ ≤ C₂ * K ^ 2 * (τ * l) * 1 := by gcongr
      _ = _ := mul_one _
  have gB := (mB α K r₀ k s η R B K0.le mid hR R1 (by simp only [R]; linarith)).mono (ν := C₁ * (K * 7) * (τ * l)) (by
    have : R ^ 2 ≤ 7 * (τ * l) := by
      have : R ^ 2 = 25 / 4 * τ := by simp only [R]; rw [mul_pow, sq ρ, ρ2]; norm_num
      rw [this]; linarith
    calc C₁ * (K * R ^ 2) ≤ C₁ * (K * (7 * (τ * l))) := by gcongr
      _ = _ := by ring)
  have gv := ((((m1.smul (a * Real.log (2 / a * R))).add (mA.smul (a * R))).add (mr.smul (b * R))).add (mi.smul (c * R))).add (mQ α ρ _ _ hρ memQ nQ)
  have gv' := gv.mono (ν := (2 * K * C₃ + K * C₆ + K ^ 2 * C₄ + K ^ 2 * C₅ + C₂ * K ^ 2) * (τ * l)) (by
    have w1 := mul_le_mul_of_nonneg_right logb hC₃
    have w2 := mul_le_mul_of_nonneg_right aR hC₆
    have w3 := mul_le_mul_of_nonneg_right (lin (x := b) (by linarith [abs_nonneg c])) hC₄
    have w4 := mul_le_mul_of_nonneg_right (lin (x := c) (by linarith [abs_nonneg b])) hC₅
    change _ + C₂ * (K * (a * l ^ 2 * τ)) ≤ _
    linarith)
  have fin := (gB.add (gv'.smul sign)).mono (ν := (C₁ * (K * 7) + (2 * K * C₃ + K * C₆ + K ^ 2 * C₄ + K ^ 2 * C₅ + C₂ * K ^ 2)) * (τ * l)) (by rw [hsg]; exact le_of_eq (by ring))
  have eq (e : ℂ) (he : e ∈ unitRing half) : pull B (R • dir e) + sign * v (R • dir e) = pull B (R • dir e) + sign * (a * Real.log (2 / a * R) * 1 +
      a * R * sphericalTail half 1 (dir e) + b * R * (dir e).re + c * R * (dir e).im + (v (R • dir e) - (articleCatenoidLogTail a ‖R • dir e‖ +
        sphericalTail half a (R • dir e) + (b * (R • dir e).re + c * (R • dir e).im)))) := by
    have nd := norm_dir (ring_ne he)
    have n1 : ‖R • dir e‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, nd, mul_one]
    have t1 : sphericalTail half a (R • dir e) = a * R * sphericalTail half 1 (dir e) := by
      cases half
      · simp [sphericalTail]
      · simp only [sphericalTail, ite_true, n1, nd]
        rw [Complex.real_smul, Complex.arg_real_mul _ hR]; ring
    rw [t1, n1, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul, articleCatenoidLogTail]
    ring
  refine ⟨fin.1.congr eq, fun j hj e he => ?_⟩
  rw [iteratedFDerivWithin_congr eq he]
  exact fin.2 j hj e he

/-- **The size conditions of the cut identification** hold for small `τ`, and the resulting relative error is `O(√τ)`. -/
theorem cut_sizes {C ρ₀ : ℝ} (hC : 0 ≤ C) (hρ₀ : 0 < ρ₀) : ∀ᶠ τ : ℝ in 𝓝[>] 0, let R := 5 / 2 * Real.sqrt τ; let μ := C * (τ * |Real.log τ|)
    0 < R ∧ R ≤ ρ₀ ∧ 0 ≤ μ ∧ μ ≤ ρ₀ ∧ μ ^ 2 ≤ ρ₀ * R ∧ R + μ ^ 2 / R ≤ 3 * Real.sqrt τ ∧ μ ≤ Real.sqrt τ := by
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hlog : Tendsto (fun t => Real.log t * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]; exact tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have h0 : Tendsto (fun t => C * |Real.log t * Real.sqrt t|) (𝓝[>] 0) (𝓝 0) := by simpa using (hlog.abs.const_mul C)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (show 0 < min 1 (min 1 ρ₀ / 3) by positivity)),
    h0.eventually (gt_mem_nhds (show 0 < min 1 ρ₀ by positivity))] with τ ht h₁ h₂ R μ
  change 0 < τ at ht
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have ρ2 : Real.sqrt τ * Real.sqrt τ = τ := Real.mul_self_sqrt ht.le
  have a1 : Real.sqrt τ < 1 := h₁.trans_le (min_le_left _ _)
  have a2 : Real.sqrt τ < min 1 ρ₀ / 3 := h₁.trans_le (min_le_right _ _)
  have a3 : min 1 ρ₀ ≤ ρ₀ := min_le_right _ _
  let κ := C * |Real.log τ * Real.sqrt τ|
  have κ0 : 0 ≤ κ := by positivity
  have κ1 : κ ≤ 1 := h₂.le.trans (min_le_left _ _)
  have κ2 : κ ≤ ρ₀ := h₂.le.trans a3
  have eμ : μ = κ * Real.sqrt τ := by simp only [μ, κ, abs_mul, abs_of_pos hρ]; linear_combination -(C * |Real.log τ|) * ρ2
  have hR : 0 < R := by positivity
  have sq : μ ^ 2 ≤ κ * τ := by
    rw [eμ, mul_pow, sq (Real.sqrt τ), ρ2]
    exact mul_le_mul_of_nonneg_right (by nlinarith) ht.le
  have τρ : τ ≤ Real.sqrt τ := by nlinarith
  refine ⟨hR, by simp only [R]; linarith, by rw [eμ]; positivity, ?_, ?_, ?_, by rw [eμ]; exact mul_le_of_le_one_left hρ.le κ1⟩
  · rw [eμ]; exact (mul_le_of_le_one_right κ0 a1.le).trans κ2
  · refine sq.trans (mul_le_mul κ2 ?_ ht.le hρ₀.le)
    simp only [R]; linarith
  · have : μ ^ 2 / R ≤ 1 / 2 * Real.sqrt τ := by
      rw [div_le_iff₀ hR]
      calc μ ^ 2 ≤ 1 * τ := sq.trans (mul_le_mul_of_nonneg_right κ1 ht.le)
        _ = Real.sqrt τ * Real.sqrt τ := by rw [ρ2, one_mul]
        _ ≤ _ := by simp only [R]; nlinarith
    simp only [R] at this ⊢; linarith

/-- **The normal derivative at the edge** passes to the extension along the rays. -/
theorem ray_neumann {G : ℂ → ℝ} {R : ℝ} {e : ℂ} (h1 : ‖e‖ = 1) (h0 : e.re = 0) (hG : DifferentiableWithinAt ℝ G (side true) (R • e)) (hR : 0 ≤ R)
    (hN : fderivWithin ℝ G (side true) (R • e) 1 = 0) : fderivWithin ℝ (fun e => G (R • dir e)) (unitRing true) e 1 = 0 := by
  have he : e ∈ unitRing true := ⟨(le_of_eq h0.symm : 0 ≤ e.re), by rw [h1]; norm_num, by rw [h1]; norm_num⟩
  have ne : e ≠ 0 := ring_ne he
  have de : dir e = e := by rw [dir, h1, inv_one, one_smul]
  have maps : MapsTo (fun e => R • dir e) (unitRing true) (side true) := fun w hw => by
    change R • dir w ∈ side true
    rw [Complex.real_smul]; exact side_smul hR (dir_mem hw.1 (ring_ne hw)).1
  have dd : HasFDerivAt dir (fderiv ℝ dir e) e := ((dir_smooth ne).differentiableAt (by simp)).hasFDerivAt
  -- the real direction is tangent to the unit circle at the endpoints
  have d1 : fderiv ℝ dir e 1 = 1 := by
    have n0 : HasFDerivAt (fun w : ℂ => ‖w‖) (fderiv ℝ (fun w : ℂ => ‖w‖) e) e := ((contDiffAt_norm ℝ ne (n := 1)).differentiableAt (by simp)).hasFDerivAt
    have nz : fderiv ℝ (fun w : ℂ => ‖w‖) e 1 = 0 := normal_zero (fun z => by
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]; simp) h0 n0
    have pr : HasFDerivAt (fun w : ℂ => ‖w‖ • dir w) (‖e‖ • fderiv ℝ dir e + (fderiv ℝ (fun w : ℂ => ‖w‖) e).smulRight (dir e)) e := n0.smul dd
    have id' : HasFDerivAt (fun w : ℂ => ‖w‖ • dir w) (ContinuousLinearMap.id ℝ ℂ) e := (hasFDerivAt_id e).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds ne] with w hw
      change ‖w‖ • (‖w‖⁻¹ • w) = w
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul])
    have h := DFunLike.congr_fun (pr.unique id') (1 : ℂ)
    simpa [h1, nz] using h
  have hG' : HasFDerivWithinAt G (fderivWithin ℝ G (side true) (R • e)) (side true) (R • dir e) := by rw [de]; exact hG.hasFDerivWithinAt
  have ch := HasFDerivWithinAt.comp e (g := G) (f := fun e => R • dir e) hG' (dd.const_smul R).hasFDerivWithinAt maps
  have eq := ch.fderivWithin (unitRing_unique true e he)
  change fderivWithin ℝ (G ∘ fun e => R • dir e) (unitRing true) e 1 = 0
  rw [eq]
  change fderivWithin ℝ G (side true) (R • e) (R • fderiv ℝ dir e 1) = 0
  rw [d1, map_smul, hN, smul_zero]


end Steklov.Realization.Analytic.Collar

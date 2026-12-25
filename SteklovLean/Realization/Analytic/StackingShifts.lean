module

public import SteklovLean.Realization.Analytic.ForceShifts
public import SteklovLean.Realization.Analytic.StackingGlued

@[expose] public section

/-! **prop:operator, lem:continuity: the displacements of the stacking are small on a small force ball.** The centres of the stacking lie on the edge and move along it by the change of the
phases. The phases and the heights are `psi (1/s, f)` with `psi` smooth at `0`, so for `‖f‖ ≤ r`, with `r` small but independent of `τ`, the displacements are at most `C ‖f‖` and the neck lengths
change by at most `C ‖f‖ / s`. So the identifications `moveMap` and `neckStretch` apply. The radii of the holes do not change. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local instance localInstance_eaeffec7_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem weight_mul_sqrt_le {τ w : ℝ} (hw : 0 < w) (hw2 : w ≤ 2) (hτ : √τ ≤ 5 / 4 / Real.cosh 4) : w * (√τ * Real.cosh 4) ≤ 5 / 2 := by
  rw [le_div_iff₀ (Real.cosh_pos 4)] at hτ
  nlinarith

/-- For small `τ` the necks are long. -/
theorem four_le_cutLength {τ w : ℝ} (ht : 0 < τ) (hw : 0 < w) (hw2 : w ≤ 2) (hτ : √τ ≤ 5 / 4 / Real.cosh 4) : 4 ≤ stackingCutLength (-Real.log τ) w := by
  have h := weight_mul_sqrt_le hw hw2 hτ
  have c4 := Real.one_le_cosh 4
  have pq := Real.sqrt_pos.mpr ht
  have sq := Real.mul_self_sqrt ht.le
  have h1 : Real.cosh 4 ≤ 5 / 2 * √(Real.exp (- -Real.log τ)) / (w * Real.exp (- -Real.log τ)) := by
    rw [neg_neg, Real.exp_log ht, le_div_iff₀ (mul_pos hw ht)]
    nlinarith [mul_le_mul_of_nonneg_right h pq.le]
  rw [stackingCutLength_eq_geometric_scale]
  rw [← Real.arcosh_cosh (by norm_num : (0 : ℝ) ≤ 4)]
  exact (Real.arcosh_le_arcosh (Real.cosh_pos 4) (by linarith)).mpr h1

/-- The lengths depend on the logarithms of the weights in a Lipschitz way. -/
theorem cutLength_sub_le {τ w w' η : ℝ} (ht : 0 < τ) (hw : 0 < w) (hw2 : w ≤ 2) (hw' : 0 < w') (hw2' : w' ≤ 2) (hτ : √τ ≤ 5 / 4 / Real.cosh 4) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (h : w' ≤ Real.exp η * w) : stackingCutLength (-Real.log τ) w - stackingCutLength (-Real.log τ) w' ≤ 4 * η := by
  have c4 := Real.one_le_cosh 4
  have small {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) : x * √τ ≤ 5 / 2 := by
    refine le_trans ?_ (weight_mul_sqrt_le hx hx2 hτ)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (Real.sqrt_nonneg _) c4) hx.le
  have e1 := cosh_stackingCutLength ht hw (small hw hw2)
  have e2 := cosh_stackingCutLength ht hw' (small hw' hw2')
  have g := four_le_cutLength ht hw' hw2' hτ
  set X := Real.cosh (stackingCutLength (-Real.log τ) w)
  set Y := Real.cosh (stackingCutLength (-Real.log τ) w') with hY
  have pY : 0 < Y := Real.cosh_pos _
  have e3 : w * X = w' * Y := mul_left_cancel₀ ht.ne' (by linarith)
  have h2 : X ≤ Real.exp η * Y := by
    refine le_of_mul_le_mul_left ?_ hw
    rw [e3]
    nlinarith [mul_le_mul_of_nonneg_right h pY.le]
  have h3 := sub_le_of_cosh_le (by linarith : 1 ≤ stackingCutLength (-Real.log τ) w') (Real.one_le_exp h0) h2
  have h4 := (abs_le.mp (Real.abs_exp_sub_one_le (x := η) (by rwa [abs_of_nonneg h0]))).2
  rw [abs_of_nonneg h0] at h4
  linarith

section
variable {n : ℕ → ℕ} {m : ℕ}

/-- The displacement of the holes of the sheet `i` from the phases `x₀` to the phases `x`: along the edge. -/
def stackShift (x₀ x : StackingFinitePhases n m) (i : Fin (m + 2)) (j : Fin (stackHoles n m i)) : ℝ × ℝ :=
  let e := (holeEnd n m i j).1
  (0, x.val e.1 e.2 - x₀.val e.1 e.2)

/-- The displaced angles are the angles for the phases `x`. -/
theorem stackShift_angle (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (x₀ x : StackingFinitePhases n m) (i : Fin (m + 2)) (j : Fin (stackHoles n m i)) :
    ((stackAngles v x₀ i j + (stackShift x₀ x i j).2 : ℝ) : Real.Angle) = ((stackAngles v x i j : ℝ) : Real.Angle) := by
  unfold stackAngles
  rw [Real.Angle.coe_add, Real.Angle.coe_toReal, Real.Angle.coe_toReal]
  change v _ _ + ((x₀.val _ _ : ℝ) : Real.Angle) + ((x.val _ _ - x₀.val _ _ : ℝ) : Real.Angle) = v _ _ + ((x.val _ _ : ℝ) : Real.Angle)
  rw [add_assoc, ← Real.Angle.coe_add, add_sub_cancel]

theorem phase_sub_le (x y : StackingFinitePhases n m) (i : Fin (m + 1)) (j : Fin (n i.val + 1)) : |x.val i j - y.val i j| ≤ ‖x - y‖ :=
  (norm_le_pi_norm ((x - y).val i) j).trans (norm_le_pi_norm (x - y).val i)

theorem waistVariable_sub_le (x y : StackingHeightVariables n m) (i : Fin (m + 1)) (j : Fin (n i.val + 1)) : |(x i).2.val j - (y i).2.val j| ≤ ‖x - y‖ :=
  (norm_le_pi_norm ((x - y) i).2.val j).trans ((norm_snd_le ((x - y) i)).trans (norm_le_pi_norm (x - y) i))

theorem bridgeWeight_eq (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {q τ : ℝ} (hτ : τ ≠ 0) (p : StackingNormalizedHeightInput n m) (e : StackBridge n m) :
    bridgeWeight v q τ p e = q ^ e.1.val * Real.exp (p.1 * (p.2.2 e.1).2.val e.2) := by
  unfold bridgeWeight
  rw [stackingPhysicalWaist_active, mul_div_cancel_left₀ _ hτ]
  rfl

/-- **The identifications of the sheets and necks of the stacking apply for `‖f‖ ≤ r`**, with `ρ, r, C` independent of `τ`. -/
theorem stacking_shifts_small (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) {psi : ℝ × StackingFinitePhases n m → StackingFinitePhases n m × StackingHeightVariables n m}
    (hs : ContDiffAt ℝ ∞ psi 0) {q gap : ℝ} (hq : 0 < q) (hq1 : q < 1) (hgap : 0 < gap) (a : ℝ) :
    ∃ ρ r C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4 ∧ 0 < r ∧ 0 < C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f : StackingFinitePhases n m, ‖f‖ ≤ r →
      let p : StackingFinitePhases n m → StackingNormalizedHeightInput n m := fun f => (1 / |Real.log τ|, psi (1 / |Real.log τ|, f))
      (∀ i, (stackingPhaseMetricSeparated n m v (p 0).2.1 gap → MovesApart ρ (fun _ => a) (stackAngles v (p 0).2.1 i)) ∧
        EdgeMoves a ρ (fun _ => a) (stackShift (p 0).2.1 (p f).2.1 i) ∧ SmallMove ρ (fun _ => a) (stackAngles v (p 0).2.1 i) (stackShift (p 0).2.1 (p f).2.1 i) 0 ∧
        ∀ j, ‖stackShift (p 0).2.1 (p f).2.1 i j‖ ≤ C * ‖f‖) ∧
      ∀ e : StackBridge n m,
        let S₀ := stackingCutLength |Real.log τ| (bridgeWeight v q τ (p 0) e)
        let S := stackingCutLength |Real.log τ| (bridgeWeight v q τ (p f) e)
        4 ≤ S₀ ∧ 4 ≤ S ∧ |S - S₀| ≤ C * ‖f‖ / |Real.log τ| ∧ ∀ x y : ℝ, |neckStretch S₀ S x - neckStretch S₀ S y - (x - y)| ≤ 1 / 2 * |x - y| := by
  obtain ⟨K, t, ht, lip⟩ := (hs.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  obtain ⟨ε, hε, ball⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨κ, hκ, sm⟩ := exists_smallMove
  obtain ⟨κ', hκ', str⟩ := exists_neckStretch_close
  let ρ := min (gap / 4) (1 / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ ≤ 1 / 4 := min_le_right _ _
  have hρ2 : ρ ≤ gap / 4 := min_le_left _ _
  have hπ := Real.pi_gt_three
  let N : ℝ := ∑ i, (stackHoles n m i : ℝ)
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let r := min (min (ε / 2) 1) (κ * ρ / (N * K + 1))
  have hK : (0 : ℝ) ≤ K := K.2
  have hr : 0 < r := lt_min (lt_min (by positivity) one_pos) (by positivity)
  let M := ‖psi 0‖ + K
  have hM : 0 ≤ M := by positivity
  have lim (c : ℝ) : Tendsto (fun τ : ℝ => c * (1 / |Real.log τ|)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).inv_tendsto_atTop.const_mul c
    simpa [Function.comp_def, one_div] using h
  have sqr : Tendsto (fun τ : ℝ => √τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨ρ, r, 4 * K + 1, hρ, by linarith, hr, by positivity, ?_⟩
  filter_upwards [(lim 1).eventually_lt_const (show 0 < min (ε / 2) 1 by positivity), (lim M).eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2), (lim (4 * K)).eventually_lt_const (show 0 < min 1 (2 * κ') by positivity),
    sqr.eventually_lt_const (show 0 < 5 / 4 / Real.cosh 4 by positivity), self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1))] with τ s1 s2 s3 s4 (hτ : 0 < τ) (hτ1 : τ < 1) f hf p
  have hlog : |Real.log τ| = -Real.log τ := abs_of_neg (Real.log_neg hτ hτ1)
  have plog : 0 < |Real.log τ| := by rw [hlog]; linarith [Real.log_neg hτ hτ1]
  set u := 1 / |Real.log τ| with hu
  have pu : 0 < u := by positivity
  rw [one_mul] at s1
  have hr1 : r ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have nrm (g : StackingFinitePhases n m) (hg : ‖g‖ ≤ r) : ‖(u, g)‖ < ε ∧ ‖(u, g)‖ ≤ 1 := by
    have h1 : ‖u‖ = u := by rw [Real.norm_eq_abs, abs_of_pos pu]
    rw [Prod.norm_def, h1]
    exact ⟨max_lt (by linarith [min_le_left (ε / 2) 1]) (by linarith), max_le (by linarith [min_le_right (ε / 2) 1]) (hg.trans hr2)⟩
  have mem (g : StackingFinitePhases n m) (hg : ‖g‖ ≤ r) : (u, g) ∈ t := ball (mem_ball_zero_iff.mpr (nrm g hg).1)
  have h0 : ‖(0 : StackingFinitePhases n m)‖ ≤ r := by rw [norm_zero]; exact hr.le
  have hdiff : ‖psi (u, f) - psi (u, 0)‖ ≤ K * ‖f‖ := by
    refine (lip.norm_sub_le (mem f hf) (mem 0 h0)).trans_eq ?_
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg f)]
  have bound (g : StackingFinitePhases n m) (hg : ‖g‖ ≤ r) : ‖psi (u, g)‖ ≤ M := by
    have h1 := lip.norm_sub_le (mem g hg) (mem_of_mem_nhds ht)
    rw [sub_zero] at h1
    have h2 := norm_le_insert' (psi (u, g)) (psi 0)
    have h3 := mul_le_mul_of_nonneg_left (nrm g hg).2 hK
    change _ ≤ ‖psi 0‖ + K
    linarith
  refine ⟨fun i => ⟨fun sep => ?_, fun j => .inl ⟨rfl, rfl⟩, ?_, ?_⟩, fun e => ?_⟩
  · intro j k hjk P hP
    exact holes_separated (dist_stackAngles v sep i) (by linarith) j k hjk P hP
  · have hj (j) : ‖stackShift (p 0).2.1 (p f).2.1 i j‖ / ρ + |(0 : Fin (stackHoles n m i) → ℝ) j| ≤ K * ‖f‖ / ρ := by
      rw [Pi.zero_apply, abs_zero, add_zero]
      refine div_le_div_of_nonneg_right ?_ hρ.le
      refine max_le ((norm_zero (E := ℝ)).le.trans (by positivity)) ((phase_sub_le _ _ _ _).trans ((norm_fst_le _).trans hdiff))
    refine sm hρ (by linarith) _ _ _ _ ((Finset.sum_le_card_nsmul _ _ _ fun j _ => hj j).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    have h1 : (stackHoles n m i : ℝ) ≤ N := Finset.single_le_sum (f := fun i => (stackHoles n m i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    have h2 : ‖f‖ ≤ κ * ρ / (N * K + 1) := hf.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    calc (stackHoles n m i : ℝ) * (K * ‖f‖ / ρ) ≤ N * (K * ‖f‖ / ρ) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ‖f‖ * (N * K) / ρ := by ring
      _ ≤ κ := by rw [div_le_iff₀ hρ]; nlinarith [norm_nonneg f]
  · intro j
    refine (max_le ((norm_zero (E := ℝ)).le.trans (by positivity)) ((phase_sub_le _ _ _ _).trans ((norm_fst_le _).trans hdiff)) : ‖stackShift (p 0).2.1 (p f).2.1 i j‖ ≤ K * ‖f‖).trans ?_
    nlinarith [norm_nonneg f]
  · intro S₀ S
    have wt (g : StackingFinitePhases n m) (hg : ‖g‖ ≤ r) : 0 < bridgeWeight v q τ (p g) e ∧ bridgeWeight v q τ (p g) e ≤ 2 := by
      rw [bridgeWeight_eq v hτ.ne']
      refine ⟨by positivity, ?_⟩
      have h1 : |((p g).2.2 e.1).2.val e.2| ≤ M := by
        have := waistVariable_sub_le (p g).2.2 0 e.1 e.2
        rw [sub_zero] at this
        exact (by simpa using this : _ ≤ ‖(p g).2.2‖).trans ((norm_snd_le _).trans (bound g hg))
      have h2 : (p g).1 * ((p g).2.2 e.1).2.val e.2 ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) pu.le
        change u * _ ≤ _
        linarith
      have h3 : Real.exp ((p g).1 * ((p g).2.2 e.1).2.val e.2) ≤ 2 := by
        have h4 := Real.exp_le_exp.mpr h2
        have h5 := (abs_le.mp (Real.abs_exp_sub_one_le (x := 1 / 2) (by norm_num))).2
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h5
        linarith
      calc _ ≤ 1 * 2 := mul_le_mul (pow_le_one₀ hq.le hq1.le) h3 (Real.exp_pos _).le (by norm_num)
        _ = 2 := one_mul 2
    let η := u * (K * ‖f‖)
    have hη : 0 ≤ η := by positivity
    have hη4 : 4 * η ≤ 4 * K * u := by
      have := mul_le_mul_of_nonneg_left (hf.trans hr2) (show 0 ≤ 4 * K * u by positivity)
      calc 4 * η = 4 * K * u * ‖f‖ := by ring
        _ ≤ _ := by linarith
    have hη1 : η ≤ 1 := by linarith [min_le_left 1 (2 * κ')]
    have hx : |((p f).2.2 e.1).2.val e.2 - ((p 0).2.2 e.1).2.val e.2| ≤ K * ‖f‖ := (waistVariable_sub_le _ _ _ _).trans ((norm_snd_le _).trans hdiff)
    have cmp (x y : ℝ) (h : |x - y| ≤ K * ‖f‖) : q ^ e.1.val * Real.exp (u * x) ≤ Real.exp η * (q ^ e.1.val * Real.exp (u * y)) := by
      rw [mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) pu.le
      change _ ≤ u * (K * ‖f‖) + _
      linarith
    have w0 := wt 0 h0
    have wf := wt f hf
    have d1 : S - S₀ ≤ 4 * η := by
      change stackingCutLength |Real.log τ| _ - stackingCutLength |Real.log τ| _ ≤ _
      rw [hlog]
      refine cutLength_sub_le hτ wf.1 wf.2 w0.1 w0.2 s4.le hη hη1 ?_
      rw [bridgeWeight_eq v hτ.ne', bridgeWeight_eq v hτ.ne']
      exact cmp _ _ (by rwa [abs_sub_comm])
    have d2 : S₀ - S ≤ 4 * η := by
      change stackingCutLength |Real.log τ| _ - stackingCutLength |Real.log τ| _ ≤ _
      rw [hlog]
      refine cutLength_sub_le hτ w0.1 w0.2 wf.1 wf.2 s4.le hη hη1 ?_
      rw [bridgeWeight_eq v hτ.ne', bridgeWeight_eq v hτ.ne']
      exact cmp _ _ hx
    have hS : |S - S₀| ≤ 4 * η := abs_sub_le_iff.mpr ⟨d1, d2⟩
    have g0 : 4 ≤ S₀ := by
      change 4 ≤ stackingCutLength |Real.log τ| _
      rw [hlog]; exact four_le_cutLength hτ w0.1 w0.2 s4.le
    have g1 : 4 ≤ S := by
      change 4 ≤ stackingCutLength |Real.log τ| _
      rw [hlog]; exact four_le_cutLength hτ wf.1 wf.2 s4.le
    refine ⟨g0, g1, hS.trans ?_, str (by linarith) (hS.trans ?_)⟩
    · calc 4 * η = 4 * K * ‖f‖ * u := by ring
        _ ≤ (4 * K + 1) * ‖f‖ * u := by gcongr; linarith
        _ = _ := by rw [hu]; ring
    · nlinarith [min_le_right 1 (2 * κ')]
end


end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Analytic.PatchActualJet

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Jets
end Steklov.Realization.Analytic.Jets

@[expose] public section

/-! **From interior estimates to the `C^{2,α}` norm on a closed region.** If the derivatives up to the second order of `U` are bounded by `M` on the open part `O` of a region `D` and are Hölder for
points at distance `< ε`, and `U` is continuous up to `D`, then `U` has finite `C^{2,α}` norm on `D`: the derivatives extend continuously to `D`. Near every point of `D` the set `O` has to be convex; `O` need not be contained in `D`. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Jets Filter Metric
set_option autoImplicit false

/-- `O` is open, `D` is contained in its closure, and `O` is convex in a small ball around every point of `D`. -/
structure IsInteriorPart (O D : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen O
  dense : D ⊆ closure O
  convex : ∀ z ∈ D, ∃ r > 0, Convex ℝ (O ∩ ball z r)

/-- The derivatives up to the second order are at most `M` on `O` and Hölder at distances `< ε`. -/
structure InteriorBound (α : ℝ≥0) (ε : ℝ) (O : Set (ℝ × ℝ)) (U : ℝ × ℝ → ℝ) (M : ℝ) : Prop where
  smooth : ∀ z ∈ O, ContDiffAt ℝ 2 U z
  size : ∀ z ∈ O, ∀ i, |smoothJet U i z| ≤ M
  close : ∀ z ∈ O, ∀ w ∈ O, dist z w < ε → ∀ i, |smoothJet U i z - smoothJet U i w| ≤ M * dist z w ^ (α : ℝ)

theorem InteriorBound.closed {α : ℝ≥0} (hα : 0 < (α : ℝ)) {ε M : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M) (hα1 : (α : ℝ) ≤ 1) {O D : Set (ℝ × ℝ)} {U : ℝ × ℝ → ℝ} (hO : IsInteriorPart O D)
    (h : InteriorBound α ε O U M) (hU : ∀ z ∈ D, ContinuousWithinAt U O z) : PatchC2Bound α D U (2 / ε * M) := by
  have pw (w : ℝ × ℝ) : Tendsto (fun x : (ℝ × ℝ) × (ℝ × ℝ) => M * dist x.1 x.2 ^ (α : ℝ)) (𝓝 (w, w)) (𝓝 0) := by
    have c : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) => M * dist x.1 x.2 ^ (α : ℝ) := continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const fun _ => .inr hα.le)
    have := c.tendsto (w, w)
    simpa [Real.zero_rpow hα.ne'] using this
  -- the limits of the derivatives
  have lim (i : Fin 6) (z) (hz : z ∈ closure O) : ∃ y, Tendsto (smoothJet U i) (𝓝[O] z) (𝓝 y) := by
    haveI : (𝓝[O] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
    refine cauchy_map_iff_exists_tendsto.mp (Metric.cauchy_iff.mpr ⟨inferInstance, fun η hη => ?_⟩)
    obtain ⟨V, hV, hVs⟩ := Filter.mem_prod_self_iff.mp ((nhds_prod_eq (x := z) (y := z)) ▸ (pw z).eventually (gt_mem_nhds hη))
    refine ⟨smoothJet U i '' (O ∩ (V ∩ ball z (ε / 2))), image_mem_map (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (inter_mem hV (ball_mem_nhds z (half_pos hε))))), ?_⟩
    rintro _ ⟨p, ⟨hp, hpV, hpb⟩, rfl⟩ _ ⟨q, ⟨hq, hqV, hqb⟩, rfl⟩
    have hd : dist p q < ε := by
      have := dist_triangle_right p q z
      rw [mem_ball] at hpb hqb
      linarith
    exact (h.close p hp q hq hd i).trans_lt (hVs (show (p, q) ∈ V ×ˢ V from ⟨hpV, hqV⟩))
  let G : Fin 6 → ℝ × ℝ → ℝ := fun i => extendFrom O (smoothJet U i)
  have tG (i) (z) (hz : z ∈ closure O) : Tendsto (smoothJet U i) (𝓝[O] z) (𝓝 (G i z)) := tendsto_extendFrom (lim i z hz)
  have cG (i) : ContinuousOn (G i) (closure O) := continuousOn_extendFrom subset_rfl (lim i)
  have eG (i) (z) (hz : z ∈ O) : G i z = smoothJet U i z :=
    extendFrom_eq (subset_closure hz) ((smoothJet_continuousAt (h.smooth z hz) i).tendsto.mono_left nhdsWithin_le_nhds)
  -- the derivatives on the closed region
  have der {i j k : Fin 6} (hd : ∀ z ∈ O, HasFDerivAt (smoothJet U i) (realCoordinateDifferential (smoothJet U j z) (smoothJet U k z)) z) (z) (hz : z ∈ D) :
      HasFDerivWithinAt (G i) (realCoordinateDifferential (G j z) (G k z)) D z := by
    obtain ⟨r, hr, hrc⟩ := hO.convex z hz
    have hs : IsOpen (O ∩ ball z r) := hO.isOpen.inter isOpen_ball
    have ev (x) (hx : x ∈ O) : G i =ᶠ[𝓝 x] smoothJet U i := by filter_upwards [hO.isOpen.mem_nhds hx] with y hy using eG i y hy
    have hdG (x) (hx : x ∈ O) : HasFDerivAt (G i) (realCoordinateDifferential (smoothJet U j x) (smoothJet U k x)) x := (hd x hx).congr_of_eventuallyEq (ev x hx)
    have cl : closure (O ∩ ball z r) ⊆ closure O := closure_mono inter_subset_left
    have key := hasFDerivWithinAt_closure_of_tendsto_fderiv (f := G i) (s := O ∩ ball z r) (x := z) (f' := realCoordinateDifferential (G j z) (G k z))
      (fun x hx => (hdG x hx.1).differentiableAt.differentiableWithinAt) hrc hs (fun y hy => ((cG i) y (cl hy)).mono (inter_subset_left.trans subset_closure)) (by
        have c : Continuous fun x : ℝ × ℝ => realCoordinateDifferential x.1 x.2 := by unfold realCoordinateDifferential; fun_prop
        have t := (c.tendsto (G j z, G k z)).comp (((tG j z (hO.dense hz)).prodMk_nhds (tG k z (hO.dense hz))).mono_left (nhdsWithin_mono z (inter_subset_left (t := ball z r))))
        refine t.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hdG x hx.1).fderiv.symm)
    have hsub : D ∩ ball z r ⊆ closure (O ∩ ball z r) := by
      rintro y ⟨hy, hyb⟩
      rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨hyb, hO.dense hy⟩
    exact (key.mono hsub).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ball_mem_nhds z hr)))
  have jd (z) (hz : z ∈ O) := smoothJet_hasFDerivAt (h.smooth z hz)
  have sz (z) (hz : z ∈ D) (i) : |G i z| ≤ M := by
    haveI : (𝓝[O] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hO.dense hz)
    exact le_of_tendsto (tG i z (hO.dense hz)).abs (eventually_mem_nhdsWithin.mono fun x hx => h.size x hx i)
  have h2 : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
  have h3 : M ≤ 2 / ε * M := by
    rw [show 2 / ε = 2 * (1 / ε) by ring]
    nlinarith
  refine ⟨G, ⟨fun z hz => ?_, der fun z hz => (jd z hz).1, der fun z hz => (jd z hz).2.1, der fun z hz => (jd z hz).2.2⟩, fun z hz i => (sz z hz i).trans h3, fun i _ z hz w hw => ?_⟩
  · haveI : (𝓝[O] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hO.dense hz)
    exact tendsto_nhds_unique (tG 0 z (hO.dense hz)) (hU z hz)
  · rcases lt_or_ge (dist z w) ε with hd | hd
    · haveI : (𝓝[O] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hO.dense hz)
      haveI : (𝓝[O] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hO.dense hw)
      have t1 : Tendsto (fun x : (ℝ × ℝ) × (ℝ × ℝ) => |smoothJet U i x.1 - smoothJet U i x.2|) (𝓝[O] z ×ˢ 𝓝[O] w) (𝓝 |G i z - G i w|) :=
        (((tG i z (hO.dense hz)).comp tendsto_fst).sub ((tG i w (hO.dense hw)).comp tendsto_snd)).abs
      have c : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) => M * dist x.1 x.2 ^ (α : ℝ) := continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const fun _ => .inr hα.le)
      have le : 𝓝[O] z ×ˢ 𝓝[O] w ≤ 𝓝 (z, w) := by rw [nhds_prod_eq]; exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
      have t2 := (c.tendsto (z, w)).mono_left le
      have dl : ∀ᶠ x : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝[O] z ×ˢ 𝓝[O] w, dist x.1 x.2 < ε := le ((continuous_fst.dist continuous_snd).continuousAt.eventually (gt_mem_nhds hd))
      refine (le_of_tendsto_of_tendsto t1 t2 ?_).trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg dist_nonneg _))
      filter_upwards [dl, prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with x hx hm
      exact h.close x.1 hm.1 x.2 hm.2 hx i
    · refine (abs_sub _ _).trans ?_
      have e1 : ε ≤ dist z w ^ (α : ℝ) := by
        refine le_trans ?_ (Real.rpow_le_rpow hε.le hd hα.le)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε1 hα1
      calc |G i z| + |G i w| ≤ 2 / ε * M * ε := by
            have := sz z hz i
            have := sz w hw i
            rw [show 2 / ε * M * ε = 2 * M by field_simp]
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 (by positivity)


end Steklov.Realization.Analytic

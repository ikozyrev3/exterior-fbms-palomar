module

public import SteklovLean.Realization.Finite.BoundaryVerticalStrip
public import SteklovLean.Realization.Finite.StackingChartRotation

@[expose] public section

noncomputable section
open Set Filter Metric Function Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A fixed physical inverse transports the entire family of Robin fields
with uniformly controlled native jets. The constant does not depend on
the mark, tangential derivative or size of the native jet bound. -/
theorem fixedAnnulus_verticalRobin_disk_holder {c α ρ η : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hα : 0 < α) (hα1 : α < 1)
    (hρ : 0 < ρ) (hη : 0 < η)
    (W : ℝ × ℝ → ℝ × ℝ) (hsmooth : ContDiffAt ℝ ∞ W 0)
    (hinv : ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) η,
      nativeBoundaryHorizontal c 0 (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1)) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ φ : Real.Angle,
      let U := Metric.closedBall (0:ℝ × ℝ) ρ ∩ {q | 0 ≤ q.1}
      ∀ (F : ℝ × ℝ → ℝ) (β B : ℝ), 0 < B → ContDiffOn ℝ 5 F U →
      (∀ q ∈ U, ∀ i ≤ 5, ‖iteratedFDerivWithin ℝ i F U q‖ ≤ B) →
      (fun w : ℝ × ℝ => F w-F 0-c*F 0*w.1-β*w.2)
        =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) →
      let P := fun x => nativeBoundaryVerticalDenom c φ.toReal (W x)*F (W x)
      let Q := fun z : ℂ => P (z.re,z.im)-(F 0+(c⁻¹*β)*z.im)
      ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*B*r^2 := by
  obtain ⟨ε,A,hε,hA,hV⟩ := smoothGerm_finite_jets_bound _
    (nativeBoundaryVerticalDenom_smooth hc hc1 0) 5
  obtain ⟨σ,M,hσ,hM,hW⟩ := smoothGerm_finite_jets_bound W hsmooth 4
  let δ := min (min η (σ/2)) (min (ε/8) (min (1/8) (ρ/4)))
  let J := max M 1
  let C₀ := 120*(32*A)*J^5
  have hJ : 1 ≤ J := le_max_right _ _
  have hC₀ : 0 < C₀ := by dsimp [C₀,J]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδρ : δ ≤ ρ/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδη : δ ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hδσ : δ < σ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _))
    (by linarith : σ/2 < σ)
  refine ⟨δ,(5+(1+Real.pi)*(4:ℝ)^(1-α))*(128*C₀),hδ,by positivity,?_⟩
  intro φ U
  let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {q | 0 ≤ q.1}
  let S := Metric.closedBall (0:ℝ × ℝ) (4*δ) ∩ {q | 0 ≤ q.1}
  let V := nativeBoundaryVerticalDenom c φ.toReal
  have ht : UniqueDiffOn ℝ T := nativeClosedHalfDisk_uniqueDiffOn hδ
  have hs : UniqueDiffOn ℝ S := nativeClosedHalfDisk_uniqueDiffOn (by positivity)
  have hu : UniqueDiffOn ℝ U :=
    nativeClosedHalfDisk_uniqueDiffOn hρ
  have hw (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall 0 δ) :
      nativeBoundaryHorizontal c φ.toReal (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧
      ContDiffAt ℝ 5 W x ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1) := by
    rw [nativeBoundaryHorizontal_rotate]
    obtain ⟨hp,hn,hs'⟩ := hinv x (closedBall_subset_closedBall hδη hx)
    exact ⟨hp,hn,(hW x (closedBall_subset_ball hδσ hx)).1,hs'⟩
  intro F β B hB hF hFb hjet P Q
  let G := fun q => V q * F q
  let C := 120*(32*A*B)*J^5
  have hC : 0 < C := by unfold C J; positivity
  have hwt : ContDiffOn ℝ 5 W T := fun x hx => (hw x hx.1).2.2.1.contDiffWithinAt
  have hm : MapsTo W T S := by
    intro x hx
    refine ⟨?_,(hw x hx.1).2.2.2.mpr hx.2⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hw x hx.1).2.1.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1) (by norm_num))
  have hq (q : ℝ × ℝ) (hq : q ∈ S) : ‖q‖ ≤ 4*δ := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hq.1
  have hv (q : ℝ × ℝ) (h : q ∈ S) :
      ContDiffAt ℝ 6 V q ∧ ∀ j ≤ 6, ‖iteratedFDeriv ℝ j V q‖ ≤ A := by
    unfold V
    rw [nativeBoundaryVerticalDenom_rotate]
    apply hV
    rw [Metric.mem_ball,dist_zero_right]
    have : δ ≤ ε/8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hq q h]
  have hvs : ContDiffOn ℝ 5 V S := fun q h => ((hv q h).1.of_le (by norm_num)).contDiffWithinAt
  have hsub : S ⊆ U := by
    intro q h
    exact ⟨closedBall_subset_closedBall (by linarith : 4*δ ≤ ρ) h.1,h.2⟩
  have hfs := hF.mono hsub
  have hg : ContDiffOn ℝ 5 G S := hvs.mul hfs
  have hb (q : ℝ × ℝ) (h : q ∈ S) (j : ℕ) (hj : j ≤ 5) :
      ‖iteratedFDerivWithin ℝ j G S q‖ ≤ 32*A*B := by
    have hh := weighted_jet_mul_le S hs 5 hvs hfs zero_le_one hj h
    simp only [one_pow,one_mul] at hh
    apply hh.trans
    calc
      _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*A*B := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hvb : ‖iteratedFDerivWithin ℝ i V S q‖ ≤ A := by
          rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((hv q h).1.of_le (by exact_mod_cast (show i ≤ 5+1 by omega))) h]
          exact (hv q h).2 i (by omega)
        have hfb : ‖iteratedFDerivWithin ℝ (j-i) F S q‖ ≤ B := by
          rw [iteratedFDerivWithin_subset hsub hs hu (hF.of_le (by exact_mod_cast (show j-i ≤ 5 by omega))) h]
          exact hFb q (hsub h) _ (by omega)
        gcongr
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Finset.sum_mul]
        have he : (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)) = (2:ℝ)^j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [he]
        have h2 : (2:ℝ)^j ≤ 32 := by
          exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans (by norm_num)
        gcongr
  have hp := hg.comp hwt hm
  have hpb (x : ℝ × ℝ) (hx : x ∈ T) (j : ℕ) (hj : j ≤ 5) :
      ‖iteratedFDerivWithin ℝ j (G ∘ W) T x‖ ≤ C := by
    have hmap (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
        ‖iteratedFDerivWithin ℝ i W T x‖ ≤ J^i := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv ht ((hw x hx.1).2.2.1.of_le
        (by exact_mod_cast hij.trans hj)) hx]
      exact ((hW x (closedBall_subset_ball hδσ hx.1)).2 i (hij.trans hj)).trans
        ((le_max_left M 1).trans (le_self_pow₀ hJ (by omega)))
    have hh := norm_iteratedFDerivWithin_comp_le hg hwt (by exact_mod_cast hj : (j:ℕ∞ω) ≤ 5)
      hs ht hm hx (fun i hi => hb _ (hm hx) i (hi.trans hj)) hmap
    have hfac : (j.factorial:ℝ) ≤ 120 := by exact_mod_cast Nat.factorial_le hj
    apply hh.trans
    dsimp [C]
    gcongr
  have hj := verticalRobin_physical_center hc hc1 hδ φ.toReal W hw F β hjet
  change P 0 = F 0 ∧ fderivWithin ℝ P T 0 = (c⁻¹*β) • ContinuousLinearMap.snd ℝ ℝ ℝ at hj
  have hh := closedHalfDisk_centered_weighted_jets hδ hC.le P hp hpb
  intro r hr hrδ
  have ha := closedHalfDisk_weightedJets_complex_holder hδ hC hα hα1 _ hh.1 hh.2 r hr
    (lt_min hrδ (by linarith))
  have he : (5+(1+Real.pi)*(4:ℝ)^(1-α))*(128*C) =
      (5+(1+Real.pi)*(4:ℝ)^(1-α))*(128*C₀)*B := by unfold C C₀; ring
  rw [he] at ha
  unfold T at hj
  rw [hj.1,hj.2] at ha
  exact ha


end SteklovLean.Realization.Finite

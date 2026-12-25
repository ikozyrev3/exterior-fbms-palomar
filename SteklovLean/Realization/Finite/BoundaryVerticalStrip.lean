module

public import SteklovLean.Realization.Finite.BoundaryCubicSeventhUniformPhysical
public import SteklovLean.Realization.Finite.BoundaryPhysicalPoissonChain
public import SteklovLean.Realization.Finite.BoundaryVerticalModeWeight
public import SteklovLean.Realization.Finite.ClosedHalfDiskUniformHolder

@[expose] public section

noncomputable section
open Set Filter Metric Function Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The physical derivative of a vertically normalized Robin field has
only the tangential component, with the scale of the inverse chart. -/
theorem verticalRobin_physical_center {c δ : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hδ : 0 < δ) (θ : ℝ) (W : ℝ × ℝ → ℝ × ℝ)
    (hw : ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ,
      nativeBoundaryHorizontal c θ (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧
      ContDiffAt ℝ 5 W x ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1))
    (F : ℝ × ℝ → ℝ) (β : ℝ)
    (hF : (fun w : ℝ × ℝ => F w-F 0-c*F 0*w.1-β*w.2)
      =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
        (fun w => (1+|Real.log ‖w‖|)*‖w‖^2)) :
    let P := fun x => nativeBoundaryVerticalDenom c θ (W x)*F (W x)
    let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
    P 0 = F 0 ∧ fderivWithin ℝ P T 0 = (c⁻¹*β) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  intro P T
  have hz : (0:ℝ × ℝ) ∈ T := by simp [T,hδ.le]
  have h0 : W 0 = 0 := norm_le_zero_iff.mp (by simpa using (hw 0 hz.1).2.1)
  let g := fun y : (ℝ × ℝ) × (ℝ × ℝ) => W y.2 + (Real.artanh c,θ)
  have he : nativeBoundaryPhysicalInverse c θ g = W := by
    funext x
    simp [nativeBoundaryPhysicalInverse,g]
  have hW : HasFDerivAt W (c⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    rw [← he]
    apply nativeBoundaryPhysicalInverse_hasFDerivAt_center hc hc1
    · rw [he]; exact (hw 0 hz.1).2.2.1.of_le (by norm_num)
    · rw [he]; exact h0
    · rw [he]
      filter_upwards [Metric.closedBall_mem_nhds (0:ℝ × ℝ) hδ] with x hx
      exact (hw x hx).1
  let G := fun q => nativeBoundaryVerticalDenom c θ q*F q
  have hg0 : G 0 = F 0 := by simp [G,(nativeBoundaryVerticalDenom_jet hc hc1 θ).2.1]
  have hg : HasFDerivWithinAt G (β • ContinuousLinearMap.snd ℝ ℝ ℝ)
      {w : ℝ × ℝ | 0 ≤ w.1} (W 0) := by
    rw [h0]
    have he' : (fun w : ℝ × ℝ => G w-G 0-0*w.1-β*w.2)
        =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)]
          (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) := by
      rw [hg0]
      simpa only [G,zero_mul,sub_zero] using nativeBoundaryVerticalDenom_mul_robin_expansion hc hc1 θ hF
    simpa using halfChart_hasFDerivWithinAt_of_quadratic_log he'
  have hm : MapsTo W T {w : ℝ × ℝ | 0 ≤ w.1} := fun x hx => (hw x hx.1).2.2.2.mpr hx.2
  refine ⟨by change G (W 0) = _; rw [h0,hg0],?_⟩
  change fderivWithin ℝ (G ∘ W) T 0 = _
  rw [(hg.comp 0 hW.hasFDerivWithinAt hm).fderivWithin (nativeClosedHalfDisk_uniqueDiffOn hδ 0 hz)]
  apply ContinuousLinearMap.ext
  intro x
  simp [smul_eq_mul]
  ring

/-- A vertically normalized Robin field on the native half-disk has a
quadratic scaled remainder on physical half-annuli. The half-disk jet bound
may vary with the data while the chart and constant stay fixed. -/
theorem criticalBranch_verticalRobin_disk_holder {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let U := Metric.closedBall (0:ℝ × ℝ) ρ ∩ {q | 0 ≤ q.1}
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) ∧
      ∀ (F : ℝ × ℝ → ℝ) (β B : ℝ), 0 < B → ContDiffOn ℝ 5 F U →
      (∀ q ∈ U, ∀ i ≤ 5, ‖iteratedFDerivWithin ℝ i F U q‖ ≤ B) →
      (fun w : ℝ × ℝ => F w-F 0-c*F 0*w.1-β*w.2)
        =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) →
      let P := fun x => nativeBoundaryVerticalDenom c φ.toReal (W x)*F (W x)
      let Q := fun z : ℂ => P (z.re,z.im)-(F 0+(c⁻¹*β)*z.im)
      ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*B*r^2 := by
  obtain ⟨ε,A,hε,hA,hV⟩ := verticalModeWeight_uniform_through (fun _ _ => 1) contDiff_const 5
  obtain ⟨R,η,M,hR,hη,hM,hW⟩ := criticalBranch_physical_inverse_uniform_halfDisk_jets 5
  let δ := min η (min (ε/8) (min (1/8) (ρ/4)))
  let J := max M 1
  let C₀ := 120*(32*A)*J^5
  have hJ : 1 ≤ J := le_max_right _ _
  have hC₀ : 0 < C₀ := by dsimp [C₀,J]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1/8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδρ : δ ≤ ρ/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨R,δ,(5+(1+Real.pi)*(4:ℝ)^(1-α))*(128*C₀),hR,hδ,by positivity,?_⟩
  intro d hd hdhalf φ c H D W U
  let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {q | 0 ≤ q.1}
  let S := Metric.closedBall (0:ℝ × ℝ) (4*δ) ∩ {q | 0 ≤ q.1}
  let V := nativeBoundaryVerticalDenom c φ.toReal
  have ht : UniqueDiffOn ℝ T := nativeClosedHalfDisk_uniqueDiffOn hδ
  have hs : UniqueDiffOn ℝ S := nativeClosedHalfDisk_uniqueDiffOn (by positivity)
  have hu : UniqueDiffOn ℝ U :=
    nativeClosedHalfDisk_uniqueDiffOn hρ
  have hw (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall 0 δ) :=
    hW d hd hdhalf φ x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
  refine ⟨fun x hx => ⟨(hw x hx).1,(hw x hx).2.2.2.2.1⟩,?_⟩
  intro F β B hB hF hFb hjet P Q
  let G := fun q => V q * F q
  let C := 120*(32*A*B)*J^5
  have hC : 0 < C := by unfold C J; positivity
  have hwt : ContDiffOn ℝ 5 W T := fun x hx => (hw x hx.1).2.1.contDiffWithinAt
  have hm : MapsTo W T S := by
    intro x hx
    refine ⟨?_,(hw x hx.1).2.2.1.mpr hx.2⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hw x hx.1).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1) (by norm_num))
  have hq (q : ℝ × ℝ) (hq : q ∈ S) : ‖q‖ ≤ 4*δ := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hq.1
  have hve : verticalModeWeight (fun _ _ => 1) d φ = V := by
    funext q
    simp [verticalModeWeight,V,c]
  have hv (q : ℝ × ℝ) (h : q ∈ S) := hV q (by
    rw [Metric.mem_ball,dist_zero_right]
    have : δ ≤ ε/8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hq q h]) d hd hdhalf φ
  simp only [hve] at hv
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
      rw [iteratedFDerivWithin_eq_iteratedFDeriv ht ((hw x hx.1).2.1.of_le
        (by exact_mod_cast hij.trans hj)) hx]
      exact ((hw x hx.1).2.2.2.2.2 i (hij.trans hj)).trans
        ((le_max_left M 1).trans (le_self_pow₀ hJ (by omega)))
    have hh := norm_iteratedFDerivWithin_comp_le hg hwt (by exact_mod_cast hj : (j:ℕ∞ω) ≤ 5)
      hs ht hm hx (fun i hi => hb _ (hm hx) i (hi.trans hj)) hmap
    have hfac : (j.factorial:ℝ) ≤ 120 := by exact_mod_cast Nat.factorial_le hj
    apply hh.trans
    dsimp [C]
    gcongr
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hj := verticalRobin_physical_center hc.1 hc.2 hδ φ.toReal W
    (fun x hx => ⟨(hw x hx).1,(hw x hx).2.2.2.2.1,(hw x hx).2.1,(hw x hx).2.2.1⟩) F β hjet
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


/-- A vertically normalized Robin field on the native strip has a
quadratic scaled remainder on physical half-annuli. The strip jet bound
may vary with the data while the chart and constant stay fixed. -/
theorem criticalBranch_verticalRobin_strip_holder {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let U := Icc (0:ℝ) (1/2) ×ˢ (univ : Set ℝ)
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖) ∧
      ∀ (F : ℝ × ℝ → ℝ) (β B : ℝ), 0 < B → ContDiffOn ℝ 5 F U →
      (∀ q ∈ U, ∀ i ≤ 5, ‖iteratedFDerivWithin ℝ i F U q‖ ≤ B) →
      (fun w : ℝ × ℝ => F w-F 0-c*F 0*w.1-β*w.2)
        =O[𝓝[{w : ℝ × ℝ | 0 ≤ w.1}] (0,0)] (fun w => (1+|Real.log ‖w‖|)*‖w‖^2) →
      let P := fun x => nativeBoundaryVerticalDenom c φ.toReal (W x)*F (W x)
      let Q := fun z : ℂ => P (z.re,z.im)-(F 0+(c⁻¹*β)*z.im)
      ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*B*r^2 := by
  obtain ⟨R,δ,K,hR,hδ,hK,h⟩ := criticalBranch_verticalRobin_disk_holder hα hα1
    (by norm_num : (0:ℝ) < 1/2)
  refine ⟨R,δ,K,hR,hδ,hK,?_⟩
  intro d hd hd' φ c H D W U
  obtain ⟨hW,hest⟩ := h d hd hd' φ
  refine ⟨hW,?_⟩
  intro F β B hB hF hb
  let S := Metric.closedBall (0:ℝ × ℝ) (1/2) ∩ {q | 0 ≤ q.1}
  have hsub : S ⊆ U := by
    intro q hq
    have hn : ‖q‖ ≤ 1/2 := by simpa [Metric.mem_closedBall] using hq.1
    have h1 : q.1 ≤ ‖q‖ := (le_abs_self _).trans (by simpa using norm_fst_le q)
    exact ⟨⟨hq.2,h1.trans hn⟩,mem_univ _⟩
  have hs : UniqueDiffOn ℝ S := nativeClosedHalfDisk_uniqueDiffOn (by norm_num)
  have hu : UniqueDiffOn ℝ U :=
    (uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1/2)).prod uniqueDiffOn_univ
  apply hest F β B hB (hF.mono hsub)
  intro q hq i hi
  rw [iteratedFDerivWithin_subset hsub hs hu (hF.of_le (by exact_mod_cast hi)) hq]
  exact hb q (hsub hq) i hi


end SteklovLean.Realization.Finite

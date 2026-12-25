module

public import SteklovLean.Realization.Finite.BoundaryCubicSeventhJointJets
public import SteklovLean.Realization.Finite.BoundaryCubicSeventhUniformPhysical
public import SteklovLean.Realization.Finite.BoundaryVerticalModeWeight
public import SteklovLean.Realization.Finite.ClosedHalfDiskUniformHolder

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Center the entire vertical product after physical pullback, including
the derivative of the spherical denominator and of the radial coefficient. -/
theorem verticalModeWeight_regular_centered_holder
    (a : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => a y.1 y.2))
    (F : ℝ → ℝ × ℝ → ℝ) {B : ℝ} (hB : 0 < B)
    (hF : ∀ c : ℝ, 1/2 ≤ c → c < 1 →
      let U := {q : ℝ × ℝ | 0 ≤ q.1}
      ContDiffOn ℝ 5 (F c) U ∧ ∀ q ∈ U, ‖q‖ ≤ 1 → ∀ i ≤ 5,
        ‖iteratedFDerivWithin ℝ i (F c) U q‖ ≤ B)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let P := fun x => verticalModeWeight a d φ (W x) * F c (W x)
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      let L := fderivWithin ℝ P T 0
      let Q := fun z : ℂ => P (z.re,z.im)-(P 0+L (z.re,z.im))
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧
        ContDiffAt ℝ 5 W x ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1)) ∧
      ContDiffOn ℝ 5 P T ∧ ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*r^2 := by
  obtain ⟨ε,A,hε,hA,hV⟩ := verticalModeWeight_uniform_through a ha 5
  obtain ⟨R,η,M,hR,hη,hM,hW⟩ := criticalBranch_physical_inverse_uniform_halfDisk_jets 5
  let δ := min η (min (ε/8) (1/8))
  let J := max M 1
  let C := 120*(32*A*B)*J^5
  have hJ : 1 ≤ J := le_max_right _ _
  have hC : 0 < C := by dsimp [C,J]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1/8 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,δ,(5+(1+Real.pi)*(4:ℝ)^(1-α))*(128*C),hR,hδ,by positivity,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
  let U := {q : ℝ × ℝ | 0 ≤ q.1}
  let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ U
  let S := Metric.closedBall (0:ℝ × ℝ) (4*δ) ∩ U
  let V := verticalModeWeight a d φ
  let G := fun q => V q * F c q
  have ht : UniqueDiffOn ℝ T := nativeClosedHalfDisk_uniqueDiffOn hδ
  have hs : UniqueDiffOn ℝ S := nativeClosedHalfDisk_uniqueDiffOn (by positivity)
  have hu : UniqueDiffOn ℝ U := by
    have he : U = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change 0 ≤ q.1 ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  have hw (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall 0 δ) :=
    hW d hd hdhalf φ x (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)
  have hwt : ContDiffOn ℝ 5 W T := fun x hx => (hw x hx.1).2.1.contDiffWithinAt
  have hm : MapsTo W T S := by
    intro x hx
    refine ⟨?_,(hw x hx.1).2.2.1.mpr hx.2⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hw x hx.1).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall,dist_zero_right] using hx.1) (by norm_num))
  have hq (q : ℝ × ℝ) (hq : q ∈ S) : ‖q‖ ≤ 4*δ := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hq.1
  have hv (q : ℝ × ℝ) (h : q ∈ S) := hV q (by
    rw [Metric.mem_ball,dist_zero_right]
    have : δ ≤ ε/8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [hq q h]) d hd hdhalf φ
  have hvs : ContDiffOn ℝ 5 V S := fun q h => ((hv q h).1.of_le (by norm_num)).contDiffWithinAt
  have hf := hF c (realizationCriticalParameter_ge_half hdhalf)
    (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hsub : S ⊆ U := inter_subset_right
  have hfs := hf.1.mono hsub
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
        have hfb : ‖iteratedFDerivWithin ℝ (j-i) (F c) S q‖ ≤ B := by
          rw [iteratedFDerivWithin_subset hsub hs hu (hf.1.of_le (by exact_mod_cast (show j-i ≤ 5 by omega))) h]
          exact hf.2 q h.2 (by linarith [hq q h]) _ (by omega)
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
  refine ⟨fun x hx => ⟨(hw x hx).1,(hw x hx).2.2.2.2.1,
    (hw x hx).2.1,(hw x hx).2.2.1⟩,hp,?_⟩
  have hh := closedHalfDisk_centered_weighted_jets hδ hC.le (G ∘ W) hp hpb
  intro r hr hrδ
  exact closedHalfDisk_weightedJets_complex_holder hδ hC hα hα1 _ hh.1 hh.2 r hr
    (lt_min hrδ (by linarith))

/-- Uniform bound for the seventh residual with its actual spherical
multiplier, centered by the physical within-derivative of the product. -/
theorem criticalBranch_verticalSeventh_centered_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let P := fun x => nativeBoundaryVerticalDenom c φ.toReal (W x) *
        boundaryPoleCubicSeventhResidual c (W x).1 (W x).2
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      let L := fderivWithin ℝ P T 0
      let Q := fun z : ℂ => P (z.re,z.im)-(P 0+L (z.re,z.im))
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧
        ContDiffAt ℝ 5 W x ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1)) ∧
      ContDiffOn ℝ 5 P T ∧ ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*r^2 := by
  classical
  have hbound (i : Fin 6) : ∃ B : ℝ, 0 < B ∧ ∀ c : ℝ, 1/2 ≤ c → c < 1 →
      ∀ q : ℝ × ℝ, 0 ≤ q.1 → ‖iteratedFDerivWithin ℝ (i:ℕ)
        (fun y : ℝ × ℝ => boundaryPoleCubicSeventhResidual c y.1 y.2)
        {x | 0 ≤ x.1} q‖ ≤ B :=
    boundaryPoleCubicSeventhResidual_closed_frechet_jet_uniform_bound i (by omega)
  choose B hB hBi using hbound
  let A := (∑ i : Fin 6, B i)+1
  have hA : 0 < A := by
    have hh : 0 ≤ ∑ i : Fin 6, B i := Finset.sum_nonneg (fun i _ => (hB i).le)
    dsimp [A]
    linarith
  let F := fun c (q : ℝ × ℝ) => boundaryPoleCubicSeventhResidual c q.1 q.2
  have hF (c : ℝ) (hc : 1/2 ≤ c) (hc1 : c < 1) :
      let U := {q : ℝ × ℝ | 0 ≤ q.1}
      ContDiffOn ℝ 5 (F c) U ∧ ∀ q ∈ U, ‖q‖ ≤ 1 → ∀ i ≤ 5,
        ‖iteratedFDerivWithin ℝ i (F c) U q‖ ≤ A := by
    refine ⟨boundaryPoleCubicSeventhResidual_closed_contDiffOn_five hc hc1,?_⟩
    intro q hq _ j hj
    let i : Fin 6 := ⟨j,by omega⟩
    have hi : B i ≤ ∑ l : Fin 6, B l :=
      Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ i)
    exact (hBi i c hc hc1 q hq).trans (hi.trans (by dsimp [A]; linarith))
  simpa only [verticalModeWeight,mul_one,F] using
    verticalModeWeight_regular_centered_holder (fun _ _ => 1) contDiff_const F hA hF hα hα1

/-- In particular this controls the smooth correction from the native
affine jet of a principal Fourier mode after vertical multiplication. -/
theorem verticalModeWeight_smooth_centered_holder
    (a : ℝ → ℝ → ℝ) (ha : ContDiff ℝ ∞ (fun y : ℝ × ℝ => a y.1 y.2))
    (F : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 5 F)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ R δ K : ℝ, 0 < R ∧ 0 < δ ∧ 0 < K ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 R) (c⁻¹ • x)
      let P := fun x => verticalModeWeight a d φ (W x) * F (W x)
      let T := Metric.closedBall (0:ℝ × ℝ) δ ∩ {x | 0 ≤ x.1}
      let L := fderivWithin ℝ P T 0
      let Q := fun z : ℂ => P (z.re,z.im)-(P 0+L (z.re,z.im))
      (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ, H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧
        ContDiffAt ℝ 5 W x ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1)) ∧
      ContDiffOn ℝ 5 P T ∧ ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ K*r^2 := by
  classical
  have hbound (i : Fin 6) : ∃ B : ℝ, 0 < B ∧ ∀ q : ℝ × ℝ, ‖q‖ ≤ 1 →
      ‖iteratedFDeriv ℝ (i:ℕ) F q‖ ≤ B := by
    have hi : (i:ℕ) ≤ 5 := by omega
    have hcont := (hf.continuous_iteratedFDeriv (by exact_mod_cast hi : ((i:ℕ):ℕ∞ω) ≤ 5)).norm
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℝ × ℝ) 1).bddAbove_image hcont.continuousOn
    refine ⟨max M 1,by positivity,?_⟩
    intro q hq
    exact (hM (mem_image_of_mem _ (show q ∈ Metric.closedBall (0:ℝ × ℝ) 1 by
      simpa [Metric.mem_closedBall,dist_zero_right] using hq))).trans (le_max_left _ _)
  choose B hB hBi using hbound
  let A := (∑ i : Fin 6, B i)+1
  have hA : 0 < A := by
    have hh : 0 ≤ ∑ i : Fin 6, B i := Finset.sum_nonneg (fun i _ => (hB i).le)
    dsimp [A]
    linarith
  apply verticalModeWeight_regular_centered_holder a ha (fun _ => F) hA _ hα hα1
  intro c _ _ U
  refine ⟨hf.contDiffOn,?_⟩
  intro q hq hq1 j hj
  have hu : UniqueDiffOn ℝ U := by
    have he : U = (Ici (0:ℝ)).prod (univ : Set ℝ) := by
      ext q
      change 0 ≤ q.1 ↔ (0 ≤ q.1 ∧ True)
      simp
    rw [he]
    exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.contDiffAt.of_le (by exact_mod_cast hj)) hq]
  let i : Fin 6 := ⟨j,by omega⟩
  have hi : B i ≤ ∑ l : Fin 6, B l :=
    Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ i)
  exact (hBi i q hq1).trans (hi.trans (by dsimp [A]; linarith))


end SteklovLean.Realization.Finite

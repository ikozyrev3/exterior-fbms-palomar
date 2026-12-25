module

public import SteklovLean.Realization.Finite.BoundaryAtInteriorHeightRate
public import SteklovLean.Realization.Finite.CriticalHeightErrorDecomposition
public import SteklovLean.Realization.Finite.CriticalPhysicalLogRadius
public import SteklovLean.Realization.Finite.DoublingInputChart
public import SteklovLean.Realization.Finite.InteriorInteractionFiniteRate
public import SteklovLean.Realization.Finite.InteriorSelfHeightJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The COMPLETE original full height residual has the precise source rate
on compact separated coordinate configurations with bounded original parameters.
Every component is estimated from its original field, not assumed small. -/
theorem criticalFullHeightResidual_compact_source_rate
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, Function.Injective (doublingComplexPoint y))
    {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W)
    {L : Set ℝ} (hL : IsCompact L) (hpos : ∀ w ∈ L, 0 < w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ y ∈ K,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      (∀ i, |doublingOffset y i| ≤ M) →
      (∀ i, |doublingFullWeight y i| ≤ W) → (∀ j, |doublingBoundaryWeight y j| ≤ W) →
      |doublingBackground y| ≤ W → (∀ i, doublingFullWeight y i ∈ L) →
      ∀ i : I, |finiteDoublingFullHeightResidual (doublingVarsigma y) d
        (criticalFiniteDoublingData d y hdom) i-limitingDoublingFullHeight y i| ≤ C*d*Real.log (1/d) := by
  obtain ⟨F,hF,hbackground⟩ := upsilon_critical_height_uniform_source_rate hM
  obtain ⟨P,hP,hboundary⟩ := criticalBoundaryAtInterior_finite_sum_height_linear_rate (J := J) hM hW
  obtain ⟨N,hN,hinterior⟩ := criticalInteriorInteractions_finite_sum_linear_rate hK hsep hW
  obtain ⟨G,hG,hlogarithm⟩ := criticalPhysicalMatchingLog_uniform_source_rate hM hL hpos
  have hself := criticalInteriorSelfHeight_native_linear_rate (isCompact_Icc : IsCompact (Icc (-M) M))
  refine ⟨W*F+P+N+W+G,by positivity,?_⟩
  have hlog : ∀ᶠ d : ℝ in 𝓝[>] 0, 1 ≤ Real.log (1/d) := by
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with d hd
    rw [one_div,Real.log_inv]
    linarith
  filter_upwards [hbackground,hboundary,hinterior,hlogarithm,hself,hlog,self_mem_nhdsWithin]
      with d hbg hbd hint hlg hselfd hLd hdpos
  intro y hy hdom hoff hfw hbw hback hweights i
  have hd : 0 < d := hdpos
  let A := criticalFiniteDoublingData d y hdom
  let q := (A.fullPole i).1
  let a := doublingBackground y*(upsilon (realizationCriticalParameter d)
    (realizationCriticalHeight d+doublingOffset y i)-2*realizationCriticalParameter 0)
  let b := ∑ j, doublingBoundaryWeight y j*
    (d*boundaryCylinderPoleFieldExtension (realizationCriticalParameter d) (A.boundaryAngle j) q-1/2)
  let c := ∑ k ∈ Finset.univ.erase i, doublingFullWeight y k*
    (d*interiorCylinderPoleFieldExtension (realizationCriticalParameter d) (A.fullPole k) q)
  let e := doublingFullWeight y i*(d*interiorCylinderPoleRegularPart (realizationCriticalParameter d) (A.fullPole i) q)
  let f := d*doublingFullWeight y i*Real.log (2*annulusRadius (realizationCriticalParameter d)
    (realizationCriticalHeight d+doublingOffset y i)/doublingFullWeight y i)
  have ha : |a| ≤ W*(F*d*Real.log (1/d)) := by
    dsimp [a]
    rw [abs_mul]
    exact mul_le_mul hback (hbg _ (hoff i)) (abs_nonneg _) hW
  have hb : |b| ≤ P*d := by
    have hp : |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ M := by
      change |realizationCriticalHeight d+doublingOffset y i-realizationCriticalHeight d| ≤ M
      simpa only [add_sub_cancel_left] using hoff i
    exact hbd (A.fullPole i) hp A.boundaryAngle (doublingBoundaryWeight y) hbw
  have hc : |c| ≤ N*d := hint y hy hdom hfw i
  have he : |e| ≤ W*d := by
    have hx : doublingOffset y i ∈ Icc (-M) M := abs_le.mp (hoff i)
    have hs := hselfd (doublingOffset y i) hx (A.fullPole i) rfl
    dsimp [e]
    rw [abs_mul]
    exact mul_le_mul (hfw i) hs (abs_nonneg _) hW
  have hf : |f| ≤ G*d*Real.log (1/d) := hlg _ (hoff i) _ (hweights i)
  have htriangle : |a+b+c+e-f| ≤ |a|+|b|+|c|+|e|+|f| := by
    calc
      _ ≤ |a+b+c+e|+|f| := abs_sub _ _
      _ ≤ (|a+b+c|+|e|)+|f| := by linarith [abs_add_le (a+b+c) e]
      _ ≤ ((|a+b|+|c|)+|e|)+|f| := by linarith [abs_add_le (a+b) c]
      _ ≤ _ := by linarith [abs_add_le a b]
  have hscale : (P+N+W)*d ≤ (P+N+W)*d*Real.log (1/d) := by
    have hh : 0 ≤ (P+N+W)*d := by positivity
    nlinarith
  rw [criticalFullHeight_error_decomposition hd.ne']
  change |a+b+c+e-f| ≤ _
  nlinarith

/-- A finite continuous family has a common bound on any compact domain. -/
theorem finiteRealParameters_compact_bounded {X T : Type*} [TopologicalSpace X]
    [Fintype T] {K : Set X} (hK : IsCompact K) (f : T → X → ℝ)
    (hf : ∀ t, ContinuousOn (f t) K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ∀ t, |f t y| ≤ B := by
  classical
  have hb : ∀ t, ∃ b : ℝ, ∀ y ∈ K, |f t y| ≤ b := by
    intro t
    obtain ⟨b,hb⟩ := hK.bddAbove_image (hf t).abs
    exact ⟨b,fun y hy => hb (mem_image_of_mem _ hy)⟩
  choose b hb using hb
  refine ⟨∑ t, max (b t) 0,Finset.sum_nonneg (fun t _ => le_max_right _ _),?_⟩
  intro y hy t
  exact (hb t y hy).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (f := fun t => max (b t) 0) (fun t _ => le_max_right _ _) (Finset.mem_univ t)))

/-- Compactness and ORIGINAL positive separated data alone supply every
bound needed for the complete full-height source rate. -/
theorem criticalFullHeightResidual_compact_positive_source_rate
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {K : Set (FiniteDoublingCoordinates I J)} (hK : IsCompact K)
    (hsep : ∀ y ∈ K, Function.Injective (doublingComplexPoint y))
    (hpos : ∀ y ∈ K, ∀ i, 0 < doublingFullWeight y i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ y ∈ K,
      ∀ hdom : ∀ i, Real.artanh (realizationCriticalParameter d) <
        realizationCriticalHeight d+doublingOffset y i,
      ∀ i : I, |finiteDoublingFullHeightResidual (doublingVarsigma y) d
        (criticalFiniteDoublingData d y hdom) i-limitingDoublingFullHeight y i| ≤ C*d*Real.log (1/d) := by
  obtain ⟨M,hM,hoff⟩ := finiteRealParameters_compact_bounded hK
    (fun i y => doublingOffset y i) (by intro i; unfold doublingOffset; fun_prop)
  obtain ⟨F,hF,hfull⟩ := finiteRealParameters_compact_bounded hK
    (fun i y => doublingFullWeight y i) (by intro i; unfold doublingFullWeight; fun_prop)
  obtain ⟨B,hB,hboundary⟩ := finiteRealParameters_compact_bounded hK
    (fun j y => doublingBoundaryWeight y j) (by intro j; unfold doublingBoundaryWeight; fun_prop)
  have hc : Continuous (doublingBackground (I := I) (J := J)) := by unfold doublingBackground; fun_prop
  obtain ⟨D,hD⟩ := hK.bddAbove_image hc.continuousOn.abs
  let L := ⋃ i : I, (fun y : FiniteDoublingCoordinates I J => doublingFullWeight y i) '' K
  have hL : IsCompact L := isCompact_iUnion (fun i => hK.image (by unfold doublingFullWeight; fun_prop))
  have hLpos : ∀ w ∈ L, 0 < w := by
    intro w hw
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hw
    exact hpos y hy i
  have hW : 0 ≤ F+B+max D 0 := by positivity
  obtain ⟨C,hC,hbound⟩ := criticalFullHeightResidual_compact_source_rate hK hsep hM hW hL hLpos
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd
  intro y hy hdom i
  apply hd y hy hdom (hoff y hy)
  · intro k; exact (hfull y hy k).trans (by linarith [le_max_right D 0])
  · intro j; exact (hboundary y hy j).trans (by linarith [le_max_right D 0])
  · exact (hD (mem_image_of_mem _ hy)).trans (by linarith [le_max_left D 0])
  · intro k; exact mem_iUnion.mpr ⟨k,mem_image_of_mem _ hy⟩

/-- On a FIXED positive-radius closed ball in the original constrained
chart, the actual full-height output of M_d has the precise source rate.
All actual moving-carrier admissibility is concluded simultaneously. -/
theorem polygonDoublingFullHeight_fixed_ball_source_rate (gamma b : ℕ)
    [NeZero gamma] [NeZero b] :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ v : DoublingInputVariations gamma b, ‖v‖ ≤ r →
        ∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b v ∧
          ∀ i : EvenReflectionIndex gamma,
            |(criticalDoublingResidualMap d z).1 i-
              (limitingDoublingResidualMap gamma b (polygonDoublingInputChart gamma b v)).1 i| ≤
                C*d*Real.log (1/d) := by
  obtain ⟨r,hr,hball⟩ := polygonDoublingInputChart_admissible_closedBall gamma b
  let K := polygonDoublingInputChart gamma b '' Metric.closedBall (0 : DoublingInputVariations gamma b) r
  have hK : IsCompact K := (isCompact_closedBall (0 : DoublingInputVariations gamma b) r).image
    (polygonDoublingInputChart_continuous gamma b)
  have hdata : ∀ y ∈ K, DoublingCoordinatesAdmissible y := by
    rintro y ⟨v,hv,rfl⟩
    apply hball v
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  obtain ⟨C,hC,hbound⟩ := criticalFullHeightResidual_compact_positive_source_rate hK
    (fun y hy => (hdata y hy).2.2.2.1) (fun y hy => (hdata y hy).1.1)
  refine ⟨r,C,hr,hC,?_⟩
  filter_upwards [hbound,admissibleCriticalDoublingCoordinates_eventually hK hdata] with d hd hcarrier
  intro v hv
  have hvK : polygonDoublingInputChart gamma b v ∈ K :=
    ⟨v,by simpa only [Metric.mem_closedBall,dist_zero_right] using hv,rfl⟩
  obtain ⟨z,hz⟩ := hcarrier _ hvK
  refine ⟨z,hz,?_⟩
  have hzK : z.1 ∈ K := by rw [hz]; exact hvK
  intro i
  rw [← hz]
  exact hd z.1 hzK z.2.2.2 i.1

end SteklovLean.Realization.Finite



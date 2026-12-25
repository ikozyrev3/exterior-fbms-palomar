module

public import SteklovLean.Realization.Finite.DoublingCoordinateAsymptotics
public import SteklovLean.Realization.Finite.DoublingResidualReflection
public import SteklovLean.Realization.Finite.PhysicalWaistJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- An actual affine coordinate map transfers smooth-germ jet estimates;
only its zero-order jet contributes the affine constant. -/
theorem norm_iteratedFDeriv_affine_comp_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (c : G) {g : E → F} {x : E}
    (hg : ContDiffAt ℝ ∞ g x) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => c + L (g y)) x‖ ≤
      ‖c‖ + ‖L‖ * ‖iteratedFDeriv ℝ n g x‖ := by
  by_cases hn : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero]
    exact (norm_add_le c (L (g x))).trans (add_le_add (le_refl _) (L.le_opNorm (g x)))
  · have hL := L.contDiff.contDiffAt.comp x hg
    have heq : (fun y => c + L (g y)) = (fun _ : E => c) + L ∘ g := rfl
    have hc : ContDiffAt ℝ n (fun _ : E => c) x := contDiffAt_const
    have hLn : ContDiffAt ℝ n (L ∘ g) x := hL.of_le (by simp)
    rw [heq,iteratedFDeriv_add_apply hc hLn,
      iteratedFDeriv_const_of_ne hn,Pi.zero_apply,zero_add]
    exact (L.norm_iteratedFDeriv_comp_left hg (by simp)).trans
      (le_add_of_nonneg_left (norm_nonneg c))

/-- ALL derivatives of the ORIGINAL seven-coordinate data vector and ALL
waist-normalized physical derivatives belong to ONE actual force family.
The full original coordinate carrier, norm, native target and source-size
estimate are retained, not replaced by abstract model coordinates. -/
theorem polygonDoublingForceVariation_original_coordinate_jets
    (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r delta B C D : ℝ, 0 < r ∧ 0 < delta ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧
      (∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces gamma b, ‖F‖ < delta →
        ContDiffAt ℝ ∞ (polygonDoublingForceVariation gamma b r d) F ∧
        ContDiffAt ℝ ∞ (polygonDoublingInputChart gamma b ∘ polygonDoublingForceVariation gamma b r d) F ∧
        ‖polygonDoublingForceVariation gamma b r d F‖ ≤ B*‖F‖+C*(d*Real.log (1/d)) ∧
        ‖polygonDoublingInputChart gamma b (polygonDoublingForceVariation gamma b r d F)-
          regularPolygonDoublingCoordinates gamma b‖ ≤ D*(B*‖F‖+C*(d*Real.log (1/d))) ∧
        (∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b (polygonDoublingForceVariation gamma b r d F) ∧
          criticalDoublingResidualMap d z = (0,0,F)) ∧
        ∀ e : ZMod gamma ⊕ ZMod b,
          0 < doublingChartPhysicalWaist gamma b d e (polygonDoublingForceVariation gamma b r d F)) ∧
      ∀ n : ℕ, ∃ A : ℝ, 0 < A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
        ∀ F : IndependentDoublingForces gamma b, ‖F‖ < delta →
          ‖iteratedFDeriv ℝ n (polygonDoublingForceVariation gamma b r d) F‖ ≤ A ∧
          ‖iteratedFDeriv ℝ n
            (polygonDoublingInputChart gamma b ∘ polygonDoublingForceVariation gamma b r d) F‖ ≤ A ∧
          ∀ e : ZMod gamma ⊕ ZMod b,
          ‖iteratedFDeriv ℝ n
            (doublingChartPhysicalWaist gamma b d e ∘ polygonDoublingForceVariation gamma b r d) F‖ /
            doublingChartPhysicalWaist gamma b d e (polygonDoublingForceVariation gamma b r d F) ≤
              A * (1/d)^n := by
  obtain ⟨r,delta,B,C,hr,hdelta,hB,hC,hbase,hjets⟩ :=
    polygonDoublingForceVariation_normalized_physical_waist_jets gamma b
  obtain ⟨D,hD,hdev⟩ := polygonDoublingInputChart_ambient_deviation_bound gamma b
  let L : DoublingInputVariations gamma b →L[ℝ] FiniteDoublingCoordinates (ZMod gamma) (ZMod b) :=
    LinearMap.toContinuousLinearMap (doublingInputEmbedding gamma b)
  refine ⟨r,delta,B,C,D,hr,hdelta,hB,hC,hD,?_,?_⟩
  · filter_upwards [hbase] with d hd
    intro F hF
    have hh := hd F hF
    exact ⟨hh.1,(polygonDoublingInputChart_contDiff gamma b).contDiffAt.comp F hh.1,
      hh.2.1,(hdev _).trans (mul_le_mul_of_nonneg_left hh.2.1 hD.le),hh.2.2⟩
  · intro n
    obtain ⟨A,hA,ha⟩ := hjets n
    let K : ℝ := ‖regularPolygonDoublingCoordinates gamma b‖ + (‖L‖+1)*A+1
    have hAK : A ≤ K := by dsimp [K]; nlinarith only [norm_nonneg L,norm_nonneg (regularPolygonDoublingCoordinates gamma b),hA]
    refine ⟨K,hA.trans_le hAK,?_⟩
    filter_upwards [hbase,ha,self_mem_nhdsWithin] with d hd hdj hdpos
    have hdp : 0 < d := hdpos
    intro F hF
    have hh := hdj F hF
    refine ⟨hh.1.trans hAK,?_,?_⟩
    · have hbound := norm_iteratedFDeriv_affine_comp_le L (regularPolygonDoublingCoordinates gamma b)
        (hd F hF).1 n
      have heq : (fun y => regularPolygonDoublingCoordinates gamma b +
          L (polygonDoublingForceVariation gamma b r d y)) =
          polygonDoublingInputChart gamma b ∘ polygonDoublingForceVariation gamma b r d := by
        funext y
        exact (polygonDoublingInputChart_eq_add gamma b _).symm
      rw [heq] at hbound
      apply hbound.trans
      have hmul := mul_le_mul_of_nonneg_left hh.1 (norm_nonneg L)
      dsimp [K]
      nlinarith only [hmul,hA]
    · intro e
      exact (hh.2 e).trans (mul_le_mul_of_nonneg_right hAK (by positivity))


/-- Prescribing independent forces with zero independent heights matches ALL
original full and boundary heights. Reflection is derived from the actual
admissible native datum; no unrepresented height equation is assumed. -/
theorem criticalDoublingResidualMap_force_target_heights_zero
    {gamma b : ℕ} [NeZero gamma] [NeZero b] (d : ℝ)
    (z : AdmissibleCriticalDoublingCoordinates gamma b d)
    (F : IndependentDoublingForces gamma b) (h : criticalDoublingResidualMap d z = (0,0,F)) :
    let A := criticalFiniteDoublingData d z.1 z.2.2.2
    (∀ i, finiteDoublingFullHeightResidual (doublingVarsigma z.1) d A i = 0) ∧
    (∀ j, finiteDoublingBoundaryHeightResidual (doublingVarsigma z.1) d A j = 0) := by
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  have href := criticalFiniteDoublingData_reflected d z.1 z.2.2.2 z.2.2.1.2.2.1
  constructor
  · apply (evenReflection_zero_iff _ (finiteDoublingFullHeightResidual_reflection (doublingVarsigma z.1) d A href)).mp
    intro r
    exact congrArg (fun y : IndependentDoublingResiduals gamma b => y.1 r) h
  · apply (evenReflection_zero_iff _ (finiteDoublingBoundaryHeightResidual_reflection (doublingVarsigma z.1) d A href)).mp
    intro r
    exact congrArg (fun y : IndependentDoublingResiduals gamma b => y.2.1 r) h

end SteklovLean.Realization.Finite



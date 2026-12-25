module

public import SteklovLean.Realization.Finite.BridgeOtherPoleTargetJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Uniform jets of an arbitrary finite family of separated actual full poles.
The constant is independent of the number, positions, angles and weights. -/
theorem interiorPole_finite_fixed_gap_uniform_jets (n : ℕ) (hn : 0 < n)
    (M κ : ℝ) (hM : 0 ≤ M) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ {I : Type} [Fintype I] (s : I → ℝ) (base : I → AddCircle (2*Real.pi))
        (w : I → ℝ) (x : ℝ × ℝ), |x.1| ≤ M → (∀ i, |s i| ≤ M) →
        (∀ i, κ ≤ articlePoleNativeChordSeparation
          (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+x.1)
            (realizationCriticalHeight d+s i) x.2 (base i))) →
        ‖iteratedFDeriv ℝ n (finiteInteriorCylinderPolePullbackSumLift d s base w) x‖ ≤
          C*(∑ i, |w i|) ∧
        ContDiffAt ℝ ∞ (finiteInteriorCylinderPolePullbackSumLift d s base w) x := by
  obtain ⟨C,hC,hbound⟩ := interiorPole_target_fixed_gap_uniform_jets n hn M κ hM hκ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with d hd I hI s base w x hx hs hgap
  have ht (i : I) := hd (base i) (s i) x hx (hs i) (hgap i)
  let f : I → (ℝ × ℝ → ℝ) := fun i y =>
    interiorCylinderTwoAnglePullback (realizationCriticalParameter d) (base i)
      (realizationCriticalHeight d+y.1) (realizationCriticalHeight d+s i)
      (y.2-Real.Angle.toReal (finitePoleCircleAngle (base i))) 0
  have hf (i : I) : ContDiffAt ℝ ∞ (f i) x := (ht i).2
  have hterm (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
      ContDiffAt ℝ n (fun y => w i * f i y) x :=
    (contDiffAt_const.mul (hf i)).of_le (by simp)
  have hsum : ContDiffAt ℝ ∞ (finiteInteriorCylinderPolePullbackSumLift d s base w) x := by
    change ContDiffAt ℝ ∞ (fun y => ∑ i, w i * f i y) x
    exact ContDiffAt.sum (fun i _ => contDiffAt_const.mul (hf i))
  refine ⟨?_,hsum⟩
  change ‖iteratedFDeriv ℝ n (fun y => ∑ i, w i * f i y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply hterm]
  calc
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ n (fun y => w i * f i y) x‖ := norm_sum_le _ _
    _ ≤ ∑ i, |w i| * C := by
      apply Finset.sum_le_sum
      intro i hi
      change ‖iteratedFDeriv ℝ n (fun y => (w i : ℝ) • f i y) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' ((hf i).of_le (by simp)), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (ht i).1 (abs_nonneg _)
    _ = C*(∑ i, |w i|) := by rw [← Finset.sum_mul]; ring

end SteklovLean.Realization.Finite



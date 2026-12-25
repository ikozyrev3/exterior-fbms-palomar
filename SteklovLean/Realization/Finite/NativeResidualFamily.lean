module

public import SteklovLean.Realization.Finite.NativeResidualSolvability

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators ContDiff NNReal
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- A single selected ORIGINAL inverse branch in the specified source ball.
The specification below uses only the already proved actual native solutions. -/
def polygonDoublingNativeInverse (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (r d : ℝ) (q : IndependentDoublingResiduals gamma b) : DoublingInputVariations gamma b := by
  classical
  exact if h : ∃ v ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
      polygonDoublingNativeResidualChart gamma b d v = q then Classical.choose h else 0

/-- Exact specification of the selected branch whenever a native solution
exists in the source ball. No inverse-value conclusion is a definition field. -/
theorem polygonDoublingNativeInverse_spec {gamma b : ℕ} [NeZero gamma] [NeZero b]
    {r d : ℝ} {q : IndependentDoublingResiduals gamma b}
    (h : ∃ v ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
      polygonDoublingNativeResidualChart gamma b d v = q) :
    polygonDoublingNativeInverse gamma b r d q ∈ Metric.closedBall 0 r ∧
      polygonDoublingNativeResidualChart gamma b d (polygonDoublingNativeInverse gamma b r d q) = q := by
  rw [polygonDoublingNativeInverse,dite_eq_left h]
  exact Classical.choose_spec h

/-- ONE coherently selected actual native inverse family works on a fixed
target ball, is unique within the fixed source ball, and has a uniform
Lipschitz constant independent of d and both target parameters. -/
theorem polygonDoublingNativeInverse_uniform_family (gamma b : ℕ) [NeZero gamma] [NeZero b] :
    ∃ r delta B : ℝ, 0 < r ∧ 0 < delta ∧ 0 < B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      (∀ q : IndependentDoublingResiduals gamma b, ‖q‖ ≤ delta →
        polygonDoublingNativeInverse gamma b r d q ∈ Metric.closedBall 0 r ∧
        (∃ z : AdmissibleCriticalDoublingCoordinates gamma b d,
          z.1 = polygonDoublingInputChart gamma b (polygonDoublingNativeInverse gamma b r d q) ∧
          criticalDoublingResidualMap d z = q) ∧
        (∀ w ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
          polygonDoublingNativeResidualChart gamma b d w = q →
          w = polygonDoublingNativeInverse gamma b r d q)) ∧
      (∀ q : IndependentDoublingResiduals gamma b, ‖q‖ ≤ delta →
        ∀ q' : IndependentDoublingResiduals gamma b, ‖q'‖ ≤ delta →
          ‖polygonDoublingNativeInverse gamma b r d q-polygonDoublingNativeInverse gamma b r d q'‖ ≤ B*‖q-q'‖) := by
  obtain ⟨r,delta,B,hr,hdelta,hB,hinverse⟩ := polygonDoublingNativeResidualChart_uniform_inverse_balls gamma b
  refine ⟨r,delta,B,hr,hdelta,hB,?_⟩
  filter_upwards [hinverse] with d hd
  have hsol (q : IndependentDoublingResiduals gamma b) (hq : ‖q‖ ≤ delta) :
      ∃ v ∈ Metric.closedBall (0 : DoublingInputVariations gamma b) r,
        polygonDoublingNativeResidualChart gamma b d v = q := by
    apply hd.2.1
    simpa only [Metric.mem_closedBall,dist_zero_right] using hq
  refine ⟨?_,?_⟩
  · intro q hq
    have hs := polygonDoublingNativeInverse_spec (hsol q hq)
    obtain ⟨⟨z,hz,he⟩,hc⟩ := hd.1 _ hs.1
    refine ⟨hs.1,⟨z,hz,he.symm.trans hs.2⟩,?_⟩
    intro w hw hew
    exact hd.2.2.1 hw hs.1 (hew.trans hs.2.symm)
  · intro q hq q' hq'
    have hs := polygonDoublingNativeInverse_spec (hsol q hq)
    have hs' := polygonDoublingNativeInverse_spec (hsol q' hq')
    have hb := hd.2.2.2 _ hs.1 _ hs'.1
    simpa only [hs.2,hs'.2] using hb

/-- ORIGINAL height-matched independent force target, with BOTH height
families zero and the entire original independent force vector retained. -/
def polygonDoublingForceTarget (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (F : IndependentDoublingForces gamma b) : IndependentDoublingResiduals gamma b := (0,0,F)

/-- Embedding the prescribed force vector preserves the ORIGINAL standard
product norm and distances exactly. -/
theorem polygonDoublingForceTarget_norm_sub (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (F G : IndependentDoublingForces gamma b) :
    ‖polygonDoublingForceTarget gamma b F-polygonDoublingForceTarget gamma b G‖ = ‖F-G‖ := by
  simp [polygonDoublingForceTarget,Prod.norm_def]

/-- A single family of original source variations for the prescribed forces. -/
def polygonDoublingForceVariation (gamma b : ℕ) [NeZero gamma] [NeZero b]
    (r d : ℝ) (F : IndependentDoublingForces gamma b) : DoublingInputVariations gamma b :=
  polygonDoublingNativeInverse gamma b r d (polygonDoublingForceTarget gamma b F)


end SteklovLean.Realization.Finite



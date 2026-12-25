module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import SteklovLean.Realization.Finite.OriginalCoordinateJets

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.ForceBallField
variable (γ b : ℕ) [NeZero γ] [NeZero b]

def input (r d : ℝ) (F : IndependentDoublingForces γ b) :=
  polygonDoublingInputChart γ b (polygonDoublingForceVariation γ b r d F)

def scale (r d : ℝ) (F : IndependentDoublingForces γ b) :=
  |Real.log (finiteDoublingWaistScale (doublingVarsigma (input γ b r d F)) d)|

/-- Simultaneous estimates on the actual force ball. The same error controls
the recovered logarithmic scale and the deviation of the entire input. -/
theorem estimates :
    ∃ r L : ℝ, 0 < r ∧ 0 < L ∧ ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      |d * scale γ b r d F - doublingSourceGamma γ b| ≤ e d ∧
      ‖input γ b r d F - regularPolygonDoublingCoordinates γ b‖ ≤ e d ∧
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.1 = input γ b r d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := criticalFiniteDoublingData d z.1 z.2.2.2
        (∀ i, |((A.fullPole i).1.1 : ℝ) - realizationCriticalHeight d| ≤ 1) ∧
        |A.background| ≤ L ∧ (∑ j, |A.boundaryWeight j|) ≤ L ∧
        (∑ i, |A.fullWeight i|) ≤ L := by
  obtain ⟨r,delta,B,C,D,hr,hdelta,hB,hC,hD,hfamily,_⟩ :=
    polygonDoublingForceVariation_original_coordinate_jets γ b
  let Gamma := doublingSourceGamma γ b
  let errorBound : ℝ → ℝ := fun d => D * (B*d^2 + C*(d*Real.log (1/d)))
  have hGamma : 0 < Gamma := doublingSourceGamma_pos γ b
  have hpow : Tendsto (fun d : ℝ => d^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun d : ℝ => d) (𝓝 0) (𝓝 0)).mono_left
      nhdsWithin_le_nhds |>.pow 2
  have herror : Tendsto errorBound (𝓝[>] 0) (𝓝 0) := by
    have hsum := (hpow.const_mul (D*B)).add
      (realizationCriticalErrorScale_tendsto_zero.const_mul (D*C))
    have heq : errorBound = fun d => (D*B)*d^2 + (D*C)*(d*Real.log (1/d)) := by
      funext d
      dsimp [errorBound]
      ring
    rw [heq]
    simpa using hsum
  let W := ‖regularPolygonDoublingCoordinates γ b‖ + 1
  let L := ((Fintype.card (ZMod b) : ℝ) + Fintype.card (ZMod γ) + 1) * W
  have cp : 0 < W := by unfold W; positivity
  refine ⟨r,L,hr,by unfold L; positivity,errorBound,herror,?_⟩
  have hsmall := herror.eventually_lt_const (by norm_num : (0:ℝ) < 1)
  have hdeltaEvent := hpow.eventually_lt_const hdelta
  filter_upwards [hfamily,hsmall,hdeltaEvent,self_mem_nhdsWithin] with d hd hErr hForceSmall hdpos
  have hd' : 0 < d := hdpos
  have hd2 : d^2 < delta := hForceSmall
  intro F hF
  have hFdelta : ‖F‖ < delta := hF.trans_lt hd2
  have hdata := hd F hFdelta
  let y := polygonDoublingInputChart γ b (polygonDoublingForceVariation γ b r d F)
  have hdev : ‖y-regularPolygonDoublingCoordinates γ b‖ ≤ errorBound d := by
    calc
      _ ≤ D*(B*‖F‖+C*(d*Real.log (1/d))) := hdata.2.2.2.1
      _ ≤ D*(B*d^2+C*(d*Real.log (1/d))) := by
        have hinner : B*‖F‖+C*(d*Real.log (1/d)) ≤
            B*d^2+C*(d*Real.log (1/d)) := by
          nlinarith [mul_le_mul_of_nonneg_left hF hB.le]
        exact mul_le_mul_of_nonneg_left hinner hD.le
      _ = errorBound d := rfl
  obtain ⟨hs,_,_,_,ho,_⟩ := doublingCoordinateDifference_abs_le y
    (regularPolygonDoublingCoordinates γ b)
  obtain ⟨z,hz,res⟩ := hdata.2.2.2.2.1
  refine ⟨?_,hdev,z,hz,res,?_⟩
  · have he : d * scale γ b r d F = |doublingVarsigma y| := by
      change d * |Real.log (finiteDoublingWaistScale (doublingVarsigma y) d)| = _
      rw [finiteDoublingWaistScale,Real.log_exp,abs_div,abs_of_pos hd']
      field_simp
    rw [he]
    have ha := abs_abs_sub_abs_le_abs_sub (doublingVarsigma y) (-Gamma)
    rw [abs_neg,abs_of_pos hGamma] at ha
    exact ha.trans (hs.trans hdev)
  · have yn : ‖z.1‖ ≤ W := by
      rw [hz]
      exact (norm_le_norm_sub_add _ (regularPolygonDoublingCoordinates γ b)).trans
        (by unfold W; linarith [hdev])
    have coord := doublingCoordinateDifference_abs_le z.1 0
    simp only [sub_zero] at coord
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      rw [(criticalFiniteDoublingData_full_coordinates d z.1 z.2.2.2 i).1,
        add_sub_cancel_left,hz]
      simpa [regularPolygonDoublingCoordinates,doublingOffset,y] using
        ((ho i).trans hdev).trans hErr.le
    · have h : |doublingBackground z.1| ≤ W := by
        simpa [doublingBackground] using coord.2.1.trans yn
      exact h.trans (by unfold L; nlinarith)
    · have h : ∀ j, |doublingBoundaryWeight z.1 j| ≤ W := fun j => by
        simpa [doublingBoundaryWeight] using (coord.2.2.2.1 j).trans yn
      exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)).trans
        (by simp [L]; nlinarith)
    · have h : ∀ i, |doublingFullWeight z.1 i| ≤ W := fun i => by
        simpa [doublingFullWeight] using (coord.2.2.1 i).trans yn
      exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans
        (by simp [L]; nlinarith)


open FraserSargentProperEmbedding (HalfCylinder)

def waist (r d : ℝ) (F : IndependentDoublingForces γ b) :=
  finiteDoublingWaistScale (doublingVarsigma (input γ b r d F)) d


end SteklovLean.Realization.Finite.ForceBallField



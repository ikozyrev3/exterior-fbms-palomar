module

public import SteklovLean.Realization.Finite.BridgeCenteredScaledHolder
public import SteklovLean.Realization.Finite.BridgeOtherPoleFiniteJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

/-- The centered remainder of any finite family of actual separated full
poles has a uniform quadratic scaled Holder bound of arbitrary finite order. -/
theorem interiorPole_finite_fixed_gap_scaled_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (M κ : ℝ) (hM : 0 ≤ M) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ {I : Type} [Fintype I] (s : I → ℝ) (base : I → AddCircle (2*Real.pi))
        (w : I → ℝ) (p : ℝ × ℝ) (T : ℝ), 0 < T →
        (∀ x ∈ Metric.closedBall p T, |x.1| ≤ M) → (∀ i, |s i| ≤ M) →
        (∀ x ∈ Metric.closedBall p T, ∀ i, κ ≤ articlePoleNativeChordSeparation
          (finitePoleTargetSourceCoordinates (realizationCriticalHeight d+x.1)
            (realizationCriticalHeight d+s i) x.2 (base i))) →
        ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ T →
          let f := finiteInteriorCylinderPolePullbackSumLift d s base w
          let g := fun x => f x-f p-fderiv ℝ f p (x-p)
          let D := Metric.ball p r
          MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
            C*(∑ i, |w i|)*r^2 := by
  classical
  have hex (j : Fin (k+1)) := interiorPole_finite_fixed_gap_uniform_jets
    (j.1+2) (by omega) M κ hM hκ
  choose B hB hbound using hex
  let D := 1+∑ j : Fin (k+1), B j
  have hD : 0 < D := by
    have hh : 0 ≤ ∑ j : Fin (k+1), B j := Finset.sum_nonneg (fun j _ => (hB j).le)
    dsimp [D]; linarith
  have hBD (j : Fin (k+1)) : B j ≤ D := by
    have hh : B j ≤ ∑ l : Fin (k+1), B l :=
      Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ j)
    dsimp [D]; linarith
  let K := (k:ℝ)+1+(2:ℝ)^(1-α)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*D,by positivity,?_⟩
  have hall := Filter.eventually_all.mpr hbound
  filter_upwards [hall] with d hd I hI s base w p T hT htarget hs hgap r hr hr1 hrT f g S
  let W := ∑ i, |w i|
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hsf (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall p T) : ContDiffAt ℝ ∞ f x := by
    exact (hd ⟨0,by omega⟩ s base w x (htarget x hx) hs (hgap x hx)).2
  have hjet (j : ℕ) (hj2 : 2 ≤ j) (hjk : j ≤ k+2) (x : ℝ × ℝ)
      (hx : x ∈ Metric.closedBall p T) : ‖iteratedFDeriv ℝ j f x‖ ≤ D*W := by
    let l : Fin (k+1) := ⟨j-2,by omega⟩
    have he : l.1+2 = j := by dsimp [l]; omega
    have hh := (hd l s base w x (htarget x hx) hs (hgap x hx)).1
    rw [he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hBD l) hW)
  have hh := centered_remainder_scaled_holder k hα hα1 f p (mul_nonneg hD.le hW) hT hsf hjet r hr hr1 hrT
  refine ⟨hh.1,?_⟩
  exact hh.2.trans_eq (by dsimp [K]; ring)

end SteklovLean.Realization.Finite.BridgeScale



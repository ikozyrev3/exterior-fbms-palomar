module

public import SteklovLean.Realization.Finite.BridgeSliceDifference
public import SteklovLean.Realization.Finite.FiniteInverseJetBounds

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff ENNReal
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1400000

theorem background_jets {R α : ℝ} (hr : 0 < R) {B : ℝ × ℝ → ℝ}
    (hm : MemScaledHolder (Metric.ball 0 R) 6 α R B)
    {y : ℝ × ℝ} (hy : ‖y‖ < 1) :
    let g := fun w : ℝ × ℝ => B (R • w)
    ContDiffAt ℝ 6 g y ∧ ∀ j : ℕ, j ≤ 6 →
      ‖iteratedFDeriv ℝ j g y‖ ≤ scaledHolderNorm (Metric.ball 0 R) 6 α R B := by
  intro g
  have hu : UniqueDiffOn ℝ (Metric.ball (0 : ℝ × ℝ) R) := Metric.isOpen_ball.uniqueDiffOn
  have hm' := (memScaledHolder_dilation_iff _ hu B hr 6 α).mpr hm
  have he := scaledHolderNorm_dilation _ hu B hr 6 α hm
  let S := (fun x : ℝ × ℝ => R • x) ⁻¹' Metric.ball 0 R
  have ho : IsOpen S := Metric.isOpen_ball.preimage (show Continuous (fun x : ℝ × ℝ => R • x) by fun_prop)
  have hx : y ∈ S := by
    change R • y ∈ Metric.ball (0 : ℝ × ℝ) R
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hy
  refine ⟨hm'.2.2.2.1.contDiffAt (ho.mem_nhds hx),?_⟩
  intro j hj
  have h := weighted_jet_sup_le_eScaledHolderNorm S 6 j α 1 g hj
  rw [one_pow,ENNReal.ofReal_one,one_mul] at h
  have h' := (ofReal_norm_le_eSupNormOn S (iteratedFDerivWithin ℝ j g S) y hx).trans h
  rw [iteratedFDerivWithin_of_isOpen j ho hx] at h'
  rw [← he]
  unfold scaledHolderNorm
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using
    ENNReal.toReal_mono hm'.2.2.2.2.ne h'

theorem background_difference_on {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {R α C D : ℝ} (hr : 0 < R) (ha : 0 < α) (ha1 : α < 1)
    (hc : 0 < C) (hd : 1 ≤ D) {B : ℝ × ℝ → ℝ}
    (hm : MemScaledHolder (Metric.ball 0 R) 6 α R B)
    (hn : scaledHolderNorm (Metric.ball 0 R) 6 α R B ≤ C*R^2)
    {f : P × ℂ → ℝ × ℝ} {p q : P}
    {S : Set ℂ} (hS : S = complexHalfAnnulus 1 4 ∨ S = closedAnnulus 1 4)
    (hf : ∀ x ∈ S, ∀ z ∈ segment ℝ (q,x) (p,x),
      ‖f z‖ < 1 ∧ ContDiffAt ℝ 6 f z ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 6 →
        ‖iteratedFDeriv ℝ i f z‖ ≤ D) :
    let u := fun y => B (R • f (p,y)) - B (R • f (q,y))
    MemScaledHolder S 4 α 1 u ∧
      scaledHolderNorm S 4 α 1 u ≤
        (5+(1+Real.pi)*(2*4:ℝ)^(1-α))*(720*(C*R^2)*D^6)*‖p-q‖ := by
  let g := fun w : ℝ × ℝ => B (R • w)
  have hd' : 0 < D := by linarith
  apply annulus_difference_on (f := g ∘ f) (p := p) (q := q) (by positivity) ha ha1 hS
  intro x hx z hz
  obtain ⟨hy,hf',hj⟩ := hf x hx z hz
  obtain ⟨hg,hb⟩ := background_jets hr hm hy
  refine ⟨hg.comp z hf',?_⟩
  intro j hj'
  have hj6 : j+1 ≤ 6 := by omega
  have hle : (↑(j+1) : ℕ∞ω) ≤ 6 := by exact_mod_cast hj6
  apply (norm_iteratedFDeriv_comp_finite_germs (j+1) (hf'.of_le hle) (hg.of_le hle)
    (C*R^2) D (fun i hi => (hb i (hi.trans hj6)).trans hn)
    (fun i hi hi' => (hj i hi (hi'.trans hj6)).trans (le_self_pow₀ hd (by omega)))).trans
  have hfact : ((j+1).factorial : ℝ) ≤ 720 := by
    have h := Nat.factorial_le hj6
    norm_num [Nat.factorial] at h
    exact_mod_cast h
  gcongr


end SteklovLean.Realization.Finite.BridgeScale



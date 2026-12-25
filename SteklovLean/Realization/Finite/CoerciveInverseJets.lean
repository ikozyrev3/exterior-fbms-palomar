module

public import SteklovLean.Realization.Finite.FiniteInverseJetBounds
public import SteklovLean.Realization.Finite.NativeInverseDerivative

@[expose] public section

/-! Finite inverse estimates from the forward jets and coercivity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Finitely many individually bounded quantities have a common bound. -/
theorem finite_order_common_bound (H : ℕ → ℝ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ n, H i ≤ C := by
  induction n with
  | zero =>
    refine ⟨max 1 (H 0),le_max_left _ _,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact le_max_right _ _
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    refine ⟨max C (H (n+1)),hC.trans (le_max_left _ _),?_⟩
    intro i hi
    by_cases hn : i ≤ n
    · exact (h i hn).trans (le_max_left _ _)
    · have : i = n+1 := by omega
      subst i
      exact le_max_right _ _

/-- Smoothness and the derivative identity for the actual inverse operator
follow from a coercive forward derivative and a local right inverse. -/
theorem inverse_identity_of_coercive
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (f : E → F) (g : F → E) (q : F) {B : ℝ}
    (hf : DifferentiableAt ℝ f (g q)) (hg : DifferentiableAt ℝ g q)
    (hr : ∀ᶠ y in 𝓝 q, f (g y) = y)
    (hb : ∀ v, ‖v‖ ≤ B * ‖fderiv ℝ f (g q) v‖) :
    fderiv ℝ g q = ContinuousLinearMap.inverse (fderiv ℝ f (g q)) ∧
      ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → (F →L[ℝ] E))
        (fderiv ℝ f (g q)) := by
  let A := fderiv ℝ f (g q)
  have hi : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change A v = 0 at hv
    have hh := hb v
    change ‖v‖ ≤ B * ‖A v‖ at hh
    rw [hv, norm_zero, mul_zero] at hh
    exact norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  let e : E ≃L[ℝ] F := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have he : (e : E →L[ℝ] F) = A := by ext v; rfl
  have hf' : HasFDerivAt f (e : E →L[ℝ] F) (g q) := he ▸ hf.hasFDerivAt
  exact ⟨fderiv_rightInverse_eq_operator_inverse q e hf' hg hr,
    operator_inverse_contDiffAt_of_lower_bound hdim A B hb⟩


/-- Uniformity over arbitrary inverse charts follows from compact operator
inversion bounds. The constant is chosen before the carriers and maps. -/
theorem uniform_coercive_inverse_jets
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (k : ℕ) {A B D : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : Set F) (_ : IsOpen U) (f : E → F) (g : F → E),
      (∀ q ∈ U, ContDiffAt ℝ (k+1) g q ∧ ContDiffAt ℝ (k+1) f (g q)) →
      (∀ q ∈ U, f (g q) = q) → (∀ q ∈ U, ‖g q‖ ≤ D) →
      (∀ i ≤ k+1, ∀ q ∈ U, ‖iteratedFDeriv ℝ i f (g q)‖ ≤ A) →
      (∀ q ∈ U, ∀ v, ‖v‖ ≤ B * ‖fderiv ℝ f (g q) v‖) →
      ∀ i ≤ k+1, ∀ q ∈ U, ‖iteratedFDeriv ℝ i g q‖ ≤ C := by
  choose T hT ht using fun i : ℕ => operator_inverse_uniform_jets_of_bounds
    (E := E) (F := F) hdim A B i
  obtain ⟨M,hM,hm⟩ := finite_order_common_bound T k
  refine ⟨inverseJetBound A M D (k+1), one_le_inverseJetBound hD _, ?_⟩
  intro U hU f g hs he hz hf hb
  apply inverse_jets_explicit_bound U hU f g k hA hM hD
  · intro q hq
    have hid := inverse_identity_of_coercive hdim f g q
      ((hs q hq).2.differentiableAt (by norm_num))
      ((hs q hq).1.differentiableAt (by norm_num))
      (Filter.Eventually.mono (hU.mem_nhds hq) (fun y hy => he y hy)) (hb q hq)
    exact ⟨(hs q hq).1,(hs q hq).2,hid.2,hid.1⟩
  · exact hz
  · exact hf
  · intro i hi q hq
    have hu : ‖fderiv ℝ f (g q)‖ ≤ A := by
      simpa only [norm_iteratedFDeriv_one] using hf 1 (by omega) q hq
    exact (ht i _ hu (hb q hq)).trans (hm i hi)

end SteklovLean.Realization.Finite



module

public import Batteries.Tactic.OpenPrivate
public import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.KonigLemma
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.TietzeExtension
public import SteklovLean.Realization.Finite.AnnulusGraphEndFlat

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.BridgeScale
end SteklovLean.Realization.Finite.BridgeScale
namespace SteklovLean.Realization.Finite.InitialError
end SteklovLean.Realization.Finite.InitialError

@[expose] public section

/-!
# The second derivative of the auxiliary graphs of the annulus

`sheetEstimate` compares the auxiliary graph of `a u` with the plane scaled by `λ(t)`. The charts of bounded geometry also need
its second derivative. `aux_second`: it is at most `K λ(t)/r` if the scaled norm of `a u` on a patch of size `r` is
at most `ε r`. The constants are universal.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
local notation "Plane" => ℝ × ℝ
local notation "E" => ExteriorAmbient
open SteklovLean.Realization.Finite.AnnulusGraph (product_bound post)

/-- The second derivative of the graph `p+fN` of the annulus. -/
theorem sheet_second : ∃ B : ℝ, 0 < B ∧ ∀ {c r : ℝ} {f : Plane → ℝ} {y : Plane}, 0 < c → c < 1 → Real.artanh c ≤ y.1 →
    1/2 ≤ annulusRadius c y.1 → 0 < r → r ≤ 1 → ContDiffAt ℝ 2 f y → (∀ i ≤ 2, r^i*‖iteratedFDeriv ℝ i f y‖ ≤ r) →
    ContDiffAt ℝ 2 (sheet c f) y ∧ ‖iteratedFDeriv ℝ 2 (sheet c f) y‖ ≤ B*(annulusRadius c y.1/r) := by
  obtain ⟨B,hB,jets⟩ := end_phase_jets 2
  refine ⟨9*B,by linarith,?_⟩
  intro c r f y hc hc1 hy hl hr hr1 hf hj
  set l := annulusRadius c y.1
  have l0 : 0 < l := by linarith
  obtain ⟨sm,jb⟩ := jets c y.1 y.2 hc hc1 hy hl 0 (by simp)
  rw [add_zero] at sm jb
  let p := ContinuousLinearMap.fst ℝ E E ∘ endPhase c y.1
  let v := ContinuousLinearMap.snd ℝ E E ∘ endPhase c y.1
  have hp : ContDiffAt ℝ ∞ p y := sm.fst
  have hv : ContDiffAt ℝ ∞ v y := sm.snd
  have hv' (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i v y‖ ≤ B :=
    (post sm _ (ContinuousLinearMap.norm_snd_le ..) i).trans (jb i hi)
  have hp' : ‖iteratedFDeriv ℝ 2 p y‖ ≤ B := (post sm _ (ContinuousLinearMap.norm_fst_le ..) 2).trans (jb 2 le_rfl)
  have e : sheet c f = fun x => l • p x+f x • v x := by
    funext x
    change annulusPosition c x.1 x.2+f x • annulusNormal x.1 x.2 =
      l • (l⁻¹ • annulusPosition c x.1 x.2)+f x • annulusNormal x.1 x.2
    rw [smul_inv_smul₀ l0.ne']
  have s₁ : ContDiffAt ℝ 2 (fun x => l • p x) y := (hp.of_le (by simp)).const_smul l
  have s₂ : ContDiffAt ℝ 2 (fun x => f x • v x) y := hf.smul (hv.of_le (by simp))
  rw [e]
  refine ⟨s₁.add s₂,?_⟩
  rw [fun_iteratedFDeriv_add_apply (g := fun x => f x • v x) s₁ s₂]
  have b₁ : ‖iteratedFDeriv ℝ 2 (fun x => l • p x) y‖ ≤ l*B := by
    rw [show (fun x => l • p x) = l • p from rfl,iteratedFDeriv_const_smul_apply (hp.of_le (by simp)),norm_smul,
      Real.norm_eq_abs,abs_of_pos l0]
    exact mul_le_mul_of_nonneg_left hp' l0.le
  have b₂ : r^2*‖iteratedFDeriv ℝ 2 (fun x => f x • v x) y‖ ≤ 4*B*r := product_bound hr hr1 hf hv hj hv' le_rfl
  refine (norm_add_le _ _).trans ?_
  have b₃ : ‖iteratedFDeriv ℝ 2 (fun x => f x • v x) y‖ ≤ 4*B/r := by
    rw [le_div_iff₀ hr]
    refine le_of_mul_le_mul_left ?_ hr
    linarith [show r*(‖iteratedFDeriv ℝ 2 (fun x => f x • v x) y‖*r) =
      r^2*‖iteratedFDeriv ℝ 2 (fun x => f x • v x) y‖ by ring]
  have b₄ : l*B ≤ l*B/r := by
    rw [le_div_iff₀ hr]; exact mul_le_of_le_one_right (by positivity) hr1
  have b₅ : 4*B/r ≤ 8*(l*B/r) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hr.le
    have := mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ B)
    linarith
  calc _ ≤ l*B/r+8*(l*B/r) := by linarith
    _ = 9*B*(l/r) := by ring

/-- **The second derivative of the auxiliary graph.** -/
theorem aux_second {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ρ ε K : ℝ, 0 < ρ ∧ 0 < ε ∧ 0 < K ∧ ∀ {S : Set Plane} {c r a M : ℝ} {u : Plane → ℝ} {y : Plane},
      0 < c → c < 1 → Real.artanh c ≤ y.1 → 1/2 ≤ annulusRadius c y.1 → IsOpen S → Convex ℝ S → S ⊆ ball y ρ →
      y ∈ closure S → (∀ x ∈ S, ∀ z ∈ S, dist x z ≤ 2*r) → r ≤ 1 → MemScaledHolder S 2 α r u →
      scaledHolderNorm S 2 α r u ≤ M → ContDiffAt ℝ 2 u y → |a| *M ≤ ε*r → ContDiffAt ℝ 2 (auxSheet c (a • u)) y →
      ‖iteratedFDeriv ℝ 2 (auxSheet c (a • u)) y‖ ≤ K*(annulusRadius c y.1/r) := by
  obtain ⟨B,hB,ref⟩ := sheet_second
  obtain ⟨ρ,δ,C,hρ,hδ,hC,corr⟩ := annulus_correction 1 ha ha1
  refine ⟨ρ,min (1/4) (δ/2),B+2*C,hρ,by positivity,by positivity,?_⟩
  intro S c r a M u y hc hc1 hy hl ho hv hS hyS hd hr1 hu hnu hu2 hsm haux
  have hr : 0 < r := hu.2.2.1
  set l := annulusRadius c y.1
  let f := a • u
  have hf : MemScaledHolder S 2 α r f := hu.const_smul ho.uniqueDiffOn a
  have hnf : scaledHolderNorm S 2 α r f ≤ |a| *M := by
    unfold f
    rw [scaledHolderNorm_smul S ho.uniqueDiffOn hu,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hnu (abs_nonneg _)
  have hf2 : ContDiffAt ℝ 2 f y := hu2.const_smul a
  have q₁ : |a| *M ≤ 1/4*r := hsm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le)
  have q₂ : |a| *M ≤ δ/2*r := hsm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)
  have jf (i : ℕ) (hi : i ≤ 2) : r^i*‖iteratedFDeriv ℝ i f y‖ ≤ |a| *M := (closed_jet_bound ho hf hi hyS hf2).trans hnf
  have aM : 0 ≤ |a| *M := (by positivity : 0 ≤ r^0*‖iteratedFDeriv ℝ 0 f y‖).trans (jf 0 (by omega))
  obtain ⟨s₁,s₂⟩ := ref hc hc1 hy hl hr hr1 hf2 fun i hi => (jf i hi).trans (by linarith)
  have pos : 0 ≤ l/r := by positivity
  by_cases hp : ‖annulusPosition c y.1 y.2‖ ≤ 4
  · have lt : |a| *M < δ := by
      have := mul_le_mul_of_nonneg_left hr1 (by linarith : 0 ≤ δ/2)
      linarith
    obtain ⟨_,m,n⟩ := corr c y.1 y.2 hc hc1 hy hp f ho hv hS hr hr1 lt hf hnf hd
    rw [← correction_eq] at m n
    have b := (closed_jet_bound ho m le_rfl hyS (haux.sub s₁)).trans n
    have b' : ‖iteratedFDeriv ℝ 2 (auxSheet c f-sheet c f) y‖ ≤ C := by
      have h₁ : (|a| *M)^2 ≤ (1/4*r)^2 := pow_le_pow_left₀ aM q₁ 2
      have h₂ := mul_le_mul_of_nonneg_left h₁ hC
      have h₃ : 0 ≤ C*r^2 := by positivity
      refine le_of_mul_le_mul_left (a := r^2) ?_ (by positivity)
      linarith [show C*(1/4*r)^2 = 1/16*(C*r^2) by ring]
    have e : auxSheet c f = (auxSheet c f-sheet c f)+sheet c f := by rw [sub_add_cancel]
    change ‖iteratedFDeriv ℝ 2 (auxSheet c f) y‖ ≤ _
    have h₀ : ContDiffAt ℝ 2 (auxSheet c f-sheet c f) y := haux.sub s₁
    rw [e,iteratedFDeriv_add_apply h₀ s₁]
    refine (norm_add_le _ _).trans ?_
    have h₄ : 1 ≤ 2*(l/r) := by
      rw [← mul_div_assoc,le_div_iff₀ hr]; linarith
    have h₅ := mul_le_mul_of_nonneg_left h₄ hC
    linarith
  · have val := jf 0 (by omega)
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at val
    push Not at hp
    have g := (relative_flat_source hf2.continuousAt (by linarith)).2.1
    change ‖iteratedFDeriv ℝ 2 (auxSheet c f) y‖ ≤ _
    rw [(g.iteratedFDeriv ℝ 2).eq_of_nhds]
    refine s₂.trans (mul_le_mul_of_nonneg_right (by linarith) pos)

end SteklovLean.Realization.Finite.StackOuter

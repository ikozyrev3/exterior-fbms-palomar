module

public import SteklovLean.Realization.Analytic.FilledZeroWeightProductHolder

@[expose] public section

/-! Actual bounded continuous representatives and the classical scalar
C2,alpha sum norm of the weighted zero-mode remainder on the closed end. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Set Holder

def boundedHalfLineFunction {a B : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Ici a))
    (hb : ∀ t : ℝ, a≤t → |f t|≤B) : Ici a →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Ici a => f t.val)
    (continuousOn_iff_continuous_restrict.mp hf) B
    (fun t => by simpa only [Real.norm_eq_abs] using hb t.val t.property)

theorem boundedHalfLineFunction_values {a B : ℝ} (f : ℝ → ℝ) (hf : ContinuousOn f (Ici a))
    (hb : ∀ t : ℝ, a≤t → |f t|≤B) (t : Ici a) :
    boundedHalfLineFunction f hf hb t=f t.val := rfl

theorem norm_boundedHalfLineFunction_le {a B : ℝ} (hB : 0≤B) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Ici a)) (hb : ∀ t : ℝ, a≤t → |f t|≤B) :
    ‖boundedHalfLineFunction f hf hb‖≤B := by
  apply (BoundedContinuousFunction.norm_le hB).mpr
  intro t
  simpa only [boundedHalfLineFunction_values,Real.norm_eq_abs] using hb t.val t.property

theorem exists_filledZero_classical_norm_data {c d δ A a : ℝ} {α H : ℝ≥0}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s))
    (hholder : HolderWith H α (fun s : Ici a => Real.exp (δ*s.val)*q s.val)) :
    ∃ f0 f1 f2 : Ici a →ᵇ ℝ,
      (∀ t, f0 t=filledZeroWeightedResidual c d δ a q t.val) ∧
      (∀ t, f1 t=filledZeroWeightedResidualFirst c d δ a q t.val) ∧
      (∀ t, f2 t=filledZeroWeightedResidualSecond c d δ a q t.val) ∧
      MemHolder α f2 ∧
      |filledZeroEndConstant c d a q|+‖f0‖+‖f1‖+‖f2‖+(nnHolderNorm α f2 : ℝ) ≤
        (H : ℝ)+(74+832*filledZeroSizeConstant δ d)*A := by
  let S := (6+65*filledZeroSizeConstant δ d)*A
  have hS : 0≤S := by dsimp [S,filledZeroSizeConstant]; positivity
  have hsize (t : ℝ) (ht : a≤t) := filledZeroWeightedResidual_C2_size_bound hd hc ha ht hδ hδ2 hA hq hdecay
  have hb0 (t : ℝ) (ht : a≤t) : |filledZeroWeightedResidual c d δ a q t|≤S := by
    have h := hsize t ht
    nlinarith only [h,abs_nonneg (filledZeroEndConstant c d a q),
      abs_nonneg (filledZeroWeightedResidualFirst c d δ a q t),abs_nonneg (filledZeroWeightedResidualSecond c d δ a q t)]
  have hb1 (t : ℝ) (ht : a≤t) : |filledZeroWeightedResidualFirst c d δ a q t|≤S := by
    have h := hsize t ht
    nlinarith only [h,abs_nonneg (filledZeroEndConstant c d a q),
      abs_nonneg (filledZeroWeightedResidual c d δ a q t),abs_nonneg (filledZeroWeightedResidualSecond c d δ a q t)]
  have hb2 (t : ℝ) (ht : a≤t) : |filledZeroWeightedResidualSecond c d δ a q t|≤S := by
    have h := hsize t ht
    nlinarith only [h,abs_nonneg (filledZeroEndConstant c d a q),
      abs_nonneg (filledZeroWeightedResidual c d δ a q t),abs_nonneg (filledZeroWeightedResidualFirst c d δ a q t)]
  have hc0 : ContinuousOn (filledZeroWeightedResidual c d δ a q) (Ici a) :=
    fun t ht => (hasDerivWithinAt_filledZeroWeightedResidual hd hc hδ hA ht hq hdecay).continuousWithinAt
  have hc1 : ContinuousOn (filledZeroWeightedResidualFirst c d δ a q) (Ici a) :=
    fun t ht => (hasDerivWithinAt_filledZeroWeightedResidualFirst hd hc hδ hA ht hq hdecay).continuousWithinAt
  have hh := filledZeroWeightedResidualSecond_holderWith hd hc ha hδ hδ2 hA hα1 hq hdecay hholder
  have hc2 : ContinuousOn (filledZeroWeightedResidualSecond c d δ a q) (Ici a) :=
    continuousOn_iff_continuous_restrict.mpr (hh.continuous (by exact_mod_cast hα0))
  let f0 := boundedHalfLineFunction _ hc0 hb0
  let f1 := boundedHalfLineFunction _ hc1 hb1
  let f2 := boundedHalfLineFunction _ hc2 hb2
  have hh2 : HolderWith ⟨(H : ℝ)+(50+572*filledZeroSizeConstant δ d)*A,
      by unfold filledZeroSizeConstant; positivity⟩ α f2 := hh
  refine ⟨f0,f1,f2,(fun _ => rfl),(fun _ => rfl),(fun _ => rfl),hh2.memHolder,?_⟩
  have hn0 := norm_boundedHalfLineFunction_le hS _ hc0 hb0
  have hn1 := norm_boundedHalfLineFunction_le hS _ hc1 hb1
  have hn2 := norm_boundedHalfLineFunction_le hS _ hc2 hb2
  have hhn : (nnHolderNorm α f2 : ℝ)≤(H : ℝ)+(50+572*filledZeroSizeConstant δ d)*A := by
    exact_mod_cast hh2.nnholderNorm_le
  have hC : |filledZeroEndConstant c d a q|≤S := by
    have h := hsize a le_rfl
    nlinarith only [h,abs_nonneg (filledZeroWeightedResidual c d δ a q a),
      abs_nonneg (filledZeroWeightedResidualFirst c d δ a q a),abs_nonneg (filledZeroWeightedResidualSecond c d δ a q a)]
  change ‖f0‖≤S at hn0
  change ‖f1‖≤S at hn1
  change ‖f2‖≤S at hn2
  dsimp [S] at hn0 hn1 hn2 hC
  nlinarith only [hn0,hn1,hn2,hC,hhn]


end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Analytic.FilledFirstPositiveWeightedHolder
public import SteklovLean.Realization.Analytic.FilledZeroClassicalNorm
public import SteklovLean.Realization.Analytic.FilledZeroHalfLineSource

@[expose] public section

/-! Actual first-mode weighted classical C2 Holder norms for every c>0,
retaining the explicit c-dependent constant. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Set Holder Neck

theorem exists_filledFirst_positive_classical_norm_data {c δ A a : ℝ} {α H : ℝ≥0}
    (hc : 0<c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s))
    (hholder : HolderWith H α (fun s : Ici a => Real.exp (δ*s.val)*q s.val)) :
    ∃ f0 f1 f2 : Ici a →ᵇ ℝ,
      (∀ t, f0 t=filledFirstWeightedValue c δ a q t.val) ∧
      (∀ t, f1 t=filledFirstWeightedJetFirst c δ a q t.val) ∧
      (∀ t, f2 t=filledFirstWeightedJetSecond c δ a q t.val) ∧
      MemHolder α f2 ∧
      ‖f0‖+‖f1‖+‖f2‖+(nnHolderNorm α f2 : ℝ)≤
        (H : ℝ)+(44+110*filledFirstPositiveSizeConstant c δ)*A := by
  let B := (6+15*filledFirstPositiveSizeConstant c δ)*A
  have hB : 0≤B := by dsimp [B]; positivity [filledFirstPositiveSizeConstant_nonneg hc hδ1]
  have hs (t : ℝ) (ht : a≤t) := filledFirstWeightedPositiveJet_C2_size_bound hc ha hw hδ hδ1 hA ht hq hdecay
  have hb0 (t : ℝ) (ht : a≤t) : |filledFirstWeightedValue c δ a q t|≤B := by
    have h := hs t ht
    dsimp [B]
    nlinarith only [h,abs_nonneg (filledFirstWeightedJetFirst c δ a q t),abs_nonneg (filledFirstWeightedJetSecond c δ a q t)]
  have hb1 (t : ℝ) (ht : a≤t) : |filledFirstWeightedJetFirst c δ a q t|≤B := by
    have h := hs t ht
    dsimp [B]
    nlinarith only [h,abs_nonneg (filledFirstWeightedValue c δ a q t),abs_nonneg (filledFirstWeightedJetSecond c δ a q t)]
  have hb2 (t : ℝ) (ht : a≤t) : |filledFirstWeightedJetSecond c δ a q t|≤B := by
    have h := hs t ht
    dsimp [B]
    nlinarith only [h,abs_nonneg (filledFirstWeightedValue c δ a q t),abs_nonneg (filledFirstWeightedJetFirst c δ a q t)]
  have hn := (filledFirstDenominator_pos (by linarith : 0<c) hw).ne'
  have hc0 : ContinuousOn (filledFirstWeightedValue c δ a q) (Ici a) :=
    fun t ht => (hasDerivWithinAt_filledFirstWeightedValue hδ hA ht hq hdecay).continuousWithinAt
  have hc1 : ContinuousOn (filledFirstWeightedJetFirst c δ a q) (Ici a) :=
    fun t ht => (hasDerivWithinAt_filledFirstWeightedJetFirst hn hδ hA ht hq hdecay).continuousWithinAt
  have hh := filledFirstWeightedPositiveJetSecond_holderWith hc ha hw hδ hδ1 hA hα1 hq hdecay hholder
  have hc2 : ContinuousOn (filledFirstWeightedJetSecond c δ a q) (Ici a) :=
    continuousOn_iff_continuous_restrict.mpr (hh.continuous (by exact_mod_cast hα0))
  let f0 := boundedHalfLineFunction _ hc0 hb0
  let f1 := boundedHalfLineFunction _ hc1 hb1
  let f2 := boundedHalfLineFunction _ hc2 hb2
  have hh2 : HolderWith (⟨(H : ℝ)+13*((2+5*filledFirstPositiveSizeConstant c δ)*A),by
      positivity [filledFirstPositiveSizeConstant_nonneg hc hδ1]⟩ : ℝ≥0) α f2 := hh
  refine ⟨f0,f1,f2,(fun _ => rfl),(fun _ => rfl),(fun _ => rfl),hh2.memHolder,?_⟩
  have hn0 := norm_boundedHalfLineFunction_le hB _ hc0 hb0
  have hn1 := norm_boundedHalfLineFunction_le hB _ hc1 hb1
  have hn2 := norm_boundedHalfLineFunction_le hB _ hc2 hb2
  change ‖f0‖≤B at hn0
  change ‖f1‖≤B at hn1
  change ‖f2‖≤B at hn2
  have hhn : (nnHolderNorm α f2 : ℝ)≤(H : ℝ)+13*((2+5*filledFirstPositiveSizeConstant c δ)*A) := by
    exact_mod_cast hh2.nnholderNorm_le
  dsimp [B] at hn0 hn1 hn2
  nlinarith only [hn0,hn1,hn2,hhn]

theorem exists_filledFirst_positive_halfLine_source_norm_data {c δ a : ℝ} {α : ℝ≥0}
    (hc : 0<c) (ha : 0≤a) (hw : zeroField a=c) (hδ : 0≤δ) (hδ1 : δ<1)
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (f : Source (Ici a) α) :
    ∃ f0 f1 f2 : Ici a →ᵇ ℝ,
      (∀ t, f0 t=filledFirstWeightedValue c δ a (filledZeroSourceExtension δ f) t.val) ∧
      (∀ t, f1 t=filledFirstWeightedJetFirst c δ a (filledZeroSourceExtension δ f) t.val) ∧
      (∀ t, f2 t=filledFirstWeightedJetSecond c δ a (filledZeroSourceExtension δ f) t.val) ∧
      MemHolder α f2 ∧
      ‖f0‖+‖f1‖+‖f2‖+(nnHolderNorm α f2 : ℝ)≤
        ‖quotient f‖+(44+110*filledFirstPositiveSizeConstant c δ)*‖values f‖ := by
  have hh : HolderWith ‖quotient f‖₊ α
      (fun t : Ici a => Real.exp (δ*t.val)*filledZeroSourceExtension δ f t.val) := by
    have he : (fun t : Ici a => Real.exp (δ*t.val)*filledZeroSourceExtension δ f t.val)=values f :=
      funext (filledZeroSourceExtension_weighted_values δ f)
    rw [he]
    exact source_values_holderWith_quotient f
  exact exists_filledFirst_positive_classical_norm_data hc ha hw hδ hδ1 (norm_nonneg _)
    hα0 hα1 (continuous_filledZeroSourceExtension δ f)
    (fun t _ => filledZeroSourceExtension_decay δ f t) hh

end Steklov.Realization.Analytic

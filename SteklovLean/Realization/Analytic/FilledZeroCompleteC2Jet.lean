module

public import SteklovLean.Realization.Analytic.FilledCylinderMeanSource
public import SteklovLean.Realization.Analytic.FilledCylinderRadialC2Jet
public import SteklovLean.Realization.Analytic.FilledZeroClassicalNorm

@[expose] public section

/-! Actual zero-mode weighted remainder in the complete closed-cylinder
C2 Holder carrier. The constant at infinity is subtracted before weighting. -/
noncomputable section
open scoped NNReal BoundedContinuousFunction
namespace Steklov.Realization.Analytic
open Holder Set

def scalarCylinderSource {a : ℝ} {α H : ℝ≥0} (f : Ici a →ᵇ ℝ)
    (hh : HolderWith H α f) : FilledCylinderSource a α :=
  ofBounded (f.compContinuous ⟨Prod.fst,continuous_fst⟩) H (by
    intro p q
    have h := hh.dist_le p.1 q.1
    apply (show |f p.1-f q.1|≤(H : ℝ)*dist p.1 q.1^(α : ℝ) by
      simpa only [Real.dist_eq] using! h).trans
    apply mul_le_mul_of_nonneg_left _ H.coe_nonneg
    exact Real.rpow_le_rpow dist_nonneg (by rw [Prod.dist_eq]; exact le_max_left _ _) α.coe_nonneg)

theorem norm_scalarCylinderSource_le {a : ℝ} {α H : ℝ≥0}
    (f : Ici a →ᵇ ℝ) (hh : HolderWith H α f) :
    ‖scalarCylinderSource f hh‖≤max ‖f‖ (H : ℝ) := by
  apply (norm_ofBounded_le _ H.coe_nonneg _).trans
  apply max_le_max _ le_rfl
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    (fun p => f.norm_coe_le_norm p.1)

theorem scalar_derivative_holder {a B : ℝ} {α : ℝ≥0}
    (hB : 0≤B) (hα1 : (α : ℝ)≤1) (f g : Ici a →ᵇ ℝ)
    (v w : ℝ → ℝ) (hv : ∀ t, f t=v t.val) (hw : ∀ t, g t=w t.val)
    (hd : ∀ t, a≤t → HasDerivWithinAt v (w t) (Ici a) t)
    (hf : ‖f‖≤B) (hg : ‖g‖≤B) :
    HolderWith (⟨2*B,by positivity⟩ : ℝ≥0) α f := by
  apply holderWith_of_real_bound
  apply bounded_lipschitz_holder_bound (B := B) (L := 2*B)
    (by positivity) le_rfl α.coe_nonneg hα1
  · intro t
    exact (f.norm_coe_le_norm t).trans hf
  · intro x y
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := v) (f' := w) (C := B) hd
      (fun t ht => by rw [← hw ⟨t,ht⟩]; exact (g.norm_coe_le_norm ⟨t,ht⟩).trans hg)
      (convex_Ici a) y.property x.property
    rw [← hv x,← hv y,Real.norm_eq_abs] at h
    have hm := mul_le_mul_of_nonneg_right (show B≤2*B by linarith) (norm_nonneg (x.val-y.val))
    exact h.trans (by simpa only [Subtype.dist_eq,Real.dist_eq,Real.norm_eq_abs] using hm)

theorem exists_filledZero_complete_C2_jet {c d δ A a : ℝ} {α H : ℝ≥0}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s))
    (hholder : HolderWith H α (fun s : Ici a => Real.exp (δ*s.val)*q s.val)) :
    ∃ U : FilledC2HolderJet a α,
      (∀ p, values (U.val 0) p=filledZeroWeightedResidual c d δ a q p.1.val) ∧
      (∀ p, values (U.val 1) p=filledZeroWeightedResidualFirst c d δ a q p.1.val) ∧
      (∀ p, values (U.val 3) p=filledZeroWeightedResidualSecond c d δ a q p.1.val) ∧
      |filledZeroEndConstant c d a q|+‖U‖≤
        3*((H : ℝ)+(74+832*filledZeroSizeConstant δ d)*A) := by
  obtain ⟨f0,f1,f2,hv0,hv1,hv2,hh,hn⟩ :=
    exists_filledZero_classical_norm_data hd hc ha hδ hδ2 hA hα0 hα1 hq hdecay hholder
  let B := (H : ℝ)+(74+832*filledZeroSizeConstant δ d)*A
  have hB : 0≤B := by dsimp [B,filledZeroSizeConstant]; positivity
  have h0 : ‖f0‖≤B := by dsimp [B]; nlinarith only [hn,abs_nonneg (filledZeroEndConstant c d a q),norm_nonneg f1,norm_nonneg f2, (nnHolderNorm α f2).coe_nonneg]
  have h1 : ‖f1‖≤B := by dsimp [B]; nlinarith only [hn,abs_nonneg (filledZeroEndConstant c d a q),norm_nonneg f0,norm_nonneg f2, (nnHolderNorm α f2).coe_nonneg]
  have h2 : ‖f2‖≤B := by dsimp [B]; nlinarith only [hn,abs_nonneg (filledZeroEndConstant c d a q),norm_nonneg f0,norm_nonneg f1, (nnHolderNorm α f2).coe_nonneg]
  have hH : (nnHolderNorm α f2 : ℝ)≤B := by dsimp [B]; nlinarith only [hn,abs_nonneg (filledZeroEndConstant c d a q),norm_nonneg f0,norm_nonneg f1,norm_nonneg f2]
  have dv := fun (t : ℝ) (ht : a≤t) => hasDerivWithinAt_filledZeroWeightedResidual hd hc hδ hA ht hq hdecay
  have dr := fun (t : ℝ) (ht : a≤t) => hasDerivWithinAt_filledZeroWeightedResidualFirst hd hc hδ hA ht hq hdecay
  let V := scalarCylinderSource f0 (scalar_derivative_holder hB hα1 f0 f1 _ _ hv0 hv1 dv h0 h1)
  let R := scalarCylinderSource f1 (scalar_derivative_holder hB hα1 f1 f2 _ _ hv1 hv2 dr h1 h2)
  let RR := scalarCylinderSource f2 hh.holderWith
  let U := filledCylinderRadialC2Jet V R RR _ _ _ (fun p => hv0 p.1)
    (fun p => hv1 p.1) (fun p => hv2 p.1) dv dr
  refine ⟨U,(fun p => hv0 p.1),(fun p => hv1 p.1),(fun p => hv2 p.1),?_⟩
  have hu : ‖U‖≤2*B := by
    apply norm_filledCylinderRadialC2Jet_le _ _ _ _ _ _ _ _ _ _ _ (by positivity)
    · exact (norm_scalarCylinderSource_le _ _).trans (max_le (h0.trans (by linarith)) le_rfl)
    · exact (norm_scalarCylinderSource_le _ _).trans (max_le (h1.trans (by linarith)) le_rfl)
    · exact (norm_scalarCylinderSource_le _ _).trans (max_le (h2.trans (by linarith)) (hH.trans (by linarith)))
  have he : |filledZeroEndConstant c d a q|≤B := by
    dsimp [B]
    nlinarith only [hn,norm_nonneg f0,norm_nonneg f1,norm_nonneg f2,(nnHolderNorm α f2).coe_nonneg]
  change |filledZeroEndConstant c d a q|+‖U‖≤3*B
  linarith

theorem exists_filledZero_complete_C2_jet_uniform {c d δ A a : ℝ} {α H : ℝ≥0}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2) (hA : 0≤A)
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s))
    (hholder : HolderWith H α (fun s : Ici a => Real.exp (δ*s.val)*q s.val)) :
    ∃ U : FilledC2HolderJet a α,
      (∀ p, values (U.val 0) p=filledZeroWeightedResidual c d δ a q p.1.val) ∧
      (∀ p, values (U.val 1) p=filledZeroWeightedResidualFirst c d δ a q p.1.val) ∧
      (∀ p, values (U.val 3) p=filledZeroWeightedResidualSecond c d δ a q p.1.val) ∧
      |filledZeroEndConstant c d a q|+‖U‖≤
        3*(75+9152*(2/δ+1/δ^2))*(1+|d|⁻¹)*(A+(H : ℝ)) := by
  obtain ⟨U,h0,h1,h2,hn⟩ := exists_filledZero_complete_C2_jet
    hd hc ha hδ hδ2 hA hα0 hα1 hq hdecay hholder
  refine ⟨U,h0,h1,h2,hn.trans ?_⟩
  have hB : 0≤2/δ+1/δ^2 := by positivity
  have hu : 0≤|d|⁻¹ := by positivity
  have hcoef : 74+832*filledZeroSizeConstant δ d≤
      (75+9152*(2/δ+1/δ^2))*(1+|d|⁻¹) := by
    unfold filledZeroSizeConstant
    nlinarith only [hu]
  have hcoef1 : 1≤(75+9152*(2/δ+1/δ^2))*(1+|d|⁻¹) := by
    nlinarith only [hB,hu,mul_nonneg hB hu]
  have h1 := mul_le_mul_of_nonneg_right hcoef hA
  have h2 := mul_le_mul_of_nonneg_right hcoef1 H.coe_nonneg
  nlinarith only [h1,h2]

theorem exists_filledZero_source_complete_C2_jet {c d δ a : ℝ} {α : ℝ≥0}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2)
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (f : Source (Ici a) α) :
    ∃ U : FilledC2HolderJet a α,
      (∀ p, values (U.val 0) p=
        filledZeroWeightedResidual c d δ a (filledZeroSourceExtension δ f) p.1.val) ∧
      |filledZeroEndConstant c d a (filledZeroSourceExtension δ f)|+‖U‖≤
        6*(75+9152*(2/δ+1/δ^2))*(1+|d|⁻¹)*‖f‖ := by
  have hh : HolderWith ‖quotient f‖₊ α
      (fun t : Ici a => Real.exp (δ*t.val)*filledZeroSourceExtension δ f t.val) := by
    have he : (fun t : Ici a => Real.exp (δ*t.val)*filledZeroSourceExtension δ f t.val)=values f :=
      funext (filledZeroSourceExtension_weighted_values δ f)
    rw [he]
    exact source_values_holderWith_quotient f
  obtain ⟨U,h0,_,_,hn⟩ := exists_filledZero_complete_C2_jet_uniform hd hc ha hδ hδ2
    (norm_nonneg _) hα0 hα1 (continuous_filledZeroSourceExtension δ f)
    (fun t _ => filledZeroSourceExtension_decay δ f t) hh
  refine ⟨U,h0,hn.trans ?_⟩
  have hs : ‖values f‖+‖quotient f‖≤2*‖f‖ := by
    have h0 := norm_fst_le f.val
    have h1 := norm_snd_le f.val
    change ‖values f‖≤‖f‖ at h0
    change ‖quotient f‖≤‖f‖ at h1
    linarith
  have hK : 0≤3*(75+9152*(2/δ+1/δ^2))*(1+|d|⁻¹) := by positivity
  calc
    _ ≤ (3*(75+9152*(2/δ+1/δ^2))*(1+|d|⁻¹))*(2*‖f‖) :=
      mul_le_mul_of_nonneg_left hs hK
    _ = _ := by ring

theorem exists_filledCylinderZero_complete_C2_jet {c d δ a : ℝ} {α : ℝ≥0}
    (hd : d≠0) (hc : |c|≤1) (ha : 0≤a) (hδ : 0<δ) (hδ2 : δ≤2)
    (hα0 : 0<(α : ℝ)) (hα1 : (α : ℝ)≤1) (f : FilledCylinderSource a α) :
    ∃ U : FilledC2HolderJet a α,
      (∀ p, values (U.val 0) p=filledZeroWeightedResidual c d δ a
        (filledCylinderPhysicalMeanSource hα0 δ f) p.1.val) ∧
      |filledZeroEndConstant c d a (filledCylinderPhysicalMeanSource hα0 δ f)|+‖U‖≤
        6*(75+9152*(2/δ+1/δ^2))*(1+|d|⁻¹)*‖f‖ := by
  obtain ⟨U,h0,hn⟩ := exists_filledZero_source_complete_C2_jet hd hc ha hδ hδ2
    hα0 hα1 (filledCylinderMeanSource hα0 f)
  refine ⟨U,h0,hn.trans ?_⟩
  apply mul_le_mul_of_nonneg_left (norm_filledCylinderMeanSource_le hα0 f)
  positivity
end Steklov.Realization.Analytic

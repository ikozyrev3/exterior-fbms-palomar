module

public import SteklovLean.Realization.Analytic.FilledFirstWeightedRegularity
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzHolder
public import SteklovLean.Realization.Analytic.Holder.SourceHolderNorm

@[expose] public section

/-! Same-exponent Holder control of the genuine first-mode weighted second jet. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Set Neck

def filledFirstWeightedCorrection (c δ a : ℝ) (q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1-2*neckPotential t)*filledFirstWeightedValue c δ a q t

theorem hasDerivWithinAt_filledFirstWeightedCorrection {c δ A a t : ℝ}
    (hδ : 0≤δ) (hA : 0≤A) (ht : a≤t) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    HasDerivWithinAt (filledFirstWeightedCorrection c δ a q)
      (4*zeroField t*neckPotential t*filledFirstWeightedValue c δ a q t+
        (1-2*neckPotential t)*filledFirstWeightedJetFirst c δ a q t) (Ici a) t := by
  apply (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_neckPotential t).const_mul 2)).hasDerivWithinAt.mul
    (hasDerivWithinAt_filledFirstWeightedValue hδ hA ht hq hdecay)).congr_deriv
  dsimp
  ring

theorem filledFirstWeightedCorrection_bounds {c δ A a t : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (ht : a≤t)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledFirstWeightedCorrection c δ a q t|≤(2+5*filledFirstSizeConstant δ)*A ∧
    |4*zeroField t*neckPotential t*filledFirstWeightedValue c δ a q t+
      (1-2*neckPotential t)*filledFirstWeightedJetFirst c δ a q t|≤
        5*((2+5*filledFirstSizeConstant δ)*A) := by
  have hs := filledFirstWeighted_raw_size_bound hc ha hw hδ hδ1 hA ht hq hdecay
  have hj := (filledFirstWeighted_derivative_bounds hc ha hw hδ hδ1 hA ht hq hdecay).1
  have hv : |filledFirstWeightedValue c δ a q t|≤(2+5*filledFirstSizeConstant δ)*A := by
    nlinarith only [hs,abs_nonneg (filledFirstWeightedFirst c δ a q t),abs_nonneg (filledFirstWeightedSecond c δ a q t)]
  have hcoef : |1-2*neckPotential t|≤1 := by
    rw [abs_le]
    have h0 := neckPotential_nonneg t
    have h1 := (le_abs_self (neckPotential t)).trans (abs_neckPotential_le t)
    constructor <;> linarith
  have hp : |zeroField t| * |neckPotential t|≤1 := by
    simpa using mul_le_mul (abs_zeroField_le t) (abs_neckPotential_le t) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hm0 := mul_le_mul_of_nonneg_right hp (abs_nonneg (filledFirstWeightedValue c δ a q t))
  have hm1 := mul_le_mul_of_nonneg_right hcoef (abs_nonneg (filledFirstWeightedJetFirst c δ a q t))
  constructor
  · unfold filledFirstWeightedCorrection
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans (by simpa using hv)
  · have h := abs_add_le (4*zeroField t*neckPotential t*filledFirstWeightedValue c δ a q t)
      ((1-2*neckPotential t)*filledFirstWeightedJetFirst c δ a q t)
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at h
    nlinarith only [h,hm0,hm1,hv,hj]

theorem filledFirstWeightedCorrection_lipschitzOn {c δ A a : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    LipschitzOnWith ⟨5*((2+5*filledFirstSizeConstant δ)*A),by
      positivity [filledFirstSizeConstant_nonneg hδ1]⟩ (filledFirstWeightedCorrection c δ a q) (Ici a) := by
  apply (convex_Ici a).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (fun t ht => (hasDerivWithinAt_filledFirstWeightedCorrection hδ hA ht hq hdecay).hasFDerivWithinAt)
  intro t ht
  change ‖ContinuousLinearMap.toSpanSingleton ℝ _‖≤_
  simpa only [ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs] using
    (filledFirstWeightedCorrection_bounds hc ha hw hδ hδ1 hA ht hq hdecay).2

theorem filledFirstWeightedCorrection_holder_bound {c δ A a α x y : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (hα0 : 0≤α) (hα1 : α≤1)
    (hx : a≤x) (hy : a≤y) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledFirstWeightedCorrection c δ a q x-filledFirstWeightedCorrection c δ a q y|≤
      (5*((2+5*filledFirstSizeConstant δ)*A))*|x-y|^α := by
  have hS : 0≤(2+5*filledFirstSizeConstant δ)*A := by positivity [filledFirstSizeConstant_nonneg hδ1]
  have hl := filledFirstWeightedCorrection_lipschitzOn hc ha hw hδ hδ1 hA hq hdecay
  have h := Holder.bounded_lipschitz_holder_bound
    (f := fun s : Ici a => filledFirstWeightedCorrection c δ a q s.val)
    (B := (2+5*filledFirstSizeConstant δ)*A) (L := 5*((2+5*filledFirstSizeConstant δ)*A)) (by positivity) (by linarith only [hS]) hα0 hα1
    (fun s => (filledFirstWeightedCorrection_bounds hc ha hw hδ hδ1 hA s.property hq hdecay).1)
    (fun s t => by simpa only [Real.dist_eq,Subtype.dist_eq,NNReal.coe_mk] using!
      hl.dist_le_mul s.val s.property t.val t.property) ⟨x,hx⟩ ⟨y,hy⟩
  simpa only [Subtype.dist_eq,Real.dist_eq] using h

theorem filledFirstWeighted_lower_holder_bounds {c δ A a α x y : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (hα0 : 0≤α) (hα1 : α≤1)
    (hx : a≤x) (hy : a≤y) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s)) :
    |filledFirstWeightedValue c δ a q x-filledFirstWeightedValue c δ a q y|≤
      (2*((2+5*filledFirstSizeConstant δ)*A))*|x-y|^α ∧
    |filledFirstWeightedFirst c δ a q x-filledFirstWeightedFirst c δ a q y|≤
      (2*((2+5*filledFirstSizeConstant δ)*A))*|x-y|^α := by
  let S := (2+5*filledFirstSizeConstant δ)*A
  have hS : 0≤S := by dsimp [S]; positivity [filledFirstSizeConstant_nonneg hδ1]
  have hb (s : Ici a) := filledFirstWeighted_raw_size_bound hc ha hw hδ hδ1 hA s.property hq hdecay
  have apply_bound (f : ℝ → ℝ) (hf : ∀ s : Ici a, |f s.val|≤S)
      (hl : LipschitzOnWith ⟨S,hS⟩ f (Ici a)) : |f x-f y|≤(2*S)*|x-y|^α := by
    have h := Holder.bounded_lipschitz_holder_bound (f := fun s : Ici a => f s.val)
      (B := S) (L := 2*S) (by positivity) le_rfl hα0 hα1 hf
      (fun s t => by
        have h : |f s.val-f t.val|≤S*|s.val-t.val| := by
          simpa only [Real.dist_eq,NNReal.coe_mk] using! hl.dist_le_mul s.val s.property t.val t.property
        have hm := mul_le_mul_of_nonneg_right (show S≤2*S by linarith only [hS]) (abs_nonneg (s.val-t.val))
        simpa only [Subtype.dist_eq,Real.dist_eq] using h.trans hm) ⟨x,hx⟩ ⟨y,hy⟩
    simpa only [Subtype.dist_eq,Real.dist_eq] using h
  constructor
  · apply apply_bound _ _ (filledFirstWeightedValue_lipschitzOn hc ha hw hδ hδ1 hA hq hdecay)
    intro s
    have h := hb s
    dsimp [S]
    nlinarith only [h,abs_nonneg (filledFirstWeightedFirst c δ a q s.val),abs_nonneg (filledFirstWeightedSecond c δ a q s.val)]
  · apply apply_bound _ _ (filledFirstWeightedFirst_lipschitzOn hc ha hw hδ hδ1 hA hq hdecay)
    intro s
    have h := hb s
    dsimp [S]
    nlinarith only [h,abs_nonneg (filledFirstWeightedValue c δ a q s.val),abs_nonneg (filledFirstWeightedSecond c δ a q s.val)]

theorem filledFirstWeightedJetSecond_holder_bound {c δ A a α H x y : ℝ}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (hα0 : 0≤α) (hα1 : α≤1)
    (hx : a≤x) (hy : a≤y) {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s))
    (hholder : ∀ s t : ℝ, a≤s → a≤t →
      |Real.exp (δ*s)*q s-Real.exp (δ*t)*q t|≤H*|s-t|^α) :
    |filledFirstWeightedJetSecond c δ a q x-filledFirstWeightedJetSecond c δ a q y|≤
      (H+13*((2+5*filledFirstSizeConstant δ)*A))*|x-y|^α := by
  obtain ⟨h0,h1⟩ := filledFirstWeighted_lower_holder_bounds hc ha hw hδ hδ1 hA hα0 hα1 hx hy hq hdecay
  have hR := filledFirstWeightedCorrection_holder_bound hc ha hw hδ hδ1 hA hα0 hα1 hx hy hq hdecay
  have hQ := hholder x y hx hy
  let v0 := filledFirstWeightedValue c δ a q x-filledFirstWeightedValue c δ a q y
  let v1 := filledFirstWeightedFirst c δ a q x-filledFirstWeightedFirst c δ a q y
  let vR := filledFirstWeightedCorrection c δ a q x-filledFirstWeightedCorrection c δ a q y
  let vQ := Real.exp (δ*x)*q x-Real.exp (δ*y)*q y
  have he : filledFirstWeightedJetSecond c δ a q x-filledFirstWeightedJetSecond c δ a q y=
      (δ^2+1)*v0+2*δ*v1+vQ+(vR-v0) := by
    dsimp [filledFirstWeightedJetSecond,filledFirstWeightedJetFirst,filledFirstWeightedSecond,
      filledFirstWeightedCorrection,filledFirstWeightedValue,v0,v1,vR,vQ]
    ring
  have he' : filledFirstWeightedJetSecond c δ a q x-filledFirstWeightedJetSecond c δ a q y=
      δ^2*v0+2*δ*v1+vQ+vR := by rw [he]; ring
  have ht0 := abs_add_le (δ^2*v0) (2*δ*v1)
  have ht1 := abs_add_le (δ^2*v0+2*δ*v1) vQ
  have ht2 := abs_add_le (δ^2*v0+2*δ*v1+vQ) vR
  simp only [abs_mul,abs_pow,abs_of_nonneg hδ,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht0
  have hd2 : δ^2≤1 := by nlinarith only [hδ,hδ1.le]
  have hm0 := mul_le_mul_of_nonneg_right hd2 (abs_nonneg v0)
  have hm1 := mul_le_mul_of_nonneg_right hδ1.le (abs_nonneg v1)
  change |v0|≤_ at h0
  change |v1|≤_ at h1
  change |vR|≤_ at hR
  change |vQ|≤_ at hQ
  rw [he']
  have hp : 0≤((2+5*filledFirstSizeConstant δ)*A)*|x-y|^α := by positivity [filledFirstSizeConstant_nonneg hδ1]
  nlinarith only [ht0,ht1,ht2,hm0,hm1,h0,h1,hR,hQ,hp]

theorem filledFirstWeightedJetSecond_holderWith {c δ A a : ℝ} {α H : ℝ≥0}
    (hc : 1/2≤c) (ha : 0≤a) (hw : zeroField a=c)
    (hδ : 0≤δ) (hδ1 : δ<1) (hA : 0≤A) (hα1 : (α : ℝ)≤1)
    {q : ℝ → ℝ} (hq : Continuous q)
    (hdecay : ∀ s : ℝ, a≤s → |q s|≤A*Real.exp (-δ*s))
    (hholder : HolderWith H α (fun s : Ici a => Real.exp (δ*s.val)*q s.val)) :
    HolderWith (⟨(H : ℝ)+13*((2+5*filledFirstSizeConstant δ)*A),by
      positivity [filledFirstSizeConstant_nonneg hδ1]⟩ : ℝ≥0) α
      (fun s : Ici a => filledFirstWeightedJetSecond c δ a q s.val) := by
  apply Holder.holderWith_of_real_bound
  intro x y
  have hraw (s t : ℝ) (hs : a≤s) (ht : a≤t) :
      |Real.exp (δ*s)*q s-Real.exp (δ*t)*q t|≤(H : ℝ)*|s-t|^(α : ℝ) := by
    simpa only [Subtype.dist_eq,Real.dist_eq] using! hholder.dist_le ⟨s,hs⟩ ⟨t,ht⟩
  simpa only [Subtype.dist_eq,Real.dist_eq] using!
    filledFirstWeightedJetSecond_holder_bound hc ha hw hδ hδ1 hA α.coe_nonneg hα1 x.property y.property hq hdecay hraw

end Steklov.Realization.Analytic

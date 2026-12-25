module

public import SteklovLean.Realization.Finite.ScaledHolderAlgebra

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A fixed explicit all-order product constant, independent of radius,
functions, domain diameter after scaling, and alpha in the source range. -/
def productConstant : ℕ → ℕ
  | 0 => 1
  | k+1 => 1+6*productConstant k


theorem eSupNormOn_le_eScaledHolderNorm (s : Set E) (k : ℕ) (a r : ℝ) (u : E → F) :
    eSupNormOn s u ≤ eScaledHolderNorm s k a r u := by
  simpa only [pow_zero,ENNReal.ofReal_one,one_mul,eSupNormOn_jet_zero] using
    weighted_jet_sup_le_eScaledHolderNorm s k 0 a r u (Nat.zero_le k)

/-- The exact source recursion controls the radius-weighted derivative norm. -/
theorem eScaledHolderNorm_weighted_derivative_le (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) (k : ℕ) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal r * eScaledHolderNorm s k a r (_root_.fderivWithin ℝ u s) ≤
      eScaledHolderNorm s (k+1) a r u := by
  rw [eScaledHolderNorm_succ s hs u k a hr]
  exact le_add_left le_rfl

/-- Zero-order FULL bilinear source norm inequality, not just membership. -/
theorem eScaledHolderNorm_zero_bilinear_le (s : Set E) (a r : ℝ)
    (B : F →L[ℝ] G →L[ℝ] H) (f : E → F) (g : E → G) :
    eScaledHolderNorm s 0 a r (fun x => B (f x) (g x)) ≤
      ENNReal.ofReal ‖B‖ * eScaledHolderNorm s 0 a r f * eScaledHolderNorm s 0 a r g := by
  simp only [eScaledHolderNorm_zero_order]
  calc
    _ ≤ ENNReal.ofReal ‖B‖ * (eSupNormOn s f * eSupNormOn s g) + ENNReal.ofReal (r^a) *
        (ENNReal.ofReal ‖B‖ * (eSupNormOn s f * eHolderSeminormOn s a g +
          eHolderSeminormOn s a f * eSupNormOn s g)) :=
      add_le_add (eSupNormOn_bilinear_le s B f g) (mul_le_mul' le_rfl (eHolderSeminormOn_bilinear_le s a B f g))
    _ ≤ (ENNReal.ofReal ‖B‖ * (eSupNormOn s f * eSupNormOn s g) + ENNReal.ofReal (r^a) *
        (ENNReal.ofReal ‖B‖ * (eSupNormOn s f * eHolderSeminormOn s a g +
          eHolderSeminormOn s a f * eSupNormOn s g))) +
        ENNReal.ofReal ‖B‖ * (ENNReal.ofReal (r^a)*eHolderSeminormOn s a f) *
          (ENNReal.ofReal (r^a)*eHolderSeminormOn s a g) := le_self_add
    _ = _ := by ring

/-- FULL quantitative all-order bilinear estimate for the ORIGINAL scaled
norm, with explicit universal productConstant(k) and actual operator norm. -/
theorem eScaledHolderNorm_bilinear_le {s : Set E} (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    (k : ℕ) (B : F →L[ℝ] G →L[ℝ] H) {a r : ℝ} {f : E → F} {g : E → G}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) :
    eScaledHolderNorm s k a r (fun x => B (f x) (g x)) ≤
      (productConstant k : ℝ≥0∞) * ENNReal.ofReal ‖B‖ * eScaledHolderNorm s k a r f * eScaledHolderNorm s k a r g := by
  induction k generalizing F G H with
  | zero => simpa only [productConstant,Nat.cast_one,one_mul] using eScaledHolderNorm_zero_bilinear_le s a r B f g
  | succ k ih =>
    have hD : 0 < 2*r := by linarith [hf.2.2.1]
    have hfk := hf.of_order_le (Nat.le_succ k) hs huq hD hd
    have hgk := hg.of_order_le (Nat.le_succ k) hs huq hD hd
    have hDf := hf.fderivWithin huq
    have hDg := hg.fderivWithin huq
    letI : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
    letI : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
    letI : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
    letI : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
    letI : NormedAddCommGroup (E →L[ℝ] H) := inferInstance
    letI : NormedSpace ℝ (E →L[ℝ] H) := inferInstance
    let BR : F →L[ℝ] (E →L[ℝ] G) →L[ℝ] (E →L[ℝ] H) := B.precompR E
    let BL : (E →L[ℝ] F) →L[ℝ] G →L[ℝ] (E →L[ℝ] H) := B.precompL E
    let R := fun x => B.precompR E (f x) (_root_.fderivWithin ℝ g s x)
    let L := fun x => B.precompL E (_root_.fderivWithin ℝ f s x) (g x)
    have hR : MemScaledHolder s k a r R := memScaledHolder_bilinear hs huq hD hd k (B.precompR E) hfk hDg
    have hL : MemScaledHolder s k a r L := memScaledHolder_bilinear hs huq hD hd k (B.precompL E) hDf hgk
    have he : EqOn (_root_.fderivWithin ℝ (fun x => B (f x) (g x)) s) (fun x => R x+L x) s := by
      intro x hx
      exact B.fderivWithin_of_bilinear (hf.2.2.2.1.differentiableOn (by norm_num) x hx)
        (hg.2.2.2.1.differentiableOn (by norm_num) x hx) (huq x hx)
    have hpreR : ENNReal.ofReal ‖BR‖ ≤ ENNReal.ofReal ‖B‖ :=
      ENNReal.ofReal_le_ofReal (show ‖BR‖ ≤ ‖B‖ from ContinuousLinearMap.norm_precompR_le E B)
    have hpreL : ENNReal.ofReal ‖BL‖ ≤ ENNReal.ofReal ‖B‖ :=
      ENNReal.ofReal_le_ofReal (show ‖BL‖ ≤ ‖B‖ from ContinuousLinearMap.norm_precompL_le E B)
    have hRw : ENNReal.ofReal r * eScaledHolderNorm s k a r R ≤
        (3*(productConstant k : ℝ≥0∞)) * ENNReal.ofReal ‖B‖ *
          eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g := by
      calc
        _ ≤ ENNReal.ofReal r * ((productConstant k : ℝ≥0∞) * ENNReal.ofReal ‖BR‖ *
            eScaledHolderNorm s k a r f * eScaledHolderNorm s k a r (_root_.fderivWithin ℝ g s)) :=
          mul_le_mul' le_rfl (ih BR hfk hDg)
        _ = (productConstant k : ℝ≥0∞) * ENNReal.ofReal ‖BR‖ * eScaledHolderNorm s k a r f *
            (ENNReal.ofReal r * eScaledHolderNorm s k a r (_root_.fderivWithin ℝ g s)) := by ring
        _ ≤ (productConstant k : ℝ≥0∞) * ENNReal.ofReal ‖B‖ * (3*eScaledHolderNorm s (k+1) a r f) *
            eScaledHolderNorm s (k+1) a r g :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hpreR)
            (hf.eNorm_lower_order_le_three (Nat.lt_succ_self k) hs huq hd))
            (eScaledHolderNorm_weighted_derivative_le s huq g k a hf.2.2.1)
        _ = _ := by ring
    have hLw : ENNReal.ofReal r * eScaledHolderNorm s k a r L ≤
        (3*(productConstant k : ℝ≥0∞)) * ENNReal.ofReal ‖B‖ *
          eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g := by
      calc
        _ ≤ ENNReal.ofReal r * ((productConstant k : ℝ≥0∞) * ENNReal.ofReal ‖BL‖ *
            eScaledHolderNorm s k a r (_root_.fderivWithin ℝ f s) * eScaledHolderNorm s k a r g) :=
          mul_le_mul' le_rfl (ih BL hDf hgk)
        _ = (productConstant k : ℝ≥0∞) * ENNReal.ofReal ‖BL‖ *
            (ENNReal.ofReal r * eScaledHolderNorm s k a r (_root_.fderivWithin ℝ f s)) * eScaledHolderNorm s k a r g := by ring
        _ ≤ (productConstant k : ℝ≥0∞) * ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f *
            (3*eScaledHolderNorm s (k+1) a r g) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hpreL)
            (eScaledHolderNorm_weighted_derivative_le s huq f k a hf.2.2.1))
            (hg.eNorm_lower_order_le_three (Nat.lt_succ_self k) hs huq hd)
        _ = _ := by ring
    have hSup : eSupNormOn s (fun x => B (f x) (g x)) ≤
        ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g :=
      (eSupNormOn_bilinear_le s B f g).trans (by
        rw [← mul_assoc]
        exact mul_le_mul' (mul_le_mul' le_rfl (eSupNormOn_le_eScaledHolderNorm s (k+1) a r f))
          (eSupNormOn_le_eScaledHolderNorm s (k+1) a r g))
    rw [eScaledHolderNorm_succ s huq _ k a hf.2.2.1,eScaledHolderNorm_congr s k a r he]
    calc
      _ ≤ (ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g) +
          ENNReal.ofReal r * (eScaledHolderNorm s k a r R + eScaledHolderNorm s k a r L) :=
        add_le_add hSup (mul_le_mul' le_rfl (eScaledHolderNorm_add_le s huq k a r hR.2.2.2.1 hL.2.2.2.1))
      _ ≤ (ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g) +
          ((3*(productConstant k : ℝ≥0∞)) * ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g +
          (3*(productConstant k : ℝ≥0∞)) * ENNReal.ofReal ‖B‖ * eScaledHolderNorm s (k+1) a r f * eScaledHolderNorm s (k+1) a r g) := by
        rw [mul_add]
        exact add_le_add le_rfl (add_le_add hRw hLw)
      _ = _ := by simp only [productConstant,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]; ring

/-- The complete actual finite REAL source norm inequality at EVERY order. -/
theorem scaledHolderNorm_bilinear_le {s : Set E} (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    (k : ℕ) (B : F →L[ℝ] G →L[ℝ] H) {a r : ℝ} {f : E → F} {g : E → G}
    (hf : MemScaledHolder s k a r f) (hg : MemScaledHolder s k a r g)
    (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) :
    scaledHolderNorm s k a r (fun x => B (f x) (g x)) ≤
      (productConstant k : ℝ) * ‖B‖ * scaledHolderNorm s k a r f * scaledHolderNorm s k a r g := by
  have hfinite : (productConstant k : ℝ≥0∞) * ENNReal.ofReal ‖B‖ *
      eScaledHolderNorm s k a r f * eScaledHolderNorm s k a r g < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top) hf.2.2.2.2) hg.2.2.2.2
  have h := ENNReal.toReal_mono hfinite.ne (eScaledHolderNorm_bilinear_le hs huq k B hf hg hd)
  simpa only [scaledHolderNorm,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (norm_nonneg B)] using h

/-- Full original scalar product estimate with the same explicit constant. -/
theorem eScaledHolderNorm_mul_le {s : Set E} (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    (k : ℕ) {a r : ℝ} {f g : E → ℝ} (hf : MemScaledHolder s k a r f)
    (hg : MemScaledHolder s k a r g) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) :
    eScaledHolderNorm s k a r (fun x => f x*g x) ≤
      (productConstant k : ℝ≥0∞) * eScaledHolderNorm s k a r f * eScaledHolderNorm s k a r g := by
  have h := eScaledHolderNorm_bilinear_le hs huq k (ContinuousLinearMap.mul ℝ ℝ) hf hg hd
  have hc : ENNReal.ofReal ‖(ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le _ _)
  exact h.trans (by
    simpa only [mul_one] using
      (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc) (le_refl (eScaledHolderNorm s k a r f)))
        (le_refl (eScaledHolderNorm s k a r g))))

theorem scaledHolderNorm_mul_le {s : Set E} (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s)
    (k : ℕ) {a r : ℝ} {f g : E → ℝ} (hf : MemScaledHolder s k a r f)
    (hg : MemScaledHolder s k a r g) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r) :
    scaledHolderNorm s k a r (fun x => f x*g x) ≤
      (productConstant k : ℝ) * scaledHolderNorm s k a r f * scaledHolderNorm s k a r g := by
  have hfinite : (productConstant k : ℝ≥0∞) * eScaledHolderNorm s k a r f * eScaledHolderNorm s k a r g < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hf.2.2.2.2) hg.2.2.2.2
  have h := ENNReal.toReal_mono hfinite.ne (eScaledHolderNorm_mul_le hs huq k hf hg hd)
  simpa only [scaledHolderNorm,ENNReal.toReal_mul,ENNReal.toReal_natCast] using h


end SteklovLean.Realization.Finite.ScaledHolder



module

public import SteklovLean.Realization.Finite.ScaledHolderProductBound

@[expose] public section

noncomputable section
open Set
open scoped ENNReal NNReal Topology BigOperators ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Exact original-domain value control, retaining the actual image condition. -/
theorem eSupNormOn_comp_le (s : Set E) (t : Set F) (f : F → G) (g : E → F)
    (hmap : MapsTo g s t) : eSupNormOn s (f ∘ g) ≤ eSupNormOn t f := by
  apply iSup_le
  intro x
  exact ofReal_norm_le_eSupNormOn t f (g x) (hmap x.property)

/-- Actual finite Holder seminorm controls EVERY original point increment;
no pairwise Holder estimate is an independent assumption. -/
theorem norm_sub_le_holderSeminorm (s : Set E) (a : ℝ) (f : E → F)
    (hfinite : eHolderSeminormOn s a f < ⊤) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f x-f y‖ ≤ (eHolderSeminormOn s a f).toReal * dist x y ^ a := by
  by_cases he : x = y
  · subst y
    simpa using mul_nonneg (show 0 ≤ (eHolderSeminormOn s a f).toReal from ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (show 0 ≤ dist x x from dist_nonneg) a)
  have hp : 0 < dist x y ^ a := Real.rpow_pos_of_pos (dist_pos.mpr he) a
  have h := ENNReal.toReal_mono hfinite.ne (ofReal_holderQuotient_le s a f x y hx hy)
  have hq : ‖f x-f y‖ / dist x y ^ a ≤ (eHolderSeminormOn s a f).toReal := by
    simpa only [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hp.le)] using h
  exact (div_le_iff₀ hp).mp hq

/-- Holder pullback by a genuine Lipschitz inner map, with the exact K^a
factor and ONLY pairs in the original source/target domains. -/
theorem eHolderSeminormOn_comp_lipschitz_inner_le (s : Set E) (t : Set F) (a : ℝ)
    (ha : 0 ≤ a) (f : F → G) (g : E → F) {K : ℝ≥0}
    (hmap : MapsTo g s t) (hg : LipschitzOnWith K g s)
    (hfinite : eHolderSeminormOn t a f < ⊤) :
    eHolderSeminormOn s a (f ∘ g) ≤ ENNReal.ofReal ((K : ℝ)^a) * eHolderSeminormOn t a f := by
  let M := (eHolderSeminormOn t a f).toReal
  have hpoint (x y : E) (hx : x ∈ s) (hy : y ∈ s) :
      ‖f (g x)-f (g y)‖ / dist x y ^ a ≤ M*(K : ℝ)^a := by
    by_cases he : x = y
    · subst y
      simpa using mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg K.coe_nonneg a)
    have hD : 0 < dist x y ^ a := Real.rpow_pos_of_pos (dist_pos.mpr he) a
    have hpow : dist (g x) (g y)^a ≤ (K : ℝ)^a * dist x y^a := by
      rw [← Real.mul_rpow K.coe_nonneg dist_nonneg]
      exact Real.rpow_le_rpow dist_nonneg (hg.dist_le_mul x hx y hy) ha
    apply (div_le_iff₀ hD).mpr
    calc
      _ ≤ M * dist (g x) (g y)^a := norm_sub_le_holderSeminorm t a f hfinite (hmap hx) (hmap hy)
      _ ≤ M * ((K : ℝ)^a * dist x y^a) := mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
      _ = _ := by ring
  have h : eHolderSeminormOn s a (f ∘ g) ≤ ENNReal.ofReal (M*(K : ℝ)^a) := by
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    exact ENNReal.ofReal_le_ofReal (hpoint x y x.property y.property)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hfinite.ne,mul_comm] at h
  exact h


/-- C1 finite original fields on convex domains supply their OWN Lipschitz
constant from the true within-derivative supremum. -/
theorem MemScaledHolder.lipschitzOnWith_derivative_sup {s : Set E} {a r : ℝ} {u : E → F}
    (hu : MemScaledHolder s 1 a r u) (hs : Convex ℝ s) (huq : UniqueDiffOn ℝ s) :
    LipschitzOnWith ⟨(eSupNormOn s (_root_.fderivWithin ℝ u s)).toReal,ENNReal.toReal_nonneg⟩ u s := by
  have hfinite : eSupNormOn s (_root_.fderivWithin ℝ u s) < ⊤ := by
    rw [← eSupNormOn_jet_one s huq]
    exact hu.jet_sup_lt_top (le_refl 1)
  apply hs.lipschitzOnWith_of_nnnorm_fderivWithin_le (hu.2.2.2.1.differentiableOn (by norm_num))
  intro x hx
  have h := ENNReal.toReal_mono hfinite.ne (ofReal_norm_le_eSupNormOn s (_root_.fderivWithin ℝ u s) x hx)
  have hr : ‖_root_.fderivWithin ℝ u s x‖ ≤ (eSupNormOn s (_root_.fderivWithin ℝ u s)).toReal := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using h
  exact_mod_cast hr

/-- Exact source zero-order composition estimate before scale normalization. -/
theorem eScaledHolderNorm_zero_comp_le (s : Set E) (t : Set F) (a r : ℝ)
    (ha : 0 ≤ a) (f : F → G) (g : E → F) {K : ℝ≥0}
    (hmap : MapsTo g s t) (hg : LipschitzOnWith K g s) (hfinite : eHolderSeminormOn t a f < ⊤) :
    eScaledHolderNorm s 0 a r (f ∘ g) ≤ eSupNormOn t f +
      ENNReal.ofReal (r^a) * (ENNReal.ofReal ((K : ℝ)^a) * eHolderSeminormOn t a f) := by
  rw [eScaledHolderNorm_zero_order]
  exact add_le_add (eSupNormOn_comp_le s t f g hmap)
    (mul_le_mul' le_rfl (eHolderSeminormOn_comp_lipschitz_inner_le s t a ha f g hmap hg hfinite))

/-- Zero-order composition preserves the ACTUAL finite source class.
The inner map is original C0 and Lipschitz on the actual original domain. -/
theorem MemScaledHolder.comp_zero_order {s : Set E} {t : Set F} {a r R : ℝ}
    {f : F → G} {g : E → F} (hf : MemScaledHolder t 0 a R f)
    (hg : ContDiffOn ℝ 0 g s) (hr : 0 < r) {K : ℝ≥0}
    (hmap : MapsTo g s t) (hLip : LipschitzOnWith K g s) : MemScaledHolder s 0 a r (f ∘ g) := by
  have hH : eHolderSeminormOn t a f < ⊤ := by
    simpa only [eHolderSeminormOn_jet_zero] using hf.top_holder_lt_top
  have hS : eSupNormOn t f < ⊤ := by
    simpa only [eSupNormOn_jet_zero] using hf.jet_sup_lt_top (le_refl 0)
  refine ⟨hf.1,hf.2.1,hr,hf.2.2.2.1.comp hg hmap,?_⟩
  exact lt_of_le_of_lt (eScaledHolderNorm_zero_comp_le s t a r hf.1.le f g hmap hLip hH)
    (ENNReal.add_lt_top.mpr ⟨hS,ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH)⟩)

/-- Exact scale normalization with DIFFERENT original source/target radii. -/
theorem composition_weight_identity {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (K : ℝ≥0) (a : ℝ) :
    r^a * (K : ℝ)^a = ((r*(K : ℝ)/R)^a) * R^a := by
  rw [Real.div_rpow (mul_nonneg hr.le K.coe_nonneg) hR.le,Real.mul_rpow hr.le K.coe_nonneg]
  exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR a).ne').symm

/-- The FULL original zero-order norm composition estimate has the actual
dimensionless scale factor (r*K/R)^a, not a hidden inverse-radius loss. -/
theorem eScaledHolderNorm_zero_comp_scaled_le {s : Set E} {t : Set F} {a r R : ℝ}
    {f : F → G} {g : E → F} (hf : MemScaledHolder t 0 a R f) (hr : 0 < r) {K : ℝ≥0}
    (hmap : MapsTo g s t) (hLip : LipschitzOnWith K g s) :
    eScaledHolderNorm s 0 a r (f ∘ g) ≤
      (1+ENNReal.ofReal ((r*(K : ℝ)/R)^a)) * eScaledHolderNorm t 0 a R f := by
  have hH : eHolderSeminormOn t a f < ⊤ := by
    simpa only [eHolderSeminormOn_jet_zero] using hf.top_holder_lt_top
  have hw : ENNReal.ofReal (r^a) * ENNReal.ofReal ((K : ℝ)^a) =
      ENNReal.ofReal ((r*(K : ℝ)/R)^a) * ENNReal.ofReal (R^a) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr a).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg (mul_nonneg hr.le K.coe_nonneg) hf.2.2.1.le) a),
      composition_weight_identity hr hf.2.2.1 K a]
  have htop : ENNReal.ofReal (R^a)*eHolderSeminormOn t a f ≤ eScaledHolderNorm t 0 a R f := by
    rw [eScaledHolderNorm_zero_order]
    exact le_add_left le_rfl
  calc
    _ ≤ eSupNormOn t f + ENNReal.ofReal (r^a) * (ENNReal.ofReal ((K : ℝ)^a)*eHolderSeminormOn t a f) :=
      eScaledHolderNorm_zero_comp_le s t a r hf.1.le f g hmap hLip hH
    _ = eSupNormOn t f + ENNReal.ofReal ((r*(K : ℝ)/R)^a) *
        (ENNReal.ofReal (R^a)*eHolderSeminormOn t a f) := by rw [← mul_assoc,hw,mul_assoc]
    _ ≤ eScaledHolderNorm t 0 a R f + ENNReal.ofReal ((r*(K : ℝ)/R)^a)*eScaledHolderNorm t 0 a R f :=
      add_le_add (eSupNormOn_le_eScaledHolderNorm t 0 a R f) (mul_le_mul' le_rfl htop)
    _ = _ := by ring

/-- The complete finite REAL source norm estimate, with every toReal
prerequisite derived and both physical scales explicit. -/
theorem scaledHolderNorm_zero_comp_scaled_le {s : Set E} {t : Set F} {a r R : ℝ}
    {f : F → G} {g : E → F} (hf : MemScaledHolder t 0 a R f) (hr : 0 < r) {K : ℝ≥0}
    (hmap : MapsTo g s t) (hLip : LipschitzOnWith K g s) :
    scaledHolderNorm s 0 a r (f ∘ g) ≤ (1+(r*(K : ℝ)/R)^a)*scaledHolderNorm t 0 a R f := by
  have hfinite : (1+ENNReal.ofReal ((r*(K : ℝ)/R)^a))*eScaledHolderNorm t 0 a R f < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨by simp,ENNReal.ofReal_lt_top⟩) hf.2.2.2.2
  have h := ENNReal.toReal_mono hfinite.ne (eScaledHolderNorm_zero_comp_scaled_le hf hr hmap hLip)
  simpa only [scaledHolderNorm,ENNReal.toReal_mul,
    ENNReal.toReal_add (by simp : (1 : ℝ≥0∞) ≠ ⊤) ENNReal.ofReal_ne_top,
    ENNReal.toReal_one,ENNReal.toReal_ofReal (Real.rpow_nonneg
      (div_nonneg (mul_nonneg hr.le K.coe_nonneg) hf.2.2.1.le) a)] using h


/-- ALL-ORDER composition closure for the original finite source classes,
with original image and inner Lipschitz hypotheses explicit. The latter
is necessary already at order zero and can be DERIVED from C1 geometry. -/
theorem memScaledHolder_comp {s : Set E} {t : Set F} (hs : Convex ℝ s)
    (hsq : UniqueDiffOn ℝ s) (htq : UniqueDiffOn ℝ t)
    {D : ℝ} (hD : 0 < D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    (k : ℕ) {a r R : ℝ} {f : F → G} {g : E → F}
    (hf : MemScaledHolder t k a R f) (hg : MemScaledHolder s k a r g)
    {K : ℝ≥0} (hLip : LipschitzOnWith K g s) (hmap : MapsTo g s t) :
    MemScaledHolder s k a r (f ∘ g) := by
  induction k generalizing G with
  | zero => exact hf.comp_zero_order hg.2.2.2.1 hg.2.2.1 hmap hLip
  | succ k ih =>
    have hgk := hg.of_order_le (Nat.le_succ k) hs hsq hD hd
    have hDf := hf.fderivWithin htq
    have hDg := hg.fderivWithin hsq
    have houter : MemScaledHolder s k a r ((_root_.fderivWithin ℝ f t) ∘ g) := ih hDf hgk
    have hder : MemScaledHolder s k a r (fun x =>
        (_root_.fderivWithin ℝ f t (g x)).comp (_root_.fderivWithin ℝ g s x)) :=
      memScaledHolder_bilinear hs hsq hD hd k (ContinuousLinearMap.compL ℝ E F G) houter hDg
    have he : EqOn (fun x => (_root_.fderivWithin ℝ f t (g x)).comp (_root_.fderivWithin ℝ g s x))
        (_root_.fderivWithin ℝ (f ∘ g) s) s := by
      intro x hx
      exact (fderivWithin_comp x (hf.2.2.2.1.differentiableOn (by norm_num) (g x) (hmap hx))
        (hg.2.2.2.1.differentiableOn (by norm_num) x hx) hmap (hsq x hx)).symm
    apply (memScaledHolder_succ_iff s hsq _ k a hg.2.2.1).mpr
    refine ⟨(hf.2.2.2.1.comp hg.2.2.2.1 hmap).differentiableOn (by norm_num),?_,hder.congr he⟩
    apply lt_of_le_of_lt (eSupNormOn_comp_le s t f g hmap)
    simpa only [eSupNormOn_jet_zero] using hf.jet_sup_lt_top (Nat.zero_le (k+1))

/-- At EVERY positive order, the original inner finite class supplies its
own Lipschitz constant, so no independent Lipschitz premise remains. -/
theorem memScaledHolder_comp_positive_order {s : Set E} {t : Set F} (hs : Convex ℝ s)
    (hsq : UniqueDiffOn ℝ s) (htq : UniqueDiffOn ℝ t)
    {D : ℝ} (hD : 0 < D) (hd : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D)
    {k : ℕ} (hk : 1 ≤ k) {a r R : ℝ} {f : F → G} {g : E → F}
    (hf : MemScaledHolder t k a R f) (hg : MemScaledHolder s k a r g)
    (hmap : MapsTo g s t) : MemScaledHolder s k a r (f ∘ g) := by
  have hg1 := hg.of_order_le hk hs hsq hD hd
  exact memScaledHolder_comp hs hsq htq hD hd k hf hg (hg1.lipschitzOnWith_derivative_sup hs hsq) hmap


end SteklovLean.Realization.Finite.ScaledHolder



module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.HolderNorm

@[expose] public section

noncomputable section
open Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.ScaledHolder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Extended supremum norm. Infinite values remain infinite on unbounded
functions, instead of being converted silently to zero. -/
def eSupNormOn (s : Set E) (f : E → F) : ℝ≥0∞ := ⨆ x : s, ENNReal.ofReal ‖f x‖

/-- Literal Holder quotient supremum, using ONLY pairs in the actual domain.
In particular straight-boundary estimates are one-sided. -/
def eHolderSeminormOn (s : Set E) (a : ℝ) (f : E → F) : ℝ≥0∞ :=
  ⨆ x : s, ⨆ y : s, ENNReal.ofReal (‖f x-f y‖ / dist (x : E) y ^ a)

/-- The EXACT source sum, with the true within-domain iterated Frechet
jets and the full highest-jet Holder seminorm. -/
def eScaledHolderNorm (s : Set E) (k : ℕ) (a r : ℝ) (u : E → F) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (k+1), ENNReal.ofReal (r^j) *
    eSupNormOn s (iteratedFDerivWithin ℝ j u s)) +
  ENNReal.ofReal (r^((k : ℝ)+a)) * eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s)

/-- Finiteness and actual Ck regularity, on the stated original domain.
This does not assume any extension across its boundary. -/
def MemScaledHolder (s : Set E) (k : ℕ) (a r : ℝ) (u : E → F) : Prop :=
  0 < a ∧ a < 1 ∧ 0 < r ∧ ContDiffOn ℝ k u s ∧ eScaledHolderNorm s k a r u < ⊤

/-- Real-valued source expression; estimates using this value must retain
MemScaledHolder, so the extended norm is genuinely finite. -/
def scaledHolderNorm (s : Set E) (k : ℕ) (a r : ℝ) (u : E → F) : ℝ :=
  (eScaledHolderNorm s k a r u).toReal

/-- Positive dilation as an actual continuous linear equivalence. -/
def dilation (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ E r hr
  continuous_toFun := continuous_const_smul r
  continuous_invFun := continuous_const_smul r⁻¹

/-- Exact ALL-ORDER jet rescaling on arbitrary unique-differentiability
domains. The derivatives are the actual within-domain derivatives. -/
theorem iteratedFDerivWithin_dilation (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) {r : ℝ} (hr : r ≠ 0) (j : ℕ) {x : E} (hx : r • x ∈ s) :
    iteratedFDerivWithin ℝ j (fun y => u (r • y)) ((fun y : E => r • y) ⁻¹' s) x =
      r^j • iteratedFDerivWithin ℝ j u s (r • x) := by
  have h := (dilation (E := E) r hr).iteratedFDerivWithin_comp_right u hs hx j
  have he (A : ContinuousMultilinearMap ℝ (fun _ : Fin j => E) F) :
      A.compContinuousLinearMap (fun _ => (dilation (E := E) r hr).toContinuousLinearMap) = r^j • A := by
    apply ContinuousMultilinearMap.ext
    intro m
    change A (fun i => r • m i) = r^j • A m
    rw [A.map_smul_univ]
    simp
  rw [he] at h
  exact h

/-- The actual operator norm of every jet carries exactly r^j under
positive rescaling, including all jets at a straight boundary. -/
theorem norm_iteratedFDerivWithin_dilation (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) {r : ℝ} (hr : 0 < r) (j : ℕ) {x : E} (hx : r • x ∈ s) :
    ‖iteratedFDerivWithin ℝ j (fun y => u (r • y)) ((fun y : E => r • y) ⁻¹' s) x‖ =
      r^j * ‖iteratedFDerivWithin ℝ j u s (r • x)‖ := by
  rw [iteratedFDerivWithin_dilation s hs u hr.ne' j hx,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.le _)]

theorem eSupNormOn_smul (s : Set E) (f : E → F) (a : ℝ) :
    eSupNormOn s (fun x => a • f x) = ENNReal.ofReal |a| * eSupNormOn s f := by
  unfold eSupNormOn
  simp_rw [norm_smul,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg a)]
  exact (ENNReal.mul_iSup _ _).symm

theorem eHolderSeminormOn_smul (s : Set E) (f : E → F) (a b : ℝ) :
    eHolderSeminormOn s b (fun x => a • f x) = ENNReal.ofReal |a| * eHolderSeminormOn s b f := by
  unfold eHolderSeminormOn
  simp_rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_div_assoc,
    ENNReal.ofReal_mul (abs_nonneg a)]
  simp only [ENNReal.mul_iSup]

/-- Supremum norms transport over the actual rescaled domain, with no
boundedness or regularity assumptions and no silently discarded points. -/
theorem eSupNormOn_dilation (s : Set E) (f : E → F) {r : ℝ} (hr : r ≠ 0) :
    eSupNormOn ((fun x : E => r • x) ⁻¹' s) (fun x => f (r • x)) = eSupNormOn s f := by
  unfold eSupNormOn
  apply le_antisymm
  · apply iSup_le
    intro x
    exact le_iSup_of_le (⟨r • (x : E),x.property⟩ : s) le_rfl
  · apply iSup_le
    intro x
    let y : ((fun x : E => r • x) ⁻¹' s) := ⟨r⁻¹ • (x : E),by simpa [smul_smul,hr] using x.property⟩
    have h := le_iSup (fun z : ((fun x : E => r • x) ⁻¹' s) => ENNReal.ofReal ‖f (r • (z : E))‖) y
    simpa only [y,smul_smul,mul_inv_cancel₀ hr,one_smul] using h

/-- Exact pointwise Holder quotient under positive dilation. -/
theorem holderQuotient_dilation (f : E → F) (a : ℝ) {r : ℝ} (hr : 0 < r) (x y : E) :
    ‖f (r • x)-f (r • y)‖ / dist x y ^ a =
      r^a * (‖f (r • x)-f (r • y)‖ / dist (r • x) (r • y) ^ a) := by
  have hd : dist (r • x) (r • y) = r * dist x y := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm]
  rw [hd,Real.mul_rpow hr.le dist_nonneg,← mul_div_assoc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hr a).ne']

/-- The actual Holder seminorm scales by r^a, on the exact rescaled domain. -/
theorem eHolderSeminormOn_dilation (s : Set E) (f : E → F) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    eHolderSeminormOn ((fun x : E => r • x) ⁻¹' s) a (fun x => f (r • x)) =
      ENNReal.ofReal (r^a) * eHolderSeminormOn s a f := by
  unfold eHolderSeminormOn
  simp only [ENNReal.mul_iSup]
  apply le_antisymm
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    rw [holderQuotient_dilation f a hr,ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr a).le]
    exact le_iSup_of_le (⟨r • (x : E),x.property⟩ : s)
      (le_iSup_of_le (⟨r • (y : E),y.property⟩ : s) le_rfl)
  · apply iSup_le
    intro x
    apply iSup_le
    intro y
    let X : ((fun x : E => r • x) ⁻¹' s) := ⟨r⁻¹ • (x : E),by simpa [smul_smul,hr.ne'] using x.property⟩
    let Y : ((fun x : E => r • x) ⁻¹' s) := ⟨r⁻¹ • (y : E),by simpa [smul_smul,hr.ne'] using y.property⟩
    have h : ENNReal.ofReal (‖f (r • (X : E))-f (r • (Y : E))‖ / dist (X : E) Y ^ a) ≤
        ⨆ z : ((fun x : E => r • x) ⁻¹' s), ⨆ w : ((fun x : E => r • x) ⁻¹' s),
          ENNReal.ofReal (‖f (r • (z : E))-f (r • (w : E))‖ / dist (z : E) w ^ a) :=
      le_iSup_of_le X (le_iSup_of_le Y le_rfl)
    rw [holderQuotient_dilation f a hr,ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr a).le] at h
    simpa only [X,Y,smul_smul,mul_inv_cancel₀ hr.ne',one_smul] using h

theorem eSupNormOn_congr (s : Set E) {f g : E → F} (h : EqOn f g s) :
    eSupNormOn s f = eSupNormOn s g := by
  unfold eSupNormOn
  apply iSup_congr
  intro x
  rw [h x.property]

theorem eHolderSeminormOn_congr (s : Set E) (a : ℝ) {f g : E → F} (h : EqOn f g s) :
    eHolderSeminormOn s a f = eHolderSeminormOn s a g := by
  unfold eHolderSeminormOn
  apply iSup_congr
  intro x
  apply iSup_congr
  intro y
  rw [h x.property,h y.property]

/-- Every actual derivative supremum, with exactly its original domain. -/
theorem eSupNormOn_jet_dilation (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) {r : ℝ} (hr : 0 < r) (j : ℕ) :
    eSupNormOn ((fun x : E => r • x) ⁻¹' s)
        (iteratedFDerivWithin ℝ j (fun x => u (r • x)) ((fun x : E => r • x) ⁻¹' s)) =
      ENNReal.ofReal (r^j) * eSupNormOn s (iteratedFDerivWithin ℝ j u s) := by
  have he : EqOn
      (iteratedFDerivWithin ℝ j (fun x => u (r • x)) ((fun x : E => r • x) ⁻¹' s))
      (fun x => r^j • iteratedFDerivWithin ℝ j u s (r • x)) ((fun x : E => r • x) ⁻¹' s) := by
    intro x hx
    exact iteratedFDerivWithin_dilation s hs u hr.ne' j hx
  rw [eSupNormOn_congr _ he,
    eSupNormOn_smul,eSupNormOn_dilation s _ hr.ne',abs_of_nonneg (pow_nonneg hr.le _)]

/-- The highest actual derivative Holder seminorm has EXACT factor r^(k+a),
including both the k derivative factors and the metric Holder factor. -/
theorem eHolderSeminormOn_jet_dilation (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) {r : ℝ} (hr : 0 < r) (k : ℕ) (a : ℝ) :
    eHolderSeminormOn ((fun x : E => r • x) ⁻¹' s) a
        (iteratedFDerivWithin ℝ k (fun x => u (r • x)) ((fun x : E => r • x) ⁻¹' s)) =
      ENNReal.ofReal (r^((k : ℝ)+a)) * eHolderSeminormOn s a (iteratedFDerivWithin ℝ k u s) := by
  have he : EqOn
      (iteratedFDerivWithin ℝ k (fun x => u (r • x)) ((fun x : E => r • x) ⁻¹' s))
      (fun x => r^k • iteratedFDerivWithin ℝ k u s (r • x)) ((fun x : E => r • x) ⁻¹' s) := by
    intro x hx
    exact iteratedFDerivWithin_dilation s hs u hr.ne' k hx
  rw [eHolderSeminormOn_congr _ _ he,
    eHolderSeminormOn_smul,eHolderSeminormOn_dilation s _ a hr,
    abs_of_nonneg (pow_nonneg hr.le _),← mul_assoc,← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rw [Real.rpow_add hr,Real.rpow_natCast]

/-- FULL exact source rescaling law for EVERY k: the scaled norm on the
original domain equals the unit-scale norm of the actual dilated function.
No jet identity, seminorm scaling or finiteness is an input. -/
theorem eScaledHolderNorm_dilation (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) {r : ℝ} (hr : 0 < r) (k : ℕ) (a : ℝ) :
    eScaledHolderNorm ((fun x : E => r • x) ⁻¹' s) k a 1 (fun x => u (r • x)) =
      eScaledHolderNorm s k a r u := by
  unfold eScaledHolderNorm
  simp only [one_pow,Real.one_rpow,ENNReal.ofReal_one,one_mul]
  simp_rw [eSupNormOn_jet_dilation s hs u hr,
    eHolderSeminormOn_jet_dilation s hs u hr]

/-- Real source norms obey the same exact law on the stated finite class. -/
theorem scaledHolderNorm_dilation (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) {r : ℝ} (hr : 0 < r) (k : ℕ) (a : ℝ)
    (_hu : MemScaledHolder s k a r u) :
    scaledHolderNorm ((fun x : E => r • x) ⁻¹' s) k a 1 (fun x => u (r • x)) =
      scaledHolderNorm s k a r u := by
  unfold scaledHolderNorm
  rw [eScaledHolderNorm_dilation s hs u hr k a]

/-- The ENTIRE finite C^(k,a) class is preserved in BOTH directions by
rescaling, with source 0<a<1 and positive physical scale retained. -/
theorem memScaledHolder_dilation_iff (s : Set E) (hs : UniqueDiffOn ℝ s)
    (u : E → F) {r : ℝ} (hr : 0 < r) (k : ℕ) (a : ℝ) :
    MemScaledHolder ((fun x : E => r • x) ⁻¹' s) k a 1 (fun x => u (r • x)) ↔
      MemScaledHolder s k a r u := by
  unfold MemScaledHolder
  rw [eScaledHolderNorm_dilation s hs u hr k a]
  have hc := (dilation (E := E) r hr.ne').contDiffOn_comp_iff (f := u) (s := s) (n := k)
  change (ContDiffOn ℝ k (fun x => u (r • x)) ((fun x : E => r • x) ⁻¹' s) ↔ ContDiffOn ℝ k u s) at hc
  rw [hc]
  simp only [zero_lt_one,hr,true_and]

end SteklovLean.Realization.Finite.ScaledHolder



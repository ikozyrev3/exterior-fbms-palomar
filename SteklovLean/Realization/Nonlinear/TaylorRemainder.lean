module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import SteklovLean.Realization.Analytic.JetCalculus

@[expose] public section

/-! **The quadratic remainder of a smooth function of the jets, in Hölder norm**, for lem:nonlinear. For `Φ (a, w)` of class `C³` near `A × {0}`, `A` compact, the remainder
`N(j) = Φ(a, j) - Φ(a, 0) - D₂Φ(a, 0) j` satisfies `‖N(j) - N(j')‖ ≤ C (‖j‖ + ‖j'‖) ‖j - j'‖` in the norms `HB D h`, with one constant for all `a` with values in `A` and increments at most
`B h` (`exists_remainder_bound`). -/
noncomputable section
namespace Steklov.Realization.Nonlinear
open Analytic.Jets Set Metric
open scoped Topology ContDiff
set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `f` is bounded by `B` on `D`, with increments at most `B h`. -/
structure VB {X V : Type*} [NormedAddCommGroup V] (D : Set X) (h : X → X → ℝ) (B : ℝ) (f : X → V) : Prop where
  bound : ∀ x ∈ D, ‖f x‖ ≤ B
  incr : ∀ x ∈ D, ∀ y ∈ D, ‖f x - f y‖ ≤ B * h x y

/-- The remainder of `Φ` at `w = 0`. -/
def remainder (Φ : E × F → ℝ) (Φ' : E → F → F →L[ℝ] ℝ) (a : E) (w : F) : ℝ := Φ (a, w) - Φ (a, 0) - Φ' a 0 w

/-- The bounds for `D₂Φ` on `A × ball ρ`. -/
structure DerivBounds (Φ : E × F → ℝ) (Φ' : E → F → F →L[ℝ] ℝ) (A : Set E) (ρ K : ℝ) : Prop where
  deriv : ∀ a ∈ A, ∀ w, ‖w‖ ≤ ρ → HasFDerivAt (fun v => Φ (a, v)) (Φ' a w) w
  lip : ∀ a ∈ A, ∀ w w', ‖w‖ ≤ ρ → ‖w'‖ ≤ ρ → ‖Φ' a w - Φ' a w'‖ ≤ K * ‖w - w'‖
  mixed : ∀ a ∈ A, ∀ a' ∈ A, ∀ w, ‖w‖ ≤ ρ → ‖(Φ' a w - Φ' a 0) - (Φ' a' w - Φ' a' 0)‖ ≤ K * ‖a - a'‖ * ‖w‖

omit [NormedSpace ℝ E] in
/-- **The estimate of the remainder in the norms `HB`.** -/
theorem DerivBounds.remainder_sub {Φ : E × F → ℝ} {Φ' : E → F → F →L[ℝ] ℝ} {A : Set E} {ρ K : ℝ} (H : DerivBounds Φ Φ' A ρ K) (hK : 0 ≤ K) {X : Type} {D : Set X} {h : X → X → ℝ}
    (hh : ∀ x y, 0 ≤ h x y) {a : X → E} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ x ∈ D, a x ∈ A) (hinc : ∀ x ∈ D, ∀ y ∈ D, ‖a x - a y‖ ≤ B * h x y) {j j' : X → F} {m m' e : ℝ}
    (hm : 0 ≤ m) (hm' : 0 ≤ m') (he : 0 ≤ e) (hmρ : m ≤ ρ) (hmρ' : m' ≤ ρ) (hj : VB D h m j) (hj' : VB D h m' j') (hd : VB D h e fun x => j x - j' x) :
    HB D h (K * (2 + B) * ((m + m') * e)) fun x => remainder Φ Φ' (a x) (j x) - remainder Φ Φ' (a x) (j' x) := by
  let c (x : X) (t : ℝ) : F := j' x + t • (j x - j' x)
  let f (x : X) (t : ℝ) : F →L[ℝ] ℝ := Φ' (a x) (c x t) - Φ' (a x) 0
  have conv (x : X) (t : ℝ) : c x t = (1 - t) • j' x + t • j x := by simp only [c]; module
  have cb {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {u v : F} {p q : ℝ} (hu : ‖u‖ ≤ p) (hv : ‖v‖ ≤ q) (hp : 0 ≤ p) (hq : 0 ≤ q) : ‖(1 - t) • u + t • v‖ ≤ p + q := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans hu) ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv)
  have c1 {x : X} (hx : x ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖c x t‖ ≤ m + m' := by
    rw [conv, add_comm m]
    exact cb ht (hj'.bound x hx) (hj.bound x hx) hm' hm
  have c2 {x : X} (hx : x ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖c x t‖ ≤ ρ := by
    have := convex_closedBall (0 : F) ρ (mem_closedBall_zero_iff.mpr ((hj'.bound x hx).trans hmρ')) (mem_closedBall_zero_iff.mpr ((hj.bound x hx).trans hmρ))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    rw [conv]
    exact mem_closedBall_zero_iff.mp this
  have c3 {x y : X} (hx : x ∈ D) (hy : y ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖c x t - c y t‖ ≤ (m + m') * h x y := by
    have e1 : c x t - c y t = (1 - t) • (j' x - j' y) + t • (j x - j y) := by simp only [c]; module
    rw [e1, add_mul, add_comm (m * _)]
    exact cb ht (hj'.incr x hx y hy) (hj.incr x hx y hy) (mul_nonneg hm' (hh x y)) (mul_nonneg hm (hh x y))
  have ρ0 : 0 ≤ ρ := hm.trans hmρ
  have z0 : ‖(0 : F)‖ ≤ ρ := norm_zero.trans_le ρ0
  have f1 {x : X} (hx : x ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖f x t‖ ≤ K * (m + m') := by
    have := H.lip _ (ha x hx) _ 0 (c2 hx ht) z0
    rw [sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (c1 hx ht) hK)
  have f2 {x y : X} (hx : x ∈ D) (hy : y ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖f x t - f y t‖ ≤ K * (1 + B) * (m + m') * h x y := by
    have e1 : f x t - f y t = (Φ' (a x) (c x t) - Φ' (a x) (c y t)) + ((Φ' (a x) (c y t) - Φ' (a x) 0) - (Φ' (a y) (c y t) - Φ' (a y) 0)) := by simp only [f]; abel
    have g1 := (H.lip _ (ha x hx) _ _ (c2 hx ht) (c2 hy ht)).trans (mul_le_mul_of_nonneg_left (c3 hx hy ht) hK)
    have g2 := (H.mixed _ (ha x hx) _ (ha y hy) _ (c2 hy ht)).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hinc x hx y hy) hK) (c1 hy ht) (norm_nonneg _)
      (mul_nonneg hK (mul_nonneg hB (hh x y))))
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add g1 g2).trans (le_of_eq (by ring)))
  have dc (x : X) (t : ℝ) : HasDerivAt (c x) (j x - j' x) t :=
    (((hasDerivAt_id t).smul_const (j x - j' x)).const_add (j' x)).congr_deriv (one_smul ℝ _)
  have dT {x : X} (hx : x ∈ D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun s => remainder Φ Φ' (a x) (c x s)) (f x t (j x - j' x)) t :=
    (((H.deriv _ (ha x hx) _ (c2 hx ht)).comp_hasDerivAt t (dc x t)).sub_const _).sub ((Φ' (a x) 0).hasFDerivAt.comp_hasDerivAt t (dc x t))
  have ends (x : X) : remainder Φ Φ' (a x) (c x 1) - remainder Φ Φ' (a x) (c x 0) = remainder Φ Φ' (a x) (j x) - remainder Φ Φ' (a x) (j' x) := by simp [c]
  have M0 : 0 ≤ m + m' := add_nonneg hm hm'
  refine ⟨fun x hx => ?_, fun x hx y hy => ?_⟩
  · have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s => remainder Φ Φ' (a x) (c x s)) (C := K * (m + m') * e) (fun t ht => (dT hx ht).hasDerivWithinAt)
      fun t ht => ((f x t).le_opNorm _).trans (mul_le_mul (f1 hx (Ico_subset_Icc_self ht)) (hd.bound x hx) (norm_nonneg _) (mul_nonneg hK M0))
    rw [ends, Real.norm_eq_abs] at this
    refine this.trans ?_
    have := mul_nonneg (mul_nonneg hK (mul_nonneg M0 he)) (by linarith : 0 ≤ 1 + B)
    linarith
  · have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s => remainder Φ Φ' (a x) (c x s) - remainder Φ Φ' (a y) (c y s)) (C := K * (2 + B) * ((m + m') * e) * h x y)
      (fun t ht => ((dT hx ht).sub (dT hy ht)).hasDerivWithinAt) fun t ht => ?_
    · rw [Real.norm_eq_abs] at this
      refine (le_of_eq (congrArg abs ?_)).trans this
      rw [← ends x, ← ends y]
      ring
    · have ht' := Ico_subset_Icc_self ht
      have e1 : f x t (j x - j' x) - f y t (j y - j' y) = (f x t - f y t) (j x - j' x) + f y t ((j x - j' x) - (j y - j' y)) := by
        generalize f x t = p
        generalize f y t = q
        simp only [sub_apply, map_sub]
        ring
      have g1 := ((f x t - f y t).le_opNorm (j x - j' x)).trans (mul_le_mul (f2 hx hy ht') (hd.bound x hx) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg hK (by linarith)) M0) (hh x y)))
      have g2 := ((f y t).le_opNorm ((j x - j' x) - (j y - j' y))).trans (mul_le_mul (f1 hy ht') (hd.incr x hx y hy) (norm_nonneg _) (mul_nonneg hK M0))
      rw [e1]
      exact (norm_add_le _ _).trans ((add_le_add g1 g2).trans (le_of_eq (by ring)))

/-- **A `C³` function satisfies the bounds**, near `w = 0` and uniformly on a compact set of parameters. -/
theorem exists_derivBounds [FiniteDimensional ℝ F] {Φ : E × F → ℝ} {O : Set (E × F)} (hO : IsOpen O) (hΦ : ContDiffOn ℝ 3 Φ O) {A : Set E} (hA : IsCompact A)
    (hAO : ∀ a ∈ A, (a, (0 : F)) ∈ O) : ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ (∀ a ∈ A, ∀ w : F, ‖w‖ ≤ ρ → (a, w) ∈ O) ∧
      DerivBounds Φ (fun a w => (fderiv ℝ Φ (a, w)).comp (ContinuousLinearMap.inr ℝ E F)) A ρ K := by
  let R := ContinuousLinearMap.inr ℝ E F
  -- a neighbourhood A × closedBall ρ in O
  obtain ⟨U, V, -, hV, hAU, h0V, hUV⟩ := generalized_tube_lemma hA (isCompact_singleton (x := (0 : F))) hO (by
    rintro ⟨a, w⟩ ⟨ha, hw⟩
    rw [show w = 0 from hw]
    exact hAO a ha)
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds (h0V rfl))
  have inO : ∀ a ∈ A, ∀ w : F, ‖w‖ ≤ ρ → (a, w) ∈ O := fun a ha w hw => hUV ⟨hAU ha, hρV (mem_closedBall_zero_iff.mpr hw)⟩
  let S : Set (E × F) := A ×ˢ closedBall 0 ρ
  have hS : IsCompact S := hA.prod (isCompact_closedBall 0 ρ)
  have hSO : S ⊆ O := fun p hp => inO p.1 hp.1 p.2 (mem_closedBall_zero_iff.mp hp.2)
  let g : E × F → F →L[ℝ] ℝ := fun p => (fderiv ℝ Φ p).comp R
  have hg : ContDiffOn ℝ 2 g O := (hΦ.fderiv_of_isOpen hO (by norm_num)).clm_comp contDiffOn_const
  let G : E × F → F →L[ℝ] F →L[ℝ] ℝ := fun p => (fderiv ℝ g p).comp R
  have hG : ContDiffOn ℝ 1 G O := (hg.fderiv_of_isOpen hO (by norm_num)).clm_comp contDiffOn_const
  obtain ⟨K₁, hK₁⟩ := hS.exists_bound_of_continuousOn (f := G) (hG.continuousOn.mono hSO)
  have hl : LocallyLipschitzOn S G := fun p hp => by
    obtain ⟨K, t, ht, h⟩ := (hG.contDiffAt (hO.mem_nhds (hSO hp))).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨K₂, hK₂⟩ := hl.exists_lipschitzOnWith_of_compact hS
  have dg {a : E} (ha : a ∈ A) {w : F} (hw : ‖w‖ ≤ ρ) : HasFDerivAt (fun v => g (a, v)) (G (a, w)) w :=
    ((hg.contDiffAt (hO.mem_nhds (inO a ha w hw))).differentiableAt (by norm_num)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right a w)
  have z0 : (0 : F) ∈ closedBall (0 : F) ρ := mem_closedBall_self hρ.le
  refine ⟨ρ, max K₁ K₂, hρ, le_max_of_le_right K₂.2, inO, fun a ha w hw => ?_, fun a ha w w' hw hw' => ?_, fun a ha a' ha' w hw => ?_⟩
  · exact ((hΦ.contDiffAt (hO.mem_nhds (inO a ha w hw))).differentiableAt (by norm_num)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right a w)
  · refine (convex_closedBall (0 : F) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun v => g (a, v)) (fun v hv => (dg ha (mem_closedBall_zero_iff.mp hv)).hasFDerivWithinAt)
      (fun v hv => (hK₁ (a, v) ⟨ha, hv⟩).trans (le_max_left _ _)) (mem_closedBall_zero_iff.mpr hw') (mem_closedBall_zero_iff.mpr hw)
  · have := (convex_closedBall (0 : F) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun v => g (a, v) - g (a', v)) (C := max K₁ K₂ * ‖a - a'‖)
      (fun v hv => ((dg ha (mem_closedBall_zero_iff.mp hv)).sub (dg ha' (mem_closedBall_zero_iff.mp hv))).hasFDerivWithinAt) (fun v hv => ?_) z0 (mem_closedBall_zero_iff.mpr hw)
    · rw [sub_zero] at this
      refine (le_of_eq (congrArg norm ?_)).trans this
      change (g (a, w) - g (a, 0)) - (g (a', w) - g (a', 0)) = (g (a, w) - g (a', w)) - (g (a, 0) - g (a', 0))
      abel
    · have e1 := hK₂.dist_le_mul (a, v) ⟨ha, hv⟩ (a', v) ⟨ha', hv⟩
      rw [dist_eq_norm, dist_eq_norm, Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at e1
      exact e1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **The quadratic remainder in Hölder norm**, with one constant for a compact set of parameters. -/
theorem exists_remainder_bound [FiniteDimensional ℝ F] {Φ : E × F → ℝ} {O : Set (E × F)} (hO : IsOpen O) (hΦ : ContDiffOn ℝ 3 Φ O) {A : Set E} (hA : IsCompact A)
    (hAO : ∀ a ∈ A, (a, (0 : F)) ∈ O) : ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ (∀ a ∈ A, ∀ w : F, ‖w‖ ≤ ρ → (a, w) ∈ O) ∧
      ∀ (X : Type) (D : Set X) (h : X → X → ℝ) (a : X → E) (B : ℝ) (j j' : X → F) (m m' e : ℝ), (∀ x y, 0 ≤ h x y) → 0 ≤ B → (∀ x ∈ D, a x ∈ A) →
        (∀ x ∈ D, ∀ y ∈ D, ‖a x - a y‖ ≤ B * h x y) → 0 ≤ m → 0 ≤ m' → 0 ≤ e → m ≤ ρ → m' ≤ ρ → VB D h m j → VB D h m' j' → VB D h e (fun x => j x - j' x) →
        HB D h (K * (2 + B) * ((m + m') * e)) fun x =>
          (Φ (a x, j x) - Φ (a x, 0) - fderiv ℝ Φ (a x, 0) (0, j x)) - (Φ (a x, j' x) - Φ (a x, 0) - fderiv ℝ Φ (a x, 0) (0, j' x)) := by
  obtain ⟨ρ, K, hρ, hK, inO, H⟩ := exists_derivBounds hO hΦ hA hAO
  exact ⟨ρ, K, hρ, hK, inO, fun X D h a B j j' m m' e hh hB ha hinc hm hm' he hmρ hmρ' hj hj' hd => H.remainder_sub hK hh hB ha hinc hm hm' he hmρ hmρ' hj hj' hd⟩


end Steklov.Realization.Nonlinear

module

public import SteklovLean.Realization.Analytic.FullPoleCollected
public import SteklovLean.Realization.Analytic.HalfPoleFullCutTraces
public import SteklovLean.Realization.Analytic.MixedLiftTraces
public import SteklovLean.Realization.Analytic.PuncturedFieldSum

@[expose] public section

/-! The monopoles of full and half centres as data of the mixed trace problem of lem:sheet. -/

noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_b04504bb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- `holeDist` is one of the distances to the images of the centre. -/
theorem holeDist_eq_image (a c : ℝ) (p : ℝ × ℝ) :
    holeDist a c p = ‖(⟨p.1 - a, p.2 - c + ((-round ((p.2 - c) / (2 * Real.pi)) : ℤ) : ℝ) * (2 * Real.pi)⟩ : ℂ)‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  unfold holeDist wrap
  push_cast
  congr 3
  ring

theorem holeDist_le_image (a c : ℝ) (p : ℝ × ℝ) (n : ℤ) :
    holeDist a c p ≤ ‖(⟨p.1 - a, p.2 - c + (n : ℝ) * (2 * Real.pi)⟩ : ℂ)‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl (sq_le_sq.mpr ((abs_wrap_le_shift (p.2 - c) (-n)).trans (le_of_eq ?_))))
  push_cast
  congr 1
  ring

theorem holeDist_le_add (a c : ℝ) (p q : ℝ × ℝ) : holeDist a c p ≤ holeDist a c q + ‖(⟨q.1 - p.1, q.2 - p.2⟩ : ℂ)‖ := by
  refine (holeDist_le_image a c p (-round ((q.2 - c) / (2 * Real.pi)))).trans ?_
  rw [holeDist_eq_image a c q]
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_sub_le _ _)
  apply Complex.ext
  · simp
  · simp
    ring

/-- The points of a cut are at distance `R/k` from its centre. -/
theorem holeDist_curve_ge {k R : ℝ} (hk : 0 < k) (hR : 0 ≤ R) (a c t1 θ1 : ℝ) (φ : AddCircle (2 * Real.pi)) :
    holeDist a c (t1, θ1) - R / k ≤ holeDist a c (filledPhysicalRadialCurve k (t1, θ1) φ R) := by
  have h := holeDist_le_add a c (t1, θ1) (filledPhysicalRadialCurve k (t1, θ1) φ R)
  have e1 : (filledPhysicalRadialCurve k (t1, θ1) φ R).1 - t1 = R / k * circleCosine (2 * Real.pi) 1 φ := by
    change t1 + R * 1 * circleCosine (2 * Real.pi) 1 φ / k - t1 = _
    ring
  have e2 : (filledPhysicalRadialCurve k (t1, θ1) φ R).2 - θ1 = R / k * circleSine (2 * Real.pi) 1 φ := by
    change θ1 + R * 1 * circleSine (2 * Real.pi) 1 φ / k - θ1 = _
    ring
  dsimp only at h
  rw [e1, e2, Complex.norm_eq_sqrt_sq_add_sq] at h
  dsimp only at h
  rw [show (R / k * circleCosine (2 * Real.pi) 1 φ) ^ 2 + (R / k * circleSine (2 * Real.pi) 1 φ) ^ 2 =
    (R / k) ^ 2 * (circleCosine (2 * Real.pi) 1 φ ^ 2 + circleSine (2 * Real.pi) 1 φ ^ 2) by ring,
    circleCosine_sq_add_circleSine_sq, mul_one, Real.sqrt_sq (div_nonneg hR hk.le)] at h
  linarith

/-- Radial differentiability where the field is twice differentiable. -/
theorem rayDifferentiable_of_contDiffAt {d t1 θ1 R : ℝ} {φ : AddCircle (2 * Real.pi)} {u : ℝ × ℝ → ℝ}
    (h : ContDiffAt ℝ 2 u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) φ R)) :
    RayDifferentiable d t1 θ1 R φ u :=
  ((h.differentiableAt (by norm_num)).comp R
    ((contDiff_filledPhysicalRadialCurve _ _ _).differentiable (by norm_num)).differentiableAt).differentiableWithinAt

/-- At a half cut regularity on the closed sheet is enough: at the end points the cut is tangent to `t = a`. -/
theorem rayDifferentiable_of_regularAt {d θ1 R : ℝ} (hk : 0 < filledDoublingScale d (filledDoublingA d)) (hR : 0 < R)
    (x : NeckHalfAngle) {u : ℝ × ℝ → ℝ} (h : RegularAt (filledDoublingA d) u (cutPoint d θ1 R x)) :
    RayDifferentiable d (filledDoublingA d) θ1 R (x.val : AddCircle (2 * Real.pi)) u := by
  have e1 (r : ℝ) : (cutPoint d θ1 r x).1 = filledDoublingA d + r * Real.cos x.val / filledDoublingScale d (filledDoublingA d) := by
    change filledDoublingA d + r * 1 * circleCosine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) / _ = _
    rw [circleFirstCosine_real, mul_one]
  have e2 (r : ℝ) : (cutPoint d θ1 r x).2 = θ1 + r * Real.sin x.val / filledDoublingScale d (filledDoublingA d) := by
    change θ1 + r * 1 * circleSine (2 * Real.pi) 1 (x.val : AddCircle (2 * Real.pi)) / _ = _
    rw [circleFirstSine_real, mul_one]
  rcases (Real.cos_nonneg_of_mem_Icc x.property).eq_or_lt with h0 | h0
  · have he (r : ℝ) : cutPoint d θ1 r x = (filledDoublingA d, θ1 + r * Real.sin x.val / filledDoublingScale d (filledDoublingA d)) := by
      refine Prod.ext ?_ (e2 r)
      rw [e1, ← h0, mul_zero, zero_div, add_zero]
    have h1 := (h.lines.self_of_nhdsWithin (cutPoint_mem hk hR.le x)).2
    rw [he R] at h1
    have h2 : DifferentiableAt ℝ (fun r : ℝ => θ1 + r * Real.sin x.val / filledDoublingScale d (filledDoublingA d)) R := by
      fun_prop
    have h3 := DifferentiableAt.comp R (f := fun r : ℝ => θ1 + r * Real.sin x.val / filledDoublingScale d (filledDoublingA d)) h1 h2
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).differentiableWithinAt
    exact congrArg u (he r)
  · refine rayDifferentiable_of_contDiffAt (h.interior ?_)
    rw [e1]
    exact lt_add_of_pos_right _ (div_pos (mul_pos hR h0) hk)

/-- The position of the centres of a sheet: the full ones are at heights between `a + 7` and `T + 1`, and all distances
(modulo `2π` in the angle) are at least `g`. -/
structure SheetGeometry {γ β : ℕ} (g d : ℝ) (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ) (θH : Fin β → ℝ) : Prop where
  far : ∀ j, filledDoublingA d + 7 ≤ (tF j).val
  top : ∀ j, (tF j).val ≤ filledDoublingT d + 1
  full_full : ∀ i j, i ≠ j → g ≤ holeDist (tF i).val (θF i) ((tF j).val, θF j)
  full_half : ∀ i j, g ≤ holeDist (tF i).val (θF i) (filledDoublingA d, θH j)
  half_half : ∀ i j, i ≠ j → g ≤ dist (θH i : AddCircle (2 * Real.pi)) (θH j)

section
variable {γ β : ℕ} {α : ℝ≥0} {δ g d R : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
  (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (hR1 : R < 1) (tF : Fin γ → Ici (filledDoublingA d)) (θF : Fin γ → ℝ)
  (θH : Fin β → ℝ) (pF : Fin γ → ℝ × ℝ → ℝ) (K : Fin γ → ℝ)

/-- The monopoles of all the centres. -/
def mixPole : Fin γ ⊕ Fin β → ℝ × ℝ → ℝ :=
  Sum.elim pF fun i => boundaryMonopole hd0 hd hα hα1 hδ hδ1 (θH i) hR hR1

/-- **The matrix `𝒢 = (log R) Id + 𝒦` of a sheet with full and half holes**: the constant term at the cut `j` of the
monopole with centre `i`. -/
def mixGreen : Fin γ ⊕ Fin β → Fin γ ⊕ Fin β → ℝ
  | .inl j, .inl i => if i = j then Real.log R + K i else pF i ((tF j).val, θF j)
  | .inr j, .inl i => pF i (filledDoublingA d, θH j)
  | .inl j, .inr i => -logPoleRegularValue hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) (θH i) (tF j, (θF j : AddCircle (2 * Real.pi)))
  | .inr j, .inr i => halfSheetGreenEntry hd0 hd hα hα1 hδ hδ1 θH R j i

variable {tF θF θH pF K}
include hR hR1

theorem radius_div_le {t : ℝ} (hd0 : FilledPole d) (hd : d ≤ 1 / 2) (ht : filledDoublingA d ≤ t) :
    R / filledDoublingScale d t ≤ 2 * R := by
  have hk := filledDoublingScale_ge_half hd0.le hd ht
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- The expansions (eq:monopole) of all the monopoles at all the cuts. -/
theorem mixPole_traces {D B1 ε : ℝ} (hG : SheetGeometry g d tF θF θH) (hg : 0 < g) (hg1 : g ≤ 1) (hRg : R ≤ g / 32)
    (hdY : 1 / |d| ≤ D * (1 + |Real.log R|))
    (hF : ∀ i, IsFullMonopole α hd0 hd (tF i) (θF i) (g / 8) D B1 (pF i) (K i)) (hε : B1 * (R * (1 + |Real.log R|) ^ 21) ≤ ε)
    (hHF : ∀ i j, FullCutTraces α d (tF j).val (θF j) R (boundaryMonopole hd0 hd hα hα1 hδ hδ1 (θH i) hR hR1)
      (fun _ => -logPoleRegularValue hd0 hd hα hα1 hδ hδ1 (boundaryHeight d) (θH i) (tF j, (θF j : AddCircle (2 * Real.pi))))
      (fun _ => 0) ε)
    (hHH : ∀ i j, HalfCutNeumannTraces α d (filledDoublingA d) (θH j) R (boundaryMonopole hd0 hd hα hα1 hδ hδ1 (θH i) hR hR1)
      (fun _ => halfSheetGreenEntry hd0 hd hα hα1 hδ hδ1 θH R j i) (fun _ => if i = j then -1 else 0) ε)
    (i j : Fin γ ⊕ Fin β) :
    MixTraces α d R (fun j => (tF j).val) θF θH j (mixPole hd0 hd hα hα1 hδ hδ1 hR hR1 θH pF i)
      (fun _ => mixGreen hd0 hd hα hα1 hδ hδ1 (R := R) tF θF θH pF K j i) (fun _ => if i = j then -1 else 0) ε := by
  have hr := fun {t : ℝ} (ht : filledDoublingA d ≤ t) => radius_div_le hR hR1 hd0 hd ht
  have hk := fun {t : ℝ} (ht : filledDoublingA d ≤ t) => filledDoublingScale_pos hd0.le hd ht
  match i, j with
  | .inl i, .inl j =>
    by_cases hij : i = j
    · subst hij
      exact ((((hF i).own R hR hR1.le (by linarith [hr (tF i).property]) hdY).mono hε).congr_leading
        (fun _ => if_pos rfl) (fun _ => if_pos rfl)).mix
    · have h1 := hG.full_full i j hij
      refine ((((hF i).full (tF j) (θF j) R hR hR1.le (by linarith [hr (tF j).property, hG.far j]) hdY (by linarith)
        fun φ => ?_).mono hε).congr_leading (fun _ => if_neg hij) (fun _ => if_neg fun e => hij (Sum.inl.inj e))).mix
      linarith [holeDist_curve_ge (hk (tF j).property) hR.le (tF i).val (θF i) (tF j).val (θF j) φ, hr (tF j).property]
  | .inl i, .inr j =>
    have h1 := hG.full_half i j
    refine ((((hF i).half (boundaryHeight d) (θH j) R rfl hR hR1.le hdY (h1.trans_lt' (by linarith))
      fun x => ?_).mono hε).congr_leading (fun _ => rfl) (fun _ => if_neg Sum.inl_ne_inr)).mix
    have h2 := holeDist_curve_ge (hk (le_refl (filledDoublingA d))) hR.le (tF i).val (θF i) (filledDoublingA d) (θH j)
      (x.val : AddCircle (2 * Real.pi))
    have h3 := hr (le_refl (filledDoublingA d))
    exact lt_of_lt_of_le (by linarith) h2
  | .inr i, .inl j =>
    exact ((hHF i j).congr_leading (fun _ => rfl) (fun _ => if_neg Sum.inr_ne_inl)).mix
  | .inr i, .inr j =>
    exact ((hHH i j).congr_leading (fun _ => rfl) (fun _ => if_congr Sum.inr_injective.eq_iff rfl rfl)).mix

/-- The monopoles are differentiable up to the cuts. -/
theorem mixPole_rayDifferentiable {D B1 : ℝ} (hG : SheetGeometry g d tF θF θH) (hg : 0 < g) (hg1 : g ≤ 1) (hRg : R ≤ g / 32)
    (hF : ∀ i, IsFullMonopole α hd0 hd (tF i) (θF i) (g / 8) D B1 (pF i) (K i)) (i j : Fin γ ⊕ Fin β)
    (x : MixA (Fin γ) (Fin β) j) :
    RayDifferentiable d (mixHeight d (fun j => (tF j).val) j) (mixAngle θF θH j) R (mixArg j x)
      (mixPole hd0 hd hα hα1 hδ hδ1 hR hR1 θH pF i) := by
  have hr := fun {t : ℝ} (ht : filledDoublingA d ≤ t) => radius_div_le hR hR1 hd0 hd ht
  have hk := fun {t : ℝ} (ht : filledDoublingA d ≤ t) => filledDoublingScale_pos hd0.le hd ht
  have hheight (j : Fin γ) (φ : AddCircle (2 * Real.pi)) : filledDoublingA d + 6 ≤
      (filledPhysicalRadialCurve (filledDoublingScale d (tF j).val) ((tF j).val, θF j) φ R).1 := by
    have h1 := (abs_le.mp (cut_height_abs_le (hk (tF j).property) hR.le (tF j).val (θF j) φ)).1
    linarith [hr (tF j).property, hG.far j]
  match i, j with
  | .inl i, .inl j =>
    refine rayDifferentiable_of_contDiffAt (((hF i).field.regular _ ((by linarith : filledDoublingA d ≤ _).trans (hheight j x))
      fun _ => ?_).interior ((by linarith : filledDoublingA d < _).trans_le (hheight j x)))
    by_cases hij : i = j
    · subst hij
      exact (div_pos hR (hk (tF i).property)).trans_eq (holeDist_curve (hk (tF i).property) hR.le
        (by linarith [hr (tF i).property, Real.pi_gt_three]) x).symm
    · exact lt_of_lt_of_le (by linarith [hr (tF j).property, hG.full_full i j hij])
        (holeDist_curve_ge (hk (tF j).property) hR.le (tF i).val (θF i) (tF j).val (θF j) x)
  | .inl i, .inr j =>
    refine rayDifferentiable_of_regularAt (hk le_rfl) hR x ((hF i).field.regular _ (cutPoint_mem (hk le_rfl) hR.le x) fun _ => ?_)
    have h2 := holeDist_curve_ge (hk (le_refl (filledDoublingA d))) hR.le (tF i).val (θF i) (filledDoublingA d) (θH j)
      ((show NeckHalfAngle from x).val : AddCircle (2 * Real.pi))
    exact lt_of_lt_of_le (by linarith [hr (le_refl (filledDoublingA d)), hG.full_half i j]) h2
  | .inr i, .inl j =>
    refine rayDifferentiable_of_contDiffAt ((boundaryMonopole_homogeneous hd0 hd hα hα1 hδ hδ1 (θH i) hR hR1).1 _ _
      ((by linarith : filledDoublingA d < _).trans_le (hheight j x)) (outsideHole_of_holeDist' (hk le_rfl) ?_)).1
    refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (abs_height_le_holeDist (filledDoublingA d) (θH i) _))
    have h6 : (6 : ℝ) ≤ (filledPhysicalRadialCurve (filledDoublingScale d (tF j).val) ((tF j).val, θF j) x R).1 -
        filledDoublingA d := by linarith [hheight j x]
    exact lt_of_lt_of_le (by linarith [hr (le_refl (filledDoublingA d))]) h6
  | .inr i, .inr j =>
    by_cases hij : i = j
    · subst hij
      exact boundaryMonopole_own_cutDifferentiable hd0 hd hα hα1 hδ hδ1 (θH i) hR hR1 x
    · exact boundaryMonopole_other_cutDifferentiable hd0 hd hα hα1 hδ hδ1 (θH i) hR hR1 hg
        (hG.half_half j i (Ne.symm hij)) (by linarith) x

/-- The monopoles are homogeneous fields on the sheet with holes. -/
theorem mixPole_isPuncturedField {D B1 : ℝ} (hF : ∀ i, IsFullMonopole α hd0 hd (tF i) (θF i) (g / 8) D B1 (pF i) (K i))
    (i : Fin γ ⊕ Fin β) :
    IsPuncturedField hd0.le hd (mixHeight d fun j => (tF j).val) (mixAngle θF θH)
      (fun j => R / filledDoublingScale d (mixHeight d (fun j => (tF j).val) j))
      (mixPole hd0 hd hα hα1 hδ hδ1 hR hR1 θH pF i) (fun _ => 0) := by
  have hk := fun {t : ℝ} (ht : filledDoublingA d ≤ t) => filledDoublingScale_pos hd0.le hd ht
  match i with
  | .inl i => exact (hF i).field.of_unit (.inl i) rfl rfl (div_pos hR (hk (tF i).property)).le
  | .inr i =>
    have h1 : flatHoleRadius d R < Real.pi := by
      have h := radius_div_le hR hR1 hd0 hd (le_refl (filledDoublingA d))
      exact lt_of_le_of_lt h (by linarith [Real.pi_gt_three])
    obtain ⟨S0, h2, h3⟩ := exists_between h1
    have h := boundaryMonopole_isSheetSolution hd0 hd hα hα1 hδ hδ1 hR hR1 (fun _ : Unit => θH i) () h2 h3
      (fun i j hij => absurd rfl hij)
    exact IsPuncturedField.of_unit (.inr i) ⟨h.field.regular, h.field.source, h.field.equation, h.field.neumann, h.field.periodic,
      ⟨_, h.field.bounded⟩, h.decay⟩ rfl rfl le_rfl

end

end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Analytic.SheetMembers

@[expose] public section

/-! Smooth test data on a full circle: a smooth function supported in an open half circle is a `C^{2,α}` datum. -/

noncomputable section
open scoped NNReal Topology ContDiff BoundedContinuousFunction
open Set Filter
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_b445994e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

theorem le_four_mul_rpow {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs4 : s ≤ 4) : s ≤ 4 * s ^ (α : ℝ) := by
  rcases hs0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have e : s = s ^ (1 - (α : ℝ)) * s ^ (α : ℝ) := by
      rw [← Real.rpow_add h0]
      simp
    have h4 : s ^ (1 - (α : ℝ)) ≤ 4 := by
      refine (Real.rpow_le_rpow hs0 hs4 (by linarith)).trans ?_
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (show 1 - (α : ℝ) ≤ 1 by linarith [α.coe_nonneg])
      rwa [Real.rpow_one] at this
    calc s = s ^ (1 - (α : ℝ)) * s ^ (α : ℝ) := e
      _ ≤ 4 * s ^ (α : ℝ) := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hs0 _)

theorem periodic_deriv {f : ℝ → ℝ} {c : ℝ} (h : Function.Periodic f c) : Function.Periodic (deriv f) c := fun x => by
  have h1 := deriv_comp_add_const f c x
  rw [← h1]
  exact congrArg (fun g => deriv g x) (funext h)

/-- A continuous periodic function on the circle. -/
def circleLift {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) : C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨hp.lift, hf.quotient_liftOn' _⟩

theorem circleLift_coe {f : ℝ → ℝ} (hf : Continuous f) (hp : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    circleLift hf hp (x : AddCircle (2 * Real.pi)) = f x := hp.lift_coe x

theorem exists_circleJet_of_smooth {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (hp : Function.Periodic G (2 * Real.pi)) :
    ∃ Y : CircleC2Jet α, ∀ θ : ℝ, Y.val.1 (θ : AddCircle (2 * Real.pi)) = G θ := by
  have h3 : ContDiff ℝ 3 G := contDiff_infty.mp hG 3
  have h2 : ContDiff ℝ 2 (deriv G) := h3.deriv'
  have h1 : ContDiff ℝ 1 (deriv (deriv G)) := h2.deriv'
  have p1 := periodic_deriv hp
  have p2 := periodic_deriv p1
  have p3 := periodic_deriv p2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 (2 * Real.pi))
    (f := deriv (deriv (deriv G))) h1.continuous_deriv_one.continuousOn
  have hM' (x : ℝ) : ‖deriv (deriv (deriv G)) x‖ ≤ M := by
    obtain ⟨y, hy, e⟩ := p3.exists_mem_Ico₀ (by positivity) x
    rw [e]
    exact hM y ⟨hy.1, hy.2.le⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  let q : AddCircle (2 * Real.pi) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact (circleLift h1.continuous p2)
  have hq (x y : AddCircle (2 * Real.pi)) : |q x - q y| ≤ M * 4 * dist x y ^ (α : ℝ) := by
    induction x using QuotientAddGroup.induction_on with | H x => ?_
    induction y using QuotientAddGroup.induction_on with | H y => ?_
    change |circleLift h1.continuous p2 (x : AddCircle (2 * Real.pi)) - circleLift h1.continuous p2 (y : AddCircle (2 * Real.pi))| ≤
      M * 4 * dist (x : AddCircle (2 * Real.pi)) (y : AddCircle (2 * Real.pi)) ^ (α : ℝ)
    rw [circleLift_coe, circleLift_coe, dist_eq_norm, ← AddCircle.coe_sub, ← abs_wrap_eq_norm]
    have e : deriv (deriv G) x = deriv (deriv G) (y + wrap (x - y)) := by
      have h := p2.int_mul (-round ((x - y) / (2 * Real.pi))) x
      rw [← h]
      congr 1
      unfold wrap
      push_cast
      ring
    have hl := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := deriv (deriv G))
      (fun z _ => h1.differentiable (by norm_num) z) (fun z _ => hM' z) (mem_univ y) (mem_univ (y + wrap (x - y)))
    rw [add_sub_cancel_left, ← e, Real.norm_eq_abs, Real.norm_eq_abs] at hl
    refine hl.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_four_mul_rpow hα1 (abs_nonneg _) ?_) hM0
    have h := AddCircle.norm_le_half_period (2 * Real.pi) (by positivity) (x := ((x - y : ℝ) : AddCircle (2 * Real.pi)))
    rw [← abs_wrap_eq_norm, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
    linarith [Real.pi_lt_four]
  refine ⟨circleC2JetOfFunctions (circleLift hG.continuous hp) (circleLift h2.continuous p1) (ofBounded q _ hq)
    (fun t => ?_) (fun t => ?_), fun θ => circleLift_coe hG.continuous hp θ⟩
  · rw [circleLift_coe]
    exact (h3.differentiable (by norm_num) t).hasDerivAt
  · change HasDerivAt _ (circleLift h1.continuous p2 (t : AddCircle (2 * Real.pi))) t
    rw [circleLift_coe]
    exact (h2.differentiable (by norm_num) t).hasDerivAt

theorem cos_wrap (x : ℝ) : Real.cos (wrap x) = Real.cos x := by
  unfold wrap
  rw [mul_comm (2 * Real.pi)]
  exact Real.cos_sub_int_mul_two_pi x _

theorem wrap_mem_of_ne {g : ℝ → ℝ} (hs : tsupport g ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) {x : ℝ} (hx : Real.cos x ≤ 0) :
    g (wrap x) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have := Real.cos_pos_of_mem_Ioo (hs h)
  rw [cos_wrap] at this
  linarith

/-- The periodic extension of a smooth function supported in `(-π/2, π/2)`. -/
theorem contDiff_comp_wrap {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ContDiff ℝ ∞ fun x => g (wrap x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge |wrap x| Real.pi with h | h
  · have h1 : ContDiffAt ℝ ∞ (fun y => g (y - 2 * Real.pi * round (x / (2 * Real.pi)))) x := by
      exact (hg.comp (contDiff_id.sub contDiff_const)).contDiffAt
    exact h1.congr_of_eventuallyEq ((wrap_eventually h).mono fun y hy => congrArg g hy)
  · have h1 : ∀ᶠ y in 𝓝 x, |y - x| < Real.pi / 2 :=
      ((continuous_id.sub continuous_const).abs.continuousAt (x := x)).eventually
        (gt_mem_nhds (by simpa using Real.pi_div_two_pos))
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (h1.mono fun y hy => ?_)
    refine image_eq_zero_of_notMem_tsupport fun h2 => ?_
    have h3 : |wrap y| < Real.pi / 2 := abs_lt.mpr (hs h2)
    linarith [abs_wrap_sub x y]

/-- The angle on the full circle of the point with angle `φ` on the side `σ`. -/
def sideAngle (σ φ : ℝ) : ℝ := (1 - σ) / 2 * Real.pi + σ * φ

theorem sideAngle_cos {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : ℝ) : Real.cos (sideAngle σ φ) = σ * Real.cos φ := by
  rcases hσ with rfl | rfl
  · simp [sideAngle]
  · rw [show sideAngle (-1) φ = Real.pi - φ by unfold sideAngle; ring, Real.cos_pi_sub]
    ring

theorem sideAngle_sin {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (φ : ℝ) : Real.sin (sideAngle σ φ) = Real.sin φ := by
  rcases hσ with rfl | rfl
  · simp [sideAngle]
  · rw [show sideAngle (-1) φ = Real.pi - φ by unfold sideAngle; ring, Real.sin_pi_sub]

/-- **Test data on one side of a full circle.** -/
theorem exists_circleJet_side {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : tsupport g ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ Y : CircleC2Jet α, ∀ σ' : ℝ, σ' = 1 ∨ σ' = -1 → ∀ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      Y.val.1 (sideAngle σ' φ : AddCircle (2 * Real.pi)) = if σ' = σ then g φ else 0 := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hper : Function.Periodic (fun x => g (wrap x)) (2 * Real.pi) := fun x => congrArg g (wrap_add x)
  have hp : Function.Periodic (fun θ => g (wrap (sideAngle σ θ))) (2 * Real.pi) := fun θ => by
    rcases hσ with rfl | rfl
    · have e : sideAngle 1 (θ + 2 * Real.pi) = sideAngle 1 θ + 2 * Real.pi := by unfold sideAngle; ring
      simp only [e]
      exact hper _
    · have e : sideAngle (-1) θ = sideAngle (-1) (θ + 2 * Real.pi) + 2 * Real.pi := by unfold sideAngle; ring
      simp only [e]
      exact (hper _).symm
  have hc : ContDiff ℝ ∞ (sideAngle σ) := by
    unfold sideAngle
    exact contDiff_const.add (contDiff_const.mul contDiff_id)
  obtain ⟨Y, hY⟩ := exists_circleJet_of_smooth hα1 ((contDiff_comp_wrap hg hs).comp hc) hp
  refine ⟨Y, fun σ' hσ' φ hφ => (hY _).trans ?_⟩
  change g (wrap (sideAngle σ (sideAngle σ' φ))) = _
  by_cases h : σ' = σ
  · subst h
    have e : sideAngle σ' (sideAngle σ' φ) = φ := by
      rcases hσ' with rfl | rfl <;> unfold sideAngle <;> ring
    rw [if_pos rfl, e, wrap_of_abs_lt (abs_lt.mpr ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2, Real.pi_pos]⟩)]
  · rw [if_neg h]
    refine wrap_mem_of_ne hs ?_
    rw [sideAngle_cos hσ, sideAngle_cos hσ', ← mul_assoc]
    have e : σ * σ' = -1 := by
      rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | exact absurd rfl h | norm_num
    rw [e]
    linarith [Real.cos_nonneg_of_mem_Icc hφ]


end Steklov.Realization.Analytic

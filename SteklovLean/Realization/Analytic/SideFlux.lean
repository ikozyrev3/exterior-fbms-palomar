module

public import SteklovLean.Realization.Analytic.SheetCutGreen

@[expose] public section

/-! Flux integrals around full and half holes of a sheet. A full circle is treated as two half circles: the side `σ = 1` above
the centre and the side `σ = -1` below it; a half hole has only the side `σ = 1`. -/

noncomputable section
open scoped Topology
open Set Filter MeasureTheory
namespace Steklov.Realization.Analytic

/-- The point with flat coordinates `(σ z₁, z₂)` around `(t₀, c)`. -/
def sidePoint (t0 c σ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (t0 + σ * z.1, c + z.2)

/-- The flux integrand on the side `σ`. -/
def sideFlux (ρ : ℝ → ℝ) (W1 W2 : ℝ × ℝ → ℝ) (t0 c σ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ρ (t0 + σ * z.1) * ((σ * z.1 * W1 (sidePoint t0 c σ z) + z.2 * W2 (sidePoint t0 c σ z)) / √(z.1 ^ 2 + z.2 ^ 2))

theorem sideFlux_one (ρ : ℝ → ℝ) (W1 W2 : ℝ × ℝ → ℝ) (t0 c : ℝ) : sideFlux ρ W1 W2 t0 c 1 = flatFlux ρ W1 W2 t0 c := by
  funext z
  simp only [sideFlux, flatFlux, sidePoint, one_mul]

theorem sideFlux_neg_one (ρ : ℝ → ℝ) (W1 W2 : ℝ × ℝ → ℝ) (t0 c : ℝ) : sideFlux ρ W1 W2 t0 c (-1) =
    flatFlux (fun t => ρ (2 * t0 - t)) (fun q => -W1 (2 * t0 - q.1, q.2)) (fun q => W2 (2 * t0 - q.1, q.2)) t0 c := by
  funext z
  have e : 2 * t0 - (t0 + z.1) = t0 + -1 * z.1 := by ring
  simp only [sideFlux, flatFlux, sidePoint, e]
  ring

section hole
variable {S ε t0 c : ℝ}

theorem holeCut_reflect (S ε t0 c : ℝ) (p : ℝ × ℝ) : holeCut S ε t0 c (2 * t0 - p.1, p.2) = holeCut S ε t0 c p := by
  unfold holeCut holeDist
  dsimp only
  rw [show 2 * t0 - p.1 - t0 = -(p.1 - t0) by ring, neg_sq]

theorem holeCut_fderiv_reflect (hS : 0 < S) (hε : 0 < ε) (hπ : S + ε < Real.pi) (t θ : ℝ) :
    fderiv ℝ (holeCut S ε t0 c) (2 * t0 - t, θ) (1, 0) = -fderiv ℝ (holeCut S ε t0 c) (t, θ) (1, 0) ∧
      fderiv ℝ (holeCut S ε t0 c) (2 * t0 - t, θ) (0, 1) = fderiv ℝ (holeCut S ε t0 c) (t, θ) (0, 1) := by
  have hd (q : ℝ × ℝ) : HasFDerivAt (holeCut S ε t0 c) (fderiv ℝ (holeCut S ε t0 c) q) q :=
    ((holeCut_contDiff hS hε hπ).differentiable (by norm_num) q).hasFDerivAt
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => (2 * t0 - s, θ)) ((-1 : ℝ), (0 : ℝ)) t :=
      ((hasDerivAt_id t).const_sub (2 * t0)).prodMk (hasDerivAt_const t θ)
    have h2 := (hd (2 * t0 - t, θ)).comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ => holeCut S ε t0 c (s, θ)) (fderiv ℝ (holeCut S ε t0 c) (t, θ) (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, θ)) t (hd (t, θ)) ((hasDerivAt_id t).prodMk (hasDerivAt_const t θ))
    have h4 : HasDerivAt (fun s : ℝ => holeCut S ε t0 c (s, θ)) (fderiv ℝ (holeCut S ε t0 c) (2 * t0 - t, θ) (-1, 0)) t :=
      h2.congr_of_eventuallyEq (Eventually.of_forall fun s => (holeCut_reflect S ε t0 c (s, θ)).symm)
    have e : ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) := by simp
    rw [← h4.unique h3, e, map_neg, neg_neg]
  · have h2 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (2 * t0 - t, s)) θ (hd (2 * t0 - t, θ))
      ((hasDerivAt_const θ (2 * t0 - t)).prodMk (hasDerivAt_id θ))
    have h3 : HasDerivAt (fun s : ℝ => holeCut S ε t0 c (t, s)) (fderiv ℝ (holeCut S ε t0 c) (t, θ) (0, 1)) θ :=
      HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (t, s)) θ (hd (t, θ)) ((hasDerivAt_const θ t).prodMk (hasDerivAt_id θ))
    exact (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => (holeCut_reflect S ε t0 c (t, s)).symm)).unique h3

/-- The gradient term of the cutoff. -/
def cutGradient (S ε t0 c : ℝ) (ρ : ℝ → ℝ) (W1 W2 : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ρ q.1 * (fderiv ℝ (holeCut S ε t0 c) q (1, 0) * W1 q + fderiv ℝ (holeCut S ε t0 c) q (0, 1) * W2 q)

theorem cutGradient_above {S0 T1 : ℝ} (hS : 0 < S) (hε : 0 < ε) (hS0 : S + ε ≤ S0) (hπ : S0 < Real.pi) (hT : t0 + S0 ≤ T1)
    {ρ : ℝ → ℝ} {W1 W2 : ℝ × ℝ → ℝ} (hW1 : ∀ t θ, W1 (t, θ + 2 * Real.pi) = W1 (t, θ))
    (hW2 : ∀ t θ, W2 (t, θ + 2 * Real.pi) = W2 (t, θ)) (hF : ContinuousOn (sideFlux ρ W1 W2 t0 c 1) (halfAnnulus S S0)) :
    ∫ t in t0..T1, ∫ θ in 0..(2 * Real.pi), cutGradient S ε t0 c ρ W1 W2 (t, θ) =
      ∫ z in {z : ℝ × ℝ | 0 < z.1}, shellWeight S ε (√(z.1 ^ 2 + z.2 ^ 2)) * sideFlux ρ W1 W2 t0 c 1 z := by
  rw [sideFlux_one] at hF ⊢
  exact holeCut_flux hS hε hS0 hπ hT hW1 hW2 hF

theorem cutGradient_below {S0 a : ℝ} (hS : 0 < S) (hε : 0 < ε) (hS0 : S + ε ≤ S0) (hπ : S0 < Real.pi) (ha : a + S0 ≤ t0)
    {ρ : ℝ → ℝ} {W1 W2 : ℝ × ℝ → ℝ} (hW1 : ∀ t θ, W1 (t, θ + 2 * Real.pi) = W1 (t, θ))
    (hW2 : ∀ t θ, W2 (t, θ + 2 * Real.pi) = W2 (t, θ)) (hF : ContinuousOn (sideFlux ρ W1 W2 t0 c (-1)) (halfAnnulus S S0)) :
    ∫ t in a..t0, ∫ θ in 0..(2 * Real.pi), cutGradient S ε t0 c ρ W1 W2 (t, θ) =
      ∫ z in {z : ℝ × ℝ | 0 < z.1}, shellWeight S ε (√(z.1 ^ 2 + z.2 ^ 2)) * sideFlux ρ W1 W2 t0 c (-1) z := by
  rw [sideFlux_neg_one] at hF ⊢
  have h := holeCut_flux (T1 := 2 * t0 - a) hS hε hS0 hπ (by linarith) (fun t θ => congrArg Neg.neg (hW1 (2 * t0 - t) θ))
    (fun t θ => hW2 (2 * t0 - t) θ) hF
  rw [← h]
  have e := intervalIntegral.integral_comp_sub_left (a := t0) (b := 2 * t0 - a)
    (fun t => ∫ θ in 0..(2 * Real.pi), cutGradient S ε t0 c ρ W1 W2 (t, θ)) (2 * t0)
  rw [show 2 * t0 - (2 * t0 - a) = a by ring, show 2 * t0 - t0 = t0 by ring] at e
  rw [← e]
  refine intervalIntegral.integral_congr fun t _ => intervalIntegral.integral_congr fun θ _ => ?_
  have hr := holeCut_fderiv_reflect (t0 := t0) (c := c) hS hε (hS0.trans_lt hπ) t θ
  simp only [cutGradient]
  rw [hr.1, hr.2]
  ring

/-- The sides of a hole: a half hole is centred on the boundary, a full hole lies inside the sheet. -/
def IsHoleSides (a t0 S0 : ℝ) (σs : Finset ℝ) : Prop := (σs = {1} ∧ t0 = a) ∨ (σs = {1, -1} ∧ a + S0 ≤ t0)

theorem IsHoleSides.mem_eq {a S0 : ℝ} {σs : Finset ℝ} (h : IsHoleSides a t0 S0 σs) {σ : ℝ} (hσ : σ ∈ σs) : σ = 1 ∨ σ = -1 := by
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Or.inl (Finset.mem_singleton.mp hσ)
  · simpa using hσ

theorem IsHoleSides.mono {a S0 S1 : ℝ} {σs : Finset ℝ} (h : IsHoleSides a t0 S0 σs) (hS : S1 ≤ S0) : IsHoleSides a t0 S1 σs :=
  h.imp id fun h => ⟨h.1, by linarith [h.2]⟩

/-- The points of a side lie on the sheet, at the right distance from the centre. -/
theorem IsHoleSides.point {a S1 S0 : ℝ} {σs : Finset ℝ} (h : IsHoleSides a t0 S0 σs) (hπ : S0 < Real.pi) {σ : ℝ} (hσ : σ ∈ σs)
    {z : ℝ × ℝ} (hz : z ∈ halfAnnulus S1 S0) :
    a ≤ (sidePoint t0 c σ z).1 ∧ holeDist t0 c (sidePoint t0 c σ z) = √(z.1 ^ 2 + z.2 ^ 2) := by
  have h0 : 0 ≤ z.1 := hz.1
  have h1 : |z.1| ≤ S0 := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])).trans hz.2.2
  have h2 : |z.2| ≤ S0 := (Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])).trans hz.2.2
  have hS0 : 0 ≤ S0 := (abs_nonneg _).trans h1
  refine ⟨?_, ?_⟩
  · change a ≤ t0 + σ * z.1
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h3⟩
    · rw [Finset.mem_singleton.mp hσ]
      linarith
    · have hσ' : σ = 1 ∨ σ = -1 := by simpa using hσ
      rcases hσ' with rfl | rfl <;> linarith [(abs_le.mp h1).2]
  · have hs : σ ^ 2 = 1 := by rcases h.mem_eq hσ with rfl | rfl <;> norm_num
    rw [holeDist_of_abs_lt (by change |c + z.2 - c| < _; rw [add_sub_cancel_left]; exact h2.trans_lt hπ)]
    change √((t0 + σ * z.1 - t0) ^ 2 + (c + z.2 - c) ^ 2) = _
    rw [add_sub_cancel_left, add_sub_cancel_left, mul_pow, hs, one_mul]

/-- **The gradient term of one hole** is the sum of the shell integrals over its sides. -/
theorem cutGradient_sides {S0 T1 a : ℝ} {σs : Finset ℝ} (h : IsHoleSides a t0 S0 σs) (hS : 0 < S) (hε : 0 < ε) (hS0 : S + ε ≤ S0)
    (hπ : S0 < Real.pi) (hT : t0 + S0 ≤ T1) {ρ : ℝ → ℝ} {W1 W2 : ℝ × ℝ → ℝ} (hW1 : ∀ t θ, W1 (t, θ + 2 * Real.pi) = W1 (t, θ))
    (hW2 : ∀ t θ, W2 (t, θ + 2 * Real.pi) = W2 (t, θ)) (hF : ∀ σ ∈ σs, ContinuousOn (sideFlux ρ W1 W2 t0 c σ) (halfAnnulus S S0))
    (hc : ContinuousOn (cutGradient S ε t0 c ρ W1 W2) {q | a ≤ q.1}) :
    ∫ t in a..T1, ∫ θ in 0..(2 * Real.pi), cutGradient S ε t0 c ρ W1 W2 (t, θ) =
      ∑ σ ∈ σs, ∫ z in {z : ℝ × ℝ | 0 < z.1}, shellWeight S ε (√(z.1 ^ 2 + z.2 ^ 2)) * sideFlux ρ W1 W2 t0 c σ z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h3⟩
  · rw [Finset.sum_singleton]
    exact cutGradient_above hS hε hS0 hπ hT hW1 hW2 (hF 1 (Finset.mem_singleton_self 1))
  · have hpi := Real.pi_pos
    have hint {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) :
        IntervalIntegrable (fun t => ∫ θ in 0..(2 * Real.pi), cutGradient S ε t0 c ρ W1 W2 (t, θ)) volume x y := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
      have h := (box_integral (T := y) hxy (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (hc.mono fun q (hq : x ≤ q.1) => hx.trans hq)).1
      have h' : Integrable (cutGradient S ε t0 c ρ W1 W2) ((volume.restrict (Ioc x y)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact h
      simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact h'.integral_prod_left
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl (by linarith : a ≤ t0)) (hint (by linarith) (by linarith : t0 ≤ T1)),
      Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1), add_comm]
    exact congrArg₂ (· + ·) (cutGradient_above hS hε hS0 hπ hT hW1 hW2 (hF 1 (by simp)))
      (cutGradient_below hS hε hS0 hπ h3 hW1 hW2 (hF (-1) (by simp)))

theorem sideFlux_continuousOn {ρ : ℝ → ℝ} (hρ : Continuous ρ) {a S0 σ : ℝ} {W1 W2 : ℝ × ℝ → ℝ} (hS : 0 < S)
    (h : ∀ z ∈ halfAnnulus S S0, a ≤ (sidePoint t0 c σ z).1 ∧ ContinuousWithinAt W1 {q | a ≤ q.1} (sidePoint t0 c σ z) ∧
      ContinuousWithinAt W2 {q | a ≤ q.1} (sidePoint t0 c σ z)) :
    ContinuousOn (sideFlux ρ W1 W2 t0 c σ) (halfAnnulus S S0) := by
  intro z hz
  have hm : Continuous (sidePoint t0 c σ) := by
    unfold sidePoint
    fun_prop
  have hmaps : MapsTo (sidePoint t0 c σ) (halfAnnulus S S0) {q | a ≤ q.1} := fun w hw => (h w hw).1
  have h1 := ContinuousWithinAt.comp (f := sidePoint t0 c σ) (h z hz).2.1 hm.continuousWithinAt hmaps
  have h2 := ContinuousWithinAt.comp (f := sidePoint t0 c σ) (h z hz).2.2 hm.continuousWithinAt hmaps
  have hr : Continuous fun z : ℝ × ℝ => √(z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  exact ((hρ.comp (continuous_const.add (continuous_const.mul continuous_fst))).continuousWithinAt).mul
    ((((continuous_const.mul continuous_fst).continuousWithinAt.mul h1).add (continuous_snd.continuousWithinAt.mul h2)).div
      hr.continuousWithinAt (hS.trans_le hz.2.1).ne')

end hole

end Steklov.Realization.Analytic

module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Analytic.DoublingCutContinuity
public import SteklovLean.Realization.Flux.HalfBase

@[expose] public section

/-! **The full bridges of the doublings are symmetric.** The reflection `θ ↦ -θ` maps the full centre `i` to `-i`. In the horizontal coordinates at the centres it is `(x₁, x₂) ↦ (x₁, -x₂)`: the middle graphs and the gap functions at `-i` are the
reflected ones at `i` (`doubling_full_bridges_reflected`). -/
noncomputable section
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Function Manifold
namespace Steklov.Realization.Analytic
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField
open SteklovLean.Realization.Finite.InitialError SteklovLean.MazetMendesHalfCylinder
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local notation "flp" => SteklovLean.Realization.Flux.flip

theorem normalizedCoordinates_flip (t : ℝ) (w : ℝ × ℝ) : physicalRadiusNormalizedCoordinates t (flp w) = flp (physicalRadiusNormalizedCoordinates t w) := by
  simp [physicalRadiusNormalizedCoordinates, SteklovLean.Realization.Flux.flip]


theorem smul_flip (a : ℝ) (x : ℝ × ℝ) : a • flp x = flp (a • x) := Prod.ext rfl (by simp [SteklovLean.Realization.Flux.flip])

/-- The point over the reflected `x` is the reflected point. -/
theorem exists_fullPoint_flip : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {c δ : ℝ}, 0 < c → c < 1 → 0 < δ → δ ≤ δ₀ → ∀ (t : ℝ) (x : ℝ × ℝ), ‖x‖ < δ / 4 * annulusRadius c t →
    fullPoint c δ (t, flp x) = flp (fullPoint c δ (t, x)) ∧ fullMiddle c δ (t, flp x) = fullMiddle c δ (t, x) := by
  obtain ⟨δ₀, h₀, H⟩ := exists_middlePoint_contDiffAt
  refine ⟨δ₀, h₀, fun {c δ} hc hc1 hδ hδ0 t x hx => ?_⟩
  obtain ⟨inj, pt⟩ := H hc hc1 hδ hδ0
  obtain ⟨-, m1, e1⟩ := pt (t, x) hx
  obtain ⟨-, m2, e2⟩ := pt (t, flp x) (by rwa [SteklovLean.Realization.Flux.flip_norm])
  have e : fullPoint c δ (t, flp x) = flp (fullPoint c δ (t, x)) := by
    refine inj t m2 ?_ ?_
    · rw [mem_ball_zero_iff] at m1 ⊢
      rwa [SteklovLean.Realization.Flux.flip_norm]
    · rw [normalizedCoordinates_flip]
      exact e2.trans ((smul_flip _ x).trans (congrArg _ e1.symm))
  refine ⟨e, ?_⟩
  change middleHeight c (t, fullPoint c δ (t, flp x)) = middleHeight c (t, fullPoint c δ (t, x))
  rw [e]
  simp [middleHeight, SteklovLean.Realization.Flux.flip]

/-- The area density of a graph that is symmetric near `x`. -/
theorem fullBaseDensity_flip {B : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (h : ∀ᶠ y in 𝓝 x, B (flp y) = B y) : fullBaseDensity B (flp x) = fullBaseDensity B x := by
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have e : fderiv ℝ B x = (fderiv ℝ B (flp x)).comp (L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) := by
    rw [← Filter.EventuallyEq.fderiv_eq (show (B ∘ L) =ᶠ[𝓝 x] B from h)]
    exact L.comp_right_fderiv
  have a : fderiv ℝ B x (1, 0) = fderiv ℝ B (flp x) (1, 0) := by
    rw [e]
    exact congrArg _ (show ((1 : ℝ), (0 : ℝ)) = (1, -0) from Prod.ext rfl neg_zero.symm).symm
  have c : fderiv ℝ B x (0, 1) = -fderiv ℝ B (flp x) (0, 1) := by
    rw [e, ← map_neg]
    exact congrArg _ (show ((0 : ℝ), (-1 : ℝ)) = -(0, 1) from Prod.ext neg_zero.symm rfl)
  rw [fullBaseDensity, fullBaseDensity, a, c, neg_sq]

/-- The gap functions of symmetric data are symmetric. -/
theorem fullGap_reflected {γ b : ℕ} [NeZero γ] [NeZero b] {u τ d δ : ℝ} {A : FiniteDoublingData u (ZMod γ) (ZMod b)} (h : FiniteDoublingDataReflected A) (i : ZMod γ) {x : ℝ × ℝ}
    (hp : ∀ᶠ y in 𝓝 x, fullMiddle u δ ((A.fullPole i).val.1, flp y) = fullMiddle u δ ((A.fullPole i).val.1, y))
    (hx : fullPoint u δ ((A.fullPole i).val.1, flp x) = flp (fullPoint u δ ((A.fullPole i).val.1, x))) : fullGap A τ d δ (-i) (flp x) = fullGap A τ d δ i x := by
  have e1 : ((A.fullPole (-i)).val.1 : ℝ) = (A.fullPole i).val.1 := congrArg (fun q => (q.1 : ℝ)) (h.2.2.1 i)
  have e2 : (A.fullPole (-i)).val.2 = -(A.fullPole i).val.2 := congrArg Prod.snd (h.2.2.1 i)
  unfold fullGap
  dsimp only
  rw [e1, hx, fullBaseDensity_flip hp]
  congr 1
  rw [← finiteDoublingField_reflection τ d A h (StackOuter.cylinderPoint (Real.artanh u) ((A.fullPole i).val.1 + (fullPoint u δ ((A.fullPole i).val.1, x)).1, _))]
  congr 1
  refine Prod.ext rfl ?_
  have r (θ : AddCircle (2 * Real.pi)) : ((Real.Angle.toReal θ : ℝ) : AddCircle (2 * Real.pi)) = θ := Real.Angle.coe_toReal θ
  change ((Real.Angle.toReal (A.fullPole (-i)).val.2 + -(fullPoint u δ ((A.fullPole i).val.1, x)).2 : ℝ) : AddCircle (2 * Real.pi)) = -((Real.Angle.toReal (A.fullPole i).val.2 + (fullPoint u δ ((A.fullPole i).val.1, x)).2 : ℝ) : AddCircle (2 * Real.pi))
  rw [AddCircle.coe_add, AddCircle.coe_add, r, r, e2, neg_add, AddCircle.coe_neg]

/-- **The full bridges are symmetric.** For small `d` and all finite data that are symmetric under the reflection, the middle graphs and the gap functions of the matched data satisfy `B_{-i} (x₁, -x₂) = B_i (x₁, x₂)` on the disc of radius `2 R` and
`gap_{-i} (x₁, -x₂) = gap_i (x₁, x₂)` on the annulus `√τ ≤ |x| ≤ 4 √τ`. -/
theorem doubling_full_bridges_reflected (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0,
    let τ := referenceWaist γ b d
    ∀ A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b), FiniteDoublingDataReflected A → ∀ (α K : ℝ) (B gap : ZMod γ → ℝ × ℝ → ℝ), (∀ i, fullMatchedData A τ d α K i (B i) (gap i)) → ∀ (i : ZMod γ) (x : ℝ × ℝ),
      (‖x‖ ≤ 2 * articleInitialErrorMatchingRadius τ → B (-i) (flp x) = B i x) ∧
      (Real.sqrt τ ≤ physicalRadiusFlatDisplacement x → physicalRadiusFlatDisplacement x ≤ 4 * Real.sqrt τ → gap (-i) (flp x) = gap i x) := by
  obtain ⟨δ₁, h₁, pt⟩ := exists_fullPoint_flip
  obtain ⟨δ₂, h₂, data⟩ := exists_fullMatched_gap
  have hδ : 0 < min δ₁ δ₂ := lt_min h₁ h₂
  filter_upwards [doubling_size_condition γ b hδ, eventually_small_holes γ b one_pos] with d size hc
  intro τ A hA α K B gap hB i x
  have hτ : 0 < τ := referenceWaist_pos (γ := γ) (b := b) d
  have s : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have eR : articleInitialErrorMatchingRadius τ = 5 / 2 * Real.sqrt τ := rfl
  have e1 : ((A.fullPole (-i)).val.1 : ℝ) = (A.fullPole i).val.1 := congrArg (fun q => (q.1 : ℝ)) (hA.2.2.1 i)
  have small (y : ℝ × ℝ) (hy : ‖y‖ < 4 * articleInitialErrorMatchingRadius τ) : ‖y‖ < min δ₁ δ₂ / 4 * annulusRadius (realizationCriticalParameter d) (A.fullPole i).val.1 := by linarith [size (A.fullPole i).val.1]
  have flat : physicalRadiusFlatDisplacement (flp x) = physicalRadiusFlatDisplacement x := by simp [physicalRadiusFlatDisplacement, SteklovLean.Realization.Flux.flip]
  obtain ⟨b1, g1⟩ := data A (-i) hc.1 hc.2.1 hτ (min_le_right _ _) (size _) (hB (-i))
  obtain ⟨b2, g2⟩ := data A i hc.1 hc.2.1 hτ (min_le_right _ _) (size _) (hB i)
  constructor
  · intro hx
    rw [b1 _ (by rwa [SteklovLean.Realization.Flux.flip_norm]), b2 x hx, e1]
    exact (pt hc.1 hc.2.1 hδ (min_le_left _ _) _ x (small x (by linarith))).2
  · intro l u
    have hx : ‖x‖ < 4 * articleInitialErrorMatchingRadius τ := ((norm_le_flat x).trans u).trans_lt (by linarith)
    rw [g1 _ (by rwa [flat]) (by rwa [flat]), g2 x l u]
    refine fullGap_reflected hA i ?_ (pt hc.1 hc.2.1 hδ (min_le_left _ _) _ x (small x hx)).1
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact (pt hc.1 hc.2.1 hδ (min_le_left _ _) _ y (small y hy)).2


end Steklov.Realization.Analytic

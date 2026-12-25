module

public import SteklovLean.Realization.Nonlinear.CutOrientation
public import SteklovLean.Realization.Nonlinear.CutSides

@[expose] public section

/-! **The coordinate change at the half cuts of a doubling.** With constants uniform in the family, `cutChange` satisfies `CutCoordinates` at every interior point of the cut. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
local instance localInstance_a7dd8a40_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

theorem cutChart_interior {ε c θ R : ℝ} {Z : ℂ → ExteriorAmbient} (h : HalfPiece (1 / 20) ε c θ R Z) (hR : 0 < R) {φ : ℝ} (hφ : |φ| < Real.pi / 2) : ContDiffAt ℝ 3 (cutChart R Z) (0, φ) := by
  have n0 : ‖polarPoint R (0, φ)‖ = R := by rw [norm_polarPoint hR]; simp
  have r0 : 0 < (polarPoint R (0, φ)).re := by
    rw [polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hφ).1, (abs_lt.mp hφ).2⟩))
  have cy : ContDiff ℝ 3 (polarPoint R) := contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp Jets.planeC.contDiff)
  have k := halfPiece_interior h hR r0 (by rw [n0]; linarith) (by rw [n0]; linarith)
  exact ContDiffAt.comp (g := Z) (0, φ) k cy.contDiffAt

/-- The same with the closeness of the collar chart as a hypothesis. -/
theorem halfCut_coordinates_of {c : ℝ} {θ : Real.Angle} {N : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {a S s ρ₀ ε ε' R : ℝ} {f : Pl → ℝ} {Ψ : ℂ → ℂ} (hRd : R = 5 / 2 * ρ₀)
    (h : HalfCutGraph N Z a S s ρ₀ ε (fun x => halfFrame c θ (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ) (ha : 0 < a) (hS : 0 < S) (hs : |s| = 1) (hρ : 0 < ρ₀) (hcut : a * Real.cosh S = R) (R1 : R ≤ 1 / 4)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hZ : HalfPiece (1 / 20) ε' c θ.toReal R Z) {φ : ℝ} (hφ : |φ| < Real.pi / 2)
    (cl : DifferentiableAt ℝ (fun y => planeProj ((halfFrame c θ).symm (Z y))) (polarPoint R (0, φ)) ∧ ‖fderiv ℝ (fun y => planeProj ((halfFrame c θ).symm (Z y))) (polarPoint R (0, φ)) - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    CutCoordinates (cutChange (halfFrame c θ) a s R Z) s S (0, φ) ∧ ∀ᶠ x in 𝓝 ((0, φ) : Pl), N (cutChange (halfFrame c θ) a s R Z x) = cutChart R Z x := by
  have hR : 0 < R := by rw [hRd]; positivity
  have aR : a < R := by
    have := Real.one_lt_cosh.mpr hS.ne'
    rw [← hcut]
    nlinarith
  have sm {ψ : ℝ} (hψ : |ψ| < Real.pi / 2) : ContDiffWithinAt ℝ ((3 : ℕ∞) : WithTop ℕ∞) (cutChart (5 / 2 * ρ₀) Z) {x | |x.2| ≤ Real.pi / 2} (0, ψ) := by
    rw [← hRd]; exact (cutChart_interior hZ hR hψ).contDiffWithinAt
  generalize halfFrame c θ = L at h cl ⊢
  have ch {ψ : ℝ} (hψ : |ψ| < Real.pi / 2) := h.change L ha hS hs hρ (hcut.trans hRd) (by rw [← hRd]; linarith) hε hψ.le (sm hψ)
  rw [← hRd] at ch
  have near : ∀ᶠ x in 𝓝 ((0, φ) : Pl), |x.2| < Real.pi / 2 := (isOpen_lt (by fun_prop : Continuous fun x : Pl => |x.2|) continuous_const).mem_nhds hφ
  have nb : {x : Pl | |x.2| ≤ Real.pi / 2} ∈ 𝓝 ((0, φ) : Pl) := near.mono fun x hx => le_of_lt hx
  obtain ⟨p0, -, sg, ev⟩ := ch hφ
  have cut : ∀ᶠ x in 𝓝 ((0, φ) : Pl), x.1 = 0 → cutChange L a s R Z x = (s * S, x.2) := by
    filter_upwards [near] with x hx x0
    have e : x = (0, x.2) := Prod.ext x0 rfl
    rw [e]
    exact (ch hx).2.1
  rw [nhdsWithin_eq_nhds.mpr nb] at ev
  have fix : (fun y => planeProj (L.symm (Z y))) (polarPoint R (0, φ)) = polarPoint R (0, φ) := p0
  have k := ringInverse_across (W := fun y => planeProj (L.symm (Z y))) (p := (0, φ)) ha aR hs rfl hφ cl.1 fix cl.2
  have k' : 0 < s * (fderiv ℝ (cutChange L a s R Z) (0, φ) (1, 0)).1 := k
  exact ⟨cutCoordinates_of rfl hs (sg.contDiffAt nb) cut k', ev.mono fun x hx => hx.2⟩

/-- **The coordinate change at an interior point of a half cut of a doubling.** The constants `ε₀`, `R₀` do not depend on the surface. -/
theorem halfCut_coordinates : ∃ ε₀ R₀ : ℝ, 0 < ε₀ ∧ 0 < R₀ ∧ ∀ (c : ℝ) (θ : Real.Angle) (N : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (a S s ρ₀ ε ε' R : ℝ) (f : Pl → ℝ) (Ψ : ℂ → ℂ), 1 / 2 ≤ c → c ≤ 3 / 4 → R = 5 / 2 * ρ₀ →
    HalfCutGraph N Z a S s ρ₀ ε (fun x => halfFrame c θ (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))) Ψ → 0 < a → 0 < S → |s| = 1 → 0 < ρ₀ → a * Real.cosh S = R → R ≤ R₀ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ ε' → ε' ≤ ε₀ → HalfPiece (1 / 20) ε' c θ.toReal R Z → ∀ φ : ℝ, |φ| < Real.pi / 2 →
      CutCoordinates (cutChange (halfFrame c θ) a s R Z) s S (0, φ) ∧ ∀ᶠ x in 𝓝 ((0, φ) : Pl), N (cutChange (halfFrame c θ) a s R Z x) = cutChart R Z x := by
  obtain ⟨ε₀, R₁, h1, h2, H⟩ := collar_plane_deriv
  refine ⟨ε₀, min R₁ (1 / 4), h1, lt_min h2 (by norm_num), ?_⟩
  intro c θ N Z a S s ρ₀ ε ε' R f Ψ c2 c3 hRd h ha hS hs hρ hcut hR0 hε hε1 hε' hε0 hZ φ hφ
  have hR : 0 < R := by rw [hRd]; positivity
  have n0 : ‖polarPoint R (0, φ)‖ = R := by rw [norm_polarPoint hR]; simp
  have r0 : 0 < (polarPoint R (0, φ)).re := by
    rw [polarPoint_re]
    exact mul_pos hR (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hφ).1, (abs_lt.mp hφ).2⟩))
  exact halfCut_coordinates_of hRd h ha hS hs hρ hcut (hR0.trans (min_le_right _ _)) hε hε1 hZ hφ (H ε' c R θ Z c2 c3 hR (hR0.trans (min_le_left _ _)) hε' hε0 hZ _ r0 (by rw [n0]; linarith) (by rw [n0]; linarith))


end Steklov.Realization.Nonlinear

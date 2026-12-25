module

public import SteklovLean.Realization.Analytic.StackingCentre
public import SteklovLean.Realization.Analytic.SurfaceDifferences

@[expose] public section

/-! **prop:operator for the stacking: the charts of the constructed surface.** `IsStackCollarChart`: a chart `Z` of a collar of a half bridge parametrizes the constructed surface (plateau,
interpolation, outer sheet). `stackingHalfNeck` is the half neck; it meets the collar chart at the cut. `stackingCharts` is the family of all charts of the surface: the half necks and the sheets
`1, …, m + 2` with their collars. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function Metric
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_e5c8e2f0_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "T₀" => Real.artanh (4 / 5 : ℝ)

/-- **`Z` is a chart of the constructed stacking at the mark `θ`**, in the frame recentred by `p`, on the side `sign`, where the outer sheet is the sheet `u`. The surface is there the graph of `f`
in the frame: `f` is the plateau for `(5/4)√τ < |x| ≤ 3√τ`, the interpolation of the construction for `2√τ ≤ |x| < 4√τ`, and for `4√τ ≤ |x| < 5√τ` its graph lies in the outer sheet. -/
def IsStackCollarChart (C τ : ℝ) (θ : Real.Angle) (p : ℝ × ℝ) (u : stackCylinder → ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) (sign : ℝ) (Z : ℂ → ExteriorAmbient) : Prop :=
  let c : ℝ := 4 / 5
  let R := 5 / 2 * Real.sqrt τ
  let S := fun (y : ℂ) (s : ℝ) => endpoint (normalPhase c (markPoint c θ.toReal y), s)
  let X := fun (f : ℝ × ℝ → ℝ) (x : ℂ) => stackFrame θ p.1 p.2 (sphereChart (articlePregluingVerticalGraphPoint f (x.re, x.im)))
  ∃ (f : ℝ × ℝ → ℝ) (Ψ : ℂ → ℂ),
    (∀ x ∈ side true, 5 / 4 * Real.sqrt τ < ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re, x.im) = f (x.re, x.im)) ∧
    (∀ x ∈ side true, 2 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 4 * Real.sqrt τ → ∀ (χ : ℝ → ℝ) (a k c' : ℝ),
      interpolant χ a k c' (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im) = f (x.re, x.im)) ∧
    (∀ x ∈ side true, 4 * Real.sqrt τ ≤ ‖x‖ → ‖x‖ < 5 * Real.sqrt τ → ∃ y ∈ side true, ‖y - x‖ ≤ R / 10 ∧ X f x = S y (u (cylinderPoint T₀ (markPoint c θ.toReal y)))) ∧
    (∀ y ∈ side true, 3 / 4 * R < ‖y‖ → ‖y‖ < 7 / 4 * R → Ψ y ∈ side true ∧ ‖Ψ y - y‖ ≤ C * (τ * |Real.log τ|) ∧ Z y = X f (Ψ y)) ∧
    ∀ x ∈ side true, ‖x‖ = R → Z x = X f x


/-- The half neck of a bridge of the stacking, in the coordinates `(σ, φ)`, `|σ| ≤ S`, of the recentred frame; `a` is the waist and `c` the slope. -/
def stackingHalfNeck (τ : ℝ) (χ ψ : ℝ → ℝ) (S a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (outer : ℝ → ℝ × ℝ → ℝ) : ℝ × ℝ → ExteriorAmbient :=
  let k := articleBridgeMiddleGraphTraceFreeCoefficient B
  neckPiece true χ ψ S a k 0 c (uncurry B) fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im)

/-- **The neck and the sheet meet at the cut.** -/
theorem stackingHalfNeck_cut {τ : ℝ} (ht : 0 < τ) {χ ψ : ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {S : ℝ} (hS : 0 < S) {a : ℝ} (c : ℝ) (hcut : a * Real.cosh S = 5 / 2 * Real.sqrt τ)
    {C : ℝ} {θ : Real.Angle} {p : ℝ × ℝ} {u : stackCylinder → ℝ} {B : ℝ → ℝ → ℝ} {v : ℂ → ℝ} {outer : ℝ → ℝ × ℝ → ℝ}
    (r : Bool) {Z : ℂ → ExteriorAmbient} (hZ : IsStackCollarChart C τ θ p u B v outer (endSign r) Z) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    stackFrame θ p.1 p.2 (stackingHalfNeck τ χ ψ S a c B v outer (endSign r * S, φ)) = cutChart (5 / 2 * Real.sqrt τ) Z (0, φ) := by
  obtain ⟨f, Ψ, -, b2, -, -, b5⟩ := hZ
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  let R := 5 / 2 * Real.sqrt τ
  have hR : 0 < R := by positivity
  let x : ℂ := (R : ℂ) * Complex.exp (Jets.planeC (0, φ))
  have hx : x = ⟨R * Real.cos φ, R * Real.sin φ⟩ := by
    have e : Jets.planeC (0, φ) = (φ : ℂ) * Complex.I := by apply Complex.ext <;> simp [Jets.planeC_apply]
    change (R : ℂ) * Complex.exp (Jets.planeC (0, φ)) = _
    rw [e, Complex.exp_mul_I]
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have nx : ‖x‖ = R := by
    change ‖(R : ℂ) * Complex.exp (Jets.planeC (0, φ))‖ = R
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hR.le]
    simp [Jets.planeC_apply]
  have sx : x ∈ side true := by
    change 0 ≤ x.re
    rw [hx]
    exact mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp hφ).1 (abs_le.mp hφ).2)
  have es : ((SignType.sign (endSign r * S) : SignType) : ℝ) = endSign r := by
    cases r <;> simp [endSign, hS]
  have ea : |endSign r * S| = S := by cases r <;> simp [endSign, abs_of_pos hS]
  have ering : ringC a (endSign r * S, φ) = x := by
    have ec : Real.cosh (endSign r * S) = Real.cosh S := by rw [← Real.cosh_abs, ea]
    rw [hx]
    unfold ringC
    simp only [ec, ← mul_assoc, hcut]
    rfl
  have shift (k c : ℝ) : (endSign r * S, φ) + endShift true χ ψ S a k 0 c (endSign r * S, φ) = (endSign r * S, φ) := by
    unfold endShift
    simp only [ea, sub_self, h1 0 (by norm_num), zero_mul]
    exact add_zero _
  change _ = Z x
  rw [b5 x sx nx]
  congr 1
  unfold stackingHalfNeck neckPiece
  rw [ite_eq_right (by change ¬ |endSign r * S| ≤ S - 1; rw [ea]; linarith)]
  simp only [shift]
  unfold ringSurface
  simp only [ering, es, ite_true]
  rw [b2 x sx (by rw [nx]; change _ ≤ 5 / 2 * Real.sqrt τ; linarith) (by rw [nx]; change 5 / 2 * Real.sqrt τ < _; linarith)]
  rfl

section
variable {n : ℕ → ℕ} {m : ℕ}

/-- The sheet of an end of a bridge, in the numbering `1, …, m + 2` of the construction. -/
theorem endSheet_stackSide (e : StackBridge n m) (r : Bool) : (endSheet (e, r)).val + 1 = stackSide (e.1.val + 1) (endSign r) := by
  cases r
  · unfold stackSide endSign; simp [endSheet]
  · unfold stackSide endSign; norm_num [endSheet]

/-- The bridge and the side of a hole of the sheet `i`. -/
abbrev holeEnd (n : ℕ → ℕ) (m : ℕ) (i : Fin (m + 2)) (j : Fin (stackHoles n m i)) : StackBridge n m × Bool := (stackEnds n m).symm ⟨i, j⟩

variable {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)

/-- The sheets of `𝒜₀` for the stacking. -/
def stackingSheets (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (τ : ℝ) (i : Fin (m + 2)) : ReferenceSheetData :=
  stackingSheetData hα hα1 hδ hδ1 (stackingRadius |Real.log τ|) (stackHoles n m i) (stackAngles v z.2.1 i)

/-- **The charts of the constructed stacking**, for given charts `Z` of the collars, indexed by the ends of the bridges. `B`, `gap` and `outer` are the data of the half bridges. -/
def stackingCharts (v : (i : ℕ) → Fin (n i + 1) → Real.Angle) (z : StackingNormalizedHeightInput n m) (q τ : ℝ) (χ ψ : ℝ → ℝ)
    (B : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ) (gap : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ)
    (outer : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ × ℝ → ℝ) (Z : StackBridge n m × Bool → ℂ → ExteriorAmbient)
    (κ : ∀ i, Fin (stackingSheets hα hα1 hδ hδ1 v z τ i).γ ⊕ Fin (stackingSheets hα hα1 hδ hδ1 v z τ i).β → ℝ)
    (G : ∀ i, (Fin (stackingSheets hα hα1 hδ hδ1 v z τ i).γ ⊕ Fin (stackingSheets hα hα1 hδ hδ1 v z τ i).β → ℝ) ≃L[ℝ]
      (Fin (stackingSheets hα hα1 hδ hδ1 v z τ i).γ ⊕ Fin (stackingSheets hα hα1 hδ hδ1 v z τ i).β → ℝ)) :
    SurfaceCharts Empty (StackBridge n m) (Fin (m + 2)) fun i => (stackingSheets hα hα1 hδ hδ1 v z τ i).toSheet (κ i) (G i) :=
  let β := stackingPhysicalRadialGrowth (m + 2) (fun r => q ^ (r - 1)) (stackingPhysicalHeightOffset n m v z) |Real.log τ|
  let a := stackingPhysicalAngle n m v z
  let s := stackingPhysicalWaist n m v q τ z
  let u := stackingSheetField (m + 2) (stackingHeightSourceCount n) a s β
  { aF := fun e => e.elim
    YF := fun e => e.elim
    pF := fun e => e.elim
    qF := fun e => e.elim
    aH := fun e => s (e.1.val + 1) e.2
    YH := fun e => stackingHalfNeck τ χ ψ (stackingCutLength |Real.log τ| (bridgeWeight v q τ z e)) (s (e.1.val + 1) e.2) (stackGapSlope (m + 2) a s β (e.1.val + 1) e.2) (B (e.1.val + 1) e.2)
      (gap (e.1.val + 1) e.2) (outer (e.1.val + 1) e.2)
    qH := fun e => stackFrame (a (e.1.val + 1) e.2) (stackMiddle a u (e.1.val + 1) e.2) (stackMiddleSlope a u (e.1.val + 1) e.2)
    X := fun i => stackChart τ (markAngle (ell := m + 2) (k := i.val + 1) a) (u (i.val + 1)) fun k => Z (holeEnd n m i ((holeMark n m i).symm k))
    ZF := fun _ (j : Fin 0) => j.elim0
    ZH := fun i j => cutChart (5 / 2 * Real.sqrt τ) (Z (holeEnd n m i j)) }
end


end Steklov.Realization.Analytic

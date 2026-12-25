module

public import SteklovLean.Realization.Analytic.CollarOnSurface
public import SteklovLean.Realization.Analytic.DoublingInstance
public import SteklovLean.Realization.Analytic.SurfaceDifferences

@[expose] public section

/-! **prop:operator for the doubling with genus zero.** The half necks, the two sheets and the collars of the constructed surface form one family of charts (`genusZeroCharts`), and the necks and the
sheets meet at the cuts. The operator of the surface in these charts is `𝒜₀ + L` on the broken spaces of `𝒜₀`, with `‖L‖ ≤ 2 E √τ d⁻ᵖ`; it is an isomorphism and its inverse is bounded by twice
the bound for `𝒜₀⁻¹`. -/
noncomputable section
open scoped NNReal Topology ContDiff
open Filter
namespace Steklov.Realization.Analytic
open Holder Neck Collar Jets Set Interface Function
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter hiding planeC
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option autoImplicit false
local instance localInstance_7af935d9_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The half neck of the doubling at the half centre `j`, in the coordinates `(σ, φ)`, `|σ| ≤ S`, of the chart of that centre. -/
def doublingHalfNeck {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃) (χ ψ : ℝ → ℝ) (S : ℝ) (j : W)
    (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) : ℝ × ℝ → ExteriorAmbient :=
  let a := τ * A.boundaryWeight j
  let k := articleBridgeMiddleGraphTraceFreeCoefficient B
  let c := a * finiteDoublingBoundaryForce d A j / realizationCriticalParameter d
  neckPiece true χ ψ S a k 0 c (uncurry B) fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) (h.outerData j) sign (x.re, x.im)

/-- **The neck and the sheet meet at the cut**: the end `σ = ±S` of the neck and the cut `|y| = R` of the collar chart are the same curve with the same parameter `φ`. -/
theorem doublingHalfNeck_cut {U W : Type} [Fintype U] [Fintype W] {d τ r₃ : ℝ} (ht : 0 < τ) {A : FiniteDoublingData (realizationCriticalParameter d) U W} (h : collarAtlas A τ d r₃)
    {χ ψ : ℝ → ℝ} (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {S : ℝ} (hS : 0 < S) (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (hcut : τ * A.boundaryWeight j * Real.cosh S = 5 / 2 * Real.sqrt τ)
    (r : Bool) {C : ℝ} {Z : ℂ → ExteriorAmbient} (hZ : IsHalfCollarChart h j B v (endSign r) C Z) {φ : ℝ} (hφ : |φ| ≤ Real.pi / 2) :
    halfFrame (realizationCriticalParameter d) (A.boundaryAngle j) (doublingHalfNeck h χ ψ S j B v (endSign r * S, φ)) = cutChart (5 / 2 * Real.sqrt τ) Z (0, φ) := by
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
  have ering : ringC (τ * A.boundaryWeight j) (endSign r * S, φ) = x := by
    have ec : Real.cosh (endSign r * S) = Real.cosh S := by rw [← Real.cosh_abs, ea]
    rw [hx]
    unfold ringC
    simp only [ec, ← mul_assoc, hcut]
    rfl
  have shift (k c : ℝ) : (endSign r * S, φ) + endShift true χ ψ S (τ * A.boundaryWeight j) k 0 c (endSign r * S, φ) = (endSign r * S, φ) := by
    unfold endShift
    simp only [ea, sub_self, h1 0 (by norm_num), zero_mul]
    exact add_zero _
  change _ = Z x
  rw [b5 x sx nx]
  congr 1
  unfold doublingHalfNeck neckPiece
  rw [if_neg (by change ¬ |endSign r * S| ≤ S - 1; rw [ea]; linarith)]
  simp only [shift]
  unfold ringSurface
  simp only [ering, es, if_true]
  rw [b2 x sx (by rw [nx]; change _ ≤ 5 / 2 * Real.sqrt τ; linarith) (by rw [nx]; change 5 / 2 * Real.sqrt τ < _; linarith)]
  rfl

/-- The data of the polygon satisfy the conditions `forcedHalfData` with zero boundary force. -/
theorem genusZero_forcedHalfData {b : ℕ} [NeZero b] {d : ℝ} (hd : d ∈ Ioo (0 : ℝ) (1 / 2)) {α K r : ℝ} {χ : ℝ → ℝ} {B : ZMod b → ℝ → ℝ → ℝ} {v : ZMod b → ℂ → ℝ}
    (hf : polygonFields d B v) (hk : polygonMarks d B) (a : collarAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r)
    (hD : HalfInputs.valid ⟨χ, fun _ => genusZeroWaist b d, fun _ => 0, α, B, v⟩ a K) (i : ZMod b) :
    forcedHalfData (genusZeroNativeData b d) (genusZeroWaist b d) d α K i (B i) (v i) := by
  have eD := genusZero_forcedInputs b hd α B v χ
  rw [← eD] at hD
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, _, _, p11⟩ := hD.2.2.2.2.2 i
  exact ⟨p1, p2, p3, p4, p11, (hk i).1, p7, p5, p6, p8, ⟨⟨hf.1 i, (hk i).2.1⟩, (hk i).2.2⟩, hf.2 i⟩

/-- `|log τ| = Γ₀/d` in genus zero. -/
theorem abs_log_genusZeroWaist (b : ℕ) [NeZero b] {d : ℝ} (hd : 0 < d) : |Real.log (genusZeroWaist b d)| = genusZeroGamma b * d⁻¹ := by
  unfold genusZeroWaist
  rw [Real.log_exp, neg_div, abs_neg, abs_of_pos (div_pos (genusZeroGamma_pos b) hd), div_eq_mul_inv]

/-- The angles of the half centres of the sheets, chosen as in the charts of the construction. -/
def polygonAngles (b : ℕ) [NeZero b] (d : ℝ) (j : Fin b) : ℝ := Real.Angle.toReal ((genusZeroNativeData b d).boundaryAngle (residue b j))

theorem polygonAngles_coe (b : ℕ) [NeZero b] (d : ℝ) (j : Fin b) : (polygonAngles b d j : AddCircle (2 * Real.pi)) = articleRegularPolygonAngle b j :=
  (Real.Angle.coe_toReal ((genusZeroNativeData b d).boundaryAngle (residue b j))).trans (phase_residue j)

/-- The sheets of `𝒜₀` for the doubling with genus zero; `false` is the lower sheet. -/
def genusZeroSheets {b : ℕ} (hb : 1 ≤ b) [NeZero b] {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (_ : Bool) : ReferenceSheetData :=
  doublingSheetData hd hd1 (fun j : Fin 0 => j.elim0) (fun j : Fin 0 => j.elim0) (polygonAngles b d) (articleDoublingGreenMatrix (genusZeroOffsets hb) (halfPoleRegularMatrix (genusZeroPoles hb)) d)

/-- **The charts of the constructed doubling with genus zero**, for given charts `Z` of the collars. -/
def genusZeroCharts {b : ℕ} (hb : 1 ≤ b) [NeZero b] {d r₃ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (h : collarAtlas (genusZeroNativeData b d) (genusZeroWaist b d) d r₃) (χ ψ : ℝ → ℝ)
    (B : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ) (Z : Bool → Fin b → ℂ → ExteriorAmbient)
    (κ : ∀ r, Fin (genusZeroSheets hb hd hd1 r).γ ⊕ Fin (genusZeroSheets hb hd hd1 r).β → ℝ)
    (G : ∀ r, (Fin (genusZeroSheets hb hd hd1 r).γ ⊕ Fin (genusZeroSheets hb hd hd1 r).β → ℝ) ≃L[ℝ] (Fin (genusZeroSheets hb hd hd1 r).γ ⊕ Fin (genusZeroSheets hb hd hd1 r).β → ℝ)) :
    SurfaceCharts (Fin 0) (Fin b) Bool fun r => (genusZeroSheets hb hd hd1 r).toSheet (κ r) (G r) where
  aF := fun e => e.elim0
  YF := fun e => e.elim0
  pF := fun e => e.elim0
  qF := fun e => e.elim0
  aH := fun j => genusZeroWaist b d * (genusZeroNativeData b d).boundaryWeight (residue b j)
  YH := fun j => doublingHalfNeck h χ ψ (articleDoublingReferenceNeckLength (genusZeroOffsets hb) (genusZeroWaists b) d (.inr j)) (residue b j) (B (residue b j)) (v (residue b j))
  qH := fun j => halfFrame (realizationCriticalParameter d) ((genusZeroNativeData b d).boundaryAngle (residue b j))
  X := fun r => gluedChart (5 / 2 * Real.sqrt (genusZeroWaist b d)) (sheetTau (d := d) (β := b) fun j : Fin 0 => j.elim0) (mixAngle (fun j : Fin 0 => j.elim0) (polygonAngles b d))
    (fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (d := d) (β := b) (fun j : Fin 0 => j.elim0) j))
    (doublingOuter d (genusZeroWaist b d) (genusZeroNativeData b d) (sideSheet (endSign r))) (Sum.elim (fun j : Fin 0 => j.elim0) (Z r))
  ZF := fun _ (j : Fin 0) => j.elim0
  ZH := fun r (j : Fin b) => cutChart (5 / 2 * Real.sqrt (genusZeroWaist b d)) (Z r j)
end Steklov.Realization.Analytic

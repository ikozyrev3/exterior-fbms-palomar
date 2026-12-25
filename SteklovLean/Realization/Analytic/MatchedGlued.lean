module

public import SteklovLean.Realization.Analytic.DoublingReferencePerturbation
public import SteklovLean.Realization.Analytic.FullCollarOnSurface
public import SteklovLean.Realization.Analytic.GenusZeroGlued

@[expose] public section

/-! **The charts of the doubling with `γ, b ≥ 1`.** The centres of the sheets are chosen as in the charts of the construction (`matchedHeights`, `matchedFullAngles`, `matchedHalfAngles`); they are
centres of `𝒜₀` in the sense of `normalized_reference_operator`. `matchedCharts` are the charts of the full and half necks, of the two sheets and of the collars. -/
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
local instance localInstance_26be0bfb_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


/-- The neck length `S = arcosh (R/a)` satisfies `a cosh S = R`. -/
theorem cosh_stackingCutLength {τ w : ℝ} (ht : 0 < τ) (hw : 0 < w) (h : w * Real.sqrt τ ≤ 5 / 2) : τ * w * Real.cosh (stackingCutLength (-Real.log τ) w) = 5 / 2 * Real.sqrt τ := by
  have sq := Real.mul_self_sqrt ht.le
  have hq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  rw [stackingCutLength_eq_geometric_scale, neg_neg, Real.exp_log ht, Real.cosh_arcosh]
  · field_simp
  · rw [le_div_iff₀ (by positivity), one_mul]
    calc w * τ = w * Real.sqrt τ * Real.sqrt τ := by rw [mul_assoc, sq]
      _ ≤ 5 / 2 * Real.sqrt τ := mul_le_mul_of_nonneg_right h hq.le

section
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) (ZMod γ) (ZMod b))

/-- The heights of the full centres. -/
def matchedHeights (j : Fin γ) : Ici (filledDoublingA d) := ⟨(A.fullPole (residue γ j)).val.1.1, (A.fullPole (residue γ j)).val.1.2⟩
/-- The angles of the full centres. -/
def matchedFullAngles (j : Fin γ) : ℝ := Real.Angle.toReal (A.fullPole (residue γ j)).val.2
/-- The angles of the half centres. -/
def matchedHalfAngles (j : Fin b) : ℝ := Real.Angle.toReal (A.boundaryAngle (residue b j))
end

/-- **The centres of the construction are centres of `𝒜₀`.** -/
theorem eventually_matched_centres (γ b : ℕ) [NeZero γ] [NeZero b] : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ (hd : 0 < d) (F : IndependentDoublingForces γ b), ‖F‖ ≤ d ^ 2 →
    ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).Centres (matchedHeights (referenceData γ b d z)) (matchedFullAngles (referenceData γ b d z)) (matchedHalfAngles (referenceData γ b d z)) := by
  filter_upwards [eventually_marks γ b, eventually_normalized_geometry γ b le_rfl 0] with d marks geo hd F hF z hz
  obtain ⟨_, geo⟩ := geo
  obtain ⟨g1, -, -⟩ := geo F hF
  let q := normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)
  choose θF hθF using fun j => QuotientAddGroup.mk_surjective (q.angleF j)
  choose θH hθH using fun j => QuotientAddGroup.mk_surjective (q.angleH j)
  let tF : Fin γ → Ici (filledDoublingA d) := fun j => ⟨q.height j, (le_add_of_nonneg_right zero_le_one).trans (g1 j)⟩
  have m := marks hd F hF z hz tF θF θH ⟨fun _ => rfl, hθF, hθH⟩
  refine ⟨fun j => (m.height (.inl j)).symm, fun j => ?_, fun j => ?_⟩
  · exact (Real.Angle.coe_toReal _).trans ((m.angle (.inl j)).symm.trans (hθF j))
  · exact (Real.Angle.coe_toReal _).trans ((m.angle (.inr j)).symm.trans (hθH j))

section
variable {γ b : ℕ} [NeZero γ] [NeZero b] {d : ℝ}

/-- The sheets of `𝒜₀` for the doubling with the force `F`; `false` is the lower sheet. -/
def matchedSheets (hd : 0 < d) (hd1 : d ≤ 1 / 2) (F : IndependentDoublingForces γ b) (z : AdmissibleCriticalDoublingCoordinates γ b d) (_ : Bool) : ReferenceSheetData :=
  doublingSheetData hd hd1 (matchedHeights (referenceData γ b d z)) (matchedFullAngles (referenceData γ b d z)) (matchedHalfAngles (referenceData γ b d z))
    (normalizedData (branchRadius γ b) hd F (referenceWaist γ b d)).matrix

/-- **The charts of the constructed doubling with `γ, b ≥ 1`**, for given charts `ZF`, `ZH` of the collars. -/
def matchedCharts (hd : 0 < d) (hd1 : d ≤ 1 / 2) (hc : 0 < realizationCriticalParameter d) (hc1 : realizationCriticalParameter d < 1) (F : IndependentDoublingForces γ b)
    (z : AdmissibleCriticalDoublingCoordinates γ b d) {r₃ : ℝ} (h : fullGraphs (referenceData γ b d z) (referenceWaist γ b d) d)
    (a : collarAtlas (referenceData γ b d z) (referenceWaist γ b d) d r₃) (χ ψ : ℝ → ℝ) (B gap : ZMod γ → ℝ × ℝ → ℝ) (P : ZMod b → ℝ → ℝ → ℝ) (v : ZMod b → ℂ → ℝ)
    (ZF : Bool → Fin γ → ℂ → ExteriorAmbient) (ZH : Bool → Fin b → ℂ → ExteriorAmbient)
    (κ : ∀ r, Fin (matchedSheets hd hd1 F z r).γ ⊕ Fin (matchedSheets hd hd1 F z r).β → ℝ)
    (G : ∀ r, (Fin (matchedSheets hd hd1 F z r).γ ⊕ Fin (matchedSheets hd hd1 F z r).β → ℝ) ≃L[ℝ] (Fin (matchedSheets hd hd1 F z r).γ ⊕ Fin (matchedSheets hd hd1 F z r).β → ℝ)) :
    SurfaceCharts (Fin γ) (Fin b) Bool fun r => (matchedSheets hd hd1 F z r).toSheet (κ r) (G r) :=
  let A := referenceData γ b d z
  let τ := referenceWaist γ b d
  let q := normalizedData (branchRadius γ b) hd F τ
  { aF := fun j => τ * A.fullWeight (residue γ j)
    YF := fun j => doublingFullNeck hc hc1 h χ ψ (q.len (.inl j)) (residue γ j) (B (residue γ j)) (gap (residue γ j))
    pF := fun j => annulusCylinderPosition (realizationCriticalParameter d) (A.fullPole (residue γ j)).val
    qF := fun j => fullFrame hc hc1 (A.fullPole (residue γ j)).val.1 (Real.Angle.toReal (A.fullPole (residue γ j)).val.2)
    aH := fun j => τ * A.boundaryWeight (residue b j)
    YH := fun j => doublingHalfNeck a χ ψ (q.len (.inr j)) (residue b j) (P (residue b j)) (v (residue b j))
    qH := fun j => halfFrame (realizationCriticalParameter d) (A.boundaryAngle (residue b j))
    X := fun r => gluedChart q.R (sheetTau (β := b) (matchedHeights A)) (mixAngle (matchedFullAngles A) (matchedHalfAngles A))
      (fun j => annulusRadius (realizationCriticalParameter d) (sheetTau (β := b) (matchedHeights A) j)) (doublingOuter d τ A (sideSheet (endSign r))) (Sum.elim (ZF r) (ZH r))
    ZF := fun r (j : Fin γ) => cutChart q.R (ZF r j)
    ZH := fun r (j : Fin b) => cutChart q.R (ZH r j) }
end

/-- The errors of the pieces are at most `E √τ sᵖ`, `s = |log τ|`, if `1/d ≤ g s`. -/
theorem matched_error_bounds {q x s g C₁ C₂ C₃ C₄ C₅ B : ℝ} (hq : 0 ≤ q) (hx : 0 ≤ x) (hs : 1 ≤ s) (hg : 0 ≤ g) (hxs : x ≤ g * s) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄)
    (h5 : 0 ≤ C₅) (hB : 0 ≤ B) (N : ℕ) :
    let E := C₁ + C₃ * (C₂ + 5 / 2) + C₄ * (C₅ * g ^ 10 + 5 / 2) + B * g ^ (N + 21)
    0 ≤ E ∧ C₁ * q ≤ E * q * s ^ (N + 22) ∧ C₃ * (C₂ * (q * s) + 5 / 2 * q) ≤ E * q * s ^ (N + 22) ∧ C₄ * (C₅ * (q * s * x ^ 10) + 5 / 2 * q) ≤ E * q * s ^ (N + 22) ∧
      B * x ^ N * (q * s * x ^ 21) ≤ E * q * s ^ (N + 22) := by
  intro E
  have s0 : 0 ≤ s := by linarith
  have p1 : 1 ≤ s ^ (N + 22) := one_le_pow₀ hs
  have p2 : s ≤ s ^ (N + 22) := le_self_pow₀ hs (by omega)
  have p3 : s ^ 11 ≤ s ^ (N + 22) := pow_le_pow_right₀ hs (by omega)
  have x1 : x ^ 10 ≤ g ^ 10 * s ^ 10 := (pow_le_pow_left₀ hx hxs 10).trans_eq (mul_pow _ _ _)
  have x2 : x ^ (N + 21) ≤ g ^ (N + 21) * s ^ (N + 21) := (pow_le_pow_left₀ hx hxs _).trans_eq (mul_pow _ _ _)
  have hE : 0 ≤ E := by positivity
  have t1 : 0 ≤ C₁ * q * s ^ (N + 22) := by positivity
  have t2 : 0 ≤ C₃ * (C₂ + 5 / 2) * q * s ^ (N + 22) := by positivity
  have t3 : 0 ≤ C₄ * (C₅ * g ^ 10 + 5 / 2) * q * s ^ (N + 22) := by positivity
  have t4 : 0 ≤ B * g ^ (N + 21) * q * s ^ (N + 22) := by positivity
  have e : E * q * s ^ (N + 22) = C₁ * q * s ^ (N + 22) + C₃ * (C₂ + 5 / 2) * q * s ^ (N + 22) + C₄ * (C₅ * g ^ 10 + 5 / 2) * q * s ^ (N + 22) + B * g ^ (N + 21) * q * s ^ (N + 22) := by ring
  refine ⟨hE, ?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left p1 (mul_nonneg h1 hq)
    linarith
  · have a1 := mul_le_mul_of_nonneg_left p2 (show 0 ≤ C₃ * C₂ * q by positivity)
    have a2 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ C₃ * (5 / 2) * q by positivity)
    linarith
  · have a1 := mul_le_mul_of_nonneg_left x1 (show 0 ≤ C₄ * C₅ * q * s by positivity)
    have a2 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ C₄ * (5 / 2) * q by positivity)
    have a3 := mul_le_mul_of_nonneg_left p3 (show 0 ≤ C₄ * C₅ * q * g ^ 10 by positivity)
    have r1 : C₄ * C₅ * q * s * (g ^ 10 * s ^ 10) = C₄ * C₅ * q * g ^ 10 * s ^ 11 := by ring
    linarith
  · have a1 := mul_le_mul_of_nonneg_left x2 (show 0 ≤ B * q * s by positivity)
    have r1 : B * x ^ N * (q * s * x ^ 21) = B * q * s * x ^ (N + 21) := by ring
    have r2 : B * q * s * (g ^ (N + 21) * s ^ (N + 21)) = B * g ^ (N + 21) * q * s ^ (N + 22) := by ring
    linarith


end Steklov.Realization.Analytic

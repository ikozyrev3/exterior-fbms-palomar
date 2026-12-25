module

public import SteklovLean.Realization.Analytic.SheetLinks
public import SteklovLean.Realization.Analytic.SourceIsomorphism

@[expose] public section

/-! **prop:operator, lem:continuity: the spaces of the sheets of the constructions for different forces.** For the doubling and for the stacking the height spaces and the source spaces of every sheet
for the force `F` are isomorphic to those for the force `0`, by composition with the identification of the sheets, with bounds polynomial in `X (1 + |log R|)`, `X ≥ 1/|d|`. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ForceBallField SteklovLean.Realization.Finite.InitialError
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_4c0c4433_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- One sheet of a family of scale functions. -/
theorem IsReferenceScaleFamily.single {I : Type} {T : I → ReferenceSheet} {R C Λ0 K1 X : ℝ} {N0 : ℕ} {K r1 : I → ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
    (h : IsReferenceScaleFamily T R C Λ0 K1 X N0 K r1 𝔯) (i : I) : IsReferenceScaleFamily (fun _ : Unit => T i) R C Λ0 K1 X N0 (fun _ => K i) (fun _ => r1 i) fun _ => 𝔯 i :=
  ⟨fun _ => h.one_le_K i, fun _ => h.r1_pos i, fun _ => h.r1_le i, fun _ => h.K_le_log i, fun _ => h.d_le i, fun _ => h.K_le i, fun _ => h.r1_inv_le i, fun _ => h.scale i⟩

/-- **The isomorphisms of the spaces of two sheets**: `eU` and `eQ` are the compositions with `Φ` on the closed sheets, and all four norms are at most `M`. -/
def HasSheetIsomorphisms {γ β : ℕ} {d : ℝ} (B : SheetBase d) (m m' : SheetMarks γ β d) (c0 : ℝ) {𝔯 𝔯' : FilledCylinder (filledDoublingA d) → ℝ}
    (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF), 0 ≤ 𝔯 p) (h𝔯' : ∀ p ∈ sheetClosedDomain (sheetTau m'.tF) (mixAngle m'.θF m'.θH) (sheetHole B.R m'.tF), 0 ≤ 𝔯' p)
    (Φ : ℝ × ℝ → ℝ × ℝ) (M : ℝ) : Prop :=
  ∃ (eU : (B.sheet m').Space ≃L[ℝ] (B.sheet m).Space) (eQ : (B.source m' c0 𝔯' h𝔯').Space ≃L[ℝ] (B.source m c0 𝔯 h𝔯).Space),
    (∀ u, ∀ p ∈ (B.sheet m).closed, (B.sheet m).toFun (eU u) p = (B.sheet m').toFun u (Φ p)) ∧
    (∀ q, ∀ p ∈ sheetClosedDomain (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF), (B.source m c0 𝔯 h𝔯).toFun (eQ q) p = (B.source m' c0 𝔯' h𝔯').toFun q (cylinderMap (filledDoublingA d) Φ p)) ∧
    ‖(eU : (B.sheet m').Space →L[ℝ] (B.sheet m).Space)‖ ≤ M ∧ ‖(eU.symm : (B.sheet m).Space →L[ℝ] (B.sheet m').Space)‖ ≤ M ∧
    ‖(eQ : (B.source m' c0 𝔯' h𝔯').Space →L[ℝ] (B.source m c0 𝔯 h𝔯).Space)‖ ≤ M ∧ ‖(eQ.symm : (B.source m c0 𝔯 h𝔯).Space →L[ℝ] (B.source m' c0 𝔯' h𝔯').Space)‖ ≤ M

/-- **Links in both directions give the isomorphisms**, with a polynomial bound. -/
theorem exists_sheet_isomorphisms {C c0 Λ0 K1 : ℝ} (C₀ : ℝ) (l N0 : ℕ) (hC : 1 ≤ C) (hc0 : 0 < c0) (hΛ : 0 ≤ Λ0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ {γ β : ℕ} {d X : ℝ} (B : SheetBase d) (m m' : SheetMarks γ β d) {Φ Ψ : ℝ × ℝ → ℝ × ℝ} {K r1 K' r1' : Unit → ℝ} {𝔯 𝔯' : FilledCylinder (filledDoublingA d) → ℝ}
      (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF), 0 ≤ 𝔯 p) (h𝔯' : ∀ p ∈ sheetClosedDomain (sheetTau m'.tF) (mixAngle m'.θF m'.θH) (sheetHole B.R m'.tF), 0 ≤ 𝔯' p), 1 ≤ X →
      SheetLink B C₀ (l * (1 + |Real.log B.R|) ^ l) m m' Φ → SheetLink B C₀ (l * (1 + |Real.log B.R|) ^ l) m' m Ψ → (∀ p, Ψ (Φ p) = p) → (∀ p, Φ (Ψ p) = p) →
      IsReferenceScaleFamily (fun _ : Unit => (B.sheet m).T) B.R C Λ0 K1 X N0 K r1 (fun _ => 𝔯) → IsReferenceScaleFamily (fun _ : Unit => (B.sheet m').T) B.R C Λ0 K1 X N0 K' r1' (fun _ => 𝔯') →
      HasSheetIsomorphisms B m m' c0 h𝔯 h𝔯' Φ (A * (X * (1 + |Real.log B.R|)) ^ N) := by
  obtain ⟨A, hA, src⟩ := exists_source_link hC hc0
  let P : ℝ := l + K1
  have hP : 1 ≤ P := by have : (0 : ℝ) ≤ l := Nat.cast_nonneg _; change 1 ≤ (l : ℝ) + K1; linarith
  refine ⟨(A + |linkConstant C₀|) * P ^ 33, (l + N0 + 1) * 33, by positivity, fun {γ β d X} B m m' {Φ Ψ K r1 K' r1' 𝔯 𝔯'} h𝔯 h𝔯' hX L L' e e' s s' => ?_⟩
  set y := 1 + |Real.log B.R|
  have hy : 1 ≤ y := by have := abs_nonneg (Real.log B.R); change 1 ≤ 1 + _; linarith
  let Y := X * y
  have hY : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hX hy
  have hXY : X ≤ Y := le_mul_of_one_le_right (by linarith) hy
  have hyY : y ≤ Y := le_mul_of_one_le_left (by linarith) hX
  let Z := P * Y ^ (l + N0 + 1)
  have hYn : 1 ≤ Y ^ (l + N0 + 1) := one_le_pow₀ hY
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hP hYn
  have z1 : l * y ^ l ≤ Z := mul_le_mul (by change (l : ℝ) ≤ l + K1; linarith) ((pow_le_pow_left₀ (by linarith) hyY l).trans (pow_le_pow_right₀ hY (by omega))) (by positivity) (by positivity)
  have z2 : K1 * X ^ N0 ≤ Z := mul_le_mul (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg _; change K1 ≤ l + K1; linarith) ((pow_le_pow_left₀ (by linarith) hXY N0).trans (pow_le_pow_right₀ hY (by omega))) (by positivity) (by positivity)
  have z3 : X ≤ Z := (hXY.trans (le_self_pow₀ hY (by omega))).trans (le_mul_of_one_le_left (by positivity) hP)
  have sl := src B m m' h𝔯 h𝔯' L (s.scale ()) (s'.scale ()) (s.one_le_K ()) (s'.one_le_K ()) (s.r1_pos ()) (s.r1_le ()) (s'.r1_pos ()) (s'.r1_le ()) hΛ ((s.d_le ()).trans z3) z1
    ((s.K_le ()).trans z2) ((s'.K_le ()).trans z2) ((s.r1_inv_le ()).trans z2)
  have sl' := src B m' m h𝔯' h𝔯 L' (s'.scale ()) (s.scale ()) (s'.one_le_K ()) (s.one_le_K ()) (s'.r1_pos ()) (s'.r1_le ()) (s.r1_pos ()) (s.r1_le ()) hΛ ((s.d_le ()).trans z3) z1
    ((s'.K_le ()).trans z2) ((s.K_le ()).trans z2) ((s'.r1_inv_le ()).trans z2)
  have inv {m m' : SheetMarks γ β d} {Φ Ψ : ℝ × ℝ → ℝ × ℝ} (L : SheetLink B C₀ (l * y ^ l) m m' Φ) (L' : SheetLink B C₀ (l * y ^ l) m' m Ψ) (e : ∀ p, Ψ (Φ p) = p) (p : FilledCylinder (filledDoublingA d)) :
      cylinderMap (filledDoublingA d) Ψ (cylinderMap (filledDoublingA d) Φ p) = p := by
    obtain ⟨r, f, H, -, -, -⟩ := L.exists_map
    obtain ⟨r', f', H', -, -, -⟩ := L'.exists_map
    obtain ⟨x, -, hx, -, rfl, -, -⟩ := exists_lifts p p
    rw [H.cylinderMap_apply hx, H'.cylinderMap_apply (H.half x hx), e]
  have eZ : (A + |linkConstant C₀|) * P ^ 33 * Y ^ ((l + N0 + 1) * 33) = (A + |linkConstant C₀|) * Z ^ 33 := by change _ = _ * (P * Y ^ (l + N0 + 1)) ^ 33; rw [mul_pow P, ← pow_mul, mul_assoc]
  have hZ33 : 0 ≤ Z ^ 33 := by positivity
  have bQ : A * Z ^ 33 ≤ (A + |linkConstant C₀|) * P ^ 33 * Y ^ ((l + N0 + 1) * 33) := by
    rw [eZ]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hZ33
  have bU : linkConstant C₀ * (l * y ^ l) ^ 8 ≤ (A + |linkConstant C₀|) * P ^ 33 * Y ^ ((l + N0 + 1) * 33) := by
    rw [eZ]
    have h1 : (l * y ^ l) ^ 8 ≤ Z ^ 33 := (pow_le_pow_left₀ (by positivity) z1 8).trans (pow_le_pow_right₀ hZ (by norm_num))
    exact mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left hA)) h1 (by positivity) (by positivity)
  exact ⟨L.equiv L' e e', sl.equiv sl' (inv L L' e) (inv L' L e'), fun u p hp => by
      change (B.sheet m).toFun (L.pull u) p = _
      rw [L.toFun_pull, indicator_of_mem hp], fun q p hp => sl.toFun_pull q hp,
    L.norm_pullCLM_le.trans bU, L'.norm_pullCLM_le.trans bU, sl.norm_pullCLM_le.trans bQ, sl'.norm_pullCLM_le.trans bQ⟩

/-- **The doubling: the spaces of the sheets for the forces `0` and `F`.** -/
theorem doubling_sheet_isomorphisms (γ b : ℕ) [NeZero γ] [NeZero b] {α : ℝ≥0} (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (k N0 : ℕ)
    {C c0 Λ0 K1 : ℝ} (hC : 1 ≤ C) (hc0 : 0 < c0) (hΛ : 0 ≤ Λ0) (hK1 : 1 ≤ K1) :
    ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ (hd : 0 < d) (hd1 : d ≤ 1 / 2), ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z₀ z : AdmissibleCriticalDoublingCoordinates γ b d, z₀.val = input γ b (branchRadius γ b) d 0 → z.val = input γ b (branchRadius γ b) d F →
      let B := doublingSheetBase γ b hd hd1 α δ
      ∀ κ₀ κ G₀ G,
        let m₀ := doublingSheetMarks z₀ κ₀ G₀
        let m := doublingSheetMarks z κ G
        SheetHeightRadii (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (sheetHole B.R m₀.tF) κ₀ (k * (1 + |Real.log B.R|) ^ k) → SheetHeightRadii (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF) κ (k * (1 + |Real.log B.R|) ^ k) →
        ∀ {K₀ r₀ K r : Unit → ℝ} {𝔯₀ 𝔯 : FilledCylinder (filledDoublingA d) → ℝ} (h𝔯₀ : ∀ p ∈ sheetClosedDomain (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (sheetHole B.R m₀.tF), 0 ≤ 𝔯₀ p)
          (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF), 0 ≤ 𝔯 p),
          IsReferenceScaleFamily (fun _ : Unit => (B.sheet m₀).T) B.R C Λ0 K1 d⁻¹ N0 K₀ r₀ (fun _ => 𝔯₀) → IsReferenceScaleFamily (fun _ : Unit => (B.sheet m).T) B.R C Λ0 K1 d⁻¹ N0 K r (fun _ => 𝔯) →
          HasSheetIsomorphisms B m₀ m c0 h𝔯₀ h𝔯 (moveMap (moveRadius γ b) (sheetTau m₀.tF) (mixAngle m₀.θF m₀.θH) (forceShift γ b d F) (heightDilation (sheetTau m₀.tF) (forceShift γ b d F)))
            (A * (d⁻¹ * (1 + |Real.log B.R|)) ^ N) := by
  obtain ⟨C₀, l, links⟩ := doubling_sheet_links γ b hα hα1 hδ hδ1 k
  obtain ⟨A, N, hA, iso⟩ := exists_sheet_isomorphisms C₀ l N0 hC hc0 hΛ hK1
  refine ⟨A, N, hA, ?_⟩
  filter_upwards [links] with d ⟨hd, hd1, links⟩
  refine ⟨hd, hd1, fun F hF z₀ z hz₀ hz => ?_⟩
  intro B κ₀ κ G₀ G m₀ m r₀ r K₀ r₁ K r₂ 𝔯₀ 𝔯 h𝔯₀ h𝔯 s₀ s
  obtain ⟨sm, L, L'⟩ := links F hF z₀ z hz₀ hz κ₀ κ G₀ G r₀ r
  exact iso B m₀ m h𝔯₀ h𝔯 ((one_le_inv₀ hd).mpr (by linarith)) L L' sm.inv_map sm.map_inv s₀ s


end Steklov.Realization.Analytic

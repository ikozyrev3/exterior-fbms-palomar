module

public import SteklovLean.Realization.Analytic.SourceTransport

@[expose] public section

/-! **prop:operator, lem:continuity: the isomorphism of the source spaces of two sheets.** The scale functions `𝔯` of the two sheets are arbitrary functions with the properties of def:pregluing.
Composition with a link of sheets is a bounded linear map of the source spaces, with norm at most `A Z³³`, where `Z` bounds the constants of the scale functions, `1/|d|` and the constant `K` of the link. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_4b9e85c3_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Upper bounds of `𝔯/λ` on the closed sheet: by a constant and by the distances to the centres. -/
theorem IsPregluingSheetScale.upper {ι : Type*} {d S C K r1 Λ0 Lm : ℝ} {τ c Sh : ι → ℝ} {𝔯 : FilledCylinder (filledDoublingA d) → ℝ} (h : IsPregluingSheetScale d τ c Sh S C K r1 Λ0 𝔯)
    (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (hτ : ∀ j, filledDoublingA d ≤ τ j) (hτS : ∀ j, τ j ≤ S) (hC : 1 ≤ C) (hK : 1 ≤ K) (hr0 : 0 < r1) (hr1 : r1 ≤ 1) (hLm : 1 ≤ Lm)
    (hL : ∀ t, filledDoublingA d ≤ t → t ≤ S → filledDoublingScale d t ≤ Lm) {p : FilledCylinder (filledDoublingA d)} (hp : p ∈ sheetClosedDomain τ c Sh) :
    𝔯 p / filledDoublingScale d p.1.val ≤ 2 * C * Lm + 2 * K / r1 ∧ ∀ j, 𝔯 p / filledDoublingScale d p.1.val ≤ (2 * C * Lm + 2 * K / r1) * centreDist (τ j) (c j) p := by
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < Lm := by linarith
  have hl := filledDoublingScale_pos_all hd0 hd p.1.val
  have hh := filledDoublingScale_ge_half hd0 hd p.1.2
  have hCL : 0 ≤ 2 * C * Lm := by positivity
  have hKr : 0 ≤ 2 * K / r1 := by positivity
  have hKr1 : 2 * K / r1 * r1 = 2 * K := div_mul_cancel₀ _ hr0.ne'
  have hKr2 : 2 * K ≤ 2 * K / r1 := le_div_self (by linarith) hr0 hr1
  have near {i : ι} (hi : centreDist (τ i) (c i) p ≤ r1) : 𝔯 p / filledDoublingScale d p.1.val ≤ 2 * C * Lm * centreDist (τ i) (c i) p := by
    have h1 := (h.near i p hp hi).2.2
    have h2 := hL _ (hτ i) (hτS i)
    have h3 := centreDist_nonneg (τ i) (c i) p
    have h4 : 0 ≤ C * (Lm * centreDist (τ i) (c i) p) := by positivity
    rw [div_le_iff₀ hl]
    calc _ ≤ C * (filledDoublingScale d (τ i) * centreDist (τ i) (c i) p) := h1
      _ ≤ C * (Lm * centreDist (τ i) (c i) p) := by gcongr
      _ ≤ _ := by nlinarith
  by_cases hn : ∃ i, centreDist (τ i) (c i) p ≤ r1
  · obtain ⟨i, hi⟩ := hn
    have h1 := near hi
    have h3 := centreDist_nonneg (τ i) (c i) p
    refine ⟨h1.trans (by nlinarith), fun j => ?_⟩
    have h4 := centreDist_nonneg (τ j) (c j) p
    rcases le_total (centreDist (τ j) (c j) p) r1 with hj | hj
    · exact (near hj).trans (by nlinarith)
    · exact h1.trans ((mul_le_mul_of_nonneg_left (hi.trans hj) hCL).trans (by nlinarith))
  · push Not at hn
    have h1 : 𝔯 p / filledDoublingScale d p.1.val ≤ 2 * K := by
      rcases le_total p.1.val S with hS | hS
      · rw [div_le_iff₀ hl]
        have := (h.between p hS fun j => (hn j).le).2
        nlinarith
      · rw [h.ends p hS, div_self hl.ne']
        linarith
    refine ⟨by linarith, fun j => h1.trans ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (hn j).le hKr
    have h3 := centreDist_nonneg (τ j) (c j) p
    nlinarith

/-- **Comparison of the scale functions of two sheets.** -/
theorem SheetMap.scale_le {ι : Type*} {α : ℝ≥0} {d S C₀ r r₀ C K K' r1 r1' Λ0 Λ0' Lm : ℝ} {τ c τ' c' m Sh Sh' : ι → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {𝔯 𝔯' : FilledCylinder (filledDoublingA d) → ℝ}
    (H : SheetMap α C₀ (filledDoublingA d) S r τ c τ' c' m Φ) (hSh : ∀ j, Sh' j = m j * Sh j) (h0 : ∀ j, 0 < Sh j) (hr : ∀ j, Sh j ≤ r) (hr₀ : 0 < r₀) (hr₀r : r₀ ≤ r) (hr₀1 : r₀ ≤ 1)
    (h : IsPregluingSheetScale d τ c Sh S C K r1 Λ0 𝔯) (h' : IsPregluingSheetScale d τ' c' Sh' S C K' r1' Λ0' 𝔯') (hd0 : FilledRange d) (hd : d ≤ 1 / 2)
    (hτ : ∀ j, filledDoublingA d ≤ τ j) (hτS : ∀ j, τ j ≤ S) (hτ' : ∀ j, filledDoublingA d ≤ τ' j) (hτS' : ∀ j, τ' j ≤ S)
    (hC : 1 ≤ C) (hK : 1 ≤ K) (hK' : 1 ≤ K') (hr1 : 0 < r1) (hr11 : r1 ≤ 1) (hr11' : r1' ≤ 1) (hΛ : 0 ≤ Λ0') (hLm : 1 ≤ Lm)
    (hL : ∀ t, filledDoublingA d ≤ t → t ≤ S → filledDoublingScale d t ≤ Lm) {p : FilledCylinder (filledDoublingA d)} (hp : p ∈ sheetClosedDomain τ c Sh) :
    𝔯 p / filledDoublingScale d p.1.val ≤ 4 * (2 * C * Lm + 2 * K / r1) * ((2 * C + K') * Lm) / r₀ * (𝔯' (cylinderMap (filledDoublingA d) Φ p) / filledDoublingScale d (cylinderMap (filledDoublingA d) Φ p).1.val) := by
  have hC0 : 0 < C := by linarith
  have hK0 : 0 < K := by linarith
  have hL0 : 0 < Lm := by linarith
  obtain ⟨u1, u2⟩ := h.upper hd0 hd hτ hτS hC hK hr1 hr11 hLm hL hp
  have low := (h'.isMixScale hd0 hd hτ' hτS' hC hK' hr11' hΛ hLm hL).lower
  have ps : 0 < 𝔯 p / filledDoublingScale d p.1.val := div_pos (h.pos hd0 hd hC0 hK0 h0 hp) (filledDoublingScale_pos_all hd0 hd _)
  obtain ⟨x, -, hx, -, rfl, -, -⟩ := exists_lifts p p
  rw [H.cylinderMap_apply hx]
  set U := 2 * C * Lm + 2 * K / r1
  have hU : 0 < U := by positivity
  set s := 𝔯 (sheetJetPoint (filledDoublingA d) x) / filledDoublingScale d (sheetJetPoint (filledDoublingA d) x).1.val
  let y := s / U
  have hy : 0 < y := by positivity
  have hy1 : y ≤ 1 := (div_le_one hU).mpr u1
  have hyU : s = U * y := (mul_div_cancel₀ s hU.ne').symm
  have hx' := H.half x hx
  have away (j) : r₀ * y / 4 ≤ holeDist (τ' j) (c' j) (Φ x) := by
    have h1 : y ≤ holeDist (τ j) (c j) x := by
      have := u2 j
      rw [centreDist_sheetJetPoint _ _ hx] at this
      exact (div_le_iff₀' hU).mpr this
    have h2 := H.away j (r₀ * y / 2) x (by nlinarith) (by nlinarith)
    have h3 := (H.factor j).1
    have h4 : 0 < r₀ * y := by positivity
    nlinarith
  have h1 := low (r₀ * y / 4) (sheetJetPoint (filledDoublingA d) (Φ x)) (by positivity) (by nlinarith) (fun j => by rw [centreDist_sheetJetPoint _ _ hx']; exact away j) fun j => by
    rw [centreDist_sheetJetPoint _ _ hx']
    exact H.closed hSh hr (fun j => by have := hp j; rwa [centreDist_sheetJetPoint _ _ hx] at this) j
  set s' := 𝔯' (sheetJetPoint (filledDoublingA d) (Φ x)) / filledDoublingScale d (sheetJetPoint (filledDoublingA d) (Φ x)).1.val
  rw [hyU]
  calc U * y = 4 * U / r₀ * (r₀ * y / 4) := by field_simp
    _ ≤ 4 * U / r₀ * ((2 * C + K') * Lm * s') := by gcongr
    _ = _ := by ring

/-! ## The maps of the source spaces -/

/-- A map of the closed sheets for which `q ↦ q ∘ φ` is bounded in the source norms. -/
structure SourceLink {ι : Type*} {a : ℝ} (D D' : SheetSourceData ι a) (φ : FilledCylinder a → FilledCylinder a) (F : ℝ) : Prop where
  nonneg : 0 ≤ F
  mapsTo : ∀ p ∈ sheetClosedDomain D.τ D.c D.Sh, φ p ∈ sheetClosedDomain D'.τ D'.c D'.Sh
  bound : ∀ (q : FilledCylinder a → ℝ) (M : ℝ), 0 ≤ M → D'.Bound M q → D.Bound (F * M) fun p => q (φ p)

namespace SourceLink
variable {ι : Type*} {a : ℝ} {D D' : SheetSourceData ι a} {φ ψ : FilledCylinder a → FilledCylinder a} {F : ℝ} (L : SourceLink D D' φ F)

/-- The source `q ∘ φ`, zero in the holes. -/
def pull : D'.Space →ₗ[ℝ] D.Space where
  toFun q := D.ofFun (fun p => D'.toFun q (φ p)) (mul_nonneg L.nonneg (norm_nonneg q)) (L.bound _ _ (norm_nonneg q) (D'.bound_norm q))
  map_add' q q' := by
    refine D.toFun_injective (Eq.trans ?_ (map_add D.toFun _ _).symm)
    change (sheetClosedDomain D.τ D.c D.Sh).indicator (fun p => D'.toFun (q + q') (φ p)) = (sheetClosedDomain D.τ D.c D.Sh).indicator (fun p => D'.toFun q (φ p)) + (sheetClosedDomain D.τ D.c D.Sh).indicator fun p => D'.toFun q' (φ p)
    rw [map_add, ← indicator_add']
    rfl
  map_smul' k q := by
    refine D.toFun_injective (Eq.trans ?_ (map_smul D.toFun _ _).symm)
    change (sheetClosedDomain D.τ D.c D.Sh).indicator (fun p => D'.toFun (k • q) (φ p)) = k • (sheetClosedDomain D.τ D.c D.Sh).indicator fun p => D'.toFun q (φ p)
    rw [map_smul]
    exact indicator_const_smul _ k _

include L in
theorem toFun_pull (q : D'.Space) {p : FilledCylinder a} (hp : p ∈ sheetClosedDomain D.τ D.c D.Sh) : D.toFun (L.pull q) p = D'.toFun q (φ p) :=
  D.ofFun_apply _ (mul_nonneg L.nonneg (norm_nonneg q)) (L.bound _ _ (norm_nonneg q) (D'.bound_norm q)) hp

theorem norm_pull_le (q : D'.Space) : ‖L.pull q‖ ≤ F * ‖q‖ :=
  D.norm_ofFun_le _ (mul_nonneg L.nonneg (norm_nonneg q)) (L.bound _ _ (norm_nonneg q) (D'.bound_norm q))

/-- The bounded linear map. -/
def pullCLM : D'.Space →L[ℝ] D.Space := L.pull.mkContinuous F L.norm_pull_le

theorem norm_pullCLM_le : ‖L.pullCLM‖ ≤ F := L.pull.mkContinuous_norm_le L.nonneg L.norm_pull_le

theorem pull_pull {F' : ℝ} (L' : SourceLink D' D ψ F') (e : ∀ p, ψ (φ p) = p) (q : D.Space) : L.pull (L'.pull q) = q := by
  refine D.toFun_injective (funext fun p => ?_)
  by_cases hp : p ∈ sheetClosedDomain D.τ D.c D.Sh
  · rw [L.toFun_pull _ hp, L'.toFun_pull _ (L.mapsTo p hp), e]
  · rw [D.toFun_off _ hp, D.toFun_off _ hp]

/-- **The isomorphism of the source spaces.** -/
def equiv {F' : ℝ} (L' : SourceLink D' D ψ F') (e : ∀ p, ψ (φ p) = p) (e' : ∀ p, φ (ψ p) = p) : D'.Space ≃L[ℝ] D.Space :=
  ContinuousLinearEquiv.equivOfInverse L.pullCLM L'.pullCLM (fun q => L'.pull_pull L e' q) fun q => L.pull_pull L' e q
end SourceLink

/-- The source space of the sheet with the marks `m` and the scale function `𝔯`. -/
abbrev SheetBase.source {γ β : ℕ} {d : ℝ} (B : SheetBase d) (m : SheetMarks γ β d) (c0 : ℝ) (𝔯 : FilledCylinder (filledDoublingA d) → ℝ)
    (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF), 0 ≤ 𝔯 p) : SheetSourceData (Fin γ ⊕ Fin β) (filledDoublingA d) :=
  (B.sheet m).T.sourceData B.R B.α B.δ c0 𝔯 h𝔯

/-- **Links of sheets give links of the source spaces**, with constants polynomial in `Z`. -/
theorem exists_source_link {C c0 : ℝ} (hC : 1 ≤ C) (hc0 : 0 < c0) : ∃ A : ℝ, 0 ≤ A ∧ ∀ {γ β : ℕ} {d : ℝ} (B : SheetBase d) (m m' : SheetMarks γ β d) {C₀ Kl Z K K' r1 r1' Λ0 Λ0' : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}
    {𝔯 𝔯' : FilledCylinder (filledDoublingA d) → ℝ} (h𝔯 : ∀ p ∈ sheetClosedDomain (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF), 0 ≤ 𝔯 p)
    (h𝔯' : ∀ p ∈ sheetClosedDomain (sheetTau m'.tF) (mixAngle m'.θF m'.θH) (sheetHole B.R m'.tF), 0 ≤ 𝔯' p), SheetLink B C₀ Kl m m' Φ →
    IsPregluingSheetScale d (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF) (filledDoublingT d + 12) C K r1 Λ0 𝔯 →
    IsPregluingSheetScale d (sheetTau m'.tF) (mixAngle m'.θF m'.θH) (sheetHole B.R m'.tF) (filledDoublingT d + 12) C K' r1' Λ0' 𝔯' →
    1 ≤ K → 1 ≤ K' → 0 < r1 → r1 ≤ 1 → 0 < r1' → r1' ≤ 1 → 0 ≤ Λ0' → 1 / |d| ≤ Z → Kl ≤ Z → K ≤ Z → K' ≤ Z → r1⁻¹ ≤ Z →
    SourceLink (B.source m c0 𝔯 h𝔯) (B.source m' c0 𝔯' h𝔯') (cylinderMap (filledDoublingA d) Φ) (A * Z ^ 33) := by
  let E := 3 * Real.exp 12
  have hE : 1 ≤ E := by have := Real.one_le_exp (show (0 : ℝ) ≤ 12 by norm_num); change 1 ≤ 3 * Real.exp 12; linarith
  let Q₀ := 4 * (2 * C * E + 2) * ((2 * C + 1) * E)
  have hC0 : 0 < C := by linarith
  have hE0 : 0 < E := by linarith
  have hQ₀ : 0 ≤ Q₀ := by positivity
  refine ⟨sourceFactor Q₀ (Real.exp (14 + c0)) c0, by unfold sourceFactor; positivity, fun {γ β d} B m m' {C₀ Kl Z K K' r1 r1' Λ0 Λ0' Φ 𝔯 𝔯'} h𝔯 h𝔯' L hs hs' hK hK' hr0 hr1 hr0' hr1' hΛ hdZ hKl hKZ hKZ' hrZ => ?_⟩
  obtain ⟨r, f, H, hSh, hKr, hr⟩ := L.exists_map
  have hKl1 := L.one_le
  have hZ : 1 ≤ Z := hKl1.trans hKl
  have hZ0 : 0 < Z := by linarith
  have hd0 := B.pole.le
  have hd := B.le_half
  have hS0 := L.top
  have ha := filledDoublingA_nonneg hd
  have pos (m : SheetMarks γ β d) (j : Fin γ ⊕ Fin β) : 0 < sheetHole B.R m.tF j := (B.sheet m).hole_pos j
  have hr' (j : Fin γ ⊕ Fin β) : sheetHole B.R m.tF j ≤ r := by linarith [hr j, pos m j]
  have side (m : SheetMarks γ β d) (j : Fin γ ⊕ Fin β) : filledDoublingA d ≤ sheetTau m.tF j := by
    match j with
    | .inl j => exact (m.tF j).2
    | .inr j => exact le_rfl
  let Lm := E * Z ^ 10
  have hZ10 : 1 ≤ Z ^ 10 := one_le_pow₀ hZ
  have hLm : 1 ≤ Lm := one_le_mul_of_one_le_of_one_le hE hZ10
  have hL (t : ℝ) (h1 : filledDoublingA d ≤ t) (h2 : t ≤ filledDoublingT d + 12) : filledDoublingScale d t ≤ Lm := by
    refine (filledDoublingScale_truncated_bound B.pole hd h1 h2).2.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdZ 10) hE0.le
  let r₀ := 1 / Kl
  have hr₀ : 0 < r₀ := by positivity
  let Q := 4 * (2 * C * Lm + 2 * K / r1) * ((2 * C + K') * Lm) / r₀
  have hQ : 0 ≤ Q := by positivity
  have hQZ : Q ≤ Q₀ * Z ^ 23 := by
    have q1 : 2 * K / r1 ≤ 2 * Z ^ 10 := by
      rw [div_eq_mul_inv]
      calc 2 * K * r1⁻¹ ≤ 2 * Z * Z := by gcongr
        _ = 2 * Z ^ 2 := by ring
        _ ≤ 2 * Z ^ 10 := by gcongr <;> first | exact hZ | norm_num
    have q2 : 2 * C + K' ≤ (2 * C + 1) * Z := by nlinarith
    have q3 : 2 * C * Lm + 2 * K / r1 ≤ (2 * C * E + 2) * Z ^ 10 := by change 2 * C * (E * Z ^ 10) + _ ≤ _; linarith
    calc Q = 4 * (2 * C * Lm + 2 * K / r1) * ((2 * C + K') * Lm) * Kl := by change _ / (1 / Kl) = _; rw [div_div_eq_mul_div, div_one]
      _ ≤ 4 * ((2 * C * E + 2) * Z ^ 10) * ((2 * C + 1) * Z * (E * Z ^ 10)) * Z := by gcongr
      _ = Q₀ * Z ^ 22 := by change _ = 4 * (2 * C * E + 2) * ((2 * C + 1) * E) * Z ^ 22; ring
      _ ≤ Q₀ * Z ^ 23 := by gcongr <;> first | exact hZ | norm_num
  have hW : Real.exp (B.δ * (filledDoublingT d + 12 + c0)) ≤ Real.exp (14 + c0) * Z ^ 10 := exp_end_le B.pole hd L.delta_le hc0.le hdZ
  have hF : sourceFactor Q (Real.exp (B.δ * (filledDoublingT d + 12 + c0))) c0 ≤ sourceFactor Q₀ (Real.exp (14 + c0)) c0 * Z ^ 33 := by
    have hZ23 : 1 ≤ Z ^ 23 := one_le_pow₀ hZ
    have h1 : 1 + 2 * Q + 2 * Q / c0 ≤ (1 + 2 * Q₀ + 2 * Q₀ / c0) * Z ^ 23 := by
      have h2 : 2 * Q / c0 ≤ 2 * Q₀ / c0 * Z ^ 23 := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by linarith) hc0.le
      nlinarith
    unfold sourceFactor
    calc _ ≤ 2 * (Real.exp (14 + c0) * Z ^ 10) * ((1 + 2 * Q₀ + 2 * Q₀ / c0) * Z ^ 23) := by gcongr
      _ = _ := by ring
  have top (m : SheetMarks γ β d) (P : SheetPieces (filledDoublingA d) (filledDoublingT d + 12) (sheetTau m.tF) (mixAngle m.θF m.θH) (sheetHole B.R m.tF) m.κ) (j : Fin γ ⊕ Fin β) : sheetTau m.tF j ≤ filledDoublingT d + 12 := by linarith [P.top j]
  have hl (p : FilledCylinder (filledDoublingA d)) := filledDoublingScale_pos_all hd0 hd p.1.val
  refine ⟨by unfold sourceFactor; positivity, fun p hp => ?_, fun q M hM hq => ?_⟩
  · obtain ⟨x, -, hx, -, rfl, -, -⟩ := exists_lifts p p
    rw [H.cylinderMap_apply hx]
    intro j
    change _ ≤ centreDist (sheetTau m'.tF j) (mixAngle m'.θF m'.θH j) _
    rw [centreDist_sheetJetPoint _ _ (H.half x hx)]
    exact H.closed hSh hr' (fun j => by have := hp j; change _ ≤ centreDist (sheetTau m.tF j) (mixAngle m.θF m.θH j) _ at this; rwa [centreDist_sheetJetPoint _ _ hx] at this) j
  · have h1 := H.source L.alpha_le hSh hr' ha hS0 L.delta hc0 hQ hM (fun p hp => div_pos (hs.pos hd0 hd hC0 (by linarith) (pos m) hp) (hl p)) (fun p hp => div_pos (hs'.pos hd0 hd hC0 (by linarith) (pos m') hp) (hl p))
      (fun p hp => by rw [hs.ends p hp, div_self (hl p).ne']) (fun p hp => H.scale_le hSh (pos m) hr' hr₀ hKr ((div_le_one (by linarith)).mpr hKl1) hs hs' hd0 hd (side m) (top m L.pieces) (side m') (top m' L.pieces')
        hC hK hK' hr0 hr1 hr1' hΛ hLm hL hp) hq
    exact h1.mono (B.source m c0 𝔯 h𝔯).ρ_nonneg (mul_le_mul_of_nonneg_right hF hM)


end Steklov.Realization.Analytic

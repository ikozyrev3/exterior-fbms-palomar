module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import SteklovLean.Realization.Analytic.NeckCoordinates
public import SteklovLean.Realization.Analytic.Reparametrization
public import SteklovLean.Realization.Finite.BridgeFullCurvature

@[expose] public section

/-! **prop:operator, a graph near the catenoid in shifted neck coordinates.** If the height over the catenoid is `O(𝔯²)` and the neck coordinates are changed by `id + η` with
`η = O(𝔯)`, the surface still differs from the reference catenoid by `O(𝔯)` after division by `𝔯`, with three derivatives. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- A graph with height `O(𝔯²)` over the catenoid, divided by `𝔯`, differs from the translated catenoid by `O(𝔯)`. -/
theorem graph_close (half : Bool) {K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (a : ℝ) (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ), IsOpen D → D ⊆ ball x₀ 1 → 0 < a → |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε →
      C3Bound D (K₁ * (a * Real.cosh x₀.1) ^ 2) h →
      C3Bound D (C * (a * Real.cosh x₀.1)) fun x => (a * Real.cosh x₀.1)⁻¹ • (neckGraph half a h x - (BridgeTail.bridgeCentre half + a • cat x.1 x.2)) := by
  obtain ⟨M₀, hM₀, hp⟩ := piece_jets
  obtain ⟨K, cR, bR, R0, R1⟩ := chartRemainder_bounds
  have K0 : 0 ≤ K := (norm_nonneg _).trans (bR 0 (by norm_num) 0 (mem_ball_self (by norm_num)))
  let M₁ := M₀ + K₁
  have hM₁ : 1 ≤ M₁ := by simp only [M₁]; linarith
  let K₂ := K₁ + 6 * (K * M₁ ^ 2) * M₁ ^ 3
  refine ⟨min 1 (1 / (4 * M₁)), K₂, by positivity, by positivity, ?_⟩
  intro a x₀ D h hD hDb apos hx₀ hρ hh
  obtain ⟨r2, r3⟩ : a * Real.cosh x₀.1 ≤ 1 ∧ a * Real.cosh x₀.1 ≤ 1 / (4 * M₁) := by simpa only [le_min_iff] using hρ
  set ρ := a * Real.cosh x₀.1 with hρd
  have hcosh := Real.cosh_pos x₀.1
  have hρ0 : 0 < ρ := mul_pos apos hcosh
  rw [le_div_iff₀ (by positivity)] at r3
  let E3 : ℝ →L[ℝ] ExteriorAmbient := (ContinuousLinearMap.id ℝ ℝ).smulRight (vec 0 0 1)
  have hE3 : ‖E3‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    have h : ‖(vec 0 0 1 : ExteriorAmbient)‖ = 1 := by simp [vec]
    change ‖y • (vec 0 0 1 : ExteriorAmbient)‖ ≤ _
    rw [norm_smul, h, mul_one, one_mul]
  have h1 : C3Bound D (K₁ * ρ) fun x => ρ⁻¹ • (h x • (vec 0 0 1 : ExteriorAmbient)) :=
    ((hh.clm hD E3 hE3).smul hD (inv_nonneg.mpr hρ0.le)).mono (le_of_eq (by field_simp))
  cases half
  · refine (h1.mono (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hρ0.le)).congr hD fun x _ => ?_
    simp [neckGraph, BridgeTail.bridgeCentre]
  · let z := fun x : ℝ × ℝ => (Real.cosh x₀.1)⁻¹ • cat x.1 x.2 + ρ⁻¹ • (h x • (vec 0 0 1 : ExteriorAmbient))
    have hz : C3Bound D M₁ z := (((C3Bound.of_jet hD fun q hq => (hp x₀ hx₀).1 q (hDb hq)).add hD h1)).mono
      (add_le_add le_rfl (mul_le_of_le_one_right hK₁ r2))
    have ez (x : ℝ × ℝ) : ρ • z x = a • cat x.1 x.2 + h x • vec 0 0 1 := by
      have h2 : ρ * (Real.cosh x₀.1)⁻¹ = a := by rw [hρd]; field_simp
      simp only [z, smul_add, smul_smul, h2, mul_inv_cancel_left₀ hρ0.ne']
    have h2 := (C3Bound.quadratic hD hρ0 r2 cR bR R0 R1 hz hM₁ (by linarith)).smul hD (inv_nonneg.mpr hρ0.le)
    refine ((h1.add hD h2).mono (le_of_eq ?_)).congr hD fun x _ => ?_
    · simp only [K₂]
      field_simp
    · rw [ez x]
      simp only [neckGraph, BridgeTail.bridgeCentre, chartRemainder, ite_true]
      rw [← smul_add]
      congr 1
      abel

/-- Composition of a bounded function with a map close to the identity on a unit patch. -/
theorem C3Bound.comp_shift {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {D D' : Set (ℝ × ℝ)} {x₀ : ℝ × ℝ} {E : ℝ × ℝ → G} {η : ℝ × ℝ → ℝ × ℝ} {M : ℝ} (hD : IsOpen D) (hD' : IsOpen D')
    (hDb : D ⊆ ball x₀ 1) (hE : C3Bound D' M E) (hM : 0 ≤ M) (hη : C3Bound D 1 η) (m : ∀ v ∈ D, v + η v ∈ D') : C3Bound D (48 * M) fun v => E (v + η v) := by
  let g := fun y : ℝ × ℝ => E (y + x₀)
  let U := (fun y : ℝ × ℝ => y + x₀) ⁻¹' D'
  have hU : IsOpen U := hD'.preimage (by fun_prop)
  let z := fun v : ℝ × ℝ => (0 + ContinuousLinearMap.id ℝ (ℝ × ℝ) (-x₀ + (1 : ℝ) • v)) + ContinuousLinearMap.id ℝ (ℝ × ℝ) (η v)
  have ez (v : ℝ × ℝ) : (1 : ℝ) • z v + x₀ = v + η v := by simp only [z, ContinuousLinearMap.id_apply, one_smul]; abel
  obtain ⟨sz, bz⟩ := affine_add_bound hD (0 : ℝ × ℝ) (-x₀) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ContinuousLinearMap.norm_id_le (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ContinuousLinearMap.norm_id_le hη
  have hz : C3Bound D 2 z := by
    refine ⟨sz, fun j hj v hv => ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | h
    · rw [norm_iteratedFDeriv_zero]
      have h1 : ‖v - x₀‖ ≤ 1 := by rw [← dist_eq_norm]; exact (mem_ball.mp (hDb hv)).le
      have h2 : ‖η v‖ ≤ 1 := by have := hη.bound 0 (by norm_num) v hv; rwa [norm_iteratedFDeriv_zero] at this
      have h3 : z v = (v - x₀) + η v := by simp only [z, ContinuousLinearMap.id_apply, one_smul]; abel
      rw [h3]
      exact (norm_add_le _ _).trans (by linarith)
    · exact bz j h hj v hv
  have h := C3Bound.dilation (g := g) (U := U) (ρ := 1) (B := M) hD hU one_pos (hE.smooth.comp (by fun_prop) fun _ h => h) hM hz (by norm_num)
    (fun v hv => by change (1 : ℝ) • z v + x₀ ∈ D'; rw [ez]; exact m v hv) fun j hj v hv => by
      rw [one_pow, one_mul]
      have e : iteratedFDeriv ℝ j g ((1 : ℝ) • z v) = iteratedFDeriv ℝ j E ((1 : ℝ) • z v + x₀) := iteratedFDeriv_comp_add_right j x₀ _
      rw [e, ez]
      exact hE.bound j hj _ (m v hv)
  refine (h.mono (le_of_eq (by ring))).congr hD fun v _ => ?_
  simp only [g, ez]

/-- **The graph in shifted coordinates.** -/
theorem shift_close (half : Bool) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (a : ℝ) (x₀ : ℝ × ℝ) (D D' : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ) (η : ℝ × ℝ → ℝ × ℝ), IsOpen D → IsOpen D' → D ⊆ D' → D' ⊆ ball x₀ 1 → 0 < a →
      |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε → C3Bound D' (K₁ * (a * Real.cosh x₀.1) ^ 2) h → C3Bound D (K₂ * (a * Real.cosh x₀.1)) η → (∀ v ∈ D, v + η v ∈ D') →
      C3Bound D (C * (a * Real.cosh x₀.1)) fun v => (a * Real.cosh x₀.1)⁻¹ • (neckGraph half a h (v + η v) - (BridgeTail.bridgeCentre half + a • cat v.1 v.2)) := by
  obtain ⟨M₀, hM₀, hp⟩ := piece_jets
  obtain ⟨ε, C, hε, hC, gr⟩ := graph_close half hK₁
  obtain ⟨P, hP, cl⟩ := reparam_close (E := ℝ × ℝ) 3
  refine ⟨min ε (1 / (K₂ + 1)), 48 * C + P * M₀ * K₂, by positivity, by positivity, ?_⟩
  intro a x₀ D D' h η hD hD' hDD hDb apos hx₀ hρ hh hη m
  obtain ⟨r1, r2⟩ := le_min_iff.mp hρ
  have E := gr a x₀ D' h hD' hDb apos hx₀ r1 hh
  have hcosh := Real.cosh_pos x₀.1
  set ρ := a * Real.cosh x₀.1 with hρd
  have hρ0 : 0 < ρ := mul_pos apos hcosh
  rw [le_div_iff₀ (by positivity)] at r2
  have small : K₂ * ρ ≤ 1 := by linarith
  have h1 := E.comp_shift hD hD' (hDD.trans hDb) (by positivity) (hη.mono small) m
  obtain ⟨s2, b2⟩ := cl ExteriorAmbient (fun x : ℝ × ℝ => (Real.cosh x₀.1)⁻¹ • cat x.1 x.2) η M₀ (K₂ * ρ) D (ball x₀ 1) hD isOpen_ball (convex_ball x₀ 1) (hDD.trans hDb)
    (fun v hv => hDb (m v hv)) (fun x hx => (((hp x₀ hx₀).1 x hx).1.of_le (by simp)).contDiffWithinAt) (fun i hi x hx => ((hp x₀ hx₀).1 x hx).2 i (by omega)) hη.smooth
    (fun i hi v hv => hη.bound i hi v hv) (by linarith) (by positivity) small
  refine ((h1.add hD ⟨s2, b2⟩).mono (le_of_eq (by ring))).congr hD fun v _ => ?_
  have e2 : (Real.cosh x₀.1)⁻¹ = ρ⁻¹ * a := by rw [hρd]; field_simp
  simp only [e2, mul_smul]
  rw [← smul_sub, ← smul_add]
  congr 1
  abel


end Steklov.Realization.Analytic.Jets

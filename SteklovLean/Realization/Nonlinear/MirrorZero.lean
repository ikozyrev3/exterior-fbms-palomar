module

public import SteklovLean.Realization.Nonlinear.MirrorJumps

@[expose] public section

/-! **The coefficients `z` of a symmetric solution vanish.** If a solution without jumps is unique in a ball that contains its reflection, then it is equal to its reflection, and the coefficient of the force at a half centre that is fixed by the reflection is zero
(`coefficient_eq_zero`). -/
noncomputable section
open scoped NNReal ContDiff Topology
open Set Filter
namespace Steklov.Realization.Nonlinear
open Analytic Holder Neck Interface Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
local instance localInstance_09ea6f16_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

variable {EF EH I : Type} [Fintype EF] [Fintype EH] [Fintype I] {SF : EF → ℝ} {SH : EH → ℝ} {hF : ∀ e, neckDNThreshold ≤ SF e} {hH : ∀ e, neckDNThreshold ≤ SH e}
  {T : I → ReferenceSheet} {R : ℝ} {hR : 0 < R} {α : ℝ≥0} {δ c0 : ℝ} {𝔯 : ∀ i, FilledCylinder (filledDoublingA (T i).d) → ℝ}
  {h𝔯 : ∀ i, ∀ p ∈ sheetClosedDomain (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) (sheetHole R (T i).tF), 0 ≤ 𝔯 i p}
  {eF : EF × Bool ≃ Σ i, Fin (T i).γ} {eH : EH × Bool ≃ Σ i, Fin (T i).β} {χ : ForceProfileCutoff} {hα1 : (α : ℝ) ≤ 1} {ς : EH → EH} {c : I → ℝ} {ςS : ∀ i, Fin (T i).β → Fin (T i).β}

theorem half_value_le (x : BrokenHeights hF hH T hR α δ) (e : EH) (p : Pl) : |heightJet (neckDN_pos (hH e)).le (x.1.2.2.1 e).val 0 p| ≤ ‖x‖ :=
  (abs_heightJet_le _ _ 0 p).trans (((norm_le_pi_norm x.1.2.2.1 e).trans ((norm_fst_le x.1.2.2).trans ((norm_snd_le x.1.2).trans (norm_snd_le x.1)))).trans (norm_fst_le x))

/-- **The coefficient at a fixed half centre is zero.** -/
theorem coefficient_eq_zero [IsEmpty EF] {D : PieceDifferences hF hH T hR α δ c0 𝔯 h𝔯} {G : SurfaceCharts EF EH I T} (hD : D.Reads hα1 G) {η : ℝ} {V : Set Phase} {flow : Phase × ℝ → Phase} (fl : auxiliaryFlow η V flow)
    (hV : ∀ x n : ExteriorAmbient, 1 ≤ ‖x‖ → ‖n‖ = 1 → (x, (Ω x)⁻¹ • n) ∈ V) {S : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient} (hS : Reversing S) (hr : IsBrokenReflection SH T eH ς c ςS) (hρ : ∀ i p, 𝔯 i (cylReflect (c i) p) = 𝔯 i p)
    (mir : G.IsMirror SH R S ς c ςS) (ext : G.IsImmersedExterior SH R) (hRc : ∀ i, 37 / 20 * R ≤ filledDoublingC (T i).d * Real.pi) (apart : ∀ i, CentresApart R (sheetTau (T i).tF) (mixAngle (T i).θF (T i).θH) fun j => filledDoublingScale (T i).d (sheetTau (T i).tF j))
    {x x' : BrokenHeights hF hH T hR α δ} (hδ : 0 ≤ δ) (hd : ∀ i, 0 ≤ filledDoublingA (T i).d) (small : 2 * ‖x‖ < η) (h : IsReflectedHeight hr x x')
    (comm : ∀ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x y → IsBrokenImage hF hH T hR δ c0 𝔯 h𝔯 χ hα1 eF eH x' (dataReflect hr hρ y)) (hx : G.Projected flow hF hH hR δ χ hα1 𝔯 x)
    (hy : ∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x y ∧ y.2.2 = 0)
    (un : G.Projected flow hF hH hR δ χ hα1 𝔯 x' ∧ (∃ y : BrokenData T hR α δ c0 𝔯 h𝔯 SF SH, D.IsGluedImage eF eH χ hα1 x' y ∧ y.2.2 = 0) → x' = x) {e : EH} (fix : ς e = e) : x.1.2.2.2 e = 0 := by
  have n0 := norm_nonneg x
  have p' : G.Projected flow hF hH hR δ χ hα1 𝔯 x' := SurfaceCharts.Projected.reflect fl hV hS hr hρ mir ext (fun e p => (half_value_le x e p).trans_lt (by linarith)) (fun i p h1 h2 => ?_) h hx
  · obtain ⟨y, y1, y2⟩ := hy
    have k := un ⟨p', gluedImage_reflect hD hr hρ mir hRc apart h comm y1 y2⟩
    have k1 := h.coefficient e
    rw [k, fix] at k1
    linarith
  · let H := SheetHeightData.mk (T i) R hR α δ
    have b2 : ‖x.2 i‖ ≤ ‖x‖ := (norm_le_pi_norm x.2 i).trans (norm_snd_le x)
    have b : |H.toFun (x.2 i) p| ≤ (1 + Real.exp (-δ * p.1)) * ((‖x‖ + η / 2) / 2) := (H.bound_of_lt (M := (‖x‖ + η / 2) / 2) (b2.trans_lt (by linarith))).value_le (H.isHeight (x.2 i)).periodic H.hole_pos ⟨h2.1, fun j => (h2.2 j).le⟩
    have b1 : Real.exp (-δ * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg hδ ((hd i).trans h1.le); linarith)
    change |H.toFun (x.2 i) p| < η
    nlinarith

/-- The radii for the existence and for the uniqueness: the second ball contains the reflections of the elements of the first. -/
theorem projected_radii_two {g A D E C₁ ρ n A₁ : ℝ} (hg : 0 < g) (hA : 0 ≤ A) (hD : 0 ≤ D) (hE : 0 ≤ E) (hC₁ : 0 ≤ C₁) (hρ : 0 < ρ) (hn : 0 ≤ n) (hA₁ : 0 ≤ A₁) (N M N₁ : ℕ) :
    ∃ C C' ε : ℝ, 0 < C ∧ 0 < C' ∧ 0 < ε ∧ ∀ x t : ℝ, 1 ≤ x → 0 < t → Real.sqrt t ≤ 1 → Real.sqrt t * x ^ (N + (N + N₁ + (N + M + 23))) ≤ ε → ∀ y : ℝ, y ≤ E * x ^ M * (C₁ * (t ^ 2 * (g * x) ^ 23)) →
      C * x ^ (N + M + 23) * t ^ 2 ≤ C' * x ^ (N + N₁ + (N + M + 23)) * t ^ 2 ∧
      A * (g * x) ^ N * (n + A₁ * x ^ N₁ + 7) * (C * x ^ (N + M + 23) * t ^ 2) ≤ C' * x ^ (N + N₁ + (N + M + 23)) * t ^ 2 ∧
      C' * x ^ (N + N₁ + (N + M + 23)) * t ^ 2 ≤ ρ * t ∧ 8 * (A * (g * x) ^ N) * (D / t) * (C' * x ^ (N + N₁ + (N + M + 23)) * t ^ 2) ≤ 1 ∧ 4 * (A * (g * x) ^ N) * y ≤ C * x ^ (N + M + 23) * t ^ 2 := by
  let C := 4 * (A * g ^ N) * (E * (C₁ * g ^ 23)) + 1
  have hC : 0 < C := by positivity
  let Q := A * g ^ N * (n + A₁ + 7) + 1
  have hQ : 0 < Q := by positivity
  let C' := Q * C
  have hC' : 0 < C' := by positivity
  let F := 8 * (A * g ^ N) * D * C' + 1
  have hF : 0 < F := by positivity
  refine ⟨C, C', min (ρ / C') (1 / F), hC, hC', by positivity, fun x t hx ht s1 sm y hy => ?_⟩
  have h0 := Real.sqrt_nonneg t
  have sq := Real.mul_self_sqrt ht.le
  have x0 : 0 < x := by linarith
  have ts : t ≤ Real.sqrt t := by nlinarith
  set P := N + N₁ + (N + M + 23) with eP
  have a1 : t * x ^ (N + P) ≤ min (ρ / C') (1 / F) := (mul_le_mul_of_nonneg_right ts (by positivity)).trans sm
  have a2 := a1.trans (min_le_left _ _)
  have a3 := a1.trans (min_le_right _ _)
  rw [le_div_iff₀ hC'] at a2
  rw [le_div_iff₀ hF] at a3
  have mono : x ^ P ≤ x ^ (N + P) := pow_le_pow_right₀ hx (by omega)
  have one : 1 ≤ x ^ (N + N₁) := one_le_pow₀ hx
  have ePx : x ^ P = x ^ (N + N₁) * x ^ (N + M + 23) := pow_add _ _ _
  have fac (k : ℝ) (hk : k ≤ Q * x ^ (N + N₁)) : k * (C * x ^ (N + M + 23) * t ^ 2) ≤ C' * x ^ P * t ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans_eq ?_
    rw [ePx]; simp only [C']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have Q1 : 1 ≤ Q := by
      have : 0 ≤ A * g ^ N * (n + A₁ + 7) := by positivity
      simp only [Q]; linarith
    have := fac 1 (one_le_mul_of_one_le_of_one_le Q1 one)
    rwa [one_mul] at this
  · refine fac _ ?_
    have x1 : 1 ≤ x ^ N₁ := one_le_pow₀ hx
    have b1 : n + A₁ * x ^ N₁ + 7 ≤ (n + A₁ + 7) * x ^ N₁ := by nlinarith
    calc A * (g * x) ^ N * (n + A₁ * x ^ N₁ + 7) ≤ A * (g * x) ^ N * ((n + A₁ + 7) * x ^ N₁) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = (Q - 1) * x ^ (N + N₁) := by simp only [Q]; ring
      _ ≤ _ := by linarith
  · calc C' * x ^ P * t ^ 2 = t * (t * x ^ P * C') := by ring
      _ ≤ t * (t * x ^ (N + P) * C') := by gcongr
      _ ≤ t * ρ := mul_le_mul_of_nonneg_left a2 ht.le
      _ = _ := mul_comm _ _
  · have e : 8 * (A * (g * x) ^ N) * (D / t) * (C' * x ^ P * t ^ 2) = t * x ^ (N + P) * (F - 1) := by
      simp only [F]; field_simp; ring
    rw [e]
    have : 0 ≤ t * x ^ (N + P) := by positivity
    linarith
  · calc 4 * (A * (g * x) ^ N) * y ≤ 4 * (A * (g * x) ^ N) * (E * x ^ M * (C₁ * (t ^ 2 * (g * x) ^ 23))) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = (C - 1) * (x ^ (N + M + 23) * t ^ 2) := by simp only [C]; ring
      _ ≤ _ := by have : 0 ≤ x ^ (N + M + 23) * t ^ 2 := by positivity
                  linarith


end Steklov.Realization.Nonlinear

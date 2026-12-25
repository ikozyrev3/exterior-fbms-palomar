module

public import Mathlib.Analysis.Complex.Angle
public import SteklovLean.Realization.Nonlinear.MirrorCollar

@[expose] public section

/-! **The glued charts of the sheets are symmetric.** Away from the centres the points of the sheets of a doubling are ends of one auxiliary geodesic only (`doubling_sheet_unique`), so the outer sheets of a symmetric doubling are mapped to themselves by the mirror. If the
collar charts at the marks are mirror images too, then so is the glued chart (`gluedChart_mirror`). -/
noncomputable section
open scoped Topology
open Set Filter Metric Function
namespace Steklov.Realization.Nonlinear
open Analytic Collar Jets Interface
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.AnnulusGraph
open SteklovLean.Realization.Finite.StackOuter hiding planeC
open SteklovLean.Realization.Finite.ForceBallField hiding wrap
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option autoImplicit false
local notation "E3" => ExteriorAmbient
local notation "Pl" => ℝ × ℝ
local notation "Circ" => AddCircle (2 * Real.pi)

/-- **Unique geodesics on the sheets of every family of doublings**, at chord distance at least `τ` from all poles. -/
theorem doubling_sheet_unique {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ → ∀ (i : Fin 2) (q : HalfCylinder (Real.artanh (realizationCriticalParameter d))), poleSeparated A (finiteDoublingWaistScale v₀ d) q →
      SheetUnique (realizationCriticalParameter d) (doublingSheets (finiteDoublingWaistScale v₀ d) d A i) q := by
  obtain ⟨ε, hε, uniq⟩ := sheetUnique_of_small
  obtain ⟨L, hL, weights⟩ := DF.weights
  filter_upwards [weights, DF.waist, relative_small DF.pos hL hε, self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds] with d weights waist small hd hd1 A v₀ hA i q sep
  change 0 < d at hd
  obtain ⟨w1, w2, w3⟩ := weights A v₀ hA
  obtain ⟨t1, sm⟩ := small v₀ (waist A v₀ hA)
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd, by linarith⟩)
  have ht : 0 < finiteDoublingWaistScale v₀ d := finiteDoublingWaistScale_pos _ _
  have hN : ‖articleAnnulusCylinderNormal (realizationCriticalParameter d) q‖ = 1 := by
    have h := articleAnnulusCylinderNormal_unit (realizationCriticalParameter d) q
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal (realizationCriticalParameter d) q)]
  have h := doubling_relative (realizationCriticalParameter_ge_half hd1.le) hc.2 (critical_neck_lower hd hd1) ht t1 q (finiteDoublingWaistScale v₀ d) hd
    (realizationCriticalParameter_criticality (by linarith)) A w1 w2 w3 sep
  refine uniq _ q (annulusCylinderPosition_exterior hc.1 hc.2 q) hN (le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right sm (norm_nonneg _))))
  unfold doublingSheets
  split <;> simp only [abs_neg, le_refl]

theorem wrap_neg {x : ℝ} (h : |wrap x| < Real.pi) : wrap (-x) = -wrap x := by
  have e : -x = -wrap x + 2 * Real.pi * ((-round (x / (2 * Real.pi)) : ℤ) : ℝ) := by
    unfold wrap
    push_cast
    ring
  rw [e, wrap_add_int, wrap_of_abs_lt (by rwa [abs_neg])]

/-- The coordinate at the reflected centre is the conjugate coordinate. -/
theorem centreCoord_reflect {t θ θ' l c : ℝ} (hθ : (θ' : Circ) = ((c - θ : ℝ) : Circ)) {q : Pl} (h : |wrap (q.2 - θ)| < Real.pi) : centreCoord t θ' l (sheetReflect c q) = (starRingEnd ℂ) (centreCoord t θ l q) := by
  obtain ⟨n, hn⟩ := (QuotientAddGroup.eq_iff_sub_mem.mp hθ : θ' - (c - θ) ∈ AddSubgroup.zmultiples (2 * Real.pi))
  have hn' : (n : ℝ) * (2 * Real.pi) = θ' - (c - θ) := by rw [← hn]; exact (zsmul_eq_mul _ _).symm
  have e : (sheetReflect c q).2 - θ' = -(q.2 - θ) + 2 * Real.pi * ((-n : ℤ) : ℝ) := by
    change c - q.2 - θ' = _
    push_cast
    linear_combination hn'
  refine Complex.ext rfl ?_
  change l * wrap ((sheetReflect c q).2 - θ') = -(l * wrap (q.2 - θ))
  rw [e, wrap_add_int, wrap_neg h, mul_neg]

section
variable {J : Type} {R a ε c₀ σ₀ : ℝ} {t θ l : J → ℝ} {O : Pl → E3} {Z : J → ℂ → E3}

/-- **The glued chart of a symmetric sheet is symmetric.** -/
theorem gluedChart_mirror (hv : CentresApart R t θ l) (hl : ∀ j, 0 < l j) (hR : 0 < R) (hRl : ∀ j, 37 / 20 * R ≤ l j * Real.pi) (hO : ∀ x y, O (x, y + 2 * Real.pi) = O (x, y)) (hZ : ∀ j, ChartPiece σ₀ ε a c₀ (t j) (θ j) (l j) R O (Z j)) (ht : ∀ j, t j = a)
    {c : ℝ} {ς : J → J} (ang : ∀ j, (θ (ς j) : Circ) = ((c - θ j : ℝ) : Circ)) (len : ∀ j, l (ς j) = l j) {S : E3 ≃ₗᵢ[ℝ] E3}
    (mir : ∀ j, ∀ y : ℂ, 0 ≤ y.re → R < ‖y‖ → ‖y‖ < 7 / 4 * R → Z (ς j) ((starRingEnd ℂ) y) = S (Z j y)) {q : Pl} (hq : a ≤ q.1) (far : ∀ j, R < ‖centreCoord (t j) (θ j) (l j) q‖) (hOq : O (sheetReflect c q) = S (O q)) :
    gluedChart R t θ l O Z (sheetReflect c q) = S (gluedChart R t θ l O Z q) := by
  have key {p : Pl} {j : J} (h : ‖centreCoord (t j) (θ j) (l j) p‖ < 37 / 20 * R) : centreCoord (t (ς j)) (θ (ς j)) (l (ς j)) (sheetReflect c p) = (starRingEnd ℂ) (centreCoord (t j) (θ j) (l j) p) := by
    rw [ht (ς j), ← ht j, len]
    refine centreCoord_reflect (ang j) ?_
    have h1 := (Complex.abs_im_le_norm (centreCoord (t j) (θ j) (l j) p)).trans_lt (h.trans_le (hRl j))
    change |l j * wrap (p.2 - θ j)| < _ at h1
    rw [abs_mul, abs_of_pos (hl j)] at h1
    exact lt_of_mul_lt_mul_left h1 (hl j).le
  by_cases n : ∃ j, ‖centreCoord (t j) (θ j) (l j) q‖ < 33 / 20 * R
  · obtain ⟨j, hj⟩ := n
    have hj' : ‖centreCoord (t j) (θ j) (l j) q‖ < 37 / 20 * R := by linarith
    have k := key hj'
    have nk : ‖centreCoord (t (ς j)) (θ (ς j)) (l (ς j)) (sheetReflect c q)‖ < 37 / 20 * R := by rw [k, RCLike.norm_conj]; exact hj'
    rw [gluedChart_near hv nk, gluedChart_near hv hj', k]
    exact mir j _ (mul_nonneg (hl j).le (by rw [ht j]; linarith)) (far j) (by linarith)
  · push Not at n
    have n' (j : J) : 33 / 20 * R ≤ ‖centreCoord (t j) (θ j) (l j) (sheetReflect c q)‖ := by
      by_contra! h
      have k := key (h.trans (by linarith))
      have e : sheetReflect c (sheetReflect c q) = q := Prod.ext rfl (sub_sub_cancel _ _)
      rw [e] at k
      have := n (ς j)
      rw [k, RCLike.norm_conj] at this
      linarith
    rw [gluedChart_away hl hO hZ (q := sheetReflect c q) hq n', gluedChart_away hl hO hZ hq n, hOq]
end


end Steklov.Realization.Nonlinear

module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import SteklovLean.Realization.Analytic.SheetIsomorphism

@[expose] public section

/-! **prop:operator, lem:continuity: the source norms under the identification of the sheets.** If `Φ` is a map of sheets (`SheetMap`) and the scale functions of the two sheets satisfy
`ρ ≤ Q ρ' ∘ Φ`, then `q ↦ q ∘ Φ` is bounded in the norms of `IsMixNormalizedSource`. For the scale functions `𝔯/λ` of def:pregluing the number `Q` is explicit. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_be7c1287_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section
variable {a : ℝ}

theorem sheetJetPoint_fst {x : ℝ × ℝ} (hx : a ≤ x.1) : (sheetJetPoint a x).1.val = x.1 := halfLineRetraction_eq hx

theorem sheetJetPoint_periodic (x : ℝ × ℝ) (n : ℤ) : sheetJetPoint a (x + (0, 2 * Real.pi * n)) = sheetJetPoint a x := by
  refine Prod.ext (congrArg (halfLineRetraction a) (add_zero _)) ?_
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mpr ⟨n, by change x.2 + 2 * Real.pi * n - x.2 = _; ring⟩

theorem sheetJetPoint_dist {x y : ℝ × ℝ} (hx : a ≤ x.1) (hy : a ≤ y.1) : dist (sheetJetPoint a x) (sheetJetPoint a y) ≤ dist x y := by
  refine max_le_max ?_ ?_
  · rw [Subtype.dist_eq, sheetJetPoint_fst hx, sheetJetPoint_fst hy]
  · rw [dist_eq_norm, dist_eq_norm]
    change ‖((x.2 : ℝ) : AddCircle (2 * Real.pi)) - ((y.2 : ℝ) : AddCircle (2 * Real.pi))‖ ≤ _
    rw [← AddCircle.coe_sub]
    exact QuotientAddGroup.norm_mk_le_norm

/-- The map of the cylinder defined by a map of the plane that commutes with the period. -/
def cylinderMap (a : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (p : FilledCylinder a) : FilledCylinder a := sheetJetPoint a (Φ (p.1.val, Real.Angle.toReal p.2))

theorem SheetMap.cylinderMap_apply {ι : Type*} {α : ℝ≥0} {C S r : ℝ} {τ c τ' c' m : ι → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} (h : SheetMap α C a S r τ c τ' c' m Φ) {x : ℝ × ℝ} (hx : a ≤ x.1) :
    cylinderMap a Φ (sheetJetPoint a x) = sheetJetPoint a (Φ x) := by
  unfold cylinderMap
  rw [sheetJetPoint_fst hx]
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.coe_toReal ((x.2 : ℝ) : Real.Angle))
  have e : (x.1, Real.Angle.toReal (sheetJetPoint a x).2) = x + (0, 2 * Real.pi * n) := by
    refine Prod.ext (add_zero _).symm ?_
    change Real.Angle.toReal ((x.2 : ℝ) : Real.Angle) = x.2 + 2 * Real.pi * n
    linarith
  rw [e, h.periodic_int, sheetJetPoint_periodic]
end

section
variable {ι : Type*} {α : ℝ≥0} {C a S r : ℝ} {τ c τ' c' m Sh Sh' : ι → ℝ} {Φ : ℝ × ℝ → ℝ × ℝ}

/-- The closed sheet goes into the closed sheet. -/
theorem SheetMap.closed (h : SheetMap α C a S r τ c τ' c' m Φ) (hSh : ∀ j, Sh' j = m j * Sh j) (hr : ∀ j, Sh j ≤ r) {x : ℝ × ℝ} (hx : ∀ j, Sh j ≤ holeDist (τ j) (c j) x) (j : ι) :
    Sh' j ≤ holeDist (τ' j) (c' j) (Φ x) := by
  rw [hSh]
  by_contra hcon
  have hf : 0 < m j := by linarith [(h.factor j).1]
  have h1 := (div_lt_iff₀' hf).mpr (not_le.mp hcon)
  have h2 := h.away j _ x (h1.le.trans ((hx j).trans ?_)) (h1.trans_le (hx j))
  · rw [mul_div_cancel₀ _ hf.ne'] at h2
    exact lt_irrefl _ h2
  · by_contra h3
    have h4 := h.away j (Sh j) x (hr j)
    rcases (hx j).lt_or_eq with h5 | h5
    · exact absurd (h4 h5) (not_lt.mpr (not_le.mp hcon).le)
    · exact h3 (h5 ▸ hr j)

/-- The factor of the source norms: `Q` compares the scale functions, `W` is the ratio of the weights. -/
def sourceFactor (Q W c0 : ℝ) : ℝ := 2 * W * (1 + 2 * Q + 2 * Q / c0)

/-- **The norm of `q ∘ Φ`.** -/
theorem SheetMap.source (h : SheetMap α C a S r τ c τ' c' m Φ) (hα1 : (α : ℝ) ≤ 1) (hSh : ∀ j, Sh' j = m j * Sh j) (hr : ∀ j, Sh j ≤ r) (ha : 0 ≤ a) (hS : 0 ≤ S)
    {δ c0 Q M : ℝ} (hδ : 0 ≤ δ) (hc0 : 0 < c0) (hQ : 0 ≤ Q) (hM : 0 ≤ M) {ρ ρ' q : FilledCylinder a → ℝ} (pos : ∀ p ∈ sheetClosedDomain τ c Sh, 0 < ρ p) (pos' : ∀ p ∈ sheetClosedDomain τ' c' Sh', 0 < ρ' p)
    (ends : ∀ p, S ≤ p.1.val → ρ p ≤ 1) (le : ∀ p ∈ sheetClosedDomain τ c Sh, ρ p ≤ Q * ρ' (cylinderMap a Φ p)) (hq : IsMixNormalizedSource α δ τ' c' Sh' c0 M ρ' q) :
    IsMixNormalizedSource α δ τ c Sh c0 (sourceFactor Q (Real.exp (δ * (S + c0))) c0 * M) ρ fun p => q (cylinderMap a Φ p) := by
  set W := Real.exp (δ * (S + c0)) with hW
  have hW0 : 0 < W := Real.exp_pos _
  have hα0 : 0 ≤ (α : ℝ) := α.2
  have mem {x : ℝ × ℝ} (hx : a ≤ x.1) (hp : sheetJetPoint a x ∈ sheetClosedDomain τ c Sh) : sheetJetPoint a (Φ x) ∈ sheetClosedDomain τ' c' Sh' := fun j => by
    rw [centreDist_sheetJetPoint _ _ (h.half x hx)]
    exact h.closed hSh hr (fun j => by have := hp j; rwa [centreDist_sheetJetPoint _ _ hx] at this) j
  -- the weights
  have wt {x y : ℝ × ℝ} (hx : a ≤ x.1) (hy : a ≤ y.1) (hd : S ≤ x.1 → x.1 - c0 ≤ y.1) : Real.exp (-δ * (Φ y).1) ≤ W * Real.exp (-δ * x.1) := by
    rw [hW, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : x.1 - (S + c0) ≤ (Φ y).1 := by
      have h2 := h.half y hy
      rcases le_total S x.1 with hs | hs
      · have h3 := hd hs
        rcases le_total S y.1 with hs' | hs'
        · rw [h.ends y hs']; linarith
        · linarith
      · linarith
    nlinarith
  have hF : 0 ≤ 2 * Q / c0 := by positivity
  refine ⟨fun p hp => ?_, fun p p' hp hp' hd => ?_⟩
  · obtain ⟨x, -, hx, -, rfl, -, -⟩ := exists_lifts p p
    rw [h.cylinderMap_apply hx, sheetJetPoint_fst hx]
    refine (hq.size _ (mem hx hp)).trans ?_
    rw [sheetJetPoint_fst (h.half x hx)]
    have h1 := mul_le_mul_of_nonneg_left (wt hx hx fun _ => by linarith) hM
    have hE := Real.exp_pos (-δ * x.1)
    have h2 : W ≤ sourceFactor Q W c0 := by unfold sourceFactor; nlinarith
    calc _ ≤ M * (W * Real.exp (-δ * x.1)) := h1
      _ ≤ M * (sourceFactor Q W c0 * Real.exp (-δ * x.1)) := by gcongr
      _ = _ := by ring
  · obtain ⟨x, y, hx, hy, rfl, rfl, hxy⟩ := exists_lifts p p'
    have pp := pos _ hp
    have pp' := pos' _ (mem hx hp)
    have hle := le _ hp
    rw [h.cylinderMap_apply hx] at hle
    rw [h.cylinderMap_apply hx, h.cylinderMap_apply hy, sheetJetPoint_fst hx]
    set t := dist (sheetJetPoint a x) (sheetJetPoint a y) with ht
    have ht0 : 0 ≤ t := dist_nonneg
    set s := ρ (sheetJetPoint a x)
    set s' := ρ' (sheetJetPoint a (Φ x))
    have hd' : dist (sheetJetPoint a (Φ x)) (sheetJetPoint a (Φ y)) ≤ 2 * t := (sheetJetPoint_dist (h.half x hx) (h.half y hy)).trans ((h.upper x y).trans_eq (by rw [hxy]))
    set t' := dist (sheetJetPoint a (Φ x)) (sheetJetPoint a (Φ y))
    have ht0' : 0 ≤ t' := dist_nonneg
    have hE := Real.exp_pos (-δ * x.1)
    have w1 := wt hx hx fun _ => by linarith
    have hratio : t' / s' ≤ 2 * Q * (t / s) := by
      rw [div_le_iff₀ pp']
      have h1 : 1 ≤ Q * s' / s := (one_le_div pp).mpr hle
      calc t' ≤ 2 * t * 1 := by linarith
        _ ≤ 2 * t * (Q * s' / s) := by gcongr
        _ = _ := by ring
    have rp (k : ℝ) (hk : 0 ≤ k) : (k * (t / s)) ^ (α : ℝ) ≤ (1 + k) * (t / s) ^ (α : ℝ) := by
      rw [Real.mul_rpow hk (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (Real.rpow_le_rpow hk (by linarith : k ≤ 1 + k) hα0).trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) hα1).trans_eq (Real.rpow_one _))
    have hT : 0 ≤ (t / s) ^ (α : ℝ) := by positivity
    have fin (k X : ℝ) (hk : 0 ≤ k) (hk1 : k ≤ 2 * Q + 2 * Q / c0) (hX : X ≤ 2 * (M * (W * Real.exp (-δ * x.1))) * (k * (t / s)) ^ (α : ℝ)) :
        X ≤ sourceFactor Q W c0 * M * Real.exp (-δ * x.1) * (t / s) ^ (α : ℝ) := by
      refine hX.trans ?_
      calc _ ≤ 2 * (M * (W * Real.exp (-δ * x.1))) * ((1 + k) * (t / s) ^ (α : ℝ)) := by gcongr; exact rp k hk
        _ ≤ 2 * (M * (W * Real.exp (-δ * x.1))) * ((1 + (2 * Q + 2 * Q / c0)) * (t / s) ^ (α : ℝ)) := by gcongr
        _ = _ := by unfold sourceFactor; ring
    by_cases hc : t' ≤ c0 * s'
    · refine fin (2 * Q) _ (by positivity) (by linarith) ?_
      refine (hq.holder _ _ (mem hx hp) (mem hy hp') hc).trans ?_
      rw [sheetJetPoint_fst (h.half x hx)]
      have h1 : (t' / s') ^ (α : ℝ) ≤ (2 * Q * (t / s)) ^ (α : ℝ) := Real.rpow_le_rpow (by positivity) hratio hα0
      have h2 : 0 ≤ M * (W * Real.exp (-δ * x.1)) := by positivity
      calc _ ≤ M * (W * Real.exp (-δ * x.1)) * (2 * Q * (t / s)) ^ (α : ℝ) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · refine fin (2 * Q / c0) _ hF (by linarith) ?_
      have h1 : 1 ≤ 2 * Q / c0 * (t / s) := by
        have h2 := ((lt_div_iff₀ pp').mpr (not_le.mp hc)).le.trans hratio
        rw [div_mul_eq_mul_div, one_le_div hc0]
        exact h2
      have h3 : 1 ≤ (2 * Q / c0 * (t / s)) ^ (α : ℝ) := Real.one_le_rpow h1 hα0
      have w2 : Real.exp (-δ * (Φ y).1) ≤ W * Real.exp (-δ * x.1) := by
        refine wt hx hy fun hs => ?_
        have h4 := ends (sheetJetPoint a x) (by rw [sheetJetPoint_fst hx]; exact hs)
        have h5 : |x.1 - y.1| ≤ dist x y := le_max_left (dist x.1 y.1) _
        have h6 : t ≤ c0 * 1 := hd.trans (mul_le_mul_of_nonneg_left h4 hc0.le)
        rw [hxy] at h5
        linarith [le_abs_self (x.1 - y.1)]
      have s1 := hq.size _ (mem hx hp)
      have s2 := hq.size _ (mem hy hp')
      rw [sheetJetPoint_fst (h.half x hx)] at s1
      rw [sheetJetPoint_fst (h.half y hy)] at s2
      have b1 := s1.trans (mul_le_mul_of_nonneg_left w1 hM)
      have b2 := s2.trans (mul_le_mul_of_nonneg_left w2 hM)
      have h2 : 0 ≤ M * (W * Real.exp (-δ * x.1)) := by positivity
      refine (abs_sub _ _).trans ?_
      nlinarith
end


end Steklov.Realization.Analytic

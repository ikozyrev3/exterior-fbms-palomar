module

public import SteklovLean.Realization.Finite.BridgeForceInverse

@[expose] public section

/-! Horizontal cuts and the sphere trace in the presence of the article's
first harmonic. Opposite edges have independent longitudinal intervals. -/
noncomputable section
open Set
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c φ ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)

include hc he hs hn hm ha hk hb in
theorem forced_deviation (s : ℝ) (hφ : |φ| ≤ Real.pi/2) :
    |forcedFactor χ a k c s φ - a * Real.cosh s| ≤ a/2 := by
  have h : |(0 : ℝ)| + |c| ≤ 1/24 := by simpa using hb
  change |forcedRadius true χ a k 0 c φ s - _| ≤ _
  unfold forcedRadius
  rw [sub_right_comm]
  refine ((abs_sub _ _).trans (add_le_add (raw_radius_error true a k s φ (fun _ => hφ))
    (force_radial_shift hc he hs hn hm ha 0 c s φ))).trans ?_
  have hk' : a*(10+|k|/4) ≤ 1/4 := by nlinarith [abs_nonneg k]
  nlinarith [mul_le_mul_of_nonneg_left hk' ha.le,mul_le_mul_of_nonneg_left h ha.le]

include hc he hs hn hm ha hk hb hr in
theorem forced_outgoing (hφ : |φ| ≤ Real.pi/2) :
    ∃ r : ℝ, 1 < r ∧ forcedFactor χ a k c r φ = ρ ∧
      ∀ s, 0 ≤ s → (forcedFactor χ a k c s φ ≤ ρ ↔ s ≤ r) ∧
        (forcedFactor χ a k c s φ = ρ ↔ s = r) := by
  have h : |(0 : ℝ)| + |c| ≤ 1/24 := by simpa using hb
  let f := forcedRadius true χ a k 0 c φ
  obtain ⟨r,h1,h2,_,_,hu⟩ := forced_positive_inverse (half := true)
    hc he hs hn hm ha hk h (fun _ => hφ) hr
  have hcont : Continuous f :=
    (forced_radius_smooth hc true a k 0 c).continuous.comp (continuous_id.prodMk continuous_const)
  have hmono : StrictMonoOn f (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn
    intro t ht
    have ht' : 1 ≤ t := interior_subset ht
    have hp := Real.sinh_pos_iff.mpr (show 0 < t by linarith)
    exact lt_of_lt_of_le (by positivity)
      (forced_deriv_lower hc he hs hn hm ha hk h (fun _ => hφ) ht')
  refine ⟨r,h1,h2,fun s h0 => ⟨?_,⟨hu s h0,fun H => H.symm ▸ h2⟩⟩⟩
  change f s ≤ ρ ↔ s ≤ r
  rcases le_total 1 s with H | H
  · rw [show ρ = f r from h2.symm]
    exact hmono.le_iff_le H h1.le
  · have hh := Real.cosh_le_cosh.mpr (show |s| ≤ |(1:ℝ)| by rwa [abs_of_nonneg h0,abs_one])
    have hd : f s - a*Real.cosh s ≤ a/2 :=
      (abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).2
    exact iff_of_true (by linarith [mul_le_mul_of_nonneg_left hh ha.le]) (H.trans h1.le)

include hc he hs hn hm ha hk hb hr in
theorem forced_window (hφ : |φ| ≤ Real.pi/2) :
    ∃ l r : ℝ, l < -1 ∧ 1 < r ∧
      (∀ s, forcedFactor χ a k c s φ ≤ ρ ↔ s ∈ Icc l r) ∧
      (∀ s, forcedFactor χ a k c s φ = ρ ↔ s = l ∨ s = r) := by
  obtain ⟨r,hr',_,h⟩ := forced_outgoing hc he hs hn hm ha hk hb hr hφ
  obtain ⟨q,hq,_,g⟩ := forced_outgoing (k := -k) hc he hs hn hm ha
    (by simpa using hk) hb hr hφ
  have hneg (s : ℝ) : forcedFactor χ a k c s φ = forcedFactor χ a (-k) c (-s) φ := by
    change forcedRadius true χ a k 0 c φ s = forcedRadius true χ a (-k) 0 c φ (-s)
    simpa using forced_reflect he true a k 0 c φ (-s) (-1) (by norm_num)
  refine ⟨-q,r,by linarith,hr',?_,?_⟩
  · intro s
    rw [mem_Icc]
    rcases le_total 0 s with H | H
    · rw [(h s H).1,and_iff_right (by linarith : -q ≤ s)]
    · rw [hneg,(g (-s) (by linarith)).1]
      constructor
      · intro; constructor <;> linarith
      · rintro ⟨_,_⟩; linarith
  · intro s
    rcases le_total 0 s with H | H
    · rw [(h s H).2,or_iff_right (by linarith : s ≠ -q)]
    · rw [hneg,(g (-s) (by linarith)).2,or_iff_left (by linarith : s ≠ r)]
      constructor <;> intro <;> linarith

def forcedPatch (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ) : Set ExteriorAmbient :=
  {X | ∃ s φ, |φ| ≤ Real.pi/2 ∧ forcedFactor χ a k c s φ ≤ ρ ∧
    sphereChart (forcedHalf χ a k c B s φ) = X}

def edgeAngle (b : Bool) : ℝ := if b then Real.pi/2 else -Real.pi/2

def forcedSide (χ : ℝ → ℝ) (a k c ρ : ℝ) (B : ℝ → ℝ → ℝ) (b : Bool) :
    Set ExteriorAmbient :=
  (fun s => sphereChart (forcedHalf χ a k c B s (edgeAngle b))) ''
    {s | forcedFactor χ a k c s (edgeAngle b) ≤ ρ}


variable (B : ℝ → ℝ → ℝ)
    (hB : ContDiff ℝ 1 (fun p : ℝ × ℝ => B p.1 p.2))
    (hN : ∀ y, (fderiv ℝ (fun p : ℝ × ℝ => B p.1 p.2) (0, y)) (1, 0) = 0)


end SteklovLean.Realization.Finite.BridgeScale

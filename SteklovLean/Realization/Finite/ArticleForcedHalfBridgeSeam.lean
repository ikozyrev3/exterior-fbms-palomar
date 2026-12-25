module

public import SteklovLean.Realization.Finite.ArticlePregluingInterpolation
public import SteklovLean.Realization.Finite.BridgeForceInverse

@[expose] public section

/-! Recover the forced tail from the horizontal coordinates and attach
its three-stage interpolation to the radially truncated half bridge. -/
noncomputable section
open Set
open scoped ContDiff
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale

variable {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {a k c ρ sign : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4)
    (hb : |c| ≤ 1/24) (hr : a*(Real.cosh 1 + 1) ≤ ρ)
    (hsg : |sign| = 1) (B : ℝ → ℝ → ℝ)

/- The inverse is used only where the signed tail exists. -/
open Classical in
def tailParam (χ : ℝ → ℝ) (a k c sign r φ : ℝ) : ℝ :=
  if h : ∃ s, 0 ≤ sign*s ∧ forcedFactor χ a k c s φ = r then h.choose else 0

def tailHeight (χ : ℝ → ℝ) (a k c sign : ℝ) (B : ℝ → ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  let φ := articlePregluingHalfAngle x
  let r := Real.sqrt (articlePregluingRadiusSq x)
  forcedHalf χ a k c B (tailParam χ a k c sign r φ) φ 2

include hc he hs hn hm ha hk hb hr hsg in
theorem tailParam_spec {φ : ℝ} (hφ : |φ| ≤ Real.pi/2) :
    let s := tailParam χ a k c sign ρ φ
    1 < sign*s ∧ forcedFactor χ a k c s φ = ρ ∧
      ∀ t, 0 ≤ sign*t → forcedFactor χ a k c t φ = ρ → t = s := by
  obtain ⟨s,h1,h2,_,hu,_⟩ := forced_inverse (half := true) (b := 0) (c := c)
    hc he hs hn hm ha hk (by simpa using hb) (fun _ => hφ) hr hsg
  have H : ∃ t, 0 ≤ sign*t ∧ forcedFactor χ a k c t φ = ρ :=
    ⟨s,by linarith,h2⟩
  have hparam : tailParam χ a k c sign ρ φ = s := by
    rw [tailParam,dite_eq_left H]
    exact hu _ H.choose_spec.1 H.choose_spec.2
  simp only [hparam]
  exact ⟨h1,h2,hu⟩


/- In the chart, a point of the bridge on the sphere has second
coordinate of magnitude at most ρ. This also rules out every unintended
contact of the annular edge with the opposite side of the bridge. -/


end SteklovLean.Realization.Finite.BridgeScale

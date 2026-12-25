module

public import SteklovLean.Realization.Finite.BridgeForceTail

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Finite.ScaledHolder
end SteklovLean.Realization.Finite.ScaledHolder

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

/-- The third argument represents q(K - log q), separately from q. -/
def tailVertical (z : ℝ × ℝ × ℝ) : ℝ :=
  let q := z.1
  let y := z.2.1
  let T := Real.sqrt (y^2-q^2)
  ((q*Real.log (y+T)+z.2.2)*T/y-q)/y

theorem tail_vertical_smooth {q y : ℝ} (t : ℝ) (hq : |q| < y) :
    ContDiffAt ℝ ∞ tailVertical (q,y,t) := by
  have hp := (abs_nonneg q).trans_lt hq
  have hs : 0 < y^2-q^2 := by nlinarith [sq_abs q,abs_nonneg q]
  have hl : 0 < y+Real.sqrt (y^2-q^2) := by positivity
  unfold tailVertical
  dsimp only
  fun_prop (disch := first | exact hs.ne' | exact hl.ne' | exact hp.ne')

theorem tail_vertical_eq {y q : ℝ} (K : ℝ) (hq : 0 < q) (hy : q < y) :
    let s := Real.arcosh (y/q)
    ((s+K)*Real.tanh s-1)/Real.cosh s = tailVertical (q,y,q*(K-Real.log q)) := by
  intro s
  let T := Real.sqrt (y^2-q^2)
  have hp := hq.trans hy
  have h1 : 1 ≤ y/q := (one_le_div hq).mpr hy.le
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  have he : Real.sqrt ((y/q)^2-1) = T/q := by
    rw [show (y/q)^2-1 = (y^2-q^2)/q^2 by field_simp,Real.sqrt_div (by nlinarith),
      Real.sqrt_sq hq.le]
  have hl : s = Real.log (y+T)-Real.log q := by
    unfold s Real.arcosh
    rw [he,← add_div,Real.log_div (by positivity) hq.ne']
  rw [Real.tanh_eq_sinh_div_cosh,show Real.cosh s = y/q from Real.cosh_arcosh h1,
    show Real.sinh s = T/q from (Real.sinh_arcosh h1).trans he,hl]
  change _ = ((q*Real.log (y+T)+q*(K-Real.log q))*T/y-q)/y
  field_simp
  ring

theorem force_vertical_eq {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) :
    ∃ K : ℝ, ∀ (a b c φ sign r y D : ℝ), 0 < a → 0 < r → |sign| = 1 →
      let q := a/r
      let s := Real.arcosh (y/q)
      q < y → 1 ≤ s → y-1 = q*D →
      forceVector χ a b c (sign*s) φ 2 - sign*(b*Real.cos φ+c*Real.sin φ)*r =
        sign*a*(b*Real.cos φ+c*Real.sin φ)*(D+tailVertical (q,y,q*(K-Real.log q))) := by
  obtain ⟨K,hK⟩ := force_tail_identity hc he hs hm
  refine ⟨K,?_⟩
  intro a b c φ sign r y D ha hr hsign q s hy hs' hd
  have hq : 0 < q := div_pos ha hr
  have h := hK a b c s φ sign hs' hsign
  have hh : Real.cosh (sign*s) = Real.cosh s := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hsign with h | h <;> simp [h]
  simp only [articleBridgeCatenoid_coord0,articleBridgeCatenoid_coord1,
    Real.Angle.cos_coe,Real.Angle.sin_coe,hh] at h
  have hu : a*Real.cosh s = r+a*D := by
    rw [show Real.cosh s = y/q from Real.cosh_arcosh ((one_le_div hq).mpr hy.le)]
    unfold q at hd ⊢
    field_simp at hd ⊢
    linarith
  rw [← tail_vertical_eq K hq hy]
  rw [sub_eq_iff_eq_add.mp h]
  change _ = sign*a*(b*Real.cos φ+c*Real.sin φ)*(D+((s+K)*Real.tanh s-1)/Real.cosh s)
  rw [hu]
  ring



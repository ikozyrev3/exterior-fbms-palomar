module

public import SteklovLean.Realization.Nonlinear.CutSides

@[expose] public section

/-! **The coordinate change from the sheet to the neck at a full cut.** Near a full cut the neck and the collar chart are graphs of one function over the tangent plane of the centre (`FullCutGraph`). The angle of a point of the plane is
not a global function on the ring; near the point of angle `φ₀` the coordinates `(σ, φ)` are read after the rotation by `-φ₀`. -/
noncomputable section
open scoped ContDiff
open Set Filter Topology Function
namespace Steklov.Realization.Nonlinear
open Analytic Analytic.Interface Analytic.Neck Analytic.Jets Analytic.Collar
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
local instance localInstance_e75f981e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
local notation "Pl" => ℝ × ℝ

/-- `N` is the neck, `Z` the collar chart, `X x` the point of the common graph over `x`; `s = ±1` is the end of the neck and `ρ₀ = √τ`. -/
structure FullCutGraph (N : Pl → ExteriorAmbient) (Z : ℂ → ExteriorAmbient) (a S s ρ₀ ε : ℝ) (X : ℂ → ExteriorAmbient) (Ψ : ℂ → ℂ) : Prop where
  neck : ∀ v : Pl, 0 < s * v.1 → S - 1 / 2 ≤ |v.1| → 2 * ρ₀ ≤ a * Real.cosh v.1 → a * Real.cosh v.1 < 4 * ρ₀ → N v = X (ringC a v)
  collar : ∀ y : ℂ, 3 / 4 * (5 / 2 * ρ₀) < ‖y‖ → ‖y‖ < 7 / 4 * (5 / 2 * ρ₀) → ‖Ψ y - y‖ ≤ ε ∧ Z y = X (Ψ y)
  cut : ∀ x : ℂ, ‖x‖ = 5 / 2 * ρ₀ → Z x = X x

/-- The rotation by the angle `φ`. -/
def turn (φ : ℝ) : ℂ := Complex.exp (φ * Complex.I)

theorem norm_turn (φ : ℝ) : ‖turn φ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
theorem turn_mul (φ : ℝ) : turn φ * turn (-φ) = 1 := by
  unfold turn
  rw [← Complex.exp_add]
  push_cast
  rw [neg_mul, add_neg_cancel, Complex.exp_zero]

theorem polarPoint_turn (R φ : ℝ) (x : Pl) : polarPoint R (x + (0, φ)) = turn φ * polarPoint R x := by
  have e : Jets.planeC (x + (0, φ)) = φ * Complex.I + Jets.planeC x := by apply Complex.ext <;> simp [Jets.planeC_apply, add_comm]
  unfold polarPoint turn
  rw [e, Complex.exp_add]
  ring

theorem ringC_turn (a φ : ℝ) (v : Pl) : ringC a (v + (0, φ)) = turn φ * ringC a v := by
  rw [ringC_eq, ringC_eq]
  unfold turn
  have e1 : (v + (0, φ)).1 = v.1 := add_zero _
  have e2 : (v + (0, φ)).2 = v.2 + φ := rfl
  rw [e1, e2]
  push_cast
  rw [← Complex.exp_mul_I, ← Complex.exp_mul_I, add_mul, Complex.exp_add]
  ring

/-- **The coordinate change at a full cut near the angle `φ₀`.** `P` is the projection to the tangent plane of the centre. -/
def fullCutChange (P : ExteriorAmbient → ℂ) (a s R : ℝ) (Z : ℂ → ExteriorAmbient) (φ₀ : ℝ) (x : Pl) : Pl := ringInverse a s (turn (-φ₀) * P (cutChart R Z x)) + (0, φ₀)

theorem FullCutGraph.coordinates {N : Pl → ExteriorAmbient} {Z : ℂ → ExteriorAmbient} {a S s ρ₀ ε R : ℝ} {X : ℂ → ExteriorAmbient} {Ψ : ℂ → ℂ} {P : ExteriorAmbient → ℂ} (hRd : R = 5 / 2 * ρ₀) (h : FullCutGraph N Z a S s ρ₀ ε X Ψ)
    (hP : ContDiff ℝ 3 P) (proj : ∀ x, P (X x) = x) (ha : 0 < a) (hS : 0 < S) (hs : |s| = 1) (hρ : 0 < ρ₀) (hcut : a * Real.cosh S = R) {φ : ℝ} (hZ : ContDiffAt ℝ 3 (cutChart R Z) (0, φ))
    (cl : DifferentiableAt ℝ (fun y => P (Z y)) (polarPoint R (0, φ)) ∧ ‖fderiv ℝ (fun y => P (Z y)) (polarPoint R (0, φ)) - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    CutCoordinates (fullCutChange P a s R Z φ) s S (0, φ) ∧ ∀ᶠ x in 𝓝 ((0, φ) : Pl), N (fullCutChange P a s R Z φ x) = cutChart R Z x := by
  have hR : 0 < R := by rw [hRd]; positivity
  have ss : s * s = 1 := by rw [← sq, ← sq_abs, hs, one_pow]
  have aR : a < R := by rw [← hcut]; exact lt_mul_of_one_lt_right ha (Real.one_lt_cosh.mpr hS.ne')
  have hp := Real.pi_pos
  have tm : turn (-φ) * turn φ = 1 := by rw [mul_comm]; exact turn_mul φ
  have ny (x : Pl) : ‖polarPoint R x‖ = R * Real.exp x.1 := norm_polarPoint hR x
  have fix (ψ : ℝ) : P (Z (polarPoint R (0, ψ))) = polarPoint R (0, ψ) := by
    rw [h.cut _ (by rw [ny, ← hRd]; simp)]; exact proj _
  have back (ψ : ℝ) : turn (-φ) * polarPoint R (0, ψ) = polarPoint R (0, ψ - φ) := by
    have : polarPoint R (0, ψ) = turn φ * polarPoint R (0, ψ - φ) := by rw [← polarPoint_turn]; congr 1; ext <;> simp
    rw [this, ← mul_assoc, tm, one_mul]
  have z0 : turn (-φ) * P (cutChart R Z (0, φ)) = polarPoint R (0, 0) := by
    change turn (-φ) * P (Z (polarPoint R (0, φ))) = _
    rw [fix, back, sub_self]
  have p00 : polarPoint R (0, 0) = (R : ℂ) := by
    have e : Jets.planeC ((0, 0) : Pl) = 0 := map_zero Jets.planeC
    unfold polarPoint
    rw [e, Complex.exp_zero, mul_one]
  have cw : ContDiffAt ℝ 3 (fun x => turn (-φ) * P (cutChart R Z x)) (0, φ) := contDiffAt_const.mul (hP.contDiffAt.comp _ hZ)
  have cg : ContDiffAt ℝ 3 (fullCutChange P a s R Z φ) (0, φ) := by
    refine ContDiffAt.add (ContDiffAt.comp (g := ringInverse a s) _ ?_ cw) contDiffAt_const
    rw [z0, p00]
    exact ringInverse_contDiffAt (n := 3) ha (by rw [Complex.norm_real, Real.norm_of_nonneg hR.le]; exact aR) (Or.inl (by simpa using hR))
  have cut : ∀ᶠ x in 𝓝 ((0, φ) : Pl), x.1 = 0 → fullCutChange P a s R Z φ x = (s * S, x.2) := by
    have near : ∀ᶠ x in 𝓝 ((0, φ) : Pl), |x.2 - φ| < Real.pi / 2 := (isOpen_lt (by fun_prop : Continuous fun x : Pl => |x.2 - φ|) continuous_const).mem_nhds (by simpa using hp)
    filter_upwards [near] with x hx x0
    have e : x = (0, x.2) := Prod.ext x0 rfl
    have k : turn (-φ) * P (cutChart R Z x) = polarPoint R (0, x.2 - φ) := by
      rw [e]
      change turn (-φ) * P (Z (polarPoint R (0, x.2))) = _
      rw [fix, back]
    unfold fullCutChange
    rw [k, show polarPoint R (0, x.2 - φ) = (R : ℂ) * Complex.exp (Jets.planeC (0, x.2 - φ)) from rfl, ringInverse_cut ha hS.le hcut hx.le]
    ext <;> simp
  -- the derivative across the cut, after the rotation
  let W : ℂ → ℂ := fun y => P (Z y)
  let W' : ℂ → ℂ := fun y => turn (-φ) * W (turn φ * y)
  let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (turn (-φ))
  let B : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (turn φ)
  have nA : ‖A‖ ≤ 1 := (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans (norm_turn _).le
  have nB : ‖B‖ ≤ 1 := (ContinuousLinearMap.opNorm_mul_apply_le ℝ ℂ _).trans (norm_turn _).le
  have y0 : turn φ * polarPoint R (0, 0) = polarPoint R (0, φ) := by rw [← polarPoint_turn]; congr 1; ext <;> simp
  have dW : HasFDerivAt W (fderiv ℝ W (polarPoint R (0, φ))) (B (polarPoint R (0, 0))) := by
    rw [show B (polarPoint R (0, 0)) = polarPoint R (0, φ) from y0]; exact cl.1.hasFDerivAt
  have dW' : HasFDerivAt W' (A.comp ((fderiv ℝ W (polarPoint R (0, φ))).comp B)) (polarPoint R (0, 0)) := A.hasFDerivAt.comp _ (dW.comp _ B.hasFDerivAt)
  have clW : ‖fderiv ℝ W' (polarPoint R (0, 0)) - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
    have e : fderiv ℝ W' (polarPoint R (0, 0)) - ContinuousLinearMap.id ℝ ℂ = A.comp ((fderiv ℝ W (polarPoint R (0, φ)) - ContinuousLinearMap.id ℝ ℂ).comp B) := by
      rw [dW'.fderiv]
      refine ContinuousLinearMap.ext fun w => ?_
      have k : turn (-φ) * (turn φ * w) = w := by rw [← mul_assoc, tm, one_mul]
      change turn (-φ) * _ - w = turn (-φ) * (_ - turn φ * w)
      rw [mul_sub, k]
      rfl
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have k := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ W (polarPoint R (0, φ)) - ContinuousLinearMap.id ℝ ℂ) B).trans (mul_le_mul cl.2 nB (norm_nonneg _) (by norm_num))
    have := mul_le_mul nA k (norm_nonneg _) zero_le_one
    linarith
  have fixW : W' (polarPoint R (0, 0)) = polarPoint R (0, 0) := by
    change turn (-φ) * W (turn φ * polarPoint R (0, 0)) = _
    rw [y0]; exact z0
  have ac := ringInverse_across (W := W') (p := ((0, 0) : Pl)) ha aR hs rfl (by simpa using hp) dW'.differentiableAt fixW clW
  have ge : fullCutChange P a s R Z φ = fun x => ringInverse a s (W' (polarPoint R (x - (0, φ)))) + (0, φ) := by
    funext x
    have k : turn φ * polarPoint R (x - (0, φ)) = polarPoint R x := by rw [← polarPoint_turn, sub_add_cancel]
    change ringInverse a s (turn (-φ) * P (Z (polarPoint R x))) + _ = ringInverse a s (turn (-φ) * P (Z (turn φ * polarPoint R (x - (0, φ))))) + _
    rw [k]
  have k' : 0 < s * (fderiv ℝ (fullCutChange P a s R Z φ) (0, φ) (1, 0)).1 := by
    have q := fderiv_comp_add_right (𝕜 := ℝ) (f := fun x => ringInverse a s (W' (polarPoint R x))) (x := ((0, φ) : Pl)) (-((0, φ) : Pl))
    simp only [← sub_eq_add_neg, sub_self] at q
    rw [ge, fderiv_add_const, q]
    exact ac
  refine ⟨cutCoordinates_of rfl hs cg cut k', ?_⟩
  -- the point of the neck
  have near1 : ∀ᶠ x : Pl in 𝓝 (0, φ), 3 / 4 * R < ‖polarPoint R x‖ ∧ ‖polarPoint R x‖ < 7 / 4 * R := by
    have c : ContinuousAt (fun x : Pl => R * Real.exp x.1) (0, φ) := by fun_prop
    filter_upwards [c.eventually (lt_mem_nhds (show 3 / 4 * R < R * Real.exp ((0, φ) : Pl).1 by simp; linarith)), c.eventually (gt_mem_nhds (show R * Real.exp ((0, φ) : Pl).1 < 7 / 4 * R by simp; linarith))] with x h1 h2
    rw [ny]
    exact ⟨h1, h2⟩
  have nw : Tendsto (fun x => ‖turn (-φ) * P (cutChart R Z x)‖) (𝓝 ((0, φ) : Pl)) (𝓝 R) := by
    have := cw.continuousAt.norm.tendsto
    rwa [z0, p00, Complex.norm_real, Real.norm_of_nonneg hR.le] at this
  have g0 : fullCutChange P a s R Z φ (0, φ) = (s * S, φ) := cut.self_of_nhds rfl
  have ng : Tendsto (fun x => s * (fullCutChange P a s R Z φ x).1) (𝓝 ((0, φ) : Pl)) (𝓝 S) := by
    have := (cg.continuousAt.fst.const_mul s).tendsto
    rwa [g0, ← mul_assoc, ss, one_mul] at this
  filter_upwards [near1, nw.eventually (lt_mem_nhds aR), nw.eventually (lt_mem_nhds (show 2 * ρ₀ < R by linarith)), nw.eventually (gt_mem_nhds (show R < 4 * ρ₀ by linarith)),
    ng.eventually (lt_mem_nhds (show max 0 (S - 1 / 2) < S from max_lt hS (by linarith)))] with x h1 h2 h3 h4 h5
  obtain ⟨-, m3⟩ := h.collar (polarPoint R x) (by rw [← hRd]; exact h1.1) (by rw [← hRd]; exact h1.2)
  have pw : P (cutChart R Z x) = Ψ (polarPoint R x) := by
    change P (Z (polarPoint R x)) = _
    rw [m3]; exact proj _
  have r1 : ringC a (fullCutChange P a s R Z φ x) = Ψ (polarPoint R x) := by
    unfold fullCutChange
    rw [ringC_turn, ringC_ringInverse ha hs h2.le, ← mul_assoc, turn_mul, one_mul, pw]
  have r3 : a * Real.cosh (fullCutChange P a s R Z φ x).1 = ‖turn (-φ) * P (cutChart R Z x)‖ := by rw [← norm_ringC ha, r1, pw, norm_mul, norm_turn, one_mul]
  rw [h.neck _ (lt_of_le_of_lt (le_max_left _ _) h5) ?_ (by rw [r3]; exact h3.le) (by rw [r3]; exact h4), r1]
  · exact m3.symm
  · calc S - 1 / 2 ≤ s * (fullCutChange P a s R Z φ x).1 := (le_max_right _ _).trans h5.le
      _ ≤ |s * (fullCutChange P a s R Z φ x).1| := le_abs_self _
      _ = |(fullCutChange P a s R Z φ x).1| := by rw [abs_mul, hs, one_mul]


end Steklov.Realization.Nonlinear

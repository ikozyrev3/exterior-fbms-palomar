module

public import Mathlib
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Mathlib.Topology.Order.Filter
public import Mathlib.Topology.Order.IsLocallyClosed
public import SteklovLean.Realization.Finite.StackCollarChart

@[expose] public section

/-!
# A sheet near its marks is close to a dilation

`markAtlas`: in the coordinates of the bridge the sheet is, up to the relative error `1/40`, the dilation by `4/5` of the coordinates
`(t-T₀,θ-θ_j)` of the cylinder, and the points of the edge `y₁ = 0` come from the edge `t = T₀`. This is `stack_collar_atlas` for the
frames of the constructed stackings.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

structure markAtlas {N : ℕ → ℕ} (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell k : ℕ) (ρ : ℝ)
    (f : stackCylinder → ℝ) : Prop where
  near : ∀ j : stackMarks ell N k, ∀ x ∈ stackBase a ell ρ k, ∀ y ∈ stackBase a ell ρ k,
    centreDistance (stackCentre a j) x ≤ 16*ρ → centreDistance (stackCentre a j) y ≤ 16*ρ →
      ‖markCoord a o p f j y-markCoord a o p f j x-(4/5:ℝ) • (collarLift (a j.1.val.val j.2) y-collarLift (a j.1.val.val j.2) x)‖ ≤
        1/40*‖collarLift (a j.1.val.val j.2) y-collarLift (a j.1.val.val j.2) x‖
  edge : ∀ j : stackMarks ell N k, ∀ y ∈ wideHalfAnnulus ρ, y.1 = 0 → ∃ x ∈ stackBase a ell ρ k,
    centreDistance (stackCentre a j) x ≤ 15*ρ ∧ markCoord a o p f j x = y ∧ (x.1 : ℝ) = T₀

theorem stack_mark_atlas (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput N M), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      ∀ k ∈ Finset.Icc 1 (M+2), markAtlas a o p (M+2) k (Real.sqrt τ) (u k) := by
  obtain ⟨κ,r,hκ,hr,atlas⟩ := stack_collar_atlas N M hd
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [atlas,stackFactor_small N M hκ,stack_middle_slope N M hd hκ,
    self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,h.eventually_lt_const (by positivity : 0 < d/3),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 12 C + 1)),
    hrt.eventually_lt_const (by positivity : 0 < min r (1/2)/400)]
    with τ atl small slope ht ht1 hτd hlog hρr
  change 0 < τ at ht
  intro w z hz sep data α a u o p k hk
  let ρ := Real.sqrt τ
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < min r (1/2)/400 at hρr
  have hl : max 12 C + 1 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hzs : ‖z.2.2‖ < |Real.log τ| := by linarith [le_max_right 12 C]
  have hb (j : stackMarks (M+2) (stackingHeightSourceCount N) k) :
      |o j.1.val.val j.2| ≤ κ*ρ ∧ |p j.1.val.val j.2| ≤ κ*ρ :=
    ⟨(stack_middle_bound hq hq1 ht ht1 hzs sep (by linarith : 3*τ ≤ d) data _
      ⟨j.1.property.1,j.1.val.isLt⟩ j.2).1.trans small,
     (slope w q z hq hq1 hzs sep data _ ⟨j.1.property.1,j.1.val.isLt⟩ j.2).2⟩
  have patch (j : stackMarks (M+2) (stackingHeightSourceCount N) k) (x) (hx : x ∈ stackBase a (M+2) ρ k)
      (hn : centreDistance (stackCentre a j) x ≤ 16*ρ) :
      x ∈ stackCollarPatch a (M+2) ρ k r (a j.1.val.val j.2) := by
    have h1 := collarLift_le_distance stack_neck (a j.1.val.val j.2) x
    change _ ≤ 24*centreDistance (stackCentre a j) x at h1
    have h2 : ‖collarLift (a j.1.val.val j.2) x‖ < min r (1/2) := by linarith
    refine ⟨⟨hx,?_⟩,(lt_min_iff.mp h2).1,hn⟩
    have h3 := (norm_fst_le (collarLift (a j.1.val.val j.2) x)).trans_lt (lt_min_iff.mp h2).2
    change |(x.1 : ℝ) - Real.artanh (4/5)| < 1/2 at h3
    linarith [(abs_lt.mp h3).2]
  have key (j) := atl w q z hq hq1 hzs sep data k hk j _ _ (hb j).1 (hb j).2
  refine ⟨fun j x hx y hy nx ny => ((key j).1 x (patch j x hx nx) y (patch j y hy ny)).2,fun j y hy y0 => ?_⟩
  obtain ⟨x,hx,h1,_,h2,h3⟩ := (key j).2 y hy
  exact ⟨x,hx.1.1,h1,h2,by rw [h3 y0]; rfl⟩

/-! ### The radius above a point -/

/-- A step of a map close to a dilation, upwards and away from the half line, does not decrease the radius by more than one part in a
thousand. -/
theorem radius_step {P Q : Plane} {Δ σ R : ℝ} (hΔ : 0 ≤ Δ) (hP : 0 ≤ P.1) (hR : 0 ≤ R) (hr : R ≤ flatRadius P)
    (h : ‖Q-P-(4/5:ℝ) • ((Δ,σ) : Plane)‖ ≤ 1/40*‖((Δ,σ) : Plane)‖) (side : σ = 0 ∨ (P.1 = 0 ∧ 0 ≤ P.2*σ)) :
    99/100*R ≤ flatRadius Q := by
  have h₁ := abs_le.mp ((norm_fst_le _).trans h)
  have h₂ := abs_le.mp ((norm_snd_le _).trans h)
  simp only [Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at h₁ h₂
  have eP : flatRadius P^2 = P.1^2+P.2^2 := flatRadius_sq P
  have eQ : flatRadius Q^2 = Q.1^2+Q.2^2 := flatRadius_sq Q
  have pQ : 0 ≤ flatRadius Q := Real.sqrt_nonneg _
  have sR := pow_le_pow_left₀ hR hr 2
  rw [eP] at sR
  refine (sq_le_sq₀ (by positivity) pQ).mp ?_
  rw [eQ]
  have n : ‖((Δ,σ) : Plane)‖ = max Δ |σ| := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hΔ]
  rw [n] at h₁ h₂
  -- a step along the axis
  have axis (q₁ q₂ p₁ p₂ : ℝ) (hp : 0 ≤ p₁) (a : p₁+31/40*Δ ≤ q₁) (b : |q₂-p₂| ≤ 1/40*Δ) (s : R^2 ≤ p₁^2+p₂^2) :
      (99/100*R)^2 ≤ q₁^2+q₂^2 := by
    have b' := abs_le.mp b
    have e₁ : (p₁+31/40*Δ)^2 ≤ q₁^2 := pow_le_pow_left₀ (by positivity) a 2
    have e₂ : p₂^2 ≤ (1+1/100)*q₂^2+101*(1/40*Δ)^2 := by
      have t : (q₂-p₂)^2 ≤ (1/40*Δ)^2 := sq_le_sq' b'.1 b'.2
      nlinarith [sq_nonneg (q₂+100*(q₂-p₂))]
    nlinarith [mul_nonneg hp hΔ,sq_nonneg Δ,sq_nonneg q₂,sq_nonneg p₁]
  rcases side with rfl | ⟨p0,ps⟩
  · rw [abs_zero,max_eq_left hΔ] at h₁ h₂
    exact axis Q.1 Q.2 P.1 P.2 hP (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩) sR
  rcases le_total |σ| Δ with m | m
  · rw [max_eq_left m] at h₁ h₂
    rcases le_total 0 P.2 with hp | hp
    · -- the second coordinate of the comparison point is moved outwards
      by_cases s0 : 0 ≤ σ
      · exact axis Q.1 Q.2 P.1 (P.2+4/5*σ) hP (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩) (by nlinarith [mul_nonneg hp s0])
      · have z : P.2 = 0 := by
          rcases hp.eq_or_lt with h | h
          · exact h.symm
          · nlinarith [mul_neg_of_pos_of_neg h (not_le.mp s0)]
        exact axis Q.1 Q.2 P.1 (P.2+4/5*σ) hP (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩) (by rw [z] at sR ⊢; nlinarith [sq_nonneg σ])
    · by_cases s0 : σ ≤ 0
      · exact axis Q.1 Q.2 P.1 (P.2+4/5*σ) hP (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩) (by nlinarith [mul_nonneg_of_nonpos_of_nonpos hp s0])
      · have z : P.2 = 0 := by
          rcases hp.eq_or_lt with h | h
          · exact h
          · nlinarith [mul_neg_of_neg_of_pos h (not_le.mp s0)]
        exact axis Q.1 Q.2 P.1 (P.2+4/5*σ) hP (by linarith) (abs_le.mpr ⟨by linarith,by linarith⟩) (by rw [z] at sR ⊢; nlinarith [sq_nonneg σ])
  · rw [max_eq_right m] at h₁ h₂
    rw [p0] at sR
    have k : P.2^2 ≤ Q.2^2 := by
      by_cases s0 : 0 ≤ σ
      · rw [abs_of_nonneg s0] at h₂
        have : 0 ≤ P.2 ∨ σ = 0 := by
          by_contra! hh
          nlinarith [mul_neg_of_neg_of_pos hh.1 (lt_of_le_of_ne s0 (Ne.symm hh.2))]
        rcases this with hp | rfl
        · exact pow_le_pow_left₀ hp (by linarith) 2
        · rw [show Q.2 = P.2 by linarith]
      · have s1 := not_le.mp s0
        rw [abs_of_neg s1] at h₂
        have hp : P.2 ≤ 0 := by
          by_contra! hh
          nlinarith [mul_neg_of_pos_of_neg hh s1]
        nlinarith
    nlinarith [sq_nonneg Q.1,sq_nonneg R]

end SteklovLean.Realization.Flux

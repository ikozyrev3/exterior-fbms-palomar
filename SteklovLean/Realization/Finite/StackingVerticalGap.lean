module

public import SteklovLean.Realization.Finite.BoundaryVerticalPhysicalPole
public import SteklovLean.Realization.Finite.StackingForceFormula
public import SteklovLean.Realization.Finite.StackingLocalSources

@[expose] public section

noncomputable section
namespace SteklovLean.Realization.Finite
open FraserSargentProperEmbedding (HalfCylinder)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "cₛ" => (4/5 : ℝ)
variable (ell : ℕ) (n : ℕ → ℕ)
  (angle : (i : ℕ) → Fin (n i) → Real.Angle)
  (waist : (i : ℕ) → Fin (n i) → ℝ)
  (alpha : ℕ → ℝ) (i : ℕ) (j : Fin (n i))

/-- The original half difference of sheets in the vertical boundary chart. -/
def stackingVerticalHalfGapPullback (u : ℝ × ℝ) : ℝ :=
  if hu : 0 ≤ u.1 then
    let θ := angle i j
    let q : HalfCylinder (Real.artanh cₛ) :=
      (⟨Real.artanh cₛ+u.1,le_add_of_nonneg_right hu⟩,θ+(u.2 : Real.Angle))
    nativeBoundaryVerticalDenom cₛ θ.toReal u * stackingHalfGap ell n angle waist alpha i q
  else 0

theorem stackingVerticalHalfGap_sources (hi : 0 < i ∧ i < ell) (u : ℝ × ℝ) (hu : 0 ≤ u.1) :
    let θ := angle i j
    let V := nativeSeparatedBoundarySum (c := cₛ) θ
      (stackingOtherAngle ell n angle i j) (stackingOtherWeight ell n waist i j)
    stackingVerticalHalfGapPullback ell n angle waist alpha i j u =
      nativeBoundaryVerticalDenom cₛ θ.toReal u *
        (stackingHalfGapHeight alpha i * upsilon cₛ (Real.artanh cₛ+u.1) +
          waist i j * boundaryCylinderPolePullback cₛ θ (Real.artanh cₛ+u.1) u.2 + V u) := by
  intro θ V
  rw [stackingVerticalHalfGapPullback,dite_eq_left hu]
  dsimp only [V]
  rw [stackingHalfGap_signed_sources ell n angle waist alpha i j hi,
    boundaryCylinderPolePullback,dite_eq_left (le_add_of_nonneg_right hu),
    nativeSeparatedBoundarySum,dite_eq_left hu]
  rfl

/-- The true height residual fixes the constant of the vertical logarithm. -/
theorem stackingVerticalHalfGap_constant (hi : 0 < i ∧ i < ell)
    (hh : stackingHeightResidual ell n angle waist alpha i j = 0) :
    let θ := angle i j
    let V := nativeSeparatedBoundarySum (c := cₛ) θ
      (stackingOtherAngle ell n angle i j) (stackingOtherWeight ell n waist i j)
    stackingHalfGapHeight alpha i + V 0 +
      waist i j * boundaryCylinderPoleRegularPart cₛ θ (boundaryCylinderPoint cₛ θ) =
      waist i j * Real.log (2*cₛ/waist i j) := by
  intro θ V
  unfold stackingHeightResidual stackingHalfGapRegularPart at hh
  rw [stackingHalfGap_signed_sources ell n angle waist alpha i j hi] at hh
  have hu : upsilon cₛ (Real.artanh cₛ) = 1 := upsilon_boundary (by norm_num) (by norm_num)
  have hv : V 0 = ∑ k, stackingOtherWeight ell n waist i j k *
      boundaryCylinderPoleFieldExtension cₛ (stackingOtherAngle ell n angle i j k)
        (boundaryCylinderPoint cₛ θ) := by
    simp [V,nativeSeparatedBoundarySum,boundaryCylinderPoint]
  rw [hv]
  change stackingHalfGapHeight alpha i * upsilon cₛ (Real.artanh cₛ) + _ + _ - _ + _ - _ = 0 at hh
  rw [hu,mul_one] at hh
  unfold θ
  linear_combination hh

/-- Native tangential jets give the signed stacking force for arbitrary
real lifts of the angular differences. -/
theorem stackingVerticalHalfGap_jet (hi : 0 < i ∧ i < ell) (ha : waist i j ≠ 0)
    (hself : ∀ k, k ≠ j → angle i j ≠ angle i k)
    (hprev : 0 < i-1 ∧ i-1 < ell → ∀ k, angle i j ≠ angle (i-1) k)
    (hnext : 0 < i+1 ∧ i+1 < ell → ∀ k, angle i j ≠ angle (i+1) k)
    (ψ : StackingOtherSources ell n i j → ℝ)
    (hψ : ∀ k, stackingOtherAngle ell n angle i j k+(ψ k : Real.Angle) = angle i j) :
    let v := stackingOtherAngle ell n angle i j
    (∑ k, stackingOtherWeight ell n waist i j k *
      deriv (fun y => boundaryCylinderPolePullback cₛ (v k) (Real.artanh cₛ) y) (ψ k)) =
      waist i j * stackingForce ell n angle waist alpha i j := by
  intro v
  let K := fun t : Real.Angle => deriv (boundaryArticleKernel cₛ) ((angle i j).toReal-t.toReal)
  have hd (k) :
      deriv (fun y => boundaryCylinderPolePullback cₛ (v k) (Real.artanh cₛ) y) (ψ k) = K (v k) := by
    have hh := (stackingOtherPole_hasDerivAt (v k) (angle i j)
      (stackingOtherAngle_ne ell n angle i j hself hprev hnext k)).deriv
    have he : (fun φ : ℝ => boundaryCylinderPoleFieldExtension cₛ (v k)
        (boundaryCylinderPoint cₛ (angle i j + (φ : Real.Angle)))) =
        (fun φ : ℝ => boundaryCylinderPolePullback cₛ (v k) (Real.artanh cₛ) (ψ k+φ)) := by
      funext φ
      rw [boundaryCylinderPolePullback,dite_eq_left le_rfl]
      dsimp [boundaryCylinderPoint]
      congr 1
      simp [v,← add_assoc]
      exact congrArg (fun x : Real.Angle => x+(φ : Real.Angle)) (hψ k).symm
    rw [he,deriv_comp_const_add,add_zero] at hh
    exact hh
  simp only [hd]
  unfold v
  rw [stackingOtherSources_sum,stackingForce_eq_kernel ell n angle waist alpha i j hi hself hprev hnext,
    mul_div_cancel₀ _ ha]

/-- Exact physical expansion before estimating the three remainders.
The neighbouring sources enter with their signed half weights. -/
theorem stackingVerticalHalfGap_three_remainders (hi : 0 < i ∧ i < ell)
    (ha : 0 < waist i j) (hh : stackingHeightResidual ell n angle waist alpha i j = 0)
    (hself : ∀ k, k ≠ j → angle i j ≠ angle i k)
    (hprev : 0 < i-1 ∧ i-1 < ell → ∀ k, angle i j ≠ angle (i-1) k)
    (hnext : 0 < i+1 ∧ i+1 < ell → ∀ k, angle i j ≠ angle (i+1) k)
    (ψ : StackingOtherSources ell n i j → ℝ)
    (hψ : ∀ k, stackingOtherAngle ell n angle i j k+(ψ k : Real.Angle) = angle i j)
    (x u : ℝ × ℝ) (hu : 0 ≤ u.1) (hx : x ≠ 0) :
    let θ := angle i j
    let a := waist i j
    let v := stackingOtherAngle ell n angle i j
    let z := stackingOtherWeight ell n waist i j
    let V := nativeSeparatedBoundarySum (c := cₛ) θ v z
    let T := ∑ k, z k * deriv (fun y => boundaryCylinderPolePullback cₛ (v k) (Real.artanh cₛ) y) (ψ k)
    let N := nativeBoundaryVerticalDenom cₛ θ.toReal u
    stackingVerticalHalfGapPullback ell n angle waist alpha i j u -
      a*Real.log (2*physicalRadiusFlatDisplacement x/a) -
      a*boundaryPoleNativeHalfTail 1 x -
      (a*stackingForce ell n angle waist alpha i j/cₛ)*x.2 =
      a*verticalPolePhysicalRemainder cₛ θ x u +
      stackingHalfGapHeight alpha i*(N*upsilon cₛ (Real.artanh cₛ+u.1)-1) +
      (N*V u-(V 0+(cₛ⁻¹*T)*x.2)) := by
  intro θ a v z V T N
  have hR := (norm_pos_iff.mpr hx).trans_le (physicalRadiusFlatDisplacement_norm_bounds x).1
  have hlog : Real.log (2*physicalRadiusFlatDisplacement x/a) =
      Real.log (2*cₛ/a)+Real.log (physicalRadiusFlatDisplacement x)-Real.log cₛ := by
    rw [Real.log_div (by positivity) ha.ne',Real.log_div (by norm_num) ha.ne',
      Real.log_mul (by norm_num) hR.ne',Real.log_mul (by norm_num) (by norm_num : cₛ ≠ 0)]
    ring
  have hJ := stackingVerticalHalfGap_jet ell n angle waist alpha i j hi ha.ne'
    hself hprev hnext ψ hψ
  change T = a*stackingForce ell n angle waist alpha i j at hJ
  have hC := stackingVerticalHalfGap_constant ell n angle waist alpha i j hi hh
  change stackingHalfGapHeight alpha i + V 0 +
      a * boundaryCylinderPoleRegularPart cₛ θ (boundaryCylinderPoint cₛ θ) =
      a * Real.log (2*cₛ/a) at hC
  have hS := stackingVerticalHalfGap_sources ell n angle waist alpha i j hi u hu
  change stackingVerticalHalfGapPullback ell n angle waist alpha i j u =
    N*(stackingHalfGapHeight alpha i * upsilon cₛ (Real.artanh cₛ+u.1) +
      a*boundaryCylinderPolePullback cₛ θ (Real.artanh cₛ+u.1) u.2+V u) at hS
  rw [hS,hlog,hJ]
  change _ = a*(N*boundaryCylinderPolePullback cₛ θ (Real.artanh cₛ+u.1) u.2 -
    Real.log (physicalRadiusFlatDisplacement x)+Real.log cₛ-boundaryPoleNativeHalfTail 1 x-
    boundaryCylinderPoleRegularPart cₛ θ (boundaryCylinderPoint cₛ θ)) + _ + _
  linear_combination hC


end SteklovLean.Realization.Finite

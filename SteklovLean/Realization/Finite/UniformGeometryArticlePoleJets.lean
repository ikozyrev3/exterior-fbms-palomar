module

public import SteklovLean.Realization.Finite.CylinderPoleChordGeometry
public import SteklovLean.Realization.Finite.NonreflectedJointJets

@[expose] public section

/-! Quantitative local jet bounds for the article's original flat logarithmic
target, using its exact complex exponential coordinates. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
open SteklovLean.FraserSargentProperEmbedding (HalfCylinder)

namespace SteklovLean.Realization.Finite

/-- The article's independent target/source radial and angular coordinates. -/
abbrev ArticlePoleCoordinates := (ℝ × ℝ) × (ℝ × ℝ)

/-- Relative three-coordinate chart obtained by fixing the source angle to
zero after rotational normalization. The target and source heights remain
independent, and the target angle remains an unrestricted real lift. -/
abbrev ArticleRelativePoleCoordinates := (ℝ × ℝ) × ℝ

/-- Insert the rotationally normalized relative-angle chart into the full
four-coordinate article pole carrier. -/
def articleRelativePoleCoordinateMap :
    ArticleRelativePoleCoordinates →L[ℝ] ArticlePoleCoordinates := {
  toLinearMap := {
    toFun := fun z => (z.1, (z.2, 0))
    map_add' := by intro x y; ext <;> simp
    map_smul' := by intro a x; ext <;> simp
  }
  cont := by fun_prop
}


/-- Euclidean plane carrier for the relative complex pole coordinate. -/
abbrev PolePlane := EuclideanSpace ℝ (Fin 2)

/-- The smooth part of the article target after separating the homogeneous
logarithm of the relative complex displacement. -/
def articlePoleSmoothLogPart (q : ArticlePoleCoordinates) : ℝ :=
  (q.1.1 - q.1.2) / 2 +
    smoothLogarithmicPoleCorrection
      (q.1.1 - q.1.2, q.2.1 - q.2.2)

/-- Relative complex displacement in the article's four independent source
and evaluation coordinates. -/
def articlePoleRelativeDisplacement (q : ArticlePoleCoordinates) : ℂ :=
  ((q.1.1 - q.1.2 : ℝ) : ℂ) + ((q.2.1 - q.2.2 : ℝ) : ℂ) * Complex.I

/-- Native radial-plus-angular chord separation in the quotient cylinder,
written using the article's independent real lifts of the two angles. -/
def articlePoleNativeChordSeparation (q : ArticlePoleCoordinates) : ℝ :=
  |q.1.1 - q.1.2| + angleChord ((q.2.1 - q.2.2 : ℝ) : Real.Angle)


/-- Actual target point in the quotient half-cylinder represented by the
article's target height and angular lift. -/
def articlePoleTargetPoint {T : ℝ} (q : ArticlePoleCoordinates)
    (hT : T ≤ q.1.1) : HalfCylinder T :=
  (⟨q.1.1, hT⟩, (q.2.1 : AddCircle (2 * Real.pi)))

/-- Actual source point in the quotient half-cylinder represented by the
article's source height and angular lift. -/
def articlePoleSourcePoint {T : ℝ} (q : ArticlePoleCoordinates)
    (hT : T ≤ q.1.2) : HalfCylinder T :=
  (⟨q.1.2, hT⟩, (q.2.2 : AddCircle (2 * Real.pi)))

/-- The four-coordinate native separation is exactly the existing
radial-plus-chord metric on the corresponding actual half-cylinder points. -/
theorem articlePoleNativeChordSeparation_eq_cylinderPoleChordSeparation
    {T : ℝ} (q : ArticlePoleCoordinates) (hsource : T ≤ q.1.2)
    (htarget : T ≤ q.1.1) :
    articlePoleNativeChordSeparation q =
      cylinderPoleChordSeparation (articlePoleSourcePoint q hsource)
        (articlePoleTargetPoint q htarget) := by
  rw [articlePoleNativeChordSeparation, cylinderPoleChordSeparation]
  simp [articlePoleSourcePoint, articlePoleTargetPoint, Real.Angle.coe_sub]
  rfl

/-- The four-coordinate complex pole displacement dominates the native
quotient-cylinder separation, uniformly for every choice of angular lifts. -/
theorem articlePoleNativeChordSeparation_le_sqrt_two_mul_displacement_norm
    (q : ArticlePoleCoordinates) :
    articlePoleNativeChordSeparation q ≤
      Real.sqrt 2 * ‖articlePoleRelativeDisplacement q‖ := by
  simpa only [articlePoleNativeChordSeparation, articlePoleRelativeDisplacement] using
    radialChord_le_sqrt_two_mul_complex_displacement_norm
      (q.1.1 - q.1.2) (q.2.1 - q.2.2)

/-- A native separation lower bound gives the matching denominator lower
bound in the article's four independent flat coordinates. -/
theorem articlePoleRelativeDisplacement_norm_ge_nativeChordSeparation_div_sqrt_two
    (q : ArticlePoleCoordinates) :
    articlePoleNativeChordSeparation q / Real.sqrt 2 ≤
      ‖articlePoleRelativeDisplacement q‖ := by
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))).2
  simpa only [mul_comm] using
    articlePoleNativeChordSeparation_le_sqrt_two_mul_displacement_norm q

/-- Continuous linear relative-displacement map in the article's four
independent real coordinates. -/
def articlePoleRelativeDisplacementCLM : ArticlePoleCoordinates →L[ℝ] ℂ :=
  { toLinearMap :=
      { toFun := articlePoleRelativeDisplacement
        map_add' := by
          intro a b
          dsimp [articlePoleRelativeDisplacement]
          push_cast
          ring
        map_smul' := by
          intro r a
          dsimp [articlePoleRelativeDisplacement]
          push_cast
          ring }
    cont := by
      change Continuous (fun q : ArticlePoleCoordinates => articlePoleRelativeDisplacement q)
      simp only [articlePoleRelativeDisplacement]
      fun_prop }

/-- Relative displacement expressed in the Euclidean plane used by the
homogeneous logarithmic-pole estimate. -/
def articlePoleRelativePlane (q : ArticlePoleCoordinates) : PolePlane :=
  Complex.orthonormalBasisOneI.repr (articlePoleRelativeDisplacement q)

/-- The linear map from all four article coordinates to the Euclidean pole
plane, including its exact operator norm in the compact jet estimate. -/
def articlePoleRelativePlaneCLM : ArticlePoleCoordinates →L[ℝ] PolePlane :=
  (Complex.orthonormalBasisOneI.repr.toContinuousLinearMap).comp
    articlePoleRelativeDisplacementCLM


/-- Pointwise Leibniz estimate when the factors are smooth only as germs.
The open neighborhood is chosen locally, so this also applies to products
whose logarithmic factor is singular elsewhere. -/
theorem iteratedFDeriv_mul_norm_bound_at {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (x : E) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn (m := n) (by simp) (by simp)
  obtain ⟨U, hUu, hUopen, hxU⟩ := mem_nhds_iff.mp hu
  obtain ⟨V, hVv, hVopen, hxV⟩ := mem_nhds_iff.mp hv
  let W := U ∩ V
  have hWopen : IsOpen W := hUopen.inter hVopen
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  have hWunique : UniqueDiffOn ℝ W := hWopen.uniqueDiffOn
  have hfw : ContDiffOn ℝ n f W := hfu.mono (fun _ hy => hUu hy.1)
  have hgw : ContDiffOn ℝ n g W := hgv.mono (fun _ hy => hVv hy.2)
  have hprod := norm_iteratedFDerivWithin_mul_le (N := (n : ℕ∞ω)) hfw hgw
    hWunique hxW (n := n) (by simp)
  have hwithinF (i : ℕ) : iteratedFDerivWithin ℝ i f W x = iteratedFDeriv ℝ i f x :=
    iteratedFDerivWithin_of_isOpen i hWopen hxW
  have hwithinG (i : ℕ) : iteratedFDerivWithin ℝ i g W x = iteratedFDeriv ℝ i g x :=
    iteratedFDerivWithin_of_isOpen i hWopen hxW
  rw [iteratedFDerivWithin_of_isOpen n hWopen hxW] at hprod
  simpa only [hwithinF, hwithinG] using hprod

/-- Smooth coefficient of the target logarithm in the exact normalized
nonreflected error. The two scaling parameters remain independent. -/
def articleScaledTargetMultiplier (p : ℝ × ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  (1 - p.2) * nonreflectedScaledPrefactor p.1 z.1.1 z.1.2 *
    (-(Real.cosh (z.1.1 - z.1.2) - Real.cos z.2))

/-- Smooth remainder after removing the target logarithm from the exact
normalized nonreflected error. -/
def articleScaledSmoothRemainder (p : ℝ × ℝ) (z : (ℝ × ℝ) × ℝ) : ℝ :=
  (1 - p.2) * nonreflectedScaledPrefactor p.1 z.1.1 z.1.2 *
      (Real.exp (z.1.1 - z.1.2) / 2 +
        ((p.1 * (Real.exp (-2 * z.1.1) + Real.exp (-2 * z.1.2)) - 1) / 4 -
          z.1.1) * Real.cos z.2) -
    p.2 * nonreflectedScaledPrefactor p.1 z.1.1 z.1.2 * Real.cos z.2

/-- Exact decomposition of the article's normalized error into a smooth
multiplier times its literal flat target and a smooth remainder. -/
theorem nonreflectedNormalizedFamily_eq_articleScaledDecomposition
    (p : ℝ × ℝ) (z : (ℝ × ℝ) × ℝ) :
    nonreflectedNormalizedFamily p z.1.1 z.1.2 z.2 =
      articleScaledTargetMultiplier p z *
          interiorFlatLogTarget z.1.1 z.1.2 z.2 0 +
        articleScaledSmoothRemainder p z := by
  unfold nonreflectedNormalizedFamily articleScaledTargetMultiplier
    articleScaledSmoothRemainder nonreflectedScaledConstant nonreflectedScaledAffine
  ring

theorem articleScaledTargetMultiplier_contDiffAt
    (z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ)) (hq : 0 ≤ z.1.1) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
      articleScaledTargetMultiplier y.1 y.2) z := by
  have hpref := (nonreflectedScaledPrefactor_contDiffAt
    (z.1.1, (z.2.1.1, z.2.1.2)) hq).comp z
      (show ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
        (y.1.1, (y.2.1.1, y.2.1.2))) z by fun_prop)
  change ContDiffAt ℝ ∞
    (fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
      (1 - y.1.2) * nonreflectedScaledPrefactor y.1.1 y.2.1.1 y.2.1.2 *
        (-(Real.cosh (y.2.1.1 - y.2.1.2) - Real.cos y.2.2))) z
  fun_prop

theorem articleScaledSmoothRemainder_contDiffAt
    (z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ)) (hq : 0 ≤ z.1.1) :
    ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
      articleScaledSmoothRemainder y.1 y.2) z := by
  have hpref := (nonreflectedScaledPrefactor_contDiffAt
    (z.1.1, (z.2.1.1, z.2.1.2)) hq).comp z
      (show ContDiffAt ℝ ∞ (fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
        (y.1.1, (y.2.1.1, y.2.1.2))) z by fun_prop)
  change ContDiffAt ℝ ∞
    (fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
      (1 - y.1.2) * nonreflectedScaledPrefactor y.1.1 y.2.1.1 y.2.1.2 *
          (Real.exp (y.2.1.1 - y.2.1.2) / 2 +
            ((y.1.1 * (Real.exp (-2 * y.2.1.1) + Real.exp (-2 * y.2.1.2)) - 1) / 4 -
              y.2.1.1) * Real.cos y.2.2) -
        y.1.2 * nonreflectedScaledPrefactor y.1.1 y.2.1.1 y.2.1.2 * Real.cos y.2.2) z
  fun_prop

/-- All jets of the exact smooth multiplier are bounded uniformly in both
scaling parameters on any compact relative-coordinate carrier. -/
theorem articleScaledTargetMultiplier_joint_compact_bound (n : ℕ)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n
        (fun y : (ℝ × ℝ) × ℝ => articleScaledTargetMultiplier p y) z‖ ≤ B := by
  let P := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let H := fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
    articleScaledTargetMultiplier y.1 y.2
  let S := P ×ˢ K
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod hK
  have hcont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ n H y‖) S := by
    intro y hy
    exact ((articleScaledTargetMultiplier_contDiffAt y hy.1.1.1).continuousAt_iteratedFDeriv
      (by simp)).norm.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hS.bddAbove_image hcont
  refine ⟨max B₀ 0 + 1, by positivity, ?_⟩
  intro p hp z hz
  have hsmooth := articleScaledTargetMultiplier_contDiffAt (p, z) hp.1.1
  have hslice := parameterSlice_iteratedFDeriv_norm_le p z n hsmooth
  have hb := hB₀ (Set.mem_image_of_mem _ (show (p, z) ∈ S from ⟨hp, hz⟩))
  calc
    _ ≤ B₀ := hslice.trans hb
    _ ≤ max B₀ 0 + 1 := by linarith [le_max_left B₀ 0]

/-- All jets of the exact smooth remainder are bounded uniformly in both
scaling parameters on any compact relative-coordinate carrier. -/
theorem articleScaledSmoothRemainder_joint_compact_bound (n : ℕ)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ n
        (fun y : (ℝ × ℝ) × ℝ => articleScaledSmoothRemainder p y) z‖ ≤ B := by
  let P := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let H := fun y : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) =>
    articleScaledSmoothRemainder y.1 y.2
  let S := P ×ˢ K
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod hK
  have hcont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ n H y‖) S := by
    intro y hy
    exact ((articleScaledSmoothRemainder_contDiffAt y hy.1.1.1).continuousAt_iteratedFDeriv
      (by simp)).norm.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hS.bddAbove_image hcont
  refine ⟨max B₀ 0 + 1, by positivity, ?_⟩
  intro p hp z hz
  have hsmooth := articleScaledSmoothRemainder_contDiffAt (p, z) hp.1.1
  have hslice := parameterSlice_iteratedFDeriv_norm_le p z n hsmooth
  have hb := hB₀ (Set.mem_image_of_mem _ (show (p, z) ∈ S from ⟨hp, hz⟩))
  calc
    _ ≤ B₀ := hslice.trans hb
    _ ≤ max B₀ 0 + 1 := by linarith [le_max_left B₀ 0]


end SteklovLean.Realization.Finite



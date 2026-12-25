module

public import SteklovLean.Realization.Analytic.FilledLogPolarJet
public import SteklovLean.Realization.Analytic.FilledReflectedHolderRegularity
public import SteklovLean.Realization.Analytic.FilledStripSublinearSchauder
import all SteklovLean.Realization.Analytic.FilledStripSublinearSchauder

@[expose] public section

/-! For lem:lift: a height on the filled sheet with the Neumann condition, reflected evenly across
`t = t₀`, is a `C^{2,α}` function on every disk of the plane `(t, θ)`. Centres on the boundary (half
cuts) and in the interior (full cuts) are treated in the same way. -/

noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_54f42b3e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {b : ℝ} {α : ℝ≥0} (hα : 0 < (α : ℝ)) (J : FilledC2HolderJet b α)
  (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (s θ : ℝ)

/-- The six reflected coordinates have the expected Fréchet derivatives. -/
theorem hasFDerivAt_filledReflectedCoordinate (i : Fin 3) (j k l : Fin 6)
    (h1 : filledC2EdgeIndices i.castSucc.castSucc.castSucc = (l, j))
    (h2 : filledC2EdgeIndices ⟨i.val + 3, by omega⟩ = (l, k)) (p : ℝ × ℝ) :
    HasFDerivAt (filledReflectedCoordinateLift hα J hB θ l)
      (filledReflectedCoordinateLift hα J hB θ j p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        filledReflectedCoordinateLift hα J hB θ k p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := (hasStrictFDerivAt_of_continuous_coordinate_partials isOpen_univ
    (continuous_filledReflectedCoordinateLift hα J hB θ j).continuousOn
    (continuous_filledReflectedCoordinateLift hα J hB θ k).continuousOn
    (fun q _ => by
      have := filledReflectedCoordinateLift_radial hα J hB θ i q
      rw [h1] at this
      exact this)
    (fun q _ => by
      have := filledReflectedCoordinateLift_angular hα J hB θ i q
      rw [h2] at this
      exact this) (mem_univ p)).hasFDerivAt
  refine h.congr_fderiv ?_
  ext <;> simp [realCoordinateDifferential]

theorem hasFDerivAt_planeShift (s : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => (s + z.1, z.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
  ((hasFDerivAt_id (𝕜 := ℝ) z).const_add ((s, 0) : ℝ × ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => by ext <;> simp)

/-- The translation `z ↦ (s + z₁, z₂)` on the disk. -/
def diskShift (a s : ℝ) : C(logPolarDisk a, ℝ × ℝ) := ⟨fun z => (s + z.val.1, z.val.2), by fun_prop⟩

theorem diskShift_lipschitz (a s : ℝ) : LipschitzWith 1 (diskShift a s) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Prod.dist_eq, Prod.dist_eq]
  change max (dist (s + p.val.1) (s + q.val.1)) _ ≤ _
  rw [dist_add_left]
  exact le_rfl

/-- The reflected height on the disk of radius `e^{-a}` around `(s, θ)`. -/
def reflectedDiskJet (a : ℝ) : LogPolarDiskJet a α where
  f i z := filledReflectedCoordinateLift hα J hB θ i (s + z.1, z.2)
  source i := nonexpandingSourcePullback (diskShift a s) (diskShift_lipschitz a s)
    (filledReflectedPlaneCoordinateSource hα J hB θ i)
  source_values _ _ := rfl
  hasFDerivAt_zero z _ := by
    have h := hasFDerivAt_filledReflectedCoordinate hα J hB θ 0 1 2 0 rfl rfl (s + z.1, z.2)
    exact h.comp z (hasFDerivAt_planeShift s z)
  hasFDerivAt_one z _ := by
    have h := hasFDerivAt_filledReflectedCoordinate hα J hB θ 1 3 4 1 rfl rfl (s + z.1, z.2)
    exact h.comp z (hasFDerivAt_planeShift s z)
  hasFDerivAt_two z _ := by
    have h := hasFDerivAt_filledReflectedCoordinate hα J hB θ 2 4 5 2 rfl rfl (s + z.1, z.2)
    exact h.comp z (hasFDerivAt_planeShift s z)

/-- **Schauder estimate for a height around a centre, uniform in the radius.** Let `J` be a height with
the Neumann condition, `U` its evenly reflected version around `(s, θ)` in log-polar coordinates, `T` a
bound for `|U|`, for its first derivatives and for the source `r² ΔJ` up to a drift term of size `B`,
and `K` a crude bound for the unit sizes. Then the unit `C^{2,α}` size at radius `r = e^{-x}` is at most
`Λ T` as soon as `x ≥ a + 5k`, where `α^k log (K/T) ≤ 1`; `Λ` depends only on `α` and `B`. -/
theorem reflectedDisk_schauder (hα1 : (α : ℝ) < 1) {B : ℝ} (hBd : 0 ≤ B) :
    ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {b : ℝ} (J : FilledC2HolderJet b α)
      (hB : ∀ θ, filledJetRobinValue 0 J θ = 0) (s θ : ℝ) {a : ℝ} (ha : 0 ≤ a) {T K : ℝ},
      let U := (reflectedDiskJet hα J hB s θ a).jet ha hα1.le
      0 < T → T ≤ K →
      (∀ p, |values (U.val 0) p| ≤ T) → (∀ p, |values (U.val 1) p| ≤ T) →
      (∀ p, |values (U.val 2) p| ≤ T) →
      (∀ x : Ici a, a + 2 ≤ x.val →
        ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (filledJetFlatSource U)‖ ≤
          T + B * (‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 1)‖ +
            ‖sourceRestriction (filledRadialStrip a (x.val - 5) (x.val + 6)) (U.val 2)‖)) →
      (∀ (y : Ici a) (φ : ℝ), filledUnitC2Size U y φ ≤ K) →
      ∀ k : ℕ, (α : ℝ) ^ k * Real.log (K / T) ≤ 1 → ∀ x : Ici a, a + 5 * k ≤ x.val → ∀ φ : ℝ,
        filledUnitC2Size U x φ ≤ Λ * T := by
  obtain ⟨Λ, hΛ, h⟩ := filledDrift_schauder hα hα1 hBd
  exact ⟨Λ, hΛ, fun J hB s θ a ha T K => h _⟩


end Steklov.Realization.Analytic

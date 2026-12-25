module

public import SteklovLean.Realization.Finite.UniformGeometryInteriorPoleMovingJets

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- All positive-order joint jets of an actual full-pole interaction are
uniformly bounded on a fixed native gap and bounded critical offsets.
The bound is uniform in source angle and in all three relative coordinates. -/
theorem interiorPole_relative_fixed_gap_uniform_jets (n : ℕ) (hn : 0 < n)
    (M κ : ℝ) (hM : 0 ≤ M) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ (base : AddCircle (2*Real.pi)) (z : ArticleRelativePoleCoordinates),
        |z.1.1| ≤ M → |z.1.2| ≤ M → |z.2| ≤ Real.pi →
        κ ≤ articlePoleNativeChordSeparation (articleRelativePoleCoordinateMap z) →
        ‖iteratedFDeriv ℝ n (fun y : ArticleRelativePoleCoordinates =>
          interiorCylinderTwoAnglePullback (realizationCriticalParameter d) base
            (realizationCriticalHeight d+y.1.1) (realizationCriticalHeight d+y.1.2) y.2 0) z‖ ≤ C := by
  let K : Set ArticleRelativePoleCoordinates := ((Icc (-M) M) ×ˢ (Icc (-M) M)) ×ˢ Icc (-Real.pi) Real.pi
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have hangle : ∀ z ∈ K, |z.2| ≤ Real.pi := by
    intro z hz
    exact abs_le.mpr hz.2
  let S : ℝ → Set ArticleRelativePoleCoordinates := fun _ => {z | z ∈ K ∧
    κ ≤ articlePoleNativeChordSeparation (articleRelativePoleCoordinateMap z)}
  have hSK : ∀ᶠ d : ℝ in 𝓝[>] 0, S d ⊆ K := Filter.Eventually.of_forall (fun _ z hz => hz.1)
  have hgap : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z ∈ S d,
      κ*d^0 ≤ articlePoleNativeChordSeparation (articleRelativePoleCoordinateMap z) := by
    exact Filter.Eventually.of_forall (fun _ z hz => by simpa using hz.2)
  obtain ⟨C,hC,hbound⟩ := eventually_interiorCylinderTwoAnglePullback_relative_joint_jet_native_gap_bound
    n hn hK hangle S hκ 0 hSK hgap
  let D := C*(1+(κ/Real.sqrt 2)⁻¹^(n+1))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [hbound] with d hd base z hx hs hθ hsep
  have hz : z ∈ S d := by
    exact ⟨⟨⟨abs_le.mp hx,abs_le.mp hs⟩,abs_le.mp hθ⟩,hsep⟩
  have hh := hd.2 base z hz
  simpa [D] using hh

end SteklovLean.Realization.Finite



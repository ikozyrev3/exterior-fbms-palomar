module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import SteklovLean.MazetMendesParametrization

@[expose] public section

/-!
Exact coordinate conversion for `def:annulus`, source lines 337–347.
The article's coordinate t starts at artanh c; the inherited coordinate u starts
at zero. These identities transfer the profiles, not yet the geometric claims.
-/
noncomputable section
namespace SteklovLean.Realization.Finite

def neckScale (c : ℝ) : ℝ := c * Real.sqrt (1 - c ^ 2)
def annulusRadius (c t : ℝ) : ℝ := neckScale c * Real.cosh t
def annulusHeight (c t : ℝ) : ℝ :=
   Real.sqrt (1 - c ^ 2) + neckScale c * (t - Real.artanh c)


theorem annulusRadius_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (u : ℝ) :
     annulusRadius c (u + Real.artanh c) =
       MazetMendesProfiles.radius (Real.arccos c) u := by
   have hmem : c ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hc1⟩
   have hs : Real.sqrt (1 - c ^ 2) ≠ 0 :=
     ne_of_gt (Real.sqrt_pos.2 (by nlinarith))
   rw [annulusRadius, neckScale, Real.cosh_add, Real.cosh_artanh hmem,
     Real.sinh_artanh hmem, MazetMendesProfiles.radius,
     Real.cos_arccos (by linarith) hc1.le]
   field_simp

theorem annulusHeight_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (u : ℝ) :
     annulusHeight c (u + Real.artanh c) =
       MazetMendesProfiles.height (Real.arccos c) u := by
   rw [annulusHeight, neckScale, MazetMendesProfiles.height, Real.sin_arccos,
     Real.cos_arccos (by linarith) hc1.le]
   ring

theorem neckScale_eq_inherited {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
     neckScale c = MazetMendesProfiles.scale (Real.arccos c) := by
   rw [neckScale, MazetMendesProfiles.scale, Real.sin_arccos,
     Real.cos_arccos (by linarith) hc1.le]
   ring

theorem annulusRadius_boundary {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
     annulusRadius c (Real.artanh c) = c := by
   simpa [MazetMendesProfiles.boundary_radius,
     Real.cos_arccos (show -1 ≤ c by linarith) hc1.le] using annulusRadius_shift hc hc1 0

theorem annulusHeight_boundary (c : ℝ) :
     annulusHeight c (Real.artanh c) = Real.sqrt (1 - c ^ 2) := by
   simp [annulusHeight]


/-- The article parametrization, with angle represented on the real cover.
Periodicity and descent to the circle remain separate geometric obligations. -/
def annulusCoordinates (c t θ : ℝ) : Fin 3 → ℝ :=
  ![annulusRadius c t * Real.cos θ, annulusRadius c t * Real.sin θ,
    annulusHeight c t]

theorem annulusCoordinates_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (u θ : ℝ) :
    annulusCoordinates c (u + Real.artanh c) θ =
      MazetMendesParametrization.coordinates (Real.arccos c) u θ := by
  simp only [annulusCoordinates, MazetMendesParametrization.coordinates,
    annulusRadius_shift hc hc1, annulusHeight_shift hc hc1]

/-- Equality at the same point in the ambient Euclidean space. -/
theorem annulusPosition_shift {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (u θ : ℝ) :
    WithLp.toLp 2 (annulusCoordinates c (u + Real.artanh c) θ) =
      MazetMendesParametrization.position (Real.arccos c) u θ := by
  rw [annulusCoordinates_shift hc hc1]
  rfl

end SteklovLean.Realization.Finite



module

public import SteklovLean.Realization.Analytic.ArticleDoublingFullPoleNormalization

@[expose] public section

/-!
# Exact §4 full-pole field family

The article defines the interior pole fields by their Fourier series and
proves their point-source normalization and local logarithmic behavior in
`def:poles` and `lem:poles` (source lines 467--492). Off-source continuity is
the local regularity of this harmonic field away from its point source. `fullPoleFieldFamily` in `Analytic.FullPoleFieldInstance` proves both for the actual pole fields. This interface contains no
regular-constant matrix and no asymptotic limit; both belong to the §7 argument.
-/

noncomputable section

namespace Steklov.Realization.Analytic.Interface

/-- Actual normalized full-centre pole fields in cylinder coordinates,
identified pointwise with the source Fourier formula. -/
structure ExactDoublingFullPoleFieldFamily (γ : ℕ) where
  centres : ExactDoublingCentreOffsets (Fin γ)
  angles : ExactDoublingFullCentreAngles γ
  poleField : ℝ → Fin γ → ℝ → AddCircle (2 * Real.pi) → ℝ
  /-- The formula holds on the sheet `t ≥ a` away from the height of the source. At the height of the source the Fourier series does not converge
  absolutely, so its `tsum` is not the field; there the field is determined by continuity. -/
  poleField_eq_formula : ∀ d, 0 < d → d ≤ 1 / 2 → ∀ j t θ,
    filledDoublingA d ≤ t → t ≠ articleDoublingFullCentreHeight centres d j →
    poleField d j t θ =
      articleFullBoundedPoleField (filledDoublingC d) d (filledDoublingA d)
        t (articleDoublingFullCentreHeight centres d j) θ (angles.angle d j)
  /-- The actual §4 pole field is continuous at every interior point away from its
  source, as follows from local regularity of the harmonic field off the pole.
  This is not a Green-matrix value or limit. -/
  poleField_continuousAt_off_source : ∀ d, 0 < d → d ≤ 1 / 2 → ∀ j t θ,
    filledDoublingA d < t →
    (t, θ) ≠ (articleDoublingFullCentreHeight centres d j, angles.angle d j) →
    ContinuousAt (fun p : ℝ × AddCircle (2 * Real.pi) =>
      poleField d j p.1 p.2) (t, θ)

end Steklov.Realization.Analytic.Interface

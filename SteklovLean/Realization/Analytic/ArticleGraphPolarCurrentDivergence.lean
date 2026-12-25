module

public import SteklovLean.Realization.Analytic.RealPolarDerivatives

@[expose] public section

/-! The exact planar-current divergence identity in polar coordinates. The
radial and angular fields are the actual components of a planar vector field,
and the weighted identity is proved from their genuine Fréchet derivatives. -/

noncomputable section
namespace Steklov.Realization.Analytic

/-- Radial component of a planar current after the polar coordinate map. -/
def planarCurrentPolarRadial (Jx Jy : (ℝ × ℝ) → ℝ)
    (r θ : ℝ) : ℝ :=
  Real.cos θ * Jx (realPolarPoint r θ) +
    Real.sin θ * Jy (realPolarPoint r θ)

/-- Angular component of a planar current after the polar coordinate map. -/
def planarCurrentPolarAngular (Jx Jy : (ℝ × ℝ) → ℝ)
    (r θ : ℝ) : ℝ :=
  (-Real.sin θ) * Jx (realPolarPoint r θ) +
    Real.cos θ * Jy (realPolarPoint r θ)

/-- The polar weighted divergence equals radius times Cartesian divergence.
Only Fréchet differentiability of the two actual current components at the
point is assumed; radial and angular derivatives follow by the chain rule. -/
theorem planarCurrentPolarWeightedDivergence_eq
    (Jx Jy : (ℝ × ℝ) → ℝ)
    (r θ : ℝ)
    (hJx : DifferentiableAt ℝ Jx (realPolarPoint r θ))
    (hJy : DifferentiableAt ℝ Jy (realPolarPoint r θ)) :
    deriv (fun s => s * planarCurrentPolarRadial Jx Jy s θ) r +
      deriv (fun φ => planarCurrentPolarAngular Jx Jy r φ) θ =
      r * ((fderiv ℝ Jx (realPolarPoint r θ)) (1, 0) +
        (fderiv ℝ Jy (realPolarPoint r θ)) (0, 1)) := by
  let e₁ : ℝ × ℝ := (1, 0)
  let e₂ : ℝ × ℝ := (0, 1)
  let Dx := fderiv ℝ Jx (realPolarPoint r θ)
  let Dy := fderiv ℝ Jy (realPolarPoint r θ)
  let jxx := Dx e₁
  let jxy := Dx e₂
  let jyx := Dy e₁
  let jyy := Dy e₂
  have hlin (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
      L v = v.1 * L e₁ + v.2 * L e₂ := by
    have hv : v = v.1 • e₁ + v.2 • e₂ := by
      ext <;> simp [e₁, e₂, smul_eq_mul]
    rw [hv, map_add, map_smul, map_smul]
    simp [smul_eq_mul, e₁, e₂]
  have hradX : Dx (realPolarRadial θ) =
      Real.cos θ * jxx + Real.sin θ * jxy := by
    simpa [jxx, jxy, e₁, e₂, realPolarRadial] using hlin Dx (realPolarRadial θ)
  have hradY : Dy (realPolarRadial θ) =
      Real.cos θ * jyx + Real.sin θ * jyy := by
    simpa [jyx, jyy, e₁, e₂, realPolarRadial] using hlin Dy (realPolarRadial θ)
  have hangX : Dx (realPolarAngular r θ) =
      (-r * Real.sin θ) * jxx + (r * Real.cos θ) * jxy := by
    simpa [jxx, jxy, e₁, e₂, realPolarAngular] using hlin Dx (realPolarAngular r θ)
  have hangY : Dy (realPolarAngular r θ) =
      (-r * Real.sin θ) * jyx + (r * Real.cos θ) * jyy := by
    simpa [jyx, jyy, e₁, e₂, realPolarAngular] using hlin Dy (realPolarAngular r θ)
  have hJxr := realPolar_radial_hasDerivAt hJx
  have hJyr := realPolar_radial_hasDerivAt hJy
  have hFr : HasDerivAt (fun s => planarCurrentPolarRadial Jx Jy s θ)
      (Real.cos θ * Dx (realPolarRadial θ) +
        Real.sin θ * Dy (realPolarRadial θ)) r := by
    change HasDerivAt
      ((fun s => Real.cos θ * Jx (realPolarPoint s θ)) +
        fun s => Real.sin θ * Jy (realPolarPoint s θ))
      (Real.cos θ * Dx (realPolarRadial θ) +
        Real.sin θ * Dy (realPolarRadial θ)) r
    exact (hJxr.const_mul (Real.cos θ)).add
      (hJyr.const_mul (Real.sin θ))
  have hR := (hasDerivAt_id r).mul hFr
  have hJxθ := realPolar_angular_hasDerivAt hJx
  have hJyθ := realPolar_angular_hasDerivAt hJy
  have hNegSin : HasDerivAt (fun φ => -Real.sin φ)
      (-Real.cos θ) θ := by
    simpa only [neg_one_mul] using
      (Real.hasDerivAt_sin θ).const_mul (-1)
  have hCos := Real.hasDerivAt_cos θ
  have hFθ : HasDerivAt (fun φ => planarCurrentPolarAngular Jx Jy r φ)
      (((-Real.cos θ) * Jx (realPolarPoint r θ) +
          (-Real.sin θ) * Dx (realPolarAngular r θ)) +
        ((-Real.sin θ) * Jy (realPolarPoint r θ) +
          Real.cos θ * Dy (realPolarAngular r θ))) θ := by
    change HasDerivAt
      ((fun φ => (-Real.sin φ) * Jx (realPolarPoint r φ)) +
        fun φ => Real.cos φ * Jy (realPolarPoint r φ))
      (((-Real.cos θ) * Jx (realPolarPoint r θ) +
          (-Real.sin θ) * Dx (realPolarAngular r θ)) +
        ((-Real.sin θ) * Jy (realPolarPoint r θ) +
          Real.cos θ * Dy (realPolarAngular r θ))) θ
    exact (hNegSin.mul hJxθ).add (hCos.mul hJyθ)
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  change deriv (id * fun s => planarCurrentPolarRadial Jx Jy s θ) r +
      deriv (fun φ => planarCurrentPolarAngular Jx Jy r φ) θ = _
  rw [hR.deriv, hFθ.deriv]
  dsimp [planarCurrentPolarRadial, planarCurrentPolarAngular]
  rw [hradX, hradY, hangX, hangY]
  dsimp [Dx, Dy, jxx, jxy, jyx, jyy, e₁, e₂]
  calc
    _ = r * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) *
          (fderiv ℝ Jx (realPolarPoint r θ) (1, 0)) +
        (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
          (fderiv ℝ Jy (realPolarPoint r θ) (0, 1))) := by ring
    _ = _ := by rw [htrig]; ring

end Steklov.Realization.Analytic



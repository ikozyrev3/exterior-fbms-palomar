module

public import SteklovLean.Realization.Finite.BoundaryCubicAssemblyFixed
public import SteklovLean.Realization.Finite.BoundarySquareGeneralPhysical
public import SteklovLean.Realization.Finite.BoundarySquareSmoothPhysicalHolder

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000


/-- A smooth physical germ whose value and first derivative vanish has the
same quadratic-logarithmic half-annulus bound. -/
theorem physicalQuadraticLogHolder_of_smooth_zero_jet (Q : ℂ → ℝ)
    (hQ : ContDiffAt ℝ ∞ Q 0) (hQ0 : Q 0 = 0) (hQd : fderiv ℝ Q 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    PhysicalQuadraticLogHolder k α Q := by
  have h := smoothGerm_centered_closed_halfAnnulus_holder Q hQ k hα hα1
  have he : centeredAffineRemainder Q = Q := by
    funext z
    simp [centeredAffineRemainder,hQ0,hQd]
  rw [he] at h
  exact physicalQuadraticLogHolder_of_quadratic h

/-- The literal smooth correction and radial-profile Taylor defect in the
boundary-pole expansion have zero value and first derivative at the pole. -/
def boundaryPoleNativeSmoothCore (c : ℝ) (q : ℝ × ℝ) : ℝ :=
  smoothLogarithmicPoleCorrection q +
    (1/(2*criticality c)-boundaryDampedSquareSeries 0 0)*
      (radialW (Real.artanh c+q.1)-c-(1-c^2)*q.1)

theorem boundaryPoleNativeSmoothCore_zero_jet {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiffAt ℝ ∞ (boundaryPoleNativeSmoothCore c) 0 ∧
      boundaryPoleNativeSmoothCore c 0 = 0 ∧
      fderiv ℝ (boundaryPoleNativeSmoothCore c) 0 = 0 := by
  let K : ℝ := 1/(2*criticality c)-boundaryDampedSquareSeries 0 0
  let V : ℝ × ℝ → ℝ := fun q => radialW (Real.artanh c+q.1)-c-(1-c^2)*q.1
  have hv : ContDiffAt ℝ ∞ V 0 := by
    exact ((radialW_contDiff.contDiffAt.comp 0 (contDiffAt_const.add contDiffAt_fst)).sub contDiffAt_const).sub
      (contDiffAt_const.mul contDiffAt_fst)
  have hv0 : V 0 = 0 := by simp [V,radialW_boundary hc hc1]
  have hvd : HasFDerivAt V (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have hr := (radialW_derivative (Real.artanh c+(0:ℝ × ℝ).1)).comp_hasFDerivAt (0:ℝ × ℝ)
      ((hasFDerivAt_const (𝕜 := ℝ) (Real.artanh c) 0).add (hasFDerivAt_fst (𝕜 := ℝ) (p := 0)))
    have hh := (hr.sub (hasFDerivAt_const (𝕜 := ℝ) c 0)).sub
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0:ℝ × ℝ))).const_mul (1-c^2))
    have hz : (1-radialW (Real.artanh c+(0:ℝ × ℝ).1)^2) •
        (0+ContinuousLinearMap.fst ℝ ℝ ℝ) - 0 -
          (1-c^2) • ContinuousLinearMap.fst ℝ ℝ ℝ = 0 := by simp [radialW_boundary hc hc1]
    rw [hz] at hh
    convert hh using 1
    funext q
    rfl
  have hs : ContDiffAt ℝ ∞ smoothLogarithmicPoleCorrection 0 := by
    simpa only [show ((0,0):ℝ × ℝ) = 0 from rfl] using
      smoothLogarithmicPoleCorrection_contDiffAt_zero.of_le (by simp)
  have hsd : HasFDerivAt smoothLogarithmicPoleCorrection (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    simpa only [show ((0,0):ℝ × ℝ) = 0 from rfl] using smoothLogarithmicPoleCorrection_hasFDerivAt_zero
  have hcore : boundaryPoleNativeSmoothCore c = fun q => smoothLogarithmicPoleCorrection q+K*V q := by
    funext q
    rfl
  rw [hcore]
  refine ⟨hs.add (contDiffAt_const.mul hv),?_,?_⟩
  · have hz : smoothLogarithmicPoleCorrection 0 = 0 := by
      simpa only [show ((0,0):ℝ × ℝ) = 0 from rfl] using smoothLogarithmicPoleCorrection_zero
    simp [hv0,hz]
  · have hh := hsd.add (hvd.const_mul K)
    convert hh.fderiv using 1 <;> simp

/-- The exact native remainder in the boundary-pole first-jet identity,
with all logarithmic terms and both literal Fourier series retained. -/
def boundaryPoleNativeFirstJetRemainder (c : ℝ) (q : ℝ × ℝ) : ℝ :=
  let h := q.1
  let φ := q.2
  let W := radialW (Real.artanh c+h)
  let L := Real.log (Real.sqrt (h^2+φ^2))
  let T := boundaryPoleNativeHalfTail 1 q
  let S₀ := boundaryDampedSquareSeries 0 0
  let S := boundaryDampedSquareSeries h φ
  smoothLogarithmicPoleCorrection q +
    (1/(2*criticality c)-S₀)*(W-c-(1-c^2)*h) +
    (c-W)*(h*L+T) + (2*c-W)*(S-S₀-h*L-T) +
    (boundaryPoleCubicSeries c h φ-boundaryPoleCubicSeries c 0 0-
      h*(∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k))

/-- The exact native first-jet remainder has the physical scaled
quadratic-logarithmic bound through order four, with no model substitution. -/
theorem boundaryPoleNativeFirstJetRemainder_actualPhysical_closed_holder
    {c : ℝ} (hc : (1/2:ℝ) ≤ c) (hc1 : c < 1) (θ : ℝ) :
    ∃ g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ,
      ContDiffAt ℝ ∞ (nativeBoundaryPhysicalInverse c θ g) 0 ∧
      nativeBoundaryPhysicalInverse c θ g 0 = 0 ∧
      (∀ᶠ x : ℝ × ℝ in 𝓝 0,
        nativeBoundaryHorizontal c θ (nativeBoundaryPhysicalInverse c θ g x) = x ∧
        (0 ≤ (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 ≤ x.1) ∧
        (0 < (nativeBoundaryPhysicalInverse c θ g x).1 ↔ 0 < x.1)) ∧
      let W := fun z : ℂ => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
      ∀ (k : ℕ), k ≤ 4 → ∀ (α : ℝ), 0 < α → α < 1 →
        PhysicalQuadraticLogHolder k α (fun z => boundaryPoleNativeFirstJetRemainder c (W z)) := by
  dsimp only
  obtain ⟨g,hg,hg0,hgeom⟩ := nativeBoundaryPhysicalInverse_exists (show 0 < c by linarith) hc1 θ
  refine ⟨g,hg,hg0,hgeom,?_⟩
  let W : ℂ → ℝ × ℝ := fun z => nativeBoundaryPhysicalInverse c θ g (z.re,z.im)
  let F : ℝ × ℝ → ℝ := fun q => c-radialW (Real.artanh c+q.1)
  let Q : ℂ → ℝ := fun z => boundaryPoleNativeSmoothCore c (W z)
  let P : ℂ → ℝ := fun z => F (W z)*(boundaryDampedSquareSeries (W z).1 (W z).2-boundaryDampedSquareSeries 0 0)
  let A : ℂ → ℝ := fun z => c*(boundaryDampedSquareSeries (W z).1 (W z).2-
    boundaryDampedSquareSeries 0 0-(W z).1*Real.log (Real.sqrt ((W z).1^2+(W z).2^2))-
      boundaryPoleNativeHalfTail 1 (W z))
  let B : ℂ → ℝ := fun z => boundaryPoleCubicSeries c (W z).1 (W z).2 -
    boundaryPoleCubicSeries c 0 0 -
      (∑' k : ℕ, boundaryPoleCubicRadialModeDerivative c 0 0 k)*(W z).1
  have hW : ContDiffAt ℝ ∞ W 0 := by
    simpa [W,Function.comp_def] using hg.comp (0:ℂ) Complex.equivRealProdCLM.contDiff.contDiffAt
  have hW0 : W 0 = 0 := by simpa [W,show ((0,0):ℝ × ℝ) = 0 from rfl] using hg0
  obtain ⟨hcore,hcore0,hcored⟩ := boundaryPoleNativeSmoothCore_zero_jet (show 0 < c by linarith) hc1
  have hQ : ContDiffAt ℝ ∞ Q 0 := by exact (hW0 ▸ hcore).comp 0 hW
  have hQ0 : Q 0 = 0 := by simp [Q,hW0,hcore0]
  have hQd : fderiv ℝ Q 0 = 0 := by
    have hcd : HasFDerivAt (boundaryPoleNativeSmoothCore c) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (W 0) := by
      rw [hW0,← hcored]
      exact ((hcore.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have hWd : HasFDerivAt W (fderiv ℝ W 0) 0 :=
      ((hW.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).differentiableAt (by norm_num)).hasFDerivAt
    simpa [Q,Function.comp_def] using (hcd.comp 0 hWd).fderiv
  have hF : ContDiffAt ℝ ∞ F 0 := contDiffAt_const.sub
    (radialW_contDiff.contDiffAt.comp 0 (contDiffAt_const.add contDiffAt_fst))
  have hF0 : F 0 = 0 := by simp [F,radialW_boundary (show 0 < c by linarith) hc1]
  intro k hk α hα hα1
  have hQb : PhysicalQuadraticLogHolder k α Q := physicalQuadraticLogHolder_of_smooth_zero_jet Q hQ hQ0 hQd k hα hα1
  have hPb : PhysicalQuadraticLogHolder k α P :=
    boundarySquare_vanishingWeight_fixedPhysical_closed_holder hc hc1 θ g hg hg0 hgeom F hF hF0 k hα hα1
  have hAb : PhysicalQuadraticLogHolder k α A := physicalQuadraticLogHolder_of_quadratic
    (boundarySquareSingularCancellation_weighted_physical_closed_holder hc hc1 θ g hg hg0
      (hgeom.mono (fun _ hx => hx.2.1)) (fun _ => c) contDiffAt_const k hα hα1)
  have hBb : PhysicalQuadraticLogHolder k α B :=
    boundaryPoleCubicSeries_fixedPhysical_nativeRadial_closed_holder hc hc1 θ g hg hg0 hgeom k hk α hα hα1
  have hall := physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add (physicalQuadraticLogHolder_add hQb hPb) hAb) hBb
  have he : Q+P+A+B = (fun z : ℂ => boundaryPoleNativeFirstJetRemainder c (W z)) := by
    funext z
    dsimp [Q,P,A,B,F,boundaryPoleNativeSmoothCore,boundaryPoleNativeFirstJetRemainder]
    ring
  rw [he] at hall
  exact hall


end SteklovLean.Realization.Finite

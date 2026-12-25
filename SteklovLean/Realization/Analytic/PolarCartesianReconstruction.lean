module

public import SteklovLean.Realization.Analytic.HoleCartesianPolarOperator
public import SteklovLean.Realization.Analytic.NeckSmoothDensity

@[expose] public section

/-! A genuine Cartesian scalar reconstructed from quotient-circle polar data.
Choice of a positive-radius representative is immaterial, proved by fibre uniqueness. -/
noncomputable section
namespace Steklov.Realization.Analytic
open Holder Neck
local instance localInstance_e77d7920_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem realPolarPoint_radius_sq (r θ : ℝ) :
    (realPolarPoint r θ).1^2+(realPolarPoint r θ).2^2=r^2 := by
  dsimp only [realPolarPoint]
  linear_combination r^2*(Real.cos_sq_add_sin_sq θ)

theorem realPolarPoint_positive_fibre {r s θ φ : ℝ} (hr : 0<r) (hs : 0<s)
    (he : realPolarPoint r θ=realPolarPoint s φ) :
    r=s ∧ (θ : AddCircle (2*Real.pi))=(φ : AddCircle (2*Real.pi)) := by
  have hsq := congrArg (fun p : ℝ × ℝ => p.1^2+p.2^2) he
  rw [realPolarPoint_radius_sq,realPolarPoint_radius_sq] at hsq
  have hrs := (sq_eq_sq₀ hr.le hs.le).mp hsq
  refine ⟨hrs,?_⟩
  subst s
  apply circle_first_coordinates_injective
  apply Prod.ext
  · change circleCosine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi))=circleCosine (2*Real.pi) 1 (φ : AddCircle (2*Real.pi))
    rw [circleFirstCosine_real,circleFirstCosine_real]
    apply mul_left_cancel₀ hr.ne'
    exact congrArg Prod.fst he
  · change circleSine (2*Real.pi) 1 (θ : AddCircle (2*Real.pi))=circleSine (2*Real.pi) 1 (φ : AddCircle (2*Real.pi))
    rw [circleFirstSine_real,circleFirstSine_real]
    apply mul_left_cancel₀ hr.ne'
    exact congrArg Prod.snd he

def polarScalarCartesian (F : ℝ → AddCircle (2*Real.pi) → ℝ) (z : ℝ × ℝ) : ℝ := by
  classical
  exact if h : ∃ p : ℝ × ℝ, 0<p.1 ∧ realPolarPoint p.1 p.2=z then
    F (Classical.choose h).1 ((Classical.choose h).2 : AddCircle (2*Real.pi)) else 0

theorem polarScalarCartesian_polar (F : ℝ → AddCircle (2*Real.pi) → ℝ)
    {r : ℝ} (hr : 0<r) (θ : ℝ) :
    polarScalarCartesian F (realPolarPoint r θ)=F r (θ : AddCircle (2*Real.pi)) := by
  have hex : ∃ p : ℝ × ℝ, 0<p.1 ∧ realPolarPoint p.1 p.2=realPolarPoint r θ := ⟨(r,θ),hr,rfl⟩
  rw [polarScalarCartesian,dif_pos hex]
  have hspec := Classical.choose_spec hex
  obtain ⟨he,hθ⟩ := realPolarPoint_positive_fibre hspec.1 hr hspec.2
  rw [he,hθ]

theorem holeCartesianPolarValue_reconstruction (F : ℝ → AddCircle (2*Real.pi) → ℝ)
    {r : ℝ} (hr : 0<r) (θ : AddCircle (2*Real.pi)) :
    holeCartesianPolarValue (polarScalarCartesian F) r θ=F r θ := by
  obtain ⟨θ,rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [holeCartesianPolarValue_real,polarScalarCartesian_polar F hr θ]

end Steklov.Realization.Analytic

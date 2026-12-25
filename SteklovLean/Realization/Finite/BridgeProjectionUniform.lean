module

public import SteklovLean.Realization.Finite.BridgeProjectionQuadratic
public import SteklovLean.Realization.Finite.BridgeRadiusUniformQuartic

@[expose] public section

noncomputable section
open Set Filter Asymptotics
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The normalized projection error is a quadratic polynomial in the
bounded height parameter. -/
theorem radiusProjectionParameter_interpolate (u : ℝ) (h : ℝ × ℝ) :
    radiusProjectionParameter u h-h =
      (2*u^2-u) • (radiusProjectionParameter (-1/2) h-h) +
      (1-4*u^2) • (radiusProjectionParameter 0 h-h) +
      (2*u^2+u) • (radiusProjectionParameter (1/2) h-h) := by
  unfold radiusProjectionParameter
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst,Prod.snd] <;> ring

theorem radiusProjectionParameter_fixed_quadratic {u : ℝ} (hu : |u| < 1) :
    (fun h : ℝ × ℝ => ‖radiusProjectionParameter u h-h‖) =O[𝓝 (0,0)]
      (fun h : ℝ × ℝ => ‖h‖^2) := by
  let t := Real.artanh u
  have ht : Real.tanh t = u := Real.tanh_artanh (abs_lt.mp hu)
  have h1 := (normalized_projection_linear_quadratic t (ContinuousLinearMap.fst ℝ ℝ ℝ)).norm_left
  have h2 := (normalized_projection_linear_quadratic t (ContinuousLinearMap.snd ℝ ℝ ℝ)).norm_left
  have hh := h1.add h2
  obtain ⟨K,hK⟩ := Asymptotics.isBigO_iff.mp hh
  refine Asymptotics.isBigO_iff.mpr ⟨K,?_⟩
  filter_upwards [hK] with h hk
  have hnon : 0 ≤ |(physicalRadiusNormalizedCoordinates t h-h).1|+
      |(physicalRadiusNormalizedCoordinates t h-h).2| := by positivity
  have hk' : |(physicalRadiusNormalizedCoordinates t h-h).1|+
      |(physicalRadiusNormalizedCoordinates t h-h).2| ≤ K*‖h‖^2 := by
    have hh : |(physicalRadiusNormalizedCoordinates t h-h).1|+|(physicalRadiusNormalizedCoordinates t h-h).2| ≤
        |(|(physicalRadiusNormalizedCoordinates t h-h).1|+|(physicalRadiusNormalizedCoordinates t h-h).2|)| := le_abs_self _
    apply hh.trans
    simpa [Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub] using hk
  calc
    _ = ‖physicalRadiusNormalizedCoordinates t h-h‖ := by rw [← ht,radiusProjectionParameter_tanh,norm_norm]
    _ ≤ |(physicalRadiusNormalizedCoordinates t h-h).1|+
        |(physicalRadiusNormalizedCoordinates t h-h).2| := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    _ ≤ _ := by simpa using hk'

/-- The true normalized tangent projection differs quadratically from the
identity, with one constant and one neighborhood for all pole heights. -/
theorem physicalRadiusNormalizedCoordinates_uniform_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℝ × ℝ in 𝓝 (0,0), ∀ t : ℝ,
      ‖physicalRadiusNormalizedCoordinates t h-h‖ ≤ C*‖h‖^2 := by
  have h0 := (radiusProjectionParameter_fixed_quadratic (u := (-1/2)) (by norm_num)).norm_left
  have h1 := (radiusProjectionParameter_fixed_quadratic (u := 0) (by norm_num)).norm_left
  have h2 := (radiusProjectionParameter_fixed_quadratic (u := (1/2)) (by norm_num)).norm_left
  have hsum := (h0.add h1).add h2
  obtain ⟨B,hB⟩ := Asymptotics.isBigO_iff.mp hsum
  let C := 5*(|B|+1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hB] with h hh t
  let u := Real.tanh t
  have hu : |u| ≤ 1 := (Real.abs_tanh_lt_one t).le
  have hu2 : u^2 ≤ 1 := by nlinarith [sq_abs u,abs_nonneg u]
  have hA : |2*u^2-u| ≤ 5 := abs_le.mpr ⟨by nlinarith [abs_le.mp hu],by nlinarith [abs_le.mp hu]⟩
  have hB' : |1-4*u^2| ≤ 5 := abs_le.mpr ⟨by nlinarith [sq_nonneg u],by nlinarith [sq_nonneg u]⟩
  have hD : |2*u^2+u| ≤ 5 := abs_le.mpr ⟨by nlinarith [abs_le.mp hu],by nlinarith [abs_le.mp hu]⟩
  let E₀ := radiusProjectionParameter (-1/2) h-h
  let E₁ := radiusProjectionParameter 0 h-h
  let E₂ := radiusProjectionParameter (1/2) h-h
  have hs : 0 ≤ ‖E₀‖+‖E₁‖+‖E₂‖ := by positivity
  have hh' : ‖E₀‖+‖E₁‖+‖E₂‖ ≤ (|B|+1)*‖h‖^2 := by
    have ht' : ‖E₀‖+‖E₁‖+‖E₂‖ ≤ B*‖h‖^2 := by
      apply (le_abs_self (‖E₀‖+‖E₁‖+‖E₂‖)).trans
      simpa [E₀,E₁,E₂,Real.norm_eq_abs] using hh
    exact ht'.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) (sq_nonneg _))
  rw [← radiusProjectionParameter_tanh]
  change ‖radiusProjectionParameter u h-h‖ ≤ _
  rw [radiusProjectionParameter_interpolate]
  calc
    _ ≤ ‖(2*u^2-u) • E₀‖+‖(1-4*u^2) • E₁‖+‖(2*u^2+u) • E₂‖ := by
      change ‖(2*u^2-u) • E₀+(1-4*u^2) • E₁+(2*u^2+u) • E₂‖ ≤ _
      calc
        _ ≤ ‖(2*u^2-u) • E₀+(1-4*u^2) • E₁‖+‖(2*u^2+u) • E₂‖ := norm_add_le _ _
        _ ≤ _ := by
          have he := norm_add_le ((2*u^2-u) • E₀) ((1-4*u^2) • E₁)
          linarith
    _ ≤ 5*(‖E₀‖+‖E₁‖+‖E₂‖) := by
      simp only [norm_smul,Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hA (norm_nonneg E₀),
        mul_le_mul_of_nonneg_right hB' (norm_nonneg E₁),
        mul_le_mul_of_nonneg_right hD (norm_nonneg E₂)]
    _ ≤ C*‖h‖^2 := by dsimp [C]; nlinarith

end SteklovLean.Realization.Finite.BridgeScale



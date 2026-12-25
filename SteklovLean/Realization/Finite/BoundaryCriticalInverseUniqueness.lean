module

public import SteklovLean.Realization.Finite.BoundaryCriticalUniformJets
public import SteklovLean.Realization.Finite.ScaledHolderAlgebra
public import SteklovLean.Realization.Finite.ScaledHolderAnnulusMeanValue

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- The genuine horizontal chart is injective on one common source ball
for every critical-branch parameter and marked boundary angle. -/
theorem criticalBranch_native_horizontal_uniform_injective :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      Set.InjOn (nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal)
        (Metric.ball (0:ℝ × ℝ) ε) := by
  obtain ⟨ε,hε,hdisp⟩ := criticalBranch_native_normalized_displacement 0
  refine ⟨ε,hε,?_⟩
  intro d hd hdhalf φ u hu v hv he
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  have hLip : LipschitzOnWith (1/2:ℝ≥0) D (Metric.ball 0 ε) := (hdisp d hd hdhalf φ).2.1
  have hd : u-v = -(D u-D v) := by
    change H u = H v at he
    dsimp [D]
    rw [he]
    abel
  have hn : ‖u-v‖ = ‖D u-D v‖ := by rw [hd,norm_neg]
  have hl := hLip.dist_le_mul u hu v hv
  have hl' : ‖D u-D v‖ ≤ (1/2:ℝ)*‖u-v‖ := by simpa [dist_eq_norm] using hl
  have hz : ‖u-v‖ = 0 := by nlinarith [norm_nonneg (u-v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Any two genuine right inverses with a common uniform linear radius
bound coincide on a single parameter-independent physical ball. -/
theorem criticalBranch_physical_rightInverses_uniform_unique {K : ℝ} (hK : 0 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ x u v : ℝ × ℝ, ‖x‖ < δ → ‖u‖ ≤ K*‖x‖ → ‖v‖ ≤ K*‖x‖ →
      nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal u = x →
      nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal v = x → u = v := by
  obtain ⟨ε,hε,hinj⟩ := criticalBranch_native_horizontal_uniform_injective
  refine ⟨ε/(K+1),by positivity,?_⟩
  intro d hd hdhalf φ x u v hx hu hv hux hvx
  have hsmall : (K+1)*‖x‖ < ε := by simpa [mul_comm] using (lt_div_iff₀ (by positivity : 0 < K+1)).mp hx
  have hu' : u ∈ Metric.ball (0:ℝ × ℝ) ε := by
    simpa [Metric.mem_ball,dist_zero_right] using (show ‖u‖ < ε by nlinarith [norm_nonneg x])
  have hv' : v ∈ Metric.ball (0:ℝ × ℝ) ε := by
    simpa [Metric.mem_ball,dist_zero_right] using (show ‖v‖ < ε by nlinarith [norm_nonneg x])
  exact hinj d hd hdhalf φ hu' hv' (hux.trans hvx.symm)


/-- On small closed physical half-annuli, Hölder membership and the exact
scaled norm are independent of the choice of controlled right inverse. -/
theorem criticalBranch_inverseChoice_halfAnnulus_holder {K : ℝ} (hK : 0 ≤ K)
    (k : ℕ) (α : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∀ W₁ W₂ : (ℝ × ℝ) → (ℝ × ℝ),
      (∀ z ∈ complexHalfAnnulus ρ (2*ρ),
        nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal (W₁ (z.re,z.im)) = (z.re,z.im) ∧
        ‖W₁ (z.re,z.im)‖ ≤ K*‖(z.re,z.im)‖) →
      (∀ z ∈ complexHalfAnnulus ρ (2*ρ),
        nativeBoundaryHorizontal (realizationCriticalParameter d) φ.toReal (W₂ (z.re,z.im)) = (z.re,z.im) ∧
        ‖W₂ (z.re,z.im)‖ ≤ K*‖(z.re,z.im)‖) →
      ∀ F : ℂ → (ℝ × ℝ) → ℝ,
        (MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => F z (W₁ (z.re,z.im))) ↔
          MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => F z (W₂ (z.re,z.im)))) ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => F z (W₁ (z.re,z.im))) =
          scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => F z (W₂ (z.re,z.im))) := by
  obtain ⟨ε,hε,hunique⟩ := criticalBranch_physical_rightInverses_uniform_unique hK
  refine ⟨ε/3,by positivity,?_⟩
  intro d hd hdhalf φ ρ hρ hρδ W₁ W₂ hW₁ hW₂ F
  let S := complexHalfAnnulus ρ (2*ρ)
  have heq : EqOn (fun z : ℂ => F z (W₁ (z.re,z.im))) (fun z : ℂ => F z (W₂ (z.re,z.im))) S := by
    intro z hz
    have hpair : ‖(z.re,z.im)‖ ≤ ‖z‖ := by
      simpa [Prod.norm_def,Real.norm_eq_abs] using
        (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
    have hx : ‖(z.re,z.im)‖ < ε := by linarith [hz.1.2]
    have h₁ := hW₁ z hz
    have h₂ := hW₂ z hz
    have hw := hunique d hd hdhalf φ (z.re,z.im) _ _ hx h₁.2 h₂.2 h₁.1 h₂.1
    exact congrArg (F z) hw
  constructor
  · constructor <;> intro hh
    · exact hh.congr heq
    · exact hh.congr heq.symm
  · exact congrArg ENNReal.toReal (eScaledHolderNorm_congr S k α ρ heq)


end SteklovLean.Realization.Finite

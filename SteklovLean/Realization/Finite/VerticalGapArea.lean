module

public import SteklovLean.Realization.Finite.BoundaryCubicPhysicalCoefficient
public import SteklovLean.Realization.Finite.ComplexHalfAnnulusProduct
public import SteklovLean.Realization.Finite.GraphEquationDivergence

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- The graph area factor in (linmodels) has a quadratic defect on
one-sided closed annuli for every smooth horizontal base graph. -/
theorem heightGraphAreaDensity_sub_one_halfAnnulus {B : ℂ → ℝ}
    (hB : ContDiffAt ℝ ∞ B 0) (h0 : fderiv ℝ B 0 = 0)
    (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r < ε →
      let S := complexHalfAnnulus r (2*r)
      let Q := fun z => heightGraphAreaDensity B z - 1
      MemScaledHolder S k α r Q ∧ scaledHolderNorm S k α r Q ≤ C*r^2 := by
  let Q := fun z => heightGraphAreaDensity B z - 1
  have hd (u : ℂ) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ B z u) 0 :=
    (hB.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hQ : ContDiffAt ℝ ∞ Q 0 := by
    exact (((contDiffAt_const.add ((hd 1).pow 2)).add ((hd Complex.I).pow 2)).sqrt
      (by simp [h0])).sub contDiffAt_const
  have hz : Q 0 = 0 := by simp [Q,heightGraphAreaDensity,h0]
  have hd2 (u : ℂ) : HasFDerivAt (fun z => (fderiv ℝ B z u)^2) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have h := ((hd u).differentiableAt (by simp)).hasFDerivAt
    simpa [pow_two,h0,Pi.mul_def] using h.mul h
  have hq : fderiv ℝ Q 0 = 0 := by
    have h := ((((hasFDerivAt_const (1:ℝ) (0:ℂ) (𝕜 := ℝ)).add (hd2 1)).add
      (hd2 Complex.I)).sqrt (by simp [h0,Pi.add_apply])).sub_const 1
    simpa [Q,heightGraphAreaDensity,Pi.add_def] using h.fderiv
  have h := smoothGerm_centered_closed_halfAnnulus_holder Q hQ k hα hα1
  rw [show centeredAffineRemainder Q = Q by funext z; simp [centeredAffineRemainder,hz,hq]] at h
  exact h


/-- Insert the area factor while retaining exactly the same leading
terms. The scale loss for the leading terms and for the unweighted
remainder can be chosen independently. -/
theorem halfGap_area_transfer {k : ℕ} {α r A M K : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) (hA : 0 ≤ A) {B v P : ℂ → ℝ}
    (hB : MemScaledHolder (complexHalfAnnulus r (2*r)) k α r
      (fun z => heightGraphAreaDensity B z - 1))
    (hBn : scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r
      (fun z => heightGraphAreaDensity B z - 1) ≤ A*r^2)
    (hP : MemScaledHolder (complexHalfAnnulus r (2*r)) k α r P)
    (hPn : scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r P ≤ M)
    (hv : MemScaledHolder (complexHalfAnnulus r (2*r)) k α r (fun z => v z-P z))
    (hvn : scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (fun z => v z-P z) ≤ K*r^2) :
    let S := complexHalfAnnulus r (2*r)
    let Q := fun z => heightGraphAreaDensity B z*v z-P z
    MemScaledHolder S k α r Q ∧ scaledHolderNorm S k α r Q ≤
      (K+2^(2*(k+1))*(chartProductConstant k : ℝ)*A*(K+M))*r^2 := by
  intro S Q
  have hu := complexHalfAnnulus_uniqueDiffOn hr (by linarith : r < 2*r)
  have hsum : (fun z => v z-P z+P z) = v := by funext z; ring
  have hw : MemScaledHolder S k α r v := hsum ▸
    (show MemScaledHolder S k α r (fun z => v z-P z+P z) from hv.add hP hu)
  have hn := scaledHolderNorm_add_le hu hv hP
  rw [hsum] at hn
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left
    ((scaledHolderNorm_nonneg _ _ _ _ _).trans hvn) (by positivity)
  have hn' : scaledHolderNorm S k α r v ≤ K+M := hn.trans (add_le_add
    (hvn.trans (mul_le_of_le_one_right hK (pow_le_one₀ hr.le hr1))) hPn)
  obtain ⟨hm,hprod⟩ := complexHalfAnnulus_scaled_mul hr k hB hw
  have he : (fun z => v z-P z+(heightGraphAreaDensity B z-1)*v z) = Q := by
    funext z; unfold Q; ring
  rw [← he]
  refine ⟨hv.add hm hu,(scaledHolderNorm_add_le hu hv hm).trans ?_⟩
  let T := (2:ℝ)^(2*(k+1))*(chartProductConstant k : ℝ)
  have hT : 0 ≤ T := by unfold T; positivity
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hBn hT) hn'
    (scaledHolderNorm_nonneg _ _ _ _ _) (by positivity)
  apply (add_le_add hvn (hprod.trans hp)).trans
  unfold T
  exact le_of_eq (by ring)

end SteklovLean.Realization.Finite

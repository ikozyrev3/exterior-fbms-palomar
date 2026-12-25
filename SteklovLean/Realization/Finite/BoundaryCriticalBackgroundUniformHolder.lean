module

public import SteklovLean.Realization.Finite.BoundaryCriticalBackgroundPhysicalJets
public import SteklovLean.Realization.Finite.BoundaryCubicSeventhUniformPhysical
public import SteklovLean.Realization.Finite.ClosedHalfDiskUniformHolder

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- The true vertically normalized radial background minus its boundary
value has a uniform quadratic scaled C⁴,α estimate, including the physical
edge, throughout the entire critical branch. -/
theorem criticalBranch_verticalBackground_physical_uniform_holder
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r δ C : ℝ, 0 < r ∧ 0 < δ ∧ 0 < C ∧
      ∀ d : ℝ, 0 < d → d ≤ 1/2 → ∀ φ : Real.Angle,
      let c := realizationCriticalParameter d
      let H := nativeBoundaryHorizontal c φ.toReal
      let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
      let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 r) (c⁻¹ • x)
      let Q : ℂ → ℝ := fun z => nativeBoundaryVerticalDenom c φ.toReal (W (z.re,z.im))*
        upsilon c (Real.artanh c+(W (z.re,z.im)).1)-1
      ∀ ρ : ℝ, 0 < ρ → ρ < δ →
        MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) 4 α ρ Q ∧
        scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) 4 α ρ Q ≤ C*ρ^2 ∧
        ∀ z ∈ complexHalfAnnulus ρ (2*ρ), H (W (z.re,z.im)) = (z.re,z.im) ∧
          ‖W (z.re,z.im)‖ ≤ 4*‖(z.re,z.im)‖ := by
  obtain ⟨r,δ₀,B,hr,hδ₀,hB,hfamily⟩ := criticalBranch_verticalBackground_physical_uniform_jets 5
  let δ := min (δ₀/8) (1/4)
  let C := (5+(1+Real.pi)*(4:ℝ)^(1-α))*((128:ℝ)*B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨r,δ,C,hr,hδ,hC,?_⟩
  intro d hd hdhalf φ
  dsimp only
  let c := realizationCriticalParameter d
  let H := nativeBoundaryHorizontal c φ.toReal
  let D := fun w : ℝ × ℝ => c⁻¹ • H w-w
  let W := fun x : ℝ × ℝ => invFunOn (fun w => w+D w) (Metric.ball 0 r) (c⁻¹ • x)
  let P : ℝ × ℝ → ℝ := fun x => nativeBoundaryVerticalDenom c φ.toReal (W x)*
    upsilon c (Real.artanh c+(W x).1)
  let T : Set (ℝ × ℝ) := Metric.closedBall (0:ℝ × ℝ) δ₀ ∩ {x | 0 ≤ x.1}
  have hf := hfamily d hd hdhalf φ
  change P 0 = 1 ∧ HasFDerivAt P (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 ∧
    (∀ x ∈ Metric.closedBall (0:ℝ × ℝ) δ₀,
      H (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ ContDiffAt ℝ 5 P x ∧ ∀ j ≤ 5, ‖iteratedFDeriv ℝ j P x‖ ≤ B) at hf
  have hTU : UniqueDiffOn ℝ T := nativeClosedHalfDisk_uniqueDiffOn hδ₀
  have h0T : (0:ℝ × ℝ) ∈ T := by simp [T,hδ₀.le]
  have hP : ContDiffOn ℝ 5 P T := fun x hx => (hf.2.2 x hx.1).2.2.1.contDiffWithinAt
  have hL : fderivWithin ℝ P T 0 = 0 := hf.2.1.hasFDerivWithinAt.fderivWithin (hTU 0 h0T)
  have hbound (x : ℝ × ℝ) (hx : x ∈ T) (j : ℕ) (hj : j ≤ 5) :
      ‖iteratedFDerivWithin ℝ j P T x‖ ≤ B := by
    have hp := (hf.2.2 x hx.1).2.2
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hTU (hp.1.of_le (by exact_mod_cast hj)) hx]
    exact hp.2 j hj
  let R : ℝ × ℝ → ℝ := fun x => P x-(P 0+fderivWithin ℝ P T 0 x)
  have hR := closedHalfDisk_centered_weighted_jets hδ₀ hB.le P hP hbound
  change ContDiffOn ℝ 5 R T ∧ ∀ x ∈ T, ‖x‖ ≤ 1 → ∀ j ≤ 5,
    ‖x‖^j*‖iteratedFDerivWithin ℝ j R T x‖ ≤ B*‖x‖^2 at hR
  have heq : R = fun x => P x-1 := by funext x; simp [R,hf.1,hL]
  have hh := closedHalfDisk_weightedJets_complex_holder hδ₀ hB hα hα1 R hR.1 hR.2
  intro ρ hρ hρδ
  have hh' := hh ρ hρ hρδ
  rw [heq] at hh'
  refine ⟨hh'.1,hh'.2,?_⟩
  intro z hz
  have hznorm : ‖(z.re,z.im)‖ ≤ ‖z‖ := by
    simpa [Prod.norm_def,Real.norm_eq_abs] using
      (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
  have hx : (z.re,z.im) ∈ Metric.closedBall (0:ℝ × ℝ) δ₀ := by
    have hδle : δ ≤ δ₀/8 := min_le_left _ _
    have hzle : ‖z‖ ≤ 2*ρ := hz.1.2
    have hnorm : ‖(z.re,z.im)‖ ≤ δ₀ := by linarith
    simpa [Metric.mem_closedBall,dist_zero_right] using hnorm
  exact ⟨(hf.2.2 _ hx).1,(hf.2.2 _ hx).2.1⟩


end SteklovLean.Realization.Finite

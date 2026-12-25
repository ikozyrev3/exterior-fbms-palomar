module

public import SteklovLean.Realization.Finite.BoundaryCubicPhysicalAssembly
public import SteklovLean.Realization.Finite.BoundaryHalfAnnulusJetEstimate
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison
public import SteklovLean.Realization.Finite.SmoothGermScaledHolder

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

/-- The original scaled Hölder norm is an algebra on the closed complex
half-annulus, with the outer radius as its scale. -/
theorem complexHalfAnnulus_scaled_mul_outer {ρ R α : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (k : ℕ) {f g : ℂ → ℝ}
    (hf : MemScaledHolder (complexHalfAnnulus ρ R) k α R f)
    (hg : MemScaledHolder (complexHalfAnnulus ρ R) k α R g) :
    MemScaledHolder (complexHalfAnnulus ρ R) k α R (fun z => f z*g z) ∧
    scaledHolderNorm (complexHalfAnnulus ρ R) k α R (fun z => f z*g z) ≤
      (chartProductConstant k : ℝ)*scaledHolderNorm (complexHalfAnnulus ρ R) k α R f*
        scaledHolderNorm (complexHalfAnnulus ρ R) k α R g := by
  let ψ := complexPlaneIsometry
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := f ∘ ψ.symm
  let G : EuclideanSpace ℝ (Fin 2) → ℝ := g ∘ ψ.symm
  let U : Set (EuclideanSpace ℝ (Fin 2)) := closedHalfAnnulus ρ R
  have hF : MemScaledHolder U k α R F := by
    apply (euclideanHalfAnnulus_memScaledHolder_isometry_iff hρ hρR k α R F).mp
    simpa [F,ψ,Function.comp_def] using hf
  have hG : MemScaledHolder U k α R G := by
    apply (euclideanHalfAnnulus_memScaledHolder_isometry_iff hρ hρR k α R G).mp
    simpa [G,ψ,Function.comp_def] using hg
  have hchart : IsChartDomain U R := Or.inr (Or.inr ⟨ρ,hρ,hρR,Or.inr rfl⟩)
  have hFG : MemScaledHolder U k α R (fun x => F x*G x) := hF.mul_chart hchart hG
  have hprod : MemScaledHolder (complexHalfAnnulus ρ R) k α R (fun z => f z*g z) := by
    have hh := (euclideanHalfAnnulus_memScaledHolder_isometry_iff hρ hρR k α R (fun x => F x*G x)).mpr hFG
    simpa [F,G,ψ,Function.comp_def] using hh
  refine ⟨hprod,?_⟩
  have hbound := scaledHolderNorm_mul_chart_le hchart k hF hG
  have hFn := euclideanHalfAnnulus_scaledHolderNorm_isometry hρ hρR k F hF
  have hGn := euclideanHalfAnnulus_scaledHolderNorm_isometry hρ hρR k G hG
  have hPn := euclideanHalfAnnulus_scaledHolderNorm_isometry hρ hρR k (fun x => F x*G x) hFG
  rw [← hFn,← hGn,← hPn] at hbound
  simpa [F,G,ψ,Function.comp_def] using hbound

/-- Algebra estimate at the paper's inner-radius scale on dyadic closed
complex half-annuli, with a constant depending only on the jet order. -/
theorem complexHalfAnnulus_scaled_mul {r α : ℝ} (hr : 0 < r) (k : ℕ) {f g : ℂ → ℝ}
    (hf : MemScaledHolder (complexHalfAnnulus r (2*r)) k α r f)
    (hg : MemScaledHolder (complexHalfAnnulus r (2*r)) k α r g) :
    MemScaledHolder (complexHalfAnnulus r (2*r)) k α r (fun z => f z*g z) ∧
    scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r (fun z => f z*g z) ≤
      ((2:ℝ)^(2*(k+1)) * (chartProductConstant k : ℝ)) *
        scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f *
        scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r g := by
  have hf2 := hf.change_radius (show 0 < 2*r by positivity)
  have hg2 := hg.change_radius (show 0 < 2*r by positivity)
  obtain ⟨hm,hbound⟩ := complexHalfAnnulus_scaled_mul_outer hr (by linarith : r < 2*r) k hf2 hg2
  have hfR := scaledHolderNorm_radius_le hf (show 0 < 2*r by positivity) (Λ := 2) (by norm_num) (by linarith : 2*r ≤ 2*r)
  have hgR := scaledHolderNorm_radius_le hg (show 0 < 2*r by positivity) (Λ := 2) (by norm_num) (by linarith : 2*r ≤ 2*r)
  have hback := scaledHolderNorm_radius_le hm hr (Λ := 1) (by norm_num) (by linarith : r ≤ 1*(2*r))
  refine ⟨hm.change_radius hr,?_⟩
  have hC : 0 ≤ (chartProductConstant k : ℝ) := by positivity
  have hnormF : 0 ≤ scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f := ENNReal.toReal_nonneg
  have hnormG : 0 ≤ scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r g := ENNReal.toReal_nonneg
  have hprod := mul_le_mul hfR hgR ENNReal.toReal_nonneg (by positivity : 0 ≤ (2:ℝ)^(k+1)*scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f)
  have hscaled := mul_le_mul_of_nonneg_left hprod hC
  calc
    _ ≤ scaledHolderNorm (complexHalfAnnulus r (2*r)) k α (2*r) (fun z => f z*g z) := by simpa using hback
    _ ≤ (chartProductConstant k : ℝ)*scaledHolderNorm (complexHalfAnnulus r (2*r)) k α (2*r) f*
          scaledHolderNorm (complexHalfAnnulus r (2*r)) k α (2*r) g := hbound
    _ ≤ (chartProductConstant k : ℝ)*((2:ℝ)^(k+1)*scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r f)*
          ((2:ℝ)^(k+1)*scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r g) := by nlinarith
    _ = _ := by rw [show 2*(k+1) = (k+1)+(k+1) by omega,pow_add]; ring

/-- A smooth physical germ has uniformly bounded scaled Hölder norms
on all sufficiently small closed dyadic half-annuli. -/
theorem smoothGerm_physical_halfAnnulus_uniform_holder (Q : ℂ → ℝ)
    (hQ : ContDiffAt ℝ ∞ Q 0) (k : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ r : ℝ, 0 < r → r < ε →
      MemScaledHolder (complexHalfAnnulus r (2*r)) k α r Q ∧
      scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r Q ≤ A := by
  obtain ⟨δ,B,hδ,hB,hjets⟩ := smoothGerm_finite_jets_bound Q hQ (k+1)
  let ε := min (δ/3) 1
  let A := ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*B
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨ε,A,lt_min (by positivity) (by norm_num),hA,?_⟩
  intro r hr hre
  have hrδ : 2*r < δ := by have h := hre.trans_le (min_le_left (δ/3) 1); linarith
  have hr1 : r ≤ 1 := (hre.trans_le (min_le_right (δ/3) 1)).le
  let S := complexHalfAnnulus r (2*r)
  have hS : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hr (by linarith)
  have hq (z : ℂ) (hz : z ∈ S) : z ∈ Metric.ball 0 δ := by
    have hh := hz.1.2
    simpa [Metric.mem_ball,dist_zero_right] using (show ‖z‖ < δ by linarith)
  have hsmooth : ContDiffOn ℝ (k+1) Q S := by
    intro z hz
    exact ((hjets z (hq z hz)).1.of_le (by simp)).contDiffWithinAt
  have hbound : ∀ j ≤ k+1, ∀ z ∈ S, r^j*‖iteratedFDerivWithin ℝ j Q S z‖ ≤ B := by
    intro j hj z hz
    have hs := hjets z (hq z hz)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hS (hs.1.of_le (by exact_mod_cast (show j ≤ k+1+1 by omega))) hz]
    exact (mul_le_mul (pow_le_one₀ hr.le hr1) (hs.2 j (by omega)) (norm_nonneg _) (by norm_num)).trans_eq (one_mul B)
  have hh := wide_halfAnnulus_scaled_holder_from_jets (Λ := 2) (by norm_num) hα hα1 hr hB.le hsmooth hbound
  convert hh using 1 <;> norm_num [A]

/-- Multiplying a quadratic-logarithmic physical remainder by a smooth
germ preserves the full scaled Hölder rate on the same closed half-annuli. -/
theorem physicalQuadraticLogHolder_mul_smooth {k : ℕ} {α : ℝ} {P : ℂ → ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hP : PhysicalQuadraticLogHolder k α P)
    (Q : ℂ → ℝ) (hQ : ContDiffAt ℝ ∞ Q 0) :
    PhysicalQuadraticLogHolder k α (fun z => Q z*P z) := by
  obtain ⟨ε,C,hε,hC,hPbound⟩ := hP
  obtain ⟨δ,A,hδ,hA,hQbound⟩ := smoothGerm_physical_halfAnnulus_uniform_holder Q hQ k hα hα1
  let K := (2:ℝ)^(2*(k+1))*(chartProductConstant k : ℝ)*A*C
  have hconst : 0 < (chartProductConstant k : ℝ) := by exact_mod_cast chartProductConstant_pos k
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min ε δ,K,lt_min hε hδ,hK,?_⟩
  intro r hr hre
  obtain ⟨hp,hpb⟩ := hPbound r hr (hre.trans_le (min_le_left _ _))
  obtain ⟨hq,hqb⟩ := hQbound r hr (hre.trans_le (min_le_right _ _))
  obtain ⟨hm,hbound⟩ := complexHalfAnnulus_scaled_mul hr k hq hp
  refine ⟨hm,hbound.trans ?_⟩
  have hnormP : 0 ≤ scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r P := ENNReal.toReal_nonneg
  have hnormQ : 0 ≤ scaledHolderNorm (complexHalfAnnulus r (2*r)) k α r Q := ENNReal.toReal_nonneg
  have hprod := mul_le_mul hqb hpb hnormP (by positivity : 0 ≤ A)
  have hconst : 0 ≤ (2:ℝ)^(2*(k+1))*(chartProductConstant k : ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left hprod hconst
  dsimp [K]
  nlinarith


end SteklovLean.Realization.Finite

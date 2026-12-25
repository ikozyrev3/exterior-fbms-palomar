module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Sym.Card
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Subpath
public import SteklovLean.Realization.Finite.BridgeForceRing
public import SteklovLean.Realization.Finite.ComplexHalfAnnulusProduct
public import SteklovLean.Realization.Finite.PhysicalBlendTrace
public import SteklovLean.Realization.Finite.ScaledHolderOpenRestriction
public import SteklovLean.Realization.Finite.ScaledHolderSmoothBall

@[expose] public section

/-!
# Curvature of radial interpolations on matching annuli

On a full or half ring of radius `R` a radial interpolation between two graphs whose difference has
scaled `C^{4,α}` size `δ` has normalized curvature `R² H` within `C δ` of the curvature of either graph.
The two cutoffs of the pregluing have radii `(R,2R)` and `(3R,4R)`; both annuli lie in the same ring.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

theorem full_mul_outer {ρ R α : ℝ} (hρ : 0 < ρ) (hR : ρ < R) (k : ℕ) {f g : ℂ → ℝ}
    (hf : MemScaledHolder (closedAnnulus ρ R) k α R f)
    (hg : MemScaledHolder (closedAnnulus ρ R) k α R g) :
    MemScaledHolder (closedAnnulus ρ R) k α R (fun z => f z*g z) ∧
    scaledHolderNorm (closedAnnulus ρ R) k α R (fun z => f z*g z) ≤
      (chartProductConstant k : ℝ)*scaledHolderNorm (closedAnnulus ρ R) k α R f*
        scaledHolderNorm (closedAnnulus ρ R) k α R g := by
  let ψ := complexPlaneIsometry
  let U : Set (EuclideanSpace ℝ (Fin 2)) := closedAnnulus ρ R
  have hu : UniqueDiffOn ℝ U := closedAnnulus_uniqueDiffOn hρ hR
  have pre : ψ ⁻¹' U = closedAnnulus ρ R := complexPlaneIsometry_annulus_preimage ρ R
  have back (h : ℂ → ℝ) : (h ∘ ψ.symm) ∘ ψ = h := by ext z; simp
  have mem (h : ℂ → ℝ) : MemScaledHolder (closedAnnulus ρ R) k α R h ↔
      MemScaledHolder U k α R (h ∘ ψ.symm) := by
    have := memScaledHolder_isometry_iff ψ U hu (h ∘ ψ.symm) k α R
    rwa [pre,back] at this
  have nor (h : ℂ → ℝ) (hh : MemScaledHolder U k α R (h ∘ ψ.symm)) :
      scaledHolderNorm (closedAnnulus ρ R) k α R h = scaledHolderNorm U k α R (h ∘ ψ.symm) := by
    have := scaledHolderNorm_isometry ψ U hu (h ∘ ψ.symm) k α R hh
    rwa [pre,back] at this
  have hF := (mem f).mp hf
  have hG := (mem g).mp hg
  have hc : IsChartDomain U R := Or.inr (Or.inr ⟨ρ,hρ,hR,Or.inl rfl⟩)
  have hP : MemScaledHolder U k α R ((fun z => f z*g z) ∘ ψ.symm) := hF.mul_chart hc hG
  refine ⟨(mem _).mpr hP,?_⟩
  rw [nor _ hP,nor f hF,nor g hG]
  exact scaledHolderNorm_mul_chart_le hc k hF hG

/-- The scaled norms on the matching rings are algebra norms, uniformly in the radius. -/
theorem ring_mul (half : Bool) {R α : ℝ} (hR : 0 < R) (k : ℕ) {f g : ℂ → ℝ}
    (hf : MemScaledHolder (matchingRing half R) k α R f)
    (hg : MemScaledHolder (matchingRing half R) k α R g) :
    MemScaledHolder (matchingRing half R) k α R (fun z => f z*g z) ∧
    scaledHolderNorm (matchingRing half R) k α R (fun z => f z*g z) ≤
      ((chartProductConstant k : ℝ)*4^(k+1)*4^(k+1))*
        scaledHolderNorm (matchingRing half R) k α R f*
          scaledHolderNorm (matchingRing half R) k α R g := by
  have h4 : 0 < 4*R := by positivity
  have outer : MemScaledHolder (matchingRing half R) k α (4*R) (fun z => f z*g z) ∧
      scaledHolderNorm (matchingRing half R) k α (4*R) (fun z => f z*g z) ≤
        (chartProductConstant k : ℝ)*scaledHolderNorm (matchingRing half R) k α (4*R) f*
          scaledHolderNorm (matchingRing half R) k α (4*R) g := by
    have hf' := hf.change_radius h4
    have hg' := hg.change_radius h4
    cases half
    · exact full_mul_outer hR (by linarith) k hf' hg'
    · exact complexHalfAnnulus_scaled_mul_outer hR (by linarith) k hf' hg'
  obtain ⟨m,n⟩ := outer
  have b := scaledHolderNorm_radius_le m hR (Λ := 1) le_rfl (by linarith)
  have b₁ := scaledHolderNorm_radius_le hf h4 (Λ := 4) (by norm_num) le_rfl
  have b₂ := scaledHolderNorm_radius_le hg h4 (Λ := 4) (by norm_num) le_rfl
  rw [one_pow,one_mul] at b
  refine ⟨m.change_radius hR,b.trans (n.trans ?_)⟩
  have h₀ := scaledHolderNorm_nonneg (matchingRing half R) k α R f
  have h₁ := scaledHolderNorm_nonneg (matchingRing half R) k α (4*R) g
  calc _ ≤ (chartProductConstant k : ℝ)*(4^(k+1)*scaledHolderNorm (matchingRing half R) k α R f)*
        (4^(k+1)*scaledHolderNorm (matchingRing half R) k α R g) := by gcongr
    _ = _ := by ring

theorem weight_scale {R : ℝ} (hR : 0 < R) (p q : ℝ) (z : ℂ) :
    physicalPregluingWeight (p*R) (q*R) (R • z) = physicalPregluingWeight p q z := by
  have e : ((R*z.re)^2+(R*z.im)^2-(p*R)^2)/((q*R)^2-(p*R)^2) =
      (z.re^2+z.im^2-p^2)/(q^2-p^2) := by
    rw [show (R*z.re)^2+(R*z.im)^2-(p*R)^2 = R^2*(z.re^2+z.im^2-p^2) by ring,
      show (q*R)^2-(p*R)^2 = R^2*(q^2-p^2) by ring]
    exact mul_div_mul_left _ _ (by positivity)
  simp only [physicalPregluingWeight,articlePregluingRadialWeight,articlePregluingRadiusSq,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  rw [e]

/-- The radial cutoffs are uniformly bounded in the scaled norms of the rings. -/
theorem weight_ring (half : Bool) (k : ℕ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (p q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      MemScaledHolder (matchingRing half R) k α R (physicalPregluingWeight (p*R) (q*R)) ∧
      scaledHolderNorm (matchingRing half R) k α R (physicalPregluingWeight (p*R) (q*R)) ≤ C := by
  let w := physicalPregluingWeight p q
  have hu := matching_unique half one_pos
  have sub : matchingRing half 1 ⊆ Metric.ball (0:ℂ) 5 := by
    intro x hx
    have := matching_norm hx
    rw [mem_ball_zero_iff]
    linarith [this.2]
  have m : MemScaledHolder (matchingRing half 1) k α 1 w :=
    memScaledHolder_subset hu Metric.isOpen_ball.uniqueDiffOn sub
      (memScaledHolder_smooth_ball w (physicalPregluingWeight_smooth _ _) 0 5 k (by norm_num)
        ha ha1 one_pos)
  refine ⟨_,scaledHolderNorm_nonneg (matchingRing half 1) k α 1 w,fun R hR => ?_⟩
  have e : (fun x : ℂ => physicalPregluingWeight (p*R) (q*R) (R • x)) = w :=
    funext (weight_scale hR p q)
  have hR' := matching_unique half hR
  have m' : MemScaledHolder (matchingRing half R) k α R (physicalPregluingWeight (p*R) (q*R)) := by
    apply (memScaledHolder_dilation_iff _ hR' _ hR k α).mp
    rw [matching_dilate half hR,e]; exact m
  refine ⟨m',?_⟩
  have n := scaledHolderNorm_dilation _ hR' _ hR k α m'
  rw [matching_dilate half hR,e] at n
  exact n.symm.le


end SteklovLean.Realization.Finite.BridgeTail

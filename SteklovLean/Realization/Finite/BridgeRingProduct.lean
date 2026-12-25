module

public import SteklovLean.Realization.Finite.BridgeLogTail
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1200000

theorem matching_product :
    ∃ C : ℝ, 0 < C ∧ ∀ (half : Bool) (R α : ℝ), 0 < R →
      ∀ f g : ℂ → ℝ, let S := matchingRing half R
      MemScaledHolder S 4 α R f → MemScaledHolder S 4 α R g →
      MemScaledHolder S 4 α R (fun z => f z*g z) ∧
      scaledHolderNorm S 4 α R (fun z => f z*g z) ≤
        C*scaledHolderNorm S 4 α R f*scaledHolderNorm S 4 α R g := by
  let B := ContinuousLinearMap.mul ℝ ℝ
  let K := (chartProductConstant 4 : ℝ)*‖B‖*(4:ℝ)^(3*(4+1:ℕ))
  refine ⟨|K|+1,by positivity,?_⟩
  intro half R α hr f g S hf hg
  let T : Set (EuclideanSpace ℝ (Fin 2)) := if half then closedHalfAnnulus R (4*R) else closedAnnulus R (4*R)
  have hc : IsChartDomain T (4*R) := by
    refine Or.inr (Or.inr ⟨R,hr,by linarith,?_⟩)
    cases half
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hT : complexPlaneIsometry ⁻¹' T = S := by
    cases half
    · exact complexPlaneIsometry_annulus_preimage _ _
    · exact complexPlaneIsometry_halfAnnulus_preimage _ _
  have ht : 0 < 4*R := by positivity
  have hu := hc.uniqueDiffOn ht
  let F := f ∘ complexPlaneIsometry.symm
  let G := g ∘ complexPlaneIsometry.symm
  have hF : F ∘ complexPlaneIsometry = f := by funext x; simp [F]
  have hG : G ∘ complexPlaneIsometry = g := by funext x; simp [G]
  have hm := memScaledHolder_isometry_iff complexPlaneIsometry T hu F 4 α R
  have hn := memScaledHolder_isometry_iff complexPlaneIsometry T hu G 4 α R
  rw [hT,hF] at hm
  rw [hT,hG] at hn
  have hp := memScaledHolder_bilinear_comparable_chart hc ht 4 B (hm.mp hf) (hn.mp hg)
  have hb := scaledHolderNorm_bilinear_comparable_chart_le hc ht (by norm_num : (1:ℝ) ≤ 4)
    (by linarith : R ≤ 4*(4*R)) le_rfl 4 B (hm.mp hf) (hn.mp hg)
  let P := fun x => B (F x) (G x)
  have he : P ∘ complexPlaneIsometry = fun x => f x*g x := by
    funext x
    change (F ∘ complexPlaneIsometry) x * (G ∘ complexPlaneIsometry) x = _
    rw [hF,hG]
  have hp' := (memScaledHolder_isometry_iff complexPlaneIsometry T hu P 4 α R).mpr hp
  have hpN := scaledHolderNorm_isometry complexPlaneIsometry T hu P 4 α R hp
  have hfN := scaledHolderNorm_isometry complexPlaneIsometry T hu F 4 α R (hm.mp hf)
  have hgN := scaledHolderNorm_isometry complexPlaneIsometry T hu G 4 α R (hn.mp hg)
  rw [hT,he] at hp' hpN
  rw [hT,hF] at hfN
  rw [hT,hG] at hgN
  refine ⟨hp',?_⟩
  rw [hpN,hfN,hgN]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show K ≤ |K|+1 by linarith [le_abs_self K])
      (scaledHolderNorm_nonneg _ _ _ _ _)) (scaledHolderNorm_nonneg _ _ _ _ _))


end SteklovLean.Realization.Finite.BridgeScale



module

public import SteklovLean.Realization.Analytic.NeckEuclideanDifferential

@[expose] public section

/-! Identification with the actual Hilbert-space normal projection: the
orthogonal complement of the true Frechet differential range is exactly
the line spanned by the computed unit normal. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Steklov.Realization.Analytic.Neck
open SteklovLean.ImmersionCoordinates (Ambient3)

def euclideanCatenoidTangentImage (a : ℝ) (p : ℝ × ℝ) : Submodule ℝ Ambient3 :=
  LinearMap.range (euclideanCatenoidDifferential a p).toLinearMap

theorem euclideanCatenoidNormal_mem_orthogonal (a : ℝ) (p : ℝ × ℝ) :
    euclideanCatenoidNormal p∈(euclideanCatenoidTangentImage a p)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  rintro _ ⟨v,rfl⟩
  exact inner_euclideanCatenoidNormal_differential a p v

theorem euclideanCatenoidNormal_ne_zero (p : ℝ × ℝ) : euclideanCatenoidNormal p≠0 := by
  intro h
  have hn := inner_euclideanCatenoidNormal_self p
  rw [h,inner_zero_left] at hn
  norm_num at hn

theorem finrank_euclideanCatenoidTangentImage {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    Module.finrank ℝ (euclideanCatenoidTangentImage a p)=2 := by
  have h := LinearMap.finrank_range_of_inj (euclideanCatenoidDifferential_injective ha p)
  simpa only [Module.finrank_prod,Module.finrank_self,one_add_one_eq_two] using! h

theorem euclideanCatenoid_normal_line {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) :
    (euclideanCatenoidTangentImage a p)ᗮ=Submodule.span ℝ {euclideanCatenoidNormal p} := by
  have hle : Submodule.span ℝ {euclideanCatenoidNormal p}≤(euclideanCatenoidTangentImage a p)ᗮ := by
    apply Submodule.span_le.mpr
    intro x hx
    have he : x=euclideanCatenoidNormal p := Set.mem_singleton_iff.mp hx
    rw [he]
    exact euclideanCatenoidNormal_mem_orthogonal a p
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  rw [finrank_span_singleton (euclideanCatenoidNormal_ne_zero p)]
  have h := Submodule.finrank_add_finrank_orthogonal (euclideanCatenoidTangentImage a p)
  rw [finrank_euclideanCatenoidTangentImage ha] at h
  have hdim : Module.finrank ℝ Ambient3=3 := by simp [Ambient3]
  rw [hdim] at h
  omega

def euclideanCatenoidNormalProjection (a : ℝ) (p : ℝ × ℝ) : Ambient3 →L[ℝ] Ambient3 :=
  (euclideanCatenoidTangentImage a p)ᗮ.starProjection

theorem euclideanCatenoidNormalProjection_apply {a : ℝ} (ha : 0<a) (p : ℝ × ℝ) (w : Ambient3) :
    euclideanCatenoidNormalProjection a p w=⟪euclideanCatenoidNormal p,w⟫ • euclideanCatenoidNormal p := by
  have he := congrArg (fun K : Submodule ℝ Ambient3 => K.starProjection w) (euclideanCatenoid_normal_line ha p)
  have hn : ‖euclideanCatenoidNormal p‖^2=1 := by
    rw [← real_inner_self_eq_norm_sq,inner_euclideanCatenoidNormal_self]
  calc
    _ = (Submodule.span ℝ {euclideanCatenoidNormal p}).starProjection w := he
    _ = (⟪euclideanCatenoidNormal p,w⟫/‖euclideanCatenoidNormal p‖^2) • euclideanCatenoidNormal p :=
      Submodule.starProjection_singleton ℝ w
    _ = _ := by rw [hn,div_one]

end Steklov.Realization.Analytic.Neck

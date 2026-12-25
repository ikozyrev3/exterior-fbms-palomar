module

public import SteklovLean.Realization.Analytic.Statement.Challenge
public import SteklovLean.Realization.Assembly.SurfaceDerivative
public import SteklovLean.Realization.Finite.DoublingAuxiliaryGraph

@[expose] public section

/-! # The surface as an exterior free-boundary minimal surface in the sense of the model statement

`S` is a closed set in the exterior of the ball with smooth patches. The inclusion of `S` is the immersion of the model statement
`RealizationChallenge.MainSurfaceWitness`; its fields on the boundary, the normal and the mean curvature are derived here. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph

local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)

variable {S : Set E3} (P : (X : ↥S) → SmoothPatch S X)

/-- The inclusion of the surface as an immersion of the model statement. -/
def surfaceImmersion : letI := surfaceCharts P; haveI := surface_isManifold P; RealizationChallenge.SurfaceImmersion ↥S :=
  letI := surfaceCharts P
  haveI := surface_isManifold P
  ⟨Subtype.val,surface_immersion P (by simp)⟩

theorem surface_exterior (cl : IsClosed S) (ext : S ⊆ {X | 1 ≤ ‖X‖}) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    RealizationChallenge.ExteriorImmersionData (surfaceImmersion P) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  refine ⟨fun p => ext p.2,?_,Subtype.val_injective,fun p => (surface_boundary P p).symm⟩
  refine IsClosedEmbedding.isProperMap ?_
  refine IsClosedEmbedding.of_comp (g := Subtype.val) IsEmbedding.subtypeVal ?_
  exact cl.isClosedEmbedding_subtypeVal

/-- A vector orthogonal to a unit normal of a plane lies in the plane. -/
theorem mem_range_of_orthogonal {L : E2 →L[ℝ] E3} (inj : Injective L) {N w : E3} (hN : ‖N‖ = 1) (hL : ∀ v, ⟪N,L v⟫ = 0)
    (hw : ⟪N,w⟫ = 0) : ∃ v, L v = w := by
  have n₀ : N ≠ 0 := by intro h; rw [h,norm_zero] at hN; norm_num at hN
  have : Fact (Module.finrank ℝ E3 = 2+1) := ⟨by simp⟩
  have le : LinearMap.range L.toLinearMap ≤ (ℝ ∙ N)ᗮ := by
    rintro _ ⟨v,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hL v)
  have eq := Submodule.eq_of_le_of_finrank_eq le (by
    rw [LinearMap.finrank_range_of_inj inj,Submodule.finrank_orthogonal_span_singleton (n := 2) n₀]
    simp)
  have m : w ∈ (ℝ ∙ N)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw
  rw [← eq] at m
  exact m

theorem patch_orthogonal (X : ↥S) {N : E3} (hN : normalAt S X N) (v : E2) : ⟪N,fderiv ℝ (P X).F ((P X).G X) v⟫ = 0 := by
  have c : planeCoord (P X).centre = (P X).G X := planeCoord.apply_symm_apply _
  have h := (P X).surfaceChart X.2
  have a := h.orthogonal (N := N) (by rw [(P X).param_centre X.2]; exact hN) (planeCoord.symm v)
  rw [(P X).fderiv_param (by rw [c]; exact (centre_mem P X).1),c] at a
  change ⟪N,fderiv ℝ (P X).F ((P X).G X) (planeCoord (planeCoord.symm v))⟫ = 0 at a
  rwa [planeCoord.apply_symm_apply] at a

/-- The tangent vectors of the model statement. -/
theorem surface_chartTangent (X : ↥S) (v : E2) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    RealizationChallenge.chartTangent (surfaceImmersion P) X v = fderiv ℝ (P X).F ((P X).G X) v := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  obtain ⟨o,r⟩ := centre_mem P X
  change fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) X X) v = _
  rw [chart_centre P X,chart_fderiv P X o r]

/-- **The unit normal.** -/
theorem surface_normal (h : ∃ ν, unitNormalOn S ν) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    ∃ N : ↥S → RealizationChallenge.Space, Continuous N ∧ (∀ p, ‖N p‖ = 1) ∧
      ∀ p v, inner ℝ (N p) (RealizationChallenge.chartTangent (surfaceImmersion P) p v) = 0 := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  obtain ⟨ν,hν⟩ := h
  refine ⟨fun X => ν X,continuousOn_iff_continuous_domRestrict.mp hν.1,fun X => (hν.2 X X.2).1,fun X v => ?_⟩
  rw [surface_chartTangent]
  exact patch_orthogonal P X (hν.2 X X.2).2 v

/-- The numerator of the mean curvature is tangent where the mean curvature of the set vanishes, also at the boundary. -/
theorem numerator_tangent (X : ↥S) (h : ∃ N, ‖N‖ = 1 ∧ normalAt S X N ∧ curvatureAt S N X 0) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    RealizationChallenge.meanCurvatureNumerator (surfaceImmersion P) X ∈
      Submodule.span ℝ {RealizationChallenge.chartTangent (surfaceImmersion P) X (WithLp.toLp 2 ![(1:ℝ),0]),
        RealizationChallenge.chartTangent (surfaceImmersion P) X (WithLp.toLp 2 ![0,(1:ℝ)])} := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  obtain ⟨N,n₁,n₂,n₃⟩ := h
  have c : planeCoord (P X).centre = (P X).G X := planeCoord.apply_symm_apply _
  have ch := (P X).surfaceChart X.2
  have tr : secondTrace N (P X).param (P X).centre = 0 :=
    curvatureAt_unique n₂ ⟨_,_,_,ch,(P X).param_centre X.2,rfl⟩ n₃
  have dp (v : ℝ × ℝ) : fderiv ℝ (P X).param (P X).centre v = fderiv ℝ (P X).F ((P X).G X) (planeCoord v) := by
    rw [(P X).fderiv_param (by rw [c]; exact (centre_mem P X).1),c]
    rfl
  let f := fderiv ℝ (P X).F ((P X).G X)
  let e₁ : E2 := WithLp.toLp 2 ![(1:ℝ),0]
  let e₂ : E2 := WithLp.toLp 2 ![0,(1:ℝ)]
  let q := fun a b : E2 => fderiv ℝ (fderiv ℝ (P X).F) ((P X).G X) b a
  have num : RealizationChallenge.meanCurvatureNumerator (surfaceImmersion P) X =
      ⟪f e₂,f e₂⟫ • q e₁ e₁-⟪f e₁,f e₂⟫ • (q e₁ e₂+q e₂ e₁)+⟪f e₁,f e₁⟫ • q e₂ e₂ := by
    have hq (a b : E2) : fderivWithin ℝ (fun y => fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm)
        (range (𝓡∂ 2)) y a) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) X X) b = q a b := by
      rw [chart_centre P X]
      exact chart_fderiv2 P X a b
    unfold RealizationChallenge.meanCurvatureNumerator
    simp only [surface_chartTangent]
    change ⟪f e₂,f e₂⟫ • fderivWithin ℝ (fun y => fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm)
        (range (𝓡∂ 2)) y e₁) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) X X) e₁-⟪f e₁,f e₂⟫ •
        (fderivWithin ℝ (fun y => fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm)
        (range (𝓡∂ 2)) y e₁) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) X X) e₂+
        fderivWithin ℝ (fun y => fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm)
        (range (𝓡∂ 2)) y e₂) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) X X) e₁)+⟪f e₁,f e₁⟫ •
        fderivWithin ℝ (fun y => fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm)
        (range (𝓡∂ 2)) y e₂) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) X X) e₂ = _
    rw [hq,hq,hq,hq]
  have sym : q e₁ e₂ = q e₂ e₁ :=
    (((P X).smoothAt (centre_mem P X).1).isSymmSndFDerivAt (by simp)) e₂ e₁
  have gram := gram_ne_zero ch.inj
  have tr' := tr
  unfold secondTrace traceForm at tr'
  rw [div_eq_zero_iff] at tr'
  replace tr' := tr'.resolve_right gram
  simp only [dp,(P X).fderiv2_param X.2,planeCoord_e₁,planeCoord_e₂] at tr'
  change ⟪f e₂,f e₂⟫*⟪N,q e₁ e₁⟫+⟪f e₁,f e₁⟫*⟪N,q e₂ e₂⟫-2*⟪f e₁,f e₂⟫*⟪N,q e₂ e₁⟫ = 0 at tr'
  obtain ⟨v,hv⟩ := mem_range_of_orthogonal ((P X).injective_fderiv X.2) n₁ (patch_orthogonal P X n₂)
    (w := RealizationChallenge.meanCurvatureNumerator (surfaceImmersion P) X) (by
      rw [num,sym,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,inner_add_right]
      linear_combination tr')
  rw [← hv,surface_chartTangent,surface_chartTangent,Submodule.mem_span_pair]
  refine ⟨v 0,v 1,?_⟩
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  ext i
  fin_cases i <;> simp

/-- **Minimality** from the vanishing of the mean curvature of the set. -/
theorem surface_minimal (h : ∀ X ∈ S, ‖X‖ ≠ 1 → ∃ N, ‖N‖ = 1 ∧ normalAt S X N ∧ curvatureAt S N X 0) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    RealizationChallenge.IsMinimal (surfaceImmersion P) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  exact fun X hX => numerator_tangent P X (h X X.2 fun e => hX ((surface_boundary P X).mpr e))

/-- **The free boundary condition** of the model statement. -/
theorem surface_freeBoundary (ext : S ⊆ {X | 1 ≤ ‖X‖}) (fb : freeBoundary S) (X : ↥S) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    (𝓡∂ 2).IsBoundaryPoint X → Nonempty (RealizationChallenge.ExteriorFreeBoundaryPointData (surfaceImmersion P) X) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  intro bd
  have sph : ‖X.val‖ = 1 := (surface_boundary P X).mp bd
  have b := (P X).back X ⟨X.2,(P X).mem⟩
  have c : planeCoord (P X).centre = (P X).G X := planeCoord.apply_symm_apply _
  have ch := (P X).surfaceChart X.2
  obtain ⟨-,cn₁,cn₂⟩ := chart_normal ch.smooth ch.inj
  let n := unitCross (fderiv ℝ (P X).param (P X).centre)
  have nN : normalAt S X n := by
    have := ch.normal cn₂.self_of_nhds
    rwa [(P X).param_centre X.2] at this
  obtain ⟨v,hv⟩ := mem_range_of_orthogonal ((P X).injective_fderiv X.2) cn₁.self_of_nhds (patch_orthogonal P X nN) (w := X.val)
    (by rw [real_inner_comm]; exact fb X X.2 sph n nN)
  let x₀ := (P X).G X
  have dF : HasFDerivAt (P X).F (fderiv ℝ (P X).F x₀) x₀ := (((P X).smoothAt b.1).differentiableAt (by simp)).hasFDerivAt
  have curve (t : ℝ) : HasDerivAt (fun s : ℝ => (P X).F (x₀+s • (t • v))) (t • X.val) 0 := by
    have l : HasDerivAt (fun s : ℝ => x₀+s • (t • v)) (t • v) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (t • v)).const_add x₀
    have dF' : HasFDerivAt (P X).F (fderiv ℝ (P X).F x₀) (x₀+(0:ℝ) • (t • v)) := by simpa using dF
    have := dF'.comp_hasDerivAt (0:ℝ) l
    rwa [map_smul,hv] at this
  have inO (w : E2) : ∀ᶠ s : ℝ in 𝓝 0, x₀+s • w ∈ (P X).O := by
    have : Continuous fun s : ℝ => x₀+s • w := by fun_prop
    exact this.continuousAt.eventually ((P X).openO.mem_nhds (by simpa using b.1))
  have x00 : x₀ 0 = 0 := by
    refine ((P X).rim x₀ b.1 b.2.1).mpr ?_
    rw [b.2.2]
    exact sph
  have v0 : 0 ≤ v 0 := by
    by_contra neg
    push Not at neg
    have d := (curve (-1)).norm_sq
    have f0 : (P X).F (x₀+(0:ℝ) • ((-1:ℝ) • v)) = X := by simpa using b.2.2
    rw [f0,real_inner_smul_right,real_inner_self_eq_norm_sq,sph] at d
    have dw := d.hasDerivWithinAt (s := Ici 0)
    have mn : IsLocalMinOn (fun s : ℝ => ‖(P X).F (x₀+s • ((-1:ℝ) • v))‖^2) (Ici 0) 0 := by
      filter_upwards [(inO ((-1:ℝ) • v)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h₁ h₂
      have p : 0 ≤ (x₀+s • ((-1:ℝ) • v)) 0 := by
        change 0 ≤ x₀ 0+s*(-1*v 0)
        rw [x00]
        have : (0:ℝ) ≤ s := h₂
        nlinarith
      have e : 1 ≤ ‖(P X).F (x₀+s • ((-1:ℝ) • v))‖ := ext ((P X).maps _ h₁ p).1
      rw [f0,sph]
      nlinarith
    have one : (1:ℝ) ∈ posTangentConeAt (Ici (0:ℝ)) 0 := by
      rw [one_mem_posTangentConeAt_iff_frequently]
      apply Eventually.frequently
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mem_Ici.mpr (mem_Ioi.mp hx).le
    have := mn.hasFDerivWithinAt_nonneg dw.hasFDerivWithinAt one
    simp at this
    norm_num at this
  let γ : ℝ → ↥S := fun s => (P X).lift X (x₀+s • v)
  have γv : ∀ᶠ s : ℝ in 𝓝[Ici 0] 0, (γ s).val = (P X).F (x₀+s • v) := by
    filter_upwards [(inO v).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s h₁ h₂
    refine (P X).lift_val X ((P X).maps _ h₁ ?_).1
    change 0 ≤ x₀ 0+s*v 0
    rw [x00,zero_add]
    exact mul_nonneg h₂ v0
  have γ0 : γ 0 = X := by
    refine Subtype.ext ((γv.self_of_nhdsWithin (mem_Ici.mpr le_rfl)).trans ?_)
    rw [zero_smul,add_zero]
    exact b.2.2
  have dv : mvfderiv (𝓡∂ 2) (Subtype.val : ↥S → E3) X (-v) = -X.val := by
    rw [chart_mvfderiv P X (-v),map_neg,hv]
  refine ⟨⟨bd,sph,-v,?_,?_,γ,γ0,?_,?_⟩⟩
  · change ‖mvfderiv (𝓡∂ 2) (Subtype.val : ↥S → E3) X (-v)‖ = 1
    rw [dv,norm_neg,sph]
  · intro w hw
    change ⟪mvfderiv (𝓡∂ 2) (Subtype.val : ↥S → E3) X (-v),w⟫ = 0
    rw [dv,inner_neg_left,neg_eq_zero]
    exact hw
  · change HasDerivWithinAt (fun s => (γ s).val) (-(mvfderiv (𝓡∂ 2) (Subtype.val : ↥S → E3) X (-v))) (Ici 0) 0
    rw [dv,neg_neg]
    have d := (curve 1).hasDerivWithinAt (s := Ici 0)
    simp only [one_smul] at d
    exact d.congr_of_eventuallyEq γv (γv.self_of_nhdsWithin (mem_Ici.mpr le_rfl))
  · refine Eventually.of_forall fun s => ?_
    change ‖(γ 0).val‖^2 ≤ ‖(γ s).val‖^2
    rw [γ0,sph]
    have : 1 ≤ ‖(γ s).val‖ := ext (γ s).2
    nlinarith


end SteklovLean.Realization.Assembly

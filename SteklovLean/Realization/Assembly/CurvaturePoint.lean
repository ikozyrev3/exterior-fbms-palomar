module

public import SteklovLean.Realization.Assembly.ArticleSurface
public import SteklovLean.Realization.Assembly.DensityChange
public import SteklovLean.Realization.Finite.NormalLineCurvature

@[expose] public section

/-! # The square of the second fundamental form in a patch

The invariant `|A|²` of the compactification theory, multiplied by the area density of a patch, is the density `curvatureDensity` of
the patch. -/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology Filter Metric Function Manifold
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "Plane" => ℝ × ℝ

/-- The area density of an immersion with the differential `D`. -/
def areaRoot (D : Plane →L[ℝ] E3) : ℝ := Real.sqrt (⟪D (1,0),D (1,0)⟫*⟪D (0,1),D (0,1)⟫-⟪D (1,0),D (0,1)⟫^2)

theorem plane_det (A : Plane →L[ℝ] Plane) : A.det = (A (1,0)).1*(A (0,1)).2-(A (1,0)).2*(A (0,1)).1 := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

theorem areaRoot_comp (D : Plane →L[ℝ] E3) (A : Plane →L[ℝ] Plane) : areaRoot (D.comp A) = |A.det| * areaRoot D := by
  have sp (v : Plane) : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
  have dD (v : Plane) : D v = v.1 • D (1,0)+v.2 • D (0,1) := by
    conv_lhs => rw [sp v]
    rw [map_add,map_smul,map_smul]
  unfold areaRoot
  rw [← Real.sqrt_sq_eq_abs,← Real.sqrt_mul (sq_nonneg _),plane_det]
  congr 1
  change ⟪D (A (1,0)),D (A (1,0))⟫*⟪D (A (0,1)),D (A (0,1))⟫-⟪D (A (1,0)),D (A (0,1))⟫^2 = _
  rw [dD (A (1,0)),dD (A (0,1))]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm (D (1,0)) (D (0,1))]
  ring

theorem det_ne_zero_of_injective {A : Plane →L[ℝ] Plane} (inj : Injective A) : A.det ≠ 0 := by
  have : IsUnit (A : Plane →ₗ[ℝ] Plane) :=
    (Module.End.isUnit_iff _).mpr ⟨inj,(LinearMap.injective_iff_surjective (f := (A : Plane →ₗ[ℝ] Plane))).mp inj⟩
  exact ((LinearMap.isUnit_iff_isUnit_det _).mp this).ne_zero

/-- **The density of a composition**: `Γ` has at `y` the same second jet as `Φ ∘ J`. -/
theorem density_comp {Γ Φ : Plane → E3} {J : Plane → Plane} {y : Plane} (cΦ : ContDiffAt ℝ 2 Φ (J y)) (cJ : ContDiffAt ℝ 2 J y)
    (inj : Injective (fderiv ℝ Γ y)) (e₁ : fderiv ℝ Γ y = fderiv ℝ (Φ ∘ J) y)
    (e₂ : fderiv ℝ (fderiv ℝ Γ) y = fderiv ℝ (fderiv ℝ (Φ ∘ J)) y) (injΦ : Injective (fderiv ℝ Φ (J y))) :
    curvatureDensity Γ y = |(fderiv ℝ J y).det| * curvatureDensity Φ (J y) ∧
      areaRoot (fderiv ℝ Γ y) = |(fderiv ℝ J y).det| * areaRoot (fderiv ℝ Φ (J y)) := by
  have dJ := (cJ.differentiableAt (by norm_num)).hasFDerivAt
  have dΦ := (cΦ.differentiableAt (by norm_num)).hasFDerivAt
  have d₁ : fderiv ℝ (Φ ∘ J) y = (fderiv ℝ Φ (J y)).comp (fderiv ℝ J y) := (dΦ.comp y dJ).fderiv
  have ev : fderiv ℝ (Φ ∘ J) =ᶠ[𝓝 y] fun z => (fderiv ℝ Φ (J z)).comp (fderiv ℝ J z) := by
    have h₁ := cJ.eventually (by simp)
    have h₂ := cJ.continuousAt.eventually (cΦ.eventually (by simp))
    filter_upwards [h₁,h₂] with z z₁ z₂
    exact ((z₂.differentiableAt (by norm_num)).hasFDerivAt.comp z (z₁.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have d₂ : HasFDerivAt (fun z => (fderiv ℝ Φ (J z)).comp (fderiv ℝ J z)) _ y := (((cΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp y dJ).clm_comp
    ((cJ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have sec (v w : Plane) : fderiv ℝ (fderiv ℝ Γ) y v w = fderiv ℝ Φ (J y) (fderiv ℝ (fderiv ℝ J) y v w)+
      fderiv ℝ (fderiv ℝ Φ) (J y) (fderiv ℝ J y v) (fderiv ℝ J y w) := by
    rw [e₂,ev.fderiv_eq,d₂.fderiv]
    simp
  have injJ : Injective (fderiv ℝ J y) := by
    rw [e₁,d₁] at inj
    exact Injective.of_comp (f := fderiv ℝ Φ (J y)) inj
  have or (v : Plane) : ⟪unitCross (fderiv ℝ Φ (J y)),fderiv ℝ Φ (J y) v⟫ = 0 := by
    rw [real_inner_comm]; exact unitCross_orthogonal _ v
  refine ⟨?_,by rw [e₁,d₁,areaRoot_comp]⟩
  rw [density_eq,density_eq]
  refine jetDensity_change injΦ (det_ne_zero_of_injective injJ) (e₁.trans d₁) (unitCross_norm injΦ) or ?_ fun v w => ?_
  · rw [(cΦ.isSymmSndFDerivAt (by simp)) (1,0) (0,1)]
  · rw [sec,inner_add_right,or,zero_add]

/-- The value of `|A|²` read in two charts at one point. -/
theorem density_chart {M : Set E3} {Φ Φ' : Plane → E3} {D D' : Set Plane} {y y' : Plane} (h : surfaceChart M Φ D y)
    (h' : surfaceChart M Φ' D' y') (e : Φ y = Φ' y') {a : ℝ} (ha : a*areaRoot (fderiv ℝ Φ' y') = curvatureDensity Φ' y') :
    a*areaRoot (fderiv ℝ Φ y) = curvatureDensity Φ y := by
  obtain ⟨J,cJ,J₀,-,eJ,-⟩ := chart_change h h' e
  subst J₀
  obtain ⟨e₁,e₂⟩ := two_jet_of_eq h.smooth (h'.smooth.comp y cJ) h.closure_mem eJ
  obtain ⟨d₁,d₂⟩ := density_comp h'.smooth cJ h.inj e₁ e₂ h'.inj
  rw [d₁,d₂,← ha]
  ring

variable {S : Set E3} (P : (X : ↥S) → SmoothPatch S X)

/-- **`|A|²` of the compactification theory** at the centre of a patch. -/
theorem article_density (hν : ∃ ν, unitNormalOn S ν) (X : ↥S) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    articleVectorIISquared (articleImmersion P) X*areaRoot (fderiv ℝ (P X).param (P X).centre) =
      curvatureDensity (P X).param (P X).centre := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  obtain ⟨ν,hν⟩ := hν
  have n₁ := (hν.2 X X.2).1
  have n₂ := (hν.2 X X.2).2
  have ch := (P X).surfaceChart X.2
  have c : planeCoord (P X).centre = (P X).G X := planeCoord.apply_symm_apply _
  let L := fderiv ℝ (P X).F ((P X).G X)
  let Q := fderiv ℝ (fderiv ℝ (P X).F) ((P X).G X)
  have dp (v : Plane) : fderiv ℝ (P X).param (P X).centre v = L (planeCoord v) := by
    rw [(P X).fderiv_param (by rw [c]; exact (centre_mem P X).1),c]
    rfl
  have nL := patch_orthogonal P X n₂
  have cd : RealizationChallenge.chartDifferential (surfaceImmersion P) X = L := by
    obtain ⟨o,r⟩ := centre_mem P X
    change fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) X X) = _
    rw [chart_centre P X,chart_fderiv P X o r]
  have hess (v w : E2) : RealizationChallenge.chartHessian (surfaceImmersion P) X v w = Q w v := by
    change fderivWithin ℝ (fun y => fderivWithin ℝ ((Subtype.val : ↥S → E3) ∘ (extChartAt (𝓡∂ 2) X).symm)
      (range (𝓡∂ 2)) y v) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) X X) w = _
    rw [chart_centre P X]
    exact chart_fderiv2 P X v w
  let q := RealizationChallenge.orthonormalChartCoords (surfaceImmersion P) X
  have injC := RealizationChallenge.chartDifferential_injective (surfaceImmersion P) X
  have q₀ := RealizationChallenge.chartDifferential_orthonormalChartCoords_first_unit (surfaceImmersion P) X injC
  have q₁ := RealizationChallenge.chartDifferential_orthonormalChartCoords_second_unit (surfaceImmersion P) X injC
  have q₂ := RealizationChallenge.chartDifferential_orthonormalChartCoords_orthogonal (surfaceImmersion P) X injC
  rw [cd] at q₀ q₁ q₂
  -- the normal component
  have nrm (v w : E2) : ‖RealizationChallenge.chartSecondFundamentalNormal (surfaceImmersion P) X v w‖^2 = ⟪ν X,Q w v⟫^2 := by
    have sub : (RealizationChallenge.chartTangentImage (surfaceImmersion P) X)ᗮ = ℝ ∙ ν X := by
      have : Fact (Module.finrank ℝ E3 = 2+1) := ⟨by simp⟩
      have n₀ : ν X ≠ 0 := by intro h; rw [h,norm_zero] at n₁; norm_num at n₁
      have le : LinearMap.range L.toLinearMap ≤ (ℝ ∙ ν X)ᗮ := by
        rintro _ ⟨v,rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (nL v)
      have eq := Submodule.eq_of_le_of_finrank_eq le (by
        rw [LinearMap.finrank_range_of_inj ((P X).injective_fderiv X.2),Submodule.finrank_orthogonal_span_singleton (n := 2) n₀]
        simp)
      rw [RealizationChallenge.chartTangentImage,cd,eq,Submodule.orthogonal_orthogonal]
    unfold RealizationChallenge.chartSecondFundamentalNormal
    have gen : ∀ (K : Submodule ℝ E3) [K.HasOrthogonalProjection], K = ℝ ∙ ν X → ∀ u, K.starProjection u = ⟪ν X,u⟫ • ν X := by
      intro K _ h u
      subst h
      exact Submodule.starProjection_unit_singleton ℝ n₁ u
    rw [gen _ sub,hess,norm_smul,n₁,mul_one,Real.norm_eq_abs,sq_abs]
  have val : articleVectorIISquared (articleImmersion P) X = ∑ i : Fin 2, ∑ j : Fin 2, ⟪ν X,Q (q j) (q i)⟫^2 := by
    have h := RealizationChallenge.SurfaceImmersion.chartSecondFundamentalNormSq_eq_intrinsicSecondFundamentalHilbertSchmidtSq
      (surfaceImmersion P) X
    have h' : articleVectorIISquared (articleImmersion P) X =
        RealizationChallenge.SurfaceImmersion.intrinsicSecondFundamentalHilbertSchmidtSq (surfaceImmersion P) X :=
      Finset.sum_comm
    rw [h',← h]
    unfold RealizationChallenge.chartSecondFundamentalNormSq
    simp only [nrm]
    rfl
  -- the orthonormal frame as a change of parameters
  let A : Plane →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (planeCoord.symm (q 0))+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (planeCoord.symm (q 1))
  have A₁ : planeCoord (A (1,0)) = q 0 := by simp [A]
  have A₂ : planeCoord (A (0,1)) = q 1 := by simp [A]
  let D := fderiv ℝ (P X).param (P X).centre
  let B := fderiv ℝ (fderiv ℝ (P X).param) (P X).centre
  have D₁ : (D.comp A) (1,0) = L (q 0) := by change D (A (1,0)) = _; rw [dp,A₁]
  have D₂ : (D.comp A) (0,1) = L (q 1) := by change D (A (0,1)) = _; rw [dp,A₂]
  have one : areaRoot (D.comp A) = 1 := by
    unfold areaRoot
    rw [D₁,D₂,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,q₀,q₁,q₂]
    norm_num
  have nD (v : Plane) : ⟪ν X,D v⟫ = 0 := by rw [dp]; exact nL _
  have injA : Injective A := by
    intro v w h
    have hd : A.det ≠ 0 := by
      intro z
      rw [areaRoot_comp,z,abs_zero,zero_mul] at one
      exact zero_ne_one one
    have : IsUnit (A : Plane →ₗ[ℝ] Plane) := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    exact ((Module.End.isUnit_iff _).mp this).1 h
  let B' : Plane →L[ℝ] Plane →L[ℝ] E3 := (ContinuousLinearMap.compL ℝ Plane Plane E3).flip A ∘L B ∘L A
  have ch' := jetDensity_change (B := B) (B' := B') ch.inj (det_ne_zero_of_injective injA) (rfl : D.comp A = D.comp A) n₁ nD
    (by rw [(ch.smooth.isSymmSndFDerivAt (by simp)) (1,0) (0,1)]) fun v w => rfl
  have Bq (v w : Plane) : B v w = Q (planeCoord v) (planeCoord w) := (P X).fderiv2_param X.2 v w
  have fr : jetDensity (D.comp A) B' = articleVectorIISquared (articleImmersion P) X := by
    rw [jetDensity_normal (fun v w h => injA (ch.inj h) : Injective (D.comp A)) B' n₁ fun v => nD _,val]
    unfold normalDensity formDensity traceForm
    have b (v w : Plane) : ⟪ν X,B' v w⟫ = ⟪ν X,Q (planeCoord (A v)) (planeCoord (A w))⟫ := by rw [← Bq]; rfl
    have sy : ⟪ν X,Q (q 0) (q 1)⟫ = ⟪ν X,Q (q 1) (q 0)⟫ := by
      rw [(((P X).smoothAt (centre_mem P X).1).isSymmSndFDerivAt (by simp)) (q 0) (q 1)]
    rw [D₁,D₂,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,q₀,q₁,q₂]
    simp only [b,A₁,A₂,Fin.sum_univ_two,sy]
    norm_num
    ring
  rw [areaRoot_comp] at one
  rw [density_eq]
  change _*areaRoot D = jetDensity D B
  rw [← fr,ch']
  linear_combination jetDensity D B*one

/-- A patch with another centre. -/
def SmoothPatch.move {X : E3} (Q : SmoothPatch S X) {Z : E3} (hZ : Z ∈ Q.W) : SmoothPatch S Z := { Q with mem := hZ }

/-- `|A|²` at every point of a patch. -/
theorem article_density_patch (hν : ∃ ν, unitNormalOn S ν) {X₀ : E3} (Q : SmoothPatch S X₀) (X : ↥S) (hX : X.val ∈ Q.W) :
    letI := surfaceCharts P; haveI := surface_isManifold P
    articleVectorIISquared (articleImmersion P) X*areaRoot (fderiv ℝ Q.param (planeCoord.symm (Q.G X))) =
      curvatureDensity Q.param (planeCoord.symm (Q.G X)) := by
  letI := surfaceCharts P
  haveI := surface_isManifold P
  exact density_chart ((Q.move hX).surfaceChart X.2) ((P X).surfaceChart X.2)
    (((Q.move hX).param_centre X.2).trans ((P X).param_centre X.2).symm) (article_density P hν X)


end SteklovLean.Realization.Assembly

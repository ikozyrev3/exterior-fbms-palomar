module

public import SteklovLean.ImmersionEuclideanFrame
public import SteklovLean.Realization.Finite.UnorientedGraphPlaneLimits
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

/-! Smoothness of the actual ORIGINAL source chart, reflected through the
actual immersion. The literal complex exterior is used at EVERY radius;
no extra norm>1 condition or stronger regular-end data is introduced. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Topology ContDiff Manifold
namespace SteklovLean.Realization.Finite

theorem isOpen_complexExterior (R : ℝ) : IsOpen {z : ℂ | R < ‖z‖} :=
  isOpen_lt continuous_const continuous_norm

instance complexExterior_nonempty (R : ℝ) : Nonempty {z : ℂ // z ∈ {w : ℂ | R < ‖w‖}} := by
  refine ⟨⟨((max R 0 + 1 : ℝ) : ℂ), ?_⟩⟩
  change R < ‖((max R 0 + 1 : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith [le_max_left R 0]

@[instance_reducible] def complexExteriorChartedSpace (R : ℝ) :
    ChartedSpace ℂ {z : ℂ // z ∈ {w : ℂ | R < ‖w‖}} :=
  (isOpen_complexExterior R).isOpenEmbedding_subtypeVal.singletonChartedSpace

theorem complexExterior_isManifold (R : ℝ) :
    letI := complexExteriorChartedSpace R
    IsManifold 𝓘(ℝ, ℂ) ∞ {z : ℂ // z ∈ {w : ℂ | R < ‖w‖}} := by
  letI := complexExteriorChartedSpace R
  exact (isOpen_complexExterior R).isOpenEmbedding_subtypeVal.isManifold_singleton

def complexExteriorSubtypePartialDiffeomorph_two (R : ℝ) :
    letI := complexExteriorChartedSpace R
    PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) {z : ℂ // z ∈ {w : ℂ | R < ‖w‖}} ℂ 2 := by
  letI := complexExteriorChartedSpace R
  let h := (isOpen_complexExterior R).isOpenEmbedding_subtypeVal
  let e := h.toOpenPartialHomeomorph (Subtype.val : {z : ℂ // z ∈ {w : ℂ | R < ‖w‖}} → ℂ)
  exact
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (contMDiff_isOpenEmbedding (I := 𝓘(ℝ, ℂ)) (n := 2) h).contMDiffOn
      contMDiffOn_invFun := by
        simpa [e] using contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, ℂ)) (n := 2) h }

theorem horizontalEndGraphPoint_contDiffOn {f : ℂ → ℝ} {s : Set ℂ}
    (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (horizontalEndGraphPoint f) s := by
  apply (contDiffOn_piLp _).mpr
  intro i
  fin_cases i
  · simpa [horizontalEndGraphPoint] using! Complex.reCLM.contDiff.contDiffOn (s := s)
  · simpa [horizontalEndGraphPoint] using! Complex.imCLM.contDiff.contDiffOn (s := s)
  · simpa [horizontalEndGraphPoint] using! hf

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] {X : M → ExteriorAmbient}

/-- The ACTUAL original homeomorphic graph parameter is C2 on the
original source smooth structure, DERIVED from immersion and graph identity. -/
theorem RegularGraphEndPresentation.parameter_contMDiff_two
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X) :
    letI := complexExteriorChartedSpace G.radius
    ContMDiff 𝓘(ℝ, ℂ) I 2 (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ (G.parameter z : M)) := by
  letI := complexExteriorChartedSpace G.radius
  let F : ImmersionCoordinates.C2Immersion I := ⟨X,hX⟩
  apply (ContMDiff.iff_comp_isImmersion
    (ImmersionEuclideanFrame.isImmersion_postcompose F G.frame)).mpr
  refine ⟨continuous_subtype_val.comp G.parameter.continuous, ?_⟩
  have heq : (G.frame ∘ X) ∘ (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ (G.parameter z : M)) =
      (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ horizontalEndGraphPoint G.height z.1) :=
    funext G.graph_eq
  rw [heq]
  have hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 2
      (Subtype.val : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} → ℂ) :=
    contMDiff_isOpenEmbedding (I := 𝓘(ℝ, ℂ))
      (isOpen_complexExterior G.radius).isOpenEmbedding_subtypeVal
  intro z
  exact (((horizontalEndGraphPoint_contDiffOn G.height_smooth).contDiffAt
    ((isOpen_complexExterior G.radius).mem_nhds z.2)).of_le
      (by norm_num)).contMDiffAt.comp z (hv z)


/-- The ACTUAL original graph chart is a local C2 diffeomorphism. Its
inverse is the literal horizontal projection of the framed immersion. -/
theorem RegularGraphEndPresentation.parameter_isLocalDiffeomorph_two
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X) :
    letI := complexExteriorChartedSpace G.radius
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) I 2
      (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ (G.parameter z : M)) := by
  letI := complexExteriorChartedSpace G.radius
  let B : M → ℂ := G.horizontal
  let L : ExteriorAmbient →L[ℝ] ℂ :=
    ⟨graphPlaneProjectionLinear, graphPlaneProjectionLinear.continuous_of_finiteDimensional⟩
  have hframe : ContMDiff I 𝓘(ℝ, ExteriorAmbient) 2 (G.frame ∘ X) :=
    G.frame.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff.comp hX.contMDiff
  have hB : ContMDiff I 𝓘(ℝ, ℂ) 2 B := by
    exact L.contMDiff.comp hframe
  have hBφ (x : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
      B (G.parameter x : M) = x.1 := G.horizontal_parameter x
  let b := complexExteriorSubtypePartialDiffeomorph_two G.radius
  have hb (x : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) : b.symm x.1 = x :=
    b.left_inv (Set.mem_univ x)
  have hmem (p : M) (hp : p ∈ G.source) : G.radius < ‖B p‖ := by
    let x := G.parameter.symm ⟨p,hp⟩
    have hx : (G.parameter x : M) = p := by simp [x]
    rw [← hx, hBφ]
    exact x.2
  let P : PartialDiffeomorph 𝓘(ℝ, ℂ) I
      {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} M 2 :=
    { toFun := fun x ↦ (G.parameter x : M)
      invFun := b.symm ∘ B
      source := Set.univ
      target := G.source
      map_source' := fun x _ ↦ (G.parameter x).2
      map_target' := fun _ _ ↦ Set.mem_univ _
      left_inv' := fun x _ ↦ by dsimp only [Function.comp_apply]; rw [hBφ, hb]
      right_inv' := by
        intro p hp
        let x := G.parameter.symm ⟨p,hp⟩
        have hx : (G.parameter x : M) = p := by simp [x]
        dsimp only [Function.comp_apply]
        rw [← hx, hBφ, hb]
      open_source := isOpen_univ
      open_target := G.source_open
      contMDiffOn_toFun := (G.parameter_contMDiff_two hX).contMDiffOn
      contMDiffOn_invFun := by
        apply b.symm.contMDiffOn.comp hB.contMDiffOn
        intro p hp
        exact ⟨⟨B p,hmem p hp⟩,Set.mem_univ _,rfl⟩ }
  intro x
  exact P.isLocalDiffeomorphAt _ _ _ (Set.mem_univ x)


theorem RegularGraphEndPresentation.parameter_mfderiv_surjective
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    letI := complexExteriorChartedSpace G.radius
    Function.Surjective (mfderiv 𝓘(ℝ, ℂ) I
      (fun z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} ↦ (G.parameter z : M)) z) := by
  letI := complexExteriorChartedSpace G.radius
  exact ((G.parameter_isLocalDiffeomorph_two hX z).mfderivToContinuousLinearEquiv
    (by norm_num)).surjective

theorem complexExterior_val_mfderiv_surjective (R : ℝ)
    (z : {z : ℂ // z ∈ {w : ℂ | R < ‖w‖}}) :
    letI := complexExteriorChartedSpace R
    Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (Subtype.val : {z : ℂ // z ∈ {w : ℂ | R < ‖w‖}} → ℂ) z) := by
  letI := complexExteriorChartedSpace R
  let b := complexExteriorSubtypePartialDiffeomorph_two R
  exact ((b.isLocalDiffeomorphAt _ _ _ (Set.mem_univ z)).mfderivToContinuousLinearEquiv
    (by norm_num)).surjective

/-- EXACT equality with the original immersion's ACTUAL tangent image.
Both parameter differential surjectivities are proved, never supplied as
fields. This links unoriented graph-plane limits to the original source. -/
theorem RegularGraphEndPresentation.tangentPlaneProjection_range_eq_source_tangent
    (G : RegularGraphEndPresentation X) (hX : IsImmersion I 𝓘(ℝ, ExteriorAmbient) 2 X)
    (z : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}}) :
    Set.range (tangentPlaneProjection (G.physicalGraphUnitNormal z.1)) =
      Set.range (mvfderiv I X (G.parameter z : M)) := by
  letI := complexExteriorChartedSpace G.radius
  let P : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} → M := fun x ↦ (G.parameter x : M)
  let V : {z : ℂ // z ∈ {w : ℂ | G.radius < ‖w‖}} → ℂ := Subtype.val
  let g : ℂ → ExteriorAmbient := fun w ↦ G.frame.symm (horizontalEndGraphPoint G.height w)
  have hPs := G.parameter_mfderiv_surjective hX z
  have hVs := complexExterior_val_mfderiv_surjective G.radius z
  have hPd : MDifferentiableAt 𝓘(ℝ, ℂ) I P z :=
    (G.parameter_isLocalDiffeomorph_two hX z).mdifferentiableAt (by norm_num)
  have hVd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V z :=
    ((complexExteriorSubtypePartialDiffeomorph_two G.radius).isLocalDiffeomorphAt
      _ _ _ (Set.mem_univ z)).mdifferentiableAt (by norm_num)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ExteriorAmbient) g z.1 :=
    (rigidHeightGraph_hasFDerivAt G.frame ((G.height_smooth.contDiffAt
      ((isOpen_complexExterior G.radius).mem_nhds z.2)).differentiableAt (by simp))).differentiableAt.mdifferentiableAt
  have hXd : MDifferentiableAt I 𝓘(ℝ, ExteriorAmbient) X (P z) :=
    hX.contMDiff.mdifferentiableAt (by norm_num)
  have hXP : mvfderiv 𝓘(ℝ, ℂ) (X ∘ P) z =
      (mvfderiv I X (P z)).comp (mfderiv 𝓘(ℝ, ℂ) I P z) := by
    unfold mvfderiv
    rw [mfderiv_comp z hXd hPd]
    rfl
  have hgV : mvfderiv 𝓘(ℝ, ℂ) (g ∘ V) z =
      (mvfderiv 𝓘(ℝ, ℂ) g z.1).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V z) := by
    unfold mvfderiv
    rw [mfderiv_comp z hgd hVd]
    rfl
  have heq : X ∘ P = g ∘ V := funext (fun x ↦ G.position x)
  have hsource : Set.range (mvfderiv 𝓘(ℝ, ℂ) (X ∘ P) z) =
      Set.range (mvfderiv I X (P z)) := by
    rw [hXP]
    exact hPs.range_comp _
  have hphysical : Set.range (mvfderiv 𝓘(ℝ, ℂ) (g ∘ V) z) =
      Set.range (fderiv ℝ g z.1) := by
    rw [hgV]
    rw [show Set.range ((mvfderiv 𝓘(ℝ, ℂ) g z.1).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) V z)) = Set.range (mvfderiv 𝓘(ℝ, ℂ) g z.1) from hVs.range_comp _]
    simp only [mvfderiv, mfderiv_eq_fderiv]
    rfl
  calc
    Set.range (tangentPlaneProjection (G.physicalGraphUnitNormal z.1)) =
        Set.range (fderiv ℝ g z.1) := G.tangentPlaneProjection_range_eq_rigid_derivative z.2
    _ = Set.range (mvfderiv 𝓘(ℝ, ℂ) (g ∘ V) z) := hphysical.symm
    _ = Set.range (mvfderiv 𝓘(ℝ, ℂ) (X ∘ P) z) := by rw [heq]
    _ = Set.range (mvfderiv I X (P z)) := hsource

end SteklovLean.Realization.Finite



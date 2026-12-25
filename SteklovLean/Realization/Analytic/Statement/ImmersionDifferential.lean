module

public import SteklovLean.Realization.Analytic.Statement.Challenge

@[expose] public section

open scoped ContDiff ContMDiff Manifold RealInnerProductSpace Topology
open RealizationChallenge Manifold Set Filter

noncomputable section
namespace RealizationChallenge

/-- The local normal form for an immersion supplies an invertible coordinate
projection after differentiation, so the manifold differential is injective. -/
theorem SurfaceImmersion_mfderiv_injective {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) :
    Function.Injective (mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Space)) X.toFun p) := by
  let hi := X.isImmersion.isImmersionAt p
  let h := hi.isImmersionAtOfComplement_complement
  let e := h.domChart
  let A := e.extend SurfaceModel
  let B := h.codChart.extend (𝓘(ℝ, Space))
  let r : Space → Plane := fun y => (h.equiv.symm (B y)).1
  have he1 : e ∈ IsManifold.maximalAtlas SurfaceModel 1 M := by
    exact IsManifold.maximalAtlas_subset_of_le (I := SurfaceModel) (M := M)
      (m := 1) (n := ∞) (by simp) h.domChart_mem_maximalAtlas
  have hb1 : h.codChart ∈ IsManifold.maximalAtlas (𝓘(ℝ, Space)) 1 Space := by
    exact IsManifold.maximalAtlas_subset_of_le (I := 𝓘(ℝ, Space)) (M := Space)
      (m := 1) (n := ∞) (by simp) h.codChart_mem_maximalAtlas
  have hAinv := isInvertible_mfderiv_extend (e := e) (I := SurfaceModel) he1
    h.mem_domChart_source
  have hAinj : Function.Injective
      (mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Plane)) A p) := hAinv.injective
  have hEqOn : EqOn (fun z => r (X.toFun z)) A e.source := by
    intro z hz
    have hu : A z ∈ A.target := A.map_source (by simpa [A] using hz)
    have hw := h.writtenInCharts hu
    change B (X.toFun (A.symm (A z))) = h.equiv (A z, 0) at hw
    rw [A.left_inv (by simpa [A] using hz)] at hw
    change (h.equiv.symm (B (X.toFun z))).1 = A z
    rw [hw]
    simp
  have hEq : (fun z => r (X.toFun z)) =ᶠ[𝓝 p] A := by
    filter_upwards [e.open_source.mem_nhds h.mem_domChart_source] with z hz
    exact hEqOn hz
  have hBmd : MDifferentiableAt (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) B (X.toFun p) := by
    dsimp [B]
    exact (h.codChart.contMDiffAt_extend hb1 h.mem_codChart_source).mdifferentiableAt
      (by norm_num)
  have hLin : MDifferentiableAt (𝓘(ℝ, Space)) (𝓘(ℝ, Plane))
      (fun y : Space => (h.equiv.symm y).1) (B (X.toFun p)) := by
    rw [mdifferentiableAt_iff_differentiableAt]
    let L : Space →L[ℝ] Plane :=
      (ContinuousLinearMap.fst ℝ Plane hi.complement).comp h.equiv.symm.toContinuousLinearMap
    have hL : (fun y : Space => (h.equiv.symm y).1) = L := by
      funext y
      simp [L]
    rw [hL]
    exact L.differentiableAt
  have hr : MDifferentiableAt (𝓘(ℝ, Space)) (𝓘(ℝ, Plane)) r (X.toFun p) := by
    dsimp [r]
    exact hLin.comp (X.toFun p) hBmd
  have hf : MDifferentiableAt SurfaceModel (𝓘(ℝ, Space)) X.toFun p := by
    exact (X.contMDiff_two.contMDiffAt).mdifferentiableAt (by norm_num)
  have hEqDer :
      mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Plane))
        (fun z => r (X.toFun z)) p =
      mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Plane)) (fun z => A z) p := by
    exact hEq.mfderiv_eq
  have hder :
      (mfderiv (I := 𝓘(ℝ, Space)) (I' := 𝓘(ℝ, Plane)) r (X.toFun p)).comp
        (mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Space)) X.toFun p) =
      mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Plane)) A p := by
    rw [← mfderiv_comp p hr hf]
    simpa [Function.comp_def] using hEqDer
  have hp : r (X.toFun p) = A p := hEqOn h.mem_domChart_source
  intro v w hv
  have h' :
      (mfderiv (I := 𝓘(ℝ, Space)) (I' := 𝓘(ℝ, Plane)) r (X.toFun p))
        ((mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Space)) X.toFun p) v) =
      (mfderiv (I := 𝓘(ℝ, Space)) (I' := 𝓘(ℝ, Plane)) r (X.toFun p))
        ((mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Space)) X.toFun p) w) :=
    congrArg (mfderiv (I := 𝓘(ℝ, Space)) (I' := 𝓘(ℝ, Plane)) r (X.toFun p)) hv
  set_option backward.isDefEq.respectTransparency false in
  have hAeq :
      (mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Plane)) A p) v =
      (mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Plane)) A p) w := by
    rw [← hder]
    convert h' using 1
    · rw [hp]
    · rfl
    · rfl
  exact hAinj hAeq

/-- The canonical half-space chart differential factors through the intrinsic manifold
differential and the differential of the inverse chart. This records the exact domain change
from model directions to manifold tangent vectors, including at boundary points. -/
theorem chartDifferential_eq_mfderiv_comp_chartSymm {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) :
    chartDifferential X p =
      (mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Space)) X.toFun p).comp
        (mfderivWithin (I := 𝓘(ℝ, Plane)) (I' := SurfaceModel)
          (extChartAt SurfaceModel p).symm (Set.range SurfaceModel)
          (extChartAt SurfaceModel p p)) := by
  let c := extChartAt SurfaceModel p
  let q := c p
  have hpSource : p ∈ c.source := by simp [c]
  have hsymm : c.symm q = p := c.left_inv hpSource
  have hqTarget : q ∈ c.target := c.map_source hpSource
  have hXmd : MDifferentiableAt SurfaceModel (𝓘(ℝ, Space))
      X.toFun (c.symm q) := by
    rw [hsymm]
    exact (X.contMDiff_two.contMDiffAt).mdifferentiableAt (by norm_num)
  have hcmd : MDifferentiableWithinAt (𝓘(ℝ, Plane)) SurfaceModel
      c.symm (Set.range SurfaceModel) q :=
    mdifferentiableWithinAt_extChartAt_symm hqTarget
  have hUnique : UniqueMDiffWithinAt (𝓘(ℝ, Plane))
      (Set.range SurfaceModel) q := by
    have hqRange : q ∈ Set.range SurfaceModel := by
      simp [c, q, extChartAt]
    exact SurfaceModel.uniqueMDiffOn q hqRange
  have hchain := mfderiv_comp_mfderivWithin q hXmd hcmd hUnique
  rw [hsymm] at hchain
  change fderivWithin ℝ (X.toFun ∘ c.symm) (Set.range SurfaceModel) q = _
  rw [← hchain, mfderivWithin_eq_fderivWithin]
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- The model-valued chart differential also factors through the library's ambient-valued
`mvfderiv`; for a Euclidean target the canonical `fromTangentSpace` map is the identity on
vectors. -/
theorem chartDifferential_eq_mvfderiv_comp_chartSymm {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) :
    chartDifferential X p =
      (mvfderiv (I := SurfaceModel) X.toFun p).comp
        (mfderivWithin (I := 𝓘(ℝ, Plane)) (I' := SurfaceModel)
          (extChartAt SurfaceModel p).symm (Set.range SurfaceModel)
          (extChartAt SurfaceModel p p)) := by
  rw [chartDifferential_eq_mfderiv_comp_chartSymm]
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- For the canonical chart, the within derivative factors through the
injective immersion differential and the invertible inverse-chart differential.
The within set is the model half-space, so this also covers boundary points. -/
theorem chartDifferential_injective {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold SurfaceModel ∞ M]
    (X : SurfaceImmersion M) (p : M) : Function.Injective (chartDifferential X p) := by
  let c := extChartAt SurfaceModel p
  let q := c p
  have hpSource : p ∈ c.source := by simp [c]
  have hsymm : c.symm q = p := c.left_inv hpSource
  have hqTarget : q ∈ c.target := c.map_source hpSource
  have hXmd : MDifferentiableAt SurfaceModel (𝓘(ℝ, Space))
      X.toFun (c.symm q) := by
    rw [hsymm]
    exact (X.contMDiff_two.contMDiffAt).mdifferentiableAt (by norm_num)
  have hcmd : MDifferentiableWithinAt (𝓘(ℝ, Plane)) SurfaceModel
      c.symm (Set.range SurfaceModel) q := by
    exact mdifferentiableWithinAt_extChartAt_symm hqTarget
  have hUnique : UniqueMDiffWithinAt (𝓘(ℝ, Plane))
      (Set.range SurfaceModel) q := by
    have hqRange : q ∈ Set.range SurfaceModel := by
      simp [c, q, extChartAt]
    exact SurfaceModel.uniqueMDiffOn q hqRange
  have hchain := mfderiv_comp_mfderivWithin q hXmd hcmd hUnique
  rw [hsymm] at hchain
  have hD : chartDifferential X p =
      (mfderiv (I := SurfaceModel) (I' := 𝓘(ℝ, Space)) X.toFun p).comp
        (mfderivWithin (I := 𝓘(ℝ, Plane)) (I' := SurfaceModel)
          c.symm (Set.range SurfaceModel) q) := by
    change fderivWithin ℝ (X.toFun ∘ c.symm) (Set.range SurfaceModel) q = _
    rw [← hchain, mfderivWithin_eq_fderivWithin]
    apply ContinuousLinearMap.ext
    intro v
    rfl
  have hXinj := SurfaceImmersion_mfderiv_injective X p
  have hcinv := isInvertible_mfderivWithin_extChartAt_symm hqTarget
  have hcinj : Function.Injective
      (mfderivWithin (I := 𝓘(ℝ, Plane)) (I' := SurfaceModel)
        c.symm (Set.range SurfaceModel) q) := hcinv.injective
  rw [hD]
  exact hXinj.comp hcinj

end RealizationChallenge



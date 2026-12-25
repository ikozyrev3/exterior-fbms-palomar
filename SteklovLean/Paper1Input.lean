module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import SteklovLean.Basic
public import SteklovLean.Peetre

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# A sign lemma for the exterior conormal, and the structure of analytic inputs

* `oriented_unit_collinear_eq_neg`: two collinear unit vectors with a negative factor are opposite.
  It is used in `SteklovLean.HigherCodimensionExteriorFreeBoundaryOrientation`.
* `Paper1AnalyticInput`: the list of analytic statements from which the discreteness of the Steklov
  spectrum of an exterior free-boundary minimal surface with one end is deduced (I. Kozyrev,
  *Discreteness of the Steklov Spectrum for Exterior Non-Compact Free-Boundary Minimal Surfaces with
  Regular Ends of Finite Total Curvature*, Theorem 6.2). References of the form `paper:N` are to the
  lines of its TeX source.

The fields of `Paper1AnalyticInput` are hypotheses. This slice constructs no instance of the
structure, and no theorem of the slice uses it.

The type variables stand for the following spaces: `H = L²(∂Σ)`, `V = H¹(∂Σ)`, `B32 = H^{3/2}(∂Σ)`,
`B12 = H^{1/2}(∂Σ)`, `W2 = W^{2,2}_δ(Σ)`, `W0 = W^{0,2}_{δ+2}(Σ)`, and `Adata` is the space of
asymptotic data, of dimension 6 for one end.
-/

open Module (finrank)
open LinearMap (BilinForm)
open SteklovLean.Peetre

noncomputable section

namespace SteklovLean.Paper1Input


section SymplecticComplements

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  {ω : BilinForm K A} {W : Submodule K A}


end SymplecticComplements


section LaplaceTransfer

variable {W2 W0 X2 X0 : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup X2] [NormedSpace ℝ X2]
  [NormedAddCommGroup X0] [NormedSpace ℝ X0]


end LaplaceTransfer


section ParametrixReduction

variable {H V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]


end ParametrixReduction


section DenseCoreSymmetry

variable {H V B32 : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]


end DenseCoreSymmetry


section CompactCollarLowerBound

variable {H V B32 : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]


namespace Paper1CompactCollarLowerBoundInput


end Paper1CompactCollarLowerBoundInput


end CompactCollarLowerBound


section S1Extension

variable {H V B32 : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]


end S1Extension


section S1Compatibility

variable {H V B32 B12 W2 W0 : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]


end S1Compatibility


section TraceConormalExtension

variable {Core W2 B32 B12 : Type*}
  [NormedAddCommGroup Core] [NormedSpace ℝ Core]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12] [CompleteSpace B12]


namespace Paper1TraceConormalExtensionInput


end Paper1TraceConormalExtensionInput


end TraceConormalExtension


section DirichletKernelFinrank

variable {W2 W0 B32 : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]


end DirichletKernelFinrank


section QInjKdirReduction

variable {W2 W0 B32 Adata : Type*}
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [AddCommGroup Adata] [Module ℝ Adata]


end QInjKdirReduction


section FBReduction

/-- Two collinear unit vectors with a strictly negative proportionality factor point in
opposite directions.  This is the abstract sign argument behind the exterior free-boundary
identity: unit length removes the magnitude of the factor, while its sign selects `-x` rather
than `x`. -/
theorem oriented_unit_collinear_eq_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {position outwardConormal : E} {scale : ℝ}
    (position_unit : ‖position‖ = 1)
    (outwardConormal_unit : ‖outwardConormal‖ = 1)
    (collinear : outwardConormal = scale • position)
    (scale_neg : scale < 0) :
    outwardConormal = -position := by
  have scale_norm : ‖scale‖ = 1 := by
    calc
      ‖scale‖ = ‖scale‖ * ‖position‖ := by rw [position_unit, mul_one]
      _ = ‖scale • position‖ := (norm_smul scale position).symm
      _ = ‖outwardConormal‖ := by rw [collinear]
      _ = 1 := outwardConormal_unit
  have scale_abs : |scale| = 1 := by
    simpa [Real.norm_eq_abs] using scale_norm
  have scale_eq : scale = -1 := by
    rw [abs_of_neg scale_neg] at scale_abs
    linarith
  calc
    outwardConormal = scale • position := collinear
    _ = (-1 : ℝ) • position := by rw [scale_eq]
    _ = -position := neg_one_smul ℝ position

variable {Boundary E W2 W0 B32 B12 : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]


end FBReduction


section CoordinateTraceIndependence

variable {Boundary E W2 W0 B32 B12 V Adata : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup Adata] [Module ℝ Adata]


end CoordinateTraceIndependence


section DirichletSurjectivity

variable {W2 W0 B32 : Type*}
  [NormedAddCommGroup W2] [InnerProductSpace ℝ W2] [CompleteSpace W2]
  [NormedAddCommGroup W0] [InnerProductSpace ℝ W0] [CompleteSpace W0]
  [NormedAddCommGroup B32] [InnerProductSpace ℝ B32] [CompleteSpace B32]


end DirichletSurjectivity


/-- The analytic statements from which Theorem 6.2 of the discreteness paper is deduced, for one end.
Every field is a hypothesis; no instance is constructed in this slice. -/
structure Paper1AnalyticInput
    (H V B32 B12 W2 W0 Adata : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
    [NormedAddCommGroup B12] [NormedSpace ℝ B12]
    [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
    [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
    [AddCommGroup Adata] [Module ℝ Adata] [FiniteDimensional ℝ Adata] where
  /-- (1) The Laplacian `Δ_g : W^{2,2}_δ(Σ) → W^{0,2}_{δ+2}(Σ)`, bounded
  (`paper:508`; the weighted norm is `paper:250-262`). -/
  lap : W2 →L[ℝ] W0
  /-- (2) The trace `Tr : W^{2,2}_δ(Σ) → H^{3/2}(∂Σ)` on the compact collar
  (`paper:513`; the paper's own trace theorem, `paper:302-334`, lands in
  `L²(∂Σ)`, and the `H^{3/2}` refinement is the compact-collar statement quoted at
  `paper:513`). -/
  tr : W2 →L[ℝ] B32
  /-- (3) The conormal derivative `∂_ν : W^{2,2}_δ(Σ) → H^{1/2}(∂Σ)`
  (`paper:513`, `paper:522`). -/
  conormal : W2 →L[ℝ] B12
  /-- (4) The inclusion `H^{3/2}(∂Σ) ↪ H^{1/2}(∂Σ)`, needed only to state the
  free-boundary condition `∂_ν x_i = -x_i` in one space (`paper:633-637`). -/
  j32 : B32 →L[ℝ] B12
  /-- (5) The full asymptotic-data map `q`, defined only on harmonic functions
  (`paper:376` extraction functionals, `paper:422` full data). -/
  q : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)) →ₗ[ℝ] Adata
  /-- (6) The symplectic form `ω` on asymptotic data (`paper:380-388`). -/
  om : BilinForm ℝ Adata
  /-- (7) `ω` is symplectic — alternating and nondegenerate (`paper:390-400`, the
  explicit formula). -/
  om_symplectic : IsSymplectic om
  /-- (8) `dim 𝒜 = 6` (`paper:402-405`).  **One end**: for `L` ends this is `6L`. -/
  finrank_Adata : finrank ℝ Adata = 6
  /-- (9) The `L²(∂Σ)` boundary pairing between `H^{3/2}` and `H^{1/2}`, i.e.
  `(f, h) ↦ ∫_{∂Σ} f h dS` (`paper:471-478`). -/
  bdry : B32 →L[ℝ] B12 →L[ℝ] ℝ
  /-- The symmetry of the boundary `L²` pairing after both arguments are viewed in
  `H^{1/2}(∂Σ)`.  In the intended boundary Sobolev scale this is commutativity of
  `∫_{∂Σ} f g dS`; it is needed to derive, rather than assume, the normalisation
  functional from Green's identity. -/
  bdry_symm : ∀ f g : B32, bdry f (j32 g) = bdry g (j32 f)
  /-- (10) **Green's identity**
  `ω(u,v) = ⟨Tr u, ∂_ν v⟩ - ⟨Tr v, ∂_ν u⟩` for harmonic `u, v`
  (`paper:469-497`, equation `eq:boundary_pairing_general`).  This is exactly the paper's
  convention `ω(u,v) = -∫(v ∂_νu - u ∂_νv)`; the order of the two boundary terms is
  load-bearing for the identity `L_V(u)_i = ω(u,x_i)`. -/
  green : ∀ u v : ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0)),
      om (q u) (q v)
        = bdry (tr (u : W2)) (conormal (v : W2))
          - bdry (tr (v : W2)) (conormal (u : W2))
  /-- (11) `dim K_D = 3`, where `K_D` is the Dirichlet kernel
  `{u : Δ_g u = 0, Tr u = 0}` (`paper:350`, Lemma 3.4). -/
  finrank_Kdir :
    finrank ℝ ↥(LinearMap.ker
      ((tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (lap : W2 →ₗ[ℝ] W0)))) = 3
  /-- (12) The extraction map `q` is injective on the Dirichlet kernel
  (`paper:350`, `paper:731`). -/
  q_inj_Kdir : ∀ u ∈ LinearMap.ker
      ((tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (lap : W2 →ₗ[ℝ] W0))),
      q u = 0 → u = 0
  /-- (13) The three ambient coordinate functions `x₁, x₂, x₃`, harmonic on `Σ`
  by minimality and lying in `W^{2,2}_δ` for `δ ∈ (-3,-2)`
  (`paper:621-631`, `paper:270-300` for the weight window). -/
  xco : Fin 3 → ↥(LinearMap.ker (lap : W2 →ₗ[ℝ] W0))
  /-- (14) The **free-boundary condition** `∂_ν x_i = -x_i` on `∂Σ`, which is where
  the eigenvalue `-1` comes from (`paper:633-637`). -/
  fb : ∀ i, conormal ((xco i : W2)) = -(j32 (tr ((xco i : W2))))
  /-- (15) Proposition 5.13(1) (`paper:429-437`): `q(x₁), q(x₂), q(x₃)` are
  linearly independent.  Uses `a ≠ 0`, i.e. that the end is catenoidal, not planar. -/
  q_xco_indep : LinearIndependent ℝ (fun i ↦ q (xco i))
  /-- (16) Proposition 5.13(2) (`paper:429-440`): `ω(x_i, x_j) = 0`, so the
  coordinate data span an isotropic subspace. -/
  xco_isotropic : ∀ i j, om (q (xco i)) (q (xco j)) = 0
  /-- (17) **Transversality** `q(K_D) ∩ V = 0` (`paper:516`, proved in
  `paper:1471-1495` by the energy identity of the finite-end argument).  It is what makes the augmented problem well-posed. -/
  transverse :
    Submodule.map q (LinearMap.ker
        ((tr : W2 →ₗ[ℝ] B32).domRestrict (LinearMap.ker (lap : W2 →ₗ[ℝ] W0))))
      ⊓ Submodule.span ℝ (Set.range fun i ↦ q (xco i)) = ⊥
  /-- (20) **Surjectivity of the unaugmented Dirichlet operator** `(Δ_g, Tr)`
  (`paper:516`, resting on Lemma 3.4, `paper:341-350`).  This replaces the
  bijectivity of the *augmented* operator, which the paper derives from it. -/
  dirichlet_surjective : ∀ (y : W0) (f : B32), ∃ u : W2, lap u = y ∧ tr u = f
  /-- (21) The embedding `H¹(∂Σ) ↪ L²(∂Σ)` (`paper:607`, Step 2). -/
  emb : V →L[ℝ] H
  /-- (22) **Rellich-Kondrachov on the compact boundary**: `H¹(∂Σ) ↪ L²(∂Σ)` is
  compact (`paper:610`, Step 4).  In the intended model this is the only place
  where compactness of `∂Σ` is used. -/
  emb_compact : IsCompactOperator (emb : V → H)
  /-- (23) The embedding of field 21 is injective (`H¹` functions are `L²`
  functions) (`paper:607`, Step 2). -/
  emb_inj : Function.Injective (emb : V → H)
  /-- (24) The embedding `H^{3/2}(∂Σ) ↪ H¹(∂Σ)` (`paper:607`, Step 2). -/
  i32 : B32 →L[ℝ] V
  /-- (25) The embedding `H^{1/2}(∂Σ) ↪ L²(∂Σ)` (`paper:522`). -/
  i12 : B12 →L[ℝ] H
  /-- (26) The two routes `H^{3/2} → L²` agree: through `H¹` and through `H^{1/2}`.
  A compatibility of inclusions, with **no paper line**: it is invisible in the
  paper because there all four spaces are subspaces of `L²(∂Σ)` and the two routes
  are literally the same map.  It has to be said here only because `H`, `V`, `B32`
  and `B12` are abstract types. -/
  incl_compat : ∀ f : B32, emb (i32 f) = i12 (j32 f)
  /-- (27) **The `L²`-realisation** of the Steklov operator, as a bounded map
  `H¹(∂Σ) → L²(∂Σ)` (`paper:607`, Step 2).  That such an extension exists is the
  `ΨDO` argument of Proposition 5.23 (`paper:529`); the paper obtains it as the
  closure of the operator first defined on `H^{3/2}`. -/
  S1 : V →L[ℝ] H
  /-- (28) The `L²`-realisation restricts on `H^{3/2}` to `f ↦ ∂_ν u_f`, where
  `u_f` is the normalised harmonic extension (`paper:522` for the definition,
  `paper:607` for the extension).  Stated as: if `u` solves the augmented problem
  with data `(0, f, 0)` then `S₁(i₃₂ f) = i₁₂(∂_ν u)`. -/
  S1_compat : ∀ (f : B32) (u : W2), lap u = 0 → tr u = f →
      (∀ i, -bdry (tr ((xco i : W2))) (conormal u + j32 (tr u)) = 0) →
      S1 (i32 f) = i12 (conormal u)
  /-- (29) **Symmetry** of the `L²`-realisation (`paper:585-598`, Proposition 5.25;
  Step 3 is `paper:609`).  In the paper this is Green's identity plus the fact
  that the normalisation makes `ω(u_f, u_g)` vanish. -/
  S1_symm : ∀ u v : V, inner ℝ (emb u) (S1 v) = inner ℝ (S1 u) (emb v)
  /-- (30) The Gårding constant of Corollary 5.21 (`paper:557-563`). -/
  C0 : ℝ
  /-- (31) **Lower semiboundedness** `⟪S f, f⟫ ≥ -C₀ ‖f‖²` (`paper:557-563`,
  Corollary 5.21, from sharp Gårding). -/
  bddBelow : ∀ u : V, -C0 * ‖emb u‖ ^ 2 ≤ inner ℝ (S1 u) (emb u)
  /-- (32) The real shift `λ` of Step 4 (`paper:610`). -/
  lam : ℝ
  /-- (33) The shift exceeds the Gårding constant, which is what makes `S + λ`
  injective (`paper:610`). -/
  lam_gt : C0 < lam
  /-- (34) The constant in the elliptic a priori estimate (`paper:607`). -/
  Cest : ℝ
  /-- (35) **The elliptic a priori estimate** `‖f‖_{H¹} ≤ C(‖(S+λ)f‖_{L²} +
  ‖f‖_{L²})` (`paper:607`: "the graph norm is equivalent to the `H¹` norm"). -/
  apriori : APriori (S1 + lam • emb) emb Cest
  /-- (36) **Index zero**, in the form "`S + λ` has dense range" (`paper:610`:
  ellipticity gives Fredholm, formal symmetry gives index `0`). -/
  range_dense : Dense (Set.range ((S1 + lam • emb : V →L[ℝ] H) : V → H))
  /-- (37) `L²(∂Σ)` is infinite dimensional, used only to prove that there are infinitely many
  eigenvalues (`paper:337`). -/
  H_infinite : ¬ FiniteDimensional ℝ H
  /-- (38) The coordinate boundary traces `x_i|_{∂Σ}` are linearly independent in
  `H¹(∂Σ)` (`paper:505`; its proof is `paper:1473-1476`, inside the finite-end
  transversality argument). -/
  coord_traces_indep : LinearIndependent ℝ (fun i ↦ i32 (tr ((xco i : W2))))


namespace Paper1AnalyticInput

variable {H V B32 B12 W2 W0 Adata : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B32] [NormedSpace ℝ B32] [CompleteSpace B32]
  [NormedAddCommGroup B12] [NormedSpace ℝ B12]
  [NormedAddCommGroup W2] [NormedSpace ℝ W2] [CompleteSpace W2]
  [NormedAddCommGroup W0] [NormedSpace ℝ W0] [CompleteSpace W0]
  [AddCommGroup Adata] [Module ℝ Adata] [FiniteDimensional ℝ Adata]
  (P : Paper1AnalyticInput H V B32 B12 W2 W0 Adata)


end Paper1AnalyticInput

end SteklovLean.Paper1Input

section AxiomCheck


end AxiomCheck

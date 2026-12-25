module

public import SteklovLean.ImmersionNativeGaussianScalar
public import SteklovLean.RiemannianSectionalCurvature

@[expose] public section

/-! The invariant continuous Gaussian scalar of a genuine intrinsic C2 metric. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold
open scoped ContDiff Manifold
namespace SteklovLean.RiemannianGaussianCurvature
open RiemannianLeviCivita RiemannianLeviRegularity RiemannianCurvature
open Set VectorField RiemannianCurvatureTensorial RiemannianCurvatureMetricSkew
open scoped RealInnerProductSpace Topology
open Filter Module RiemannianSectionalCurvature
open ImmersionLocalSmoothGerm ImmersionNativeFrameIndependence
open ImmersionNativeGaussianScalar (chosenFrame chosenFrame_smooth chosenFrame_linearIndependent)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- Locality of once-covariantly-differentiated tangent fields. -/
theorem connection_inner_eventuallyEq
    (Z Z' Y Y' : ∀ q : M, TangentSpace I q)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hZ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z'))
    (p : M) (hZe : Z =ᶠ[𝓝 p] Z') (hYe : Y =ᶠ[𝓝 p] Y') :
    (fun q => connection (M := M) I Z q (Y q)) =ᶠ[𝓝 p]
      (fun q => connection (M := M) I Z' q (Y' q)) := by
  let cov := connection (M := M) I
  filter_upwards [hZe.eventuallyEq_nhds, hYe] with q hZq hYq
  have hcov : cov Z q = cov Z' q :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hZ' q).mdifferentiableAt (by norm_num)) Filter.univ_mem hZq
  change cov Z q (Y q) = cov Z' q (Y' q)
  rw [hcov, hYq]

/-- The actual global native Riemann commutator depends only on the
germs of its three C2 tangent fields at the point. -/
theorem riemann_congr_of_eventuallyEq
    (X X' Y Y' Z Z' : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X'))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y'))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hZ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z'))
    (p : M)
    (hXe : X =ᶠ[𝓝 p] X') (hYe : Y =ᶠ[𝓝 p] Y')
    (hZe : Z =ᶠ[𝓝 p] Z') :
    riemann I X Y Z p =
      riemann I X' Y' Z' p := by
  let cov := connection (M := M) I
  let A : ∀ q : M, TangentSpace I q := fun q => cov Z q (Y q)
  let A' : ∀ q : M, TangentSpace I q := fun q => cov Z' q (Y' q)
  let B : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  let B' : ∀ q : M, TangentSpace I q := fun q => cov Z' q (X' q)
  have hAe : A =ᶠ[𝓝 p] A' :=
    connection_inner_eventuallyEq I Z Z' Y Y' hZ hZ' p hZe hYe
  have hBe : B =ᶠ[𝓝 p] B' :=
    connection_inner_eventuallyEq I Z Z' X X' hZ hZ' p hZe hXe
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% A) :=
    connection_inner_contMDiff_one I Z Y hZ
      (hY.of_le (by norm_num))
  have hA' : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% A') :=
    connection_inner_contMDiff_one I Z' Y' hZ'
      (hY'.of_le (by norm_num))
  have hB : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% B) :=
    connection_inner_contMDiff_one I Z X hZ
      (hX.of_le (by norm_num))
  have hB' : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% B') :=
    connection_inner_contMDiff_one I Z' X' hZ'
      (hX'.of_le (by norm_num))
  have hcovA : cov A p = cov A' p :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hA p).mdifferentiableAt (by norm_num))
      ((hA' p).mdifferentiableAt (by norm_num)) Filter.univ_mem hAe
  have hcovB : cov B p = cov B' p :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hB p).mdifferentiableAt (by norm_num))
      ((hB' p).mdifferentiableAt (by norm_num)) Filter.univ_mem hBe
  have hcovZ : cov Z p = cov Z' p :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hZ p).mdifferentiableAt (by norm_num))
      ((hZ' p).mdifferentiableAt (by norm_num)) Filter.univ_mem hZe
  have hbr : VectorField.mlieBracket I X Y p =
      VectorField.mlieBracket I X' Y' p :=
    hXe.mlieBracket_vectorField_eq hYe
  change cov A p (X p) - cov B p (Y p) -
    cov Z p (VectorField.mlieBracket I X Y p) =
      cov A' p (X' p) - cov B' p (Y' p) -
    cov Z' p (VectorField.mlieBracket I X' Y' p)
  rw [hcovA, hcovB, hcovZ, hXe.self_of_nhds,
    hYe.self_of_nhds, hbr]

/-- The actual sectional numerator depends only on germs of its two
supplied C2 tangent fields. -/
theorem metricNumerator_congr_of_eventuallyEq
    (X X' Y Y' : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X'))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y'))
    (p : M) (hXe : X =ᶠ[𝓝 p] X') (hYe : Y =ᶠ[𝓝 p] Y') :
    metricNumerator I X Y p = metricNumerator I X' Y' p := by
  change inner ℝ (riemann I X Y Y p) (X p) =
    inner ℝ (riemann I X' Y' Y' p) (X' p)
  rw [riemann_congr_of_eventuallyEq I X X' Y Y' Y Y'
    hX hX' hY hY' hY hY' p hXe hYe hYe, hXe.self_of_nhds]

/-- The actual induced Gram determinant is likewise germ-local. -/
theorem gramDet_congr_of_eventuallyEq
    (X X' Y Y' : ∀ q : M, TangentSpace I q)
    (p : M) (hXe : X =ᶠ[𝓝 p] X') (hYe : Y =ᶠ[𝓝 p] Y') :
    gramDet I X Y p = gramDet I X' Y' p := by
  have hx := hXe.self_of_nhds
  have hy := hYe.self_of_nhds
  simp only [gramDet, hx, hy]

/-- The native sectional quotient can be evaluated using any pair of
C2 fields with the same germs. -/
theorem sectionalQuotient_congr_of_eventuallyEq
    (X X' Y Y' : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X'))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y'))
    (p : M) (hXe : X =ᶠ[𝓝 p] X') (hYe : Y =ᶠ[𝓝 p] Y') :
    sectionalQuotient I X Y p = sectionalQuotient I X' Y' p := by
  rw [sectionalQuotient, sectionalQuotient,
    metricNumerator_congr_of_eventuallyEq I X X' Y Y'
      hX hX' hY hY' p hXe hYe,
    gramDet_congr_of_eventuallyEq I X X' Y Y' p hXe hYe]

/-- The exact GL2 invariance law only needs the frame-transition
formula near the chosen point, not globally. The four scalar coefficient
functions are global C2 representatives of that local transition. -/
theorem sectionalQuotient_localGL2
    (a b c d : M → ℝ)
    (ha : ContMDiff I 𝓘(ℝ, ℝ) 2 a)
    (hb : ContMDiff I 𝓘(ℝ, ℝ) 2 b)
    (hc : ContMDiff I 𝓘(ℝ, ℝ) 2 c)
    (hd : ContMDiff I 𝓘(ℝ, ℝ) 2 d)
    (X Y U V : ∀ q : M, TangentSpace I q)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V))
    (p : M)
    (hUe : U =ᶠ[𝓝 p] (a • X + b • Y))
    (hVe : V =ᶠ[𝓝 p] (c • X + d • Y))
    (hdet : a p * d p - b p * c p ≠ 0) :
    sectionalQuotient I U V p = sectionalQuotient I X Y p := by
  have hAX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (a • X)) := ha.smul_section hX
  have hBY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (b • Y)) := hb.smul_section hY
  have hCX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (c • X)) := hc.smul_section hX
  have hDY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (d • Y)) := hd.smul_section hY
  calc
    sectionalQuotient I U V p =
        sectionalQuotient I (a • X + b • Y) (c • X + d • Y) p :=
      sectionalQuotient_congr_of_eventuallyEq I U
        (a • X + b • Y) V (c • X + d • Y) hU
        (hAX.add_section hBY) hV (hCX.add_section hDY) p hUe hVe
    _ = sectionalQuotient I X Y p :=
      sectionalQuotient_linearCombination I a b c d ha hb hc hd
        X Y hX hY p hdet


/-! A linearly independent pair has an invertible transition matrix
relative to the globalized local frame. -/
theorem sectionalQuotient_eq_globalizedFrame
    (p : M) (e : Basis (Fin 2) ℝ E)
    (X : Fin 2 → (∀ q : M, TangentSpace I q))
    (hX : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (X i)))
    (hXe : ∀ i, (trivializationAt E (TangentSpace I) p).localFrame e i =ᶠ[𝓝 p] X i)
    (U V : ∀ q : M, TangentSpace I q)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V))
    (hli : LinearIndependent ℝ ![U p, V p]) :
    sectionalQuotient I U V p =
      sectionalQuotient I (X 0) (X 1) p := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hUe, hVe⟩ :=
    exists_global_transition_coefficients p e X hXe U V hU hV
  have hdet : a p * d p - b p * c p ≠ 0 := by
    intro hzero
    have hpositive := gramDet_pos_of_linearIndependent I U V p hli
    have hgram := gramDet_congr_of_eventuallyEq I U
      (a • X 0 + b • X 1) V (c • X 0 + d • X 1) p hUe hVe
    rw [hgram, gramDet_linearCombination I a b c d (X 0) (X 1) p,
      hzero] at hpositive
    norm_num at hpositive
  exact sectionalQuotient_localGL2 I a b c d ha hb hc hd
    (X 0) (X 1) U V (hX 0) (hX 1) hU hV p hUe hVe hdet

/-- The actual intrinsic Levi--Civita sectional curvature scalar is independent of
the choice of globally C2 tangent frame at any point of a two-dimensional
smooth source. The comparison frame is constructed from the tangent-bundle
trivialization at that point. -/
theorem sectionalQuotient_frame_independent
    (p : M) (e : Basis (Fin 2) ℝ E)
    (U V U' V' : ∀ q : M, TangentSpace I q)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V))
    (hU' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U'))
    (hV' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V'))
    (hli : LinearIndependent ℝ ![U p, V p])
    (hli' : LinearIndependent ℝ ![U' p, V' p]) :
    sectionalQuotient I U V p = sectionalQuotient I U' V' p := by
  obtain ⟨X, hX, hXe, _⟩ := exists_global_tangent_frame_at (I := I) p e
  calc
    sectionalQuotient I U V p =
        sectionalQuotient I (X 0) (X 1) p :=
      sectionalQuotient_eq_globalizedFrame I p e X hX hXe U V hU hV hli
    _ = sectionalQuotient I U' V' p :=
      (sectionalQuotient_eq_globalizedFrame I p e X hX hXe
        U' V' hU' hV' hli').symm


/-- Pointwise intrinsic Gaussian curvature of the actual intrinsic
Levi--Civita connection. The chosen local frame affects only its definition,
not its value. -/
def gaussianScalar
    (e : Basis (Fin 2) ℝ E) (p : M) : ℝ :=
  sectionalQuotient I (chosenFrame (I := I) p e 0)
    (chosenFrame (I := I) p e 1) p

theorem gaussianScalar_eq_quotient
    (e : Basis (Fin 2) ℝ E) (p : M)
    (U V : ∀ q : M, TangentSpace I q)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V))
    (hli : LinearIndependent ℝ ![U p, V p]) :
    gaussianScalar I e p = sectionalQuotient I U V p := by
  exact sectionalQuotient_frame_independent I p e
    (chosenFrame (I := I) p e 0) (chosenFrame (I := I) p e 1) U V
    (chosenFrame_smooth (I := I) p e 0)
    (chosenFrame_smooth (I := I) p e 1) hU hV
    (by
      have hfun : (fun i : Fin 2 => chosenFrame (I := I) p e i p) =
          ![chosenFrame (I := I) p e 0 p, chosenFrame (I := I) p e 1 p] := by
        funext i
        fin_cases i <;> rfl
      rw [← hfun]
      exact chosenFrame_linearIndependent (I := I) p e) hli

/-- The genuine induced Gram determinant is nonzero exactly when the two
tangent vectors are linearly independent. -/
theorem gramDet_ne_zero_iff_linearIndependent
    (U V : ∀ q : M, TangentSpace I q) (p : M) :
    gramDet I U V p ≠ 0 ↔ LinearIndependent ℝ ![U p, V p] := by
  have heq : gramDet I U V p = (Matrix.gram ℝ ![U p, V p]).det := by
    simp [gramDet, Matrix.det_fin_two, Matrix.gram_apply, real_inner_comm, sq]
  rw [heq]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent

/-- The invariant intrinsic Gaussian curvature of the intrinsic surface is continuous at every source point, including the compact core and
physical boundary. -/
theorem continuous_gaussianScalar
    (e : Basis (Fin 2) ℝ E) :
    Continuous (gaussianScalar (M := M) I e) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let X := chosenFrame (I := I) p e
  have hX0 := chosenFrame_smooth (I := I) p e 0
  have hX1 := chosenFrame_smooth (I := I) p e 1
  have hLIX : LinearIndependent ℝ ![X 0 p, X 1 p] := by
    have hfun : (fun i : Fin 2 => X i p) = ![X 0 p, X 1 p] := by
      funext i
      fin_cases i <;> rfl
    rw [← hfun]
    exact chosenFrame_linearIndependent (I := I) p e
  have hpos : 0 < gramDet I (X 0) (X 1) p :=
    gramDet_pos_of_linearIndependent I (X 0) (X 1) p hLIX
  have hposNear : ∀ᶠ q in 𝓝 p, 0 < gramDet I (X 0) (X 1) q :=
    (gramDet_continuous I (X 0) (X 1) hX0 hX1).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hpos)
  have hEq : gaussianScalar I e =ᶠ[𝓝 p]
      sectionalQuotient I (X 0) (X 1) := by
    filter_upwards [hposNear] with q hq
    exact gaussianScalar_eq_quotient I e q (X 0) (X 1)
      hX0 hX1 ((gramDet_ne_zero_iff_linearIndependent I (X 0) (X 1) q).mp
        (ne_of_gt hq))
  exact (sectionalQuotient_continuousAt_of_linearIndependent I
    (X 0) (X 1) hX0 hX1 p hLIX).congr hEq.symm


end SteklovLean.RiemannianGaussianCurvature



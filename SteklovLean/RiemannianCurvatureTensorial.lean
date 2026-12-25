module

public import SteklovLean.RiemannianCurvature
public import SteklovLean.RiemannianHessianSymmetry

@[expose] public section

/-! Scalar commutator and smooth-function multilinearity of actual intrinsic curvature. -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold
open scoped ContDiff Manifold
namespace SteklovLean.RiemannianCurvatureTensorial
open RiemannianLeviCivita RiemannianLeviRegularity RiemannianCurvature
open Set VectorField
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun p : M ↦ TangentSpace I p)]
  [IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 1 E (fun p : M ↦ TangentSpace I p)]
  [IsContMDiffRiemannianBundle I 2 E (fun p : M ↦ TangentSpace I p)]

set_option linter.style.haveILetI false in
/-- The genuine manifold identity `X(Yf)-Y(Xf)=[X,Y]f` for an intrinsic
Riemannian metric.  It holds at boundary points as well as in the
interior, because the existing scalar Hessian symmetry is global. -/
theorem scalar_commutator_eq_mlieBracket
    {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (X Y : ∀ p : M, TangentSpace I p) (p : M)
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    mvfderiv I (fun q => mvfderiv I f q (Y q)) p (X p) -
      mvfderiv I (fun q => mvfderiv I f q (X q)) p (Y p) =
        mvfderiv I f p (VectorField.mlieBracket I X Y p) := by
  let cov := connection (M := M) I
  have hgrad : MDiffAt (T% (ContGrad.grad I f)) p :=
    (LocalMetricGradient.grad_contMDiffAt I isOpen_univ hf.contMDiffOn
      (Set.mem_univ p)).mdifferentiableAt (by norm_num)
  have hfirst := MetricHessianDirectional.inner_hessian_eq I cov
    (connection_metric I) f X Y p hX hY hgrad
  have hsecond := MetricHessianDirectional.inner_hessian_eq I cov
    (connection_metric I) f Y X p hY hX hgrad
  have hsymm := RiemannianHessianSymmetry.inner_hessian_symm I hf p (X p) (Y p)
  have htorsion := (CovariantDerivative.torsion_eq_zero_iff cov).mp
    (connection_torsion_eq_zero I) hX hY
  change cov Y p (X p) - cov X p (Y p) =
    VectorField.mlieBracket I X Y p at htorsion
  rw [← htorsion]
  rw [map_sub]
  linarith [hfirst, hsecond, hsymm]


set_option maxHeartbeats 800000 in
/-- The intrinsic Levi--Civita Riemann commutator is pointwise linear over a
smooth scalar multiplier in its first direction. -/
theorem riemann_smul_first
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (X Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (_hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    riemann I (f • X) Y Z p =
      f p • riemann I X Y Z p := by
  let cov := connection (M := M) I
  let U : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  have hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 1 (T% U) :=
    connection_inner_contMDiff_one I Z X hZ
      (hX.of_le (by norm_num))
  have hUd : MDiffAt (T% U) p := (hU p).mdifferentiableAt (by norm_num)
  have hfd : MDiffAt f p := (hf p).mdifferentiableAt (by norm_num)
  have hXd : MDiffAt (T% X) p := (hX p).mdifferentiableAt (by norm_num)
  have hfield : (fun q => cov Z q ((f • X) q)) = f • U := by
    funext q
    simp [U, map_smul]
  have hleib := cov.isCovariantDerivativeOn.leibniz hUd hfd
  have hleibY := congrArg (fun L : TangentSpace I p →L[ℝ] TangentSpace I p => L (Y p)) hleib
  have hbracket := VectorField.mlieBracket_smul_left (I := I) (V := X) (W := Y)
    hfd hXd
  unfold riemann
  change cov (fun q => cov Z q (Y q)) p ((f • X) p) -
      cov (fun q => cov Z q ((f • X) q)) p (Y p) -
      cov Z p (VectorField.mlieBracket I (f • X) Y p) = _
  rw [hfield, hbracket]
  simp only [map_smul, map_add] at *
  rw [hleibY]
  simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply] at *
  change cov (fun q => cov Z q (Y q)) p (f p • X p) -
      (f p • cov U p (Y p) + (d% f p) (Y p) • U p) -
      (-(d% f p) (Y p) • cov Z p (X p) +
        f p • cov Z p (VectorField.mlieBracket I X Y p)) =
    f p • (cov (fun q => cov Z q (Y q)) p (X p) -
      cov U p (Y p) - cov Z p (VectorField.mlieBracket I X Y p))
  rw [map_smul]
  dsimp only [U]
  module

/-- The chosen Riemann commutator is antisymmetric in its first two
directions, with no regularity assumptions needed for this algebraic fact. -/
theorem riemann_swap
    (X Y Z : ∀ p : M, TangentSpace I p) (p : M) :
    riemann I X Y Z p =
      -riemann I Y X Z p := by
  have hb : VectorField.mlieBracket I Y X p =
      -VectorField.mlieBracket I X Y p :=
    VectorField.mlieBracket_swap_apply
  unfold riemann
  rw [hb, map_neg]
  module

/-- Consequently the commutator is also pointwise linear over smooth
scalars in its second tangent direction. -/
theorem riemann_smul_second
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (X Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    riemann I X (f • Y) Z p =
      f p • riemann I X Y Z p := by
  calc
    riemann I X (f • Y) Z p =
        -riemann I (f • Y) X Z p :=
      riemann_swap I X (f • Y) Z p
    _ = -(f p • riemann I Y X Z p) := by
      rw [riemann_smul_first I f hf Y X Z hY hX hZ p]
    _ = f p • riemann I X Y Z p := by
      rw [riemann_swap I Y X Z p]
      module


set_option maxHeartbeats 800000 in
/-- Pointwise additivity of the actual Riemann commutator in its first
tangent direction. -/
theorem riemann_add_first
    (X X' Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hX' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X'))
    (_hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    riemann I (X + X') Y Z p =
      riemann I X Y Z p +
        riemann I X' Y Z p := by
  let cov := connection (M := M) I
  let U : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  let U' : ∀ q : M, TangentSpace I q := fun q => cov Z q (X' q)
  have hU : MDiffAt (T% U) p :=
    ((connection_inner_contMDiff_one I Z X hZ
      (hX.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hU' : MDiffAt (T% U') p :=
    ((connection_inner_contMDiff_one I Z X' hZ
      (hX'.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hfield : (fun q => cov Z q ((X + X') q)) = U + U' := by
    funext q
    simp [U, U', map_add]
  have hcovAdd := cov.isCovariantDerivativeOn.add hU hU'
  have hbracket := VectorField.mlieBracket_add_left
    ((hX p).mdifferentiableAt (by norm_num))
    ((hX' p).mdifferentiableAt (by norm_num)) (W := Y)
  unfold riemann
  change cov (fun q => cov Z q (Y q)) p ((X + X') p) -
      cov (fun q => cov Z q ((X + X') q)) p (Y p) -
      cov Z p (VectorField.mlieBracket I (X + X') Y p) = _
  rw [hfield, hbracket, hcovAdd]
  change cov (fun q => cov Z q (Y q)) p (X p + X' p) -
      (cov U p (Y p) + cov U' p (Y p)) -
      cov Z p (VectorField.mlieBracket I X Y p +
        VectorField.mlieBracket I X' Y p) =
    (cov (fun q => cov Z q (Y q)) p (X p) - cov U p (Y p) -
      cov Z p (VectorField.mlieBracket I X Y p)) +
    (cov (fun q => cov Z q (Y q)) p (X' p) - cov U' p (Y p) -
      cov Z p (VectorField.mlieBracket I X' Y p))
  rw [map_add, map_add]
  module

/-- Pointwise additivity in the second tangent direction follows from
antisymmetry and first-direction additivity. -/
theorem riemann_add_second
    (X Y Y' Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hY' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y'))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    riemann I X (Y + Y') Z p =
      riemann I X Y Z p +
        riemann I X Y' Z p := by
  calc
    riemann I X (Y + Y') Z p =
        -riemann I (Y + Y') X Z p :=
      riemann_swap I X (Y + Y') Z p
    _ = -(riemann I Y X Z p +
          riemann I Y' X Z p) := by
      rw [riemann_add_first I Y Y' X Z hY hY' hX hZ p]
    _ = riemann I X Y Z p +
          riemann I X Y' Z p := by
      rw [riemann_swap I Y X Z p,
        riemann_swap I Y' X Z p]
      module

/-- Pointwise additivity in the third tangent field follows from actual
connection additivity at both levels of the Riemann commutator. -/
theorem riemann_add_third
    (X Y Z Z' : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (hZ' : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z'))
    (p : M) :
    riemann I X Y (Z + Z') p =
      riemann I X Y Z p +
        riemann I X Y Z' p := by
  let cov := connection (M := M) I
  let U : ∀ q : M, TangentSpace I q := fun q => cov Z q (Y q)
  let U' : ∀ q : M, TangentSpace I q := fun q => cov Z' q (Y q)
  let V : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  let V' : ∀ q : M, TangentSpace I q := fun q => cov Z' q (X q)
  have hU : MDiffAt (T% U) p :=
    ((connection_inner_contMDiff_one I Z Y hZ
      (hY.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hU' : MDiffAt (T% U') p :=
    ((connection_inner_contMDiff_one I Z' Y hZ'
      (hY.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hV : MDiffAt (T% V) p :=
    ((connection_inner_contMDiff_one I Z X hZ
      (hX.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hV' : MDiffAt (T% V') p :=
    ((connection_inner_contMDiff_one I Z' X hZ'
      (hX.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hfield (W : ∀ q : M, TangentSpace I q) :
      (fun q => cov (Z + Z') q (W q)) =
        (fun q => cov Z q (W q)) + (fun q => cov Z' q (W q)) := by
    funext q
    have hadd := cov.isCovariantDerivativeOn.add
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hZ' q).mdifferentiableAt (by norm_num))
    simpa only [Pi.add_apply, add_apply] using
      congrArg (fun L : TangentSpace I q →L[ℝ] TangentSpace I q => L (W q)) hadd
  have hcovU := cov.isCovariantDerivativeOn.add hU hU'
  have hcovV := cov.isCovariantDerivativeOn.add hV hV'
  have hcovZ := cov.isCovariantDerivativeOn.add
    ((hZ p).mdifferentiableAt (by norm_num))
    ((hZ' p).mdifferentiableAt (by norm_num))
  unfold riemann
  change cov (fun q => cov (Z + Z') q (Y q)) p (X p) -
      cov (fun q => cov (Z + Z') q (X q)) p (Y p) -
      cov (Z + Z') p (VectorField.mlieBracket I X Y p) = _
  rw [hfield Y, hfield X, hcovU, hcovV, hcovZ]
  change (cov U p (X p) + cov U' p (X p)) -
      (cov V p (Y p) + cov V' p (Y p)) -
      (cov Z p (VectorField.mlieBracket I X Y p) +
        cov Z' p (VectorField.mlieBracket I X Y p)) =
    (cov U p (X p) - cov V p (Y p) -
      cov Z p (VectorField.mlieBracket I X Y p)) +
    (cov U' p (X p) - cov V' p (Y p) -
      cov Z' p (VectorField.mlieBracket I X Y p))
  module


set_option maxHeartbeats 800000 in
/-- The intrinsic Levi--Civita commutator is pointwise linear over a C²
scalar in its third tangent field. -/
theorem riemann_smul_third
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (X Y Z : ∀ p : M, TangentSpace I p)
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% Z))
    (p : M) :
    riemann I X Y (f • Z) p =
      f p • riemann I X Y Z p := by
  let cov := connection (M := M) I
  let U : ∀ q : M, TangentSpace I q := fun q => cov Z q (Y q)
  let V : ∀ q : M, TangentSpace I q := fun q => cov Z q (X q)
  let a : M → ℝ := fun q => mvfderiv I f q (Y q)
  let b : M → ℝ := fun q => mvfderiv I f q (X q)
  have hUd : MDiffAt (T% U) p :=
    ((connection_inner_contMDiff_one I Z Y hZ
      (hY.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have hVd : MDiffAt (T% V) p :=
    ((connection_inner_contMDiff_one I Z X hZ
      (hX.of_le (by norm_num))) p).mdifferentiableAt (by norm_num)
  have had : MDiffAt a p :=
    (LocalMetricGradient.directional_contMDiffAt I isOpen_univ hf.contMDiffOn
      (Set.mem_univ p) Y ((hY p).of_le (by norm_num))).mdifferentiableAt (by norm_num)
  have hbd : MDiffAt b p :=
    (LocalMetricGradient.directional_contMDiffAt I isOpen_univ hf.contMDiffOn
      (Set.mem_univ p) X ((hX p).of_le (by norm_num))).mdifferentiableAt (by norm_num)
  have hfd : MDiffAt f p := (hf p).mdifferentiableAt (by norm_num)
  have hXd : MDiffAt (T% X) p := (hX p).mdifferentiableAt (by norm_num)
  have hYd : MDiffAt (T% Y) p := (hY p).mdifferentiableAt (by norm_num)
  have hZd : MDiffAt (T% Z) p := (hZ p).mdifferentiableAt (by norm_num)
  have hinnerY : (fun q => cov (f • Z) q (Y q)) = f • U + a • Z := by
    funext q
    have h := cov.isCovariantDerivativeOn.leibniz
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hf q).mdifferentiableAt (by norm_num))
    have h' := congrArg (fun L : TangentSpace I q →L[ℝ] TangentSpace I q => L (Y q)) h
    simpa [U, a] using h'
  have hinnerX : (fun q => cov (f • Z) q (X q)) = f • V + b • Z := by
    funext q
    have h := cov.isCovariantDerivativeOn.leibniz
      ((hZ q).mdifferentiableAt (by norm_num))
      ((hf q).mdifferentiableAt (by norm_num))
    have h' := congrArg (fun L : TangentSpace I q →L[ℝ] TangentSpace I q => L (X q)) h
    simpa [V, b] using h'
  have houterY := cov.isCovariantDerivativeOn.add
    (hfd.smul_section hUd) (had.smul_section hZd)
  have houterX := cov.isCovariantDerivativeOn.add
    (hfd.smul_section hVd) (hbd.smul_section hZd)
  have hleibFU := cov.isCovariantDerivativeOn.leibniz hUd hfd
  have hleibFV := cov.isCovariantDerivativeOn.leibniz hVd hfd
  have hleibAZ := cov.isCovariantDerivativeOn.leibniz hZd had
  have hleibBZ := cov.isCovariantDerivativeOn.leibniz hZd hbd
  have hleibZ := cov.isCovariantDerivativeOn.leibniz hZd hfd
  have hscalar := scalar_commutator_eq_mlieBracket
    I hf X Y p hXd hYd
  unfold riemann
  change cov (fun q => cov (f • Z) q (Y q)) p (X p) -
      cov (fun q => cov (f • Z) q (X q)) p (Y p) -
      cov (f • Z) p (VectorField.mlieBracket I X Y p) =
    f p • (cov U p (X p) - cov V p (Y p) -
      cov Z p (VectorField.mlieBracket I X Y p))
  rw [hinnerY, hinnerX, houterY, houterX,
    hleibFU, hleibFV, hleibAZ, hleibBZ, hleibZ]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  change (f p • cov U p (X p) + mvfderiv I f p (X p) • U p +
        (a p • cov Z p (X p) + mvfderiv I a p (X p) • Z p)) -
      (f p • cov V p (Y p) + mvfderiv I f p (Y p) • V p +
        (b p • cov Z p (Y p) + mvfderiv I b p (Y p) • Z p)) -
      (f p • cov Z p (VectorField.mlieBracket I X Y p) +
        mvfderiv I f p (VectorField.mlieBracket I X Y p) • Z p) =
    f p • (cov U p (X p) - cov V p (Y p) -
      cov Z p (VectorField.mlieBracket I X Y p))
  dsimp only [a, b, U, V] at hscalar ⊢
  rw [← hscalar]
  module

end SteklovLean.RiemannianCurvatureTensorial



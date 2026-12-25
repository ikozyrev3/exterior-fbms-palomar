module

public import SteklovLean.BilinearHilbertSchmidt
public import SteklovLean.MinimalCoordinateTrace

@[expose] public section

/-!
# Frame independence of the actual vector second-form trace

For each ambient coordinate, the trace of a vector-valued bilinear form is
the linear trace of its Riesz operator.  Hence the vector trace and mean
curvature do not depend on the orthonormal tangent frame used to read them.
-/

noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace SteklovLean.MinimalCoordinateTraceBasisIndependent

open MinimalCoordinateTrace BilinearHilbertSchmidt ImmersionCoordinates

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
  [CompleteSpace T] [FiniteDimensional ℝ T]

/-- A scalar bilinear form has the same metric trace in every finite
orthonormal basis: it is the trace of its genuine Riesz operator. -/
theorem scalarTrace_eq_riesz_trace
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ T) (B : T →L[ℝ] T →L[ℝ] ℝ) :
    (∑ i, B (b i) (b i)) =
      (rieszOperator B).toLinearMap.trace ℝ T := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  exact (inner_rieszOperator B (b i) (b i)).symm

/-- The ambient-valued trace of the genuine pointwise second fundamental
form is independent of its orthonormal tangent frame. -/
theorem traceII_eq_traceII
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ T) (c : OrthonormalBasis κ ℝ T)
    (II : VectorBilinearForm (T := T)) :
    (∑ i, II (b i) (b i)) = ∑ i, II (c i) (c i) := by
  ext j
  have hb := scalarTrace_eq_riesz_trace b (coordinateScalarForm j II)
  have hc := scalarTrace_eq_riesz_trace c (coordinateScalarForm j II)
  change ambientCoordinate j (∑ i, II (b i) (b i)) =
    ambientCoordinate j (∑ i, II (c i) (c i))
  rw [map_sum, map_sum]
  simpa only [coordinateScalarForm_apply] using hb.trans hc.symm

/-- In particular the geometric mean-curvature vector does not depend on
the orthonormal tangent basis. -/
theorem meanCurvature_eq_meanCurvature
    (b c : OrthonormalBasis (Fin 2) ℝ T)
    (II : VectorBilinearForm (T := T)) :
    meanCurvature b II = meanCurvature c II := by
  unfold meanCurvature traceII
  rw [traceII_eq_traceII b c II]

/-- The vector-valued second form has a frame-independent squared
Hilbert--Schmidt sum. This follows coordinatewise from the real bilinear
Riesz-operator theorem. -/
theorem sum_norm_sq_eq_sum_norm_sq
    (b c : OrthonormalBasis (Fin 2) ℝ T)
    (II : VectorBilinearForm (T := T)) :
    (∑ a : Fin 2, ∑ d : Fin 2, ‖II (b a) (b d)‖ ^ 2) =
      ∑ a : Fin 2, ∑ d : Fin 2, ‖II (c a) (c d)‖ ^ 2 := by
  have hnorm (v : Ambient3) :
      ‖v‖ ^ 2 = ∑ j : Fin 3, (ambientCoordinate j v) ^ 2 := by
    simpa only [ambientCoordinate_apply] using EuclideanSpace.real_norm_sq_eq v
  simp_rw [hnorm]
  have hreorder (q : OrthonormalBasis (Fin 2) ℝ T) :
      (∑ a : Fin 2, ∑ d : Fin 2,
        ∑ j : Fin 3, (ambientCoordinate j (II (q a) (q d))) ^ 2) =
      ∑ j : Fin 3, ∑ a : Fin 2, ∑ d : Fin 2,
        (coordinateScalarForm j II (q a) (q d)) ^ 2 := by
    simp only [coordinateScalarForm_apply]
    calc
      _ = ∑ a : Fin 2, ∑ j : Fin 3, ∑ d : Fin 2,
          (ambientCoordinate j (II (q a) (q d))) ^ 2 := by
            apply Finset.sum_congr rfl
            intro a _
            exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hreorder b, hreorder c]
  apply Finset.sum_congr rfl
  intro j _
  exact sum_sq_apply_eq_sum_sq_apply (coordinateScalarForm j II) b c


/-- The genuine vector-valued Gauss contraction in an orthonormal tangent
two-frame. -/
def gaussContraction (b : OrthonormalBasis (Fin 2) ℝ T)
    (II : VectorBilinearForm (T := T)) : ℝ :=
  inner ℝ (II (b 0) (b 0)) (II (b 1) (b 1)) -
    inner ℝ (II (b 0) (b 1)) (II (b 1) (b 0))

omit [CompleteSpace T] [FiniteDimensional ℝ T] in
/-- For a symmetric second form, twice the Gauss contraction is the squared
norm of its metric trace minus its squared Hilbert--Schmidt norm. -/
theorem two_gaussContraction_eq_trace_sq_sub_hilbertSchmidt
    (b : OrthonormalBasis (Fin 2) ℝ T)
    (II : VectorBilinearForm (T := T))
    (hSymm : ∀ x y, II x y = II y x) :
    2 * gaussContraction b II =
      ‖traceII b II‖ ^ 2 -
        ∑ a : Fin 2, ∑ d : Fin 2, ‖II (b a) (b d)‖ ^ 2 := by
  let u := II (b 0) (b 0)
  let v := II (b 1) (b 1)
  let w := II (b 0) (b 1)
  have h10 : II (b 1) (b 0) = w := (hSymm (b 1) (b 0))
  have hp := norm_add_sq_real u v
  simp only [traceII, Fin.sum_univ_two, gaussContraction, h10] at hp ⊢
  change 2 * (inner ℝ u v - inner ℝ w w) =
    ‖u + v‖ ^ 2 - (‖u‖ ^ 2 + ‖w‖ ^ 2 + (‖w‖ ^ 2 + ‖v‖ ^ 2))
  rw [real_inner_self_eq_norm_sq]
  nlinarith [hp]


end SteklovLean.MinimalCoordinateTraceBasisIndependent



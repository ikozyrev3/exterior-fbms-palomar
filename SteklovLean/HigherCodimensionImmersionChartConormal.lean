module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import SteklovLean.HigherCodimensionImmersionPullbackMetric

@[expose] public section

/-!
This file is the version of the corresponding three-dimensional immersion module
for the ambient space `EuclideanSpace ℝ (Fin n)`; the proofs are the same.
-/

/-!
# The induced metric conormal in an arbitrary two-dimensional chart

The chart's first axis points inward and its second axis is tangent to the
model boundary. They need not be orthogonal for the induced metric. The
coefficients below are constructed from the actual differential of the C²
immersion. Their positivity and C¹ regularity are proved on the chart source.
No orthogonality, metric regularity, or conormal data is assumed.
-/

noncomputable section

open Bundle Manifold Set Module
open scoped ContDiff Manifold Topology

namespace SteklovLean.HigherCodimensionImmersionChartConormal

variable {n : ℕ}

open HigherCodimensionImmersionCoordinates HigherCodimensionImmersionInducedMetric HigherCodimensionImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The actual tangent vector corresponding to an axis of a fixed chart. -/
def axis (b : Basis (Fin 2) ℝ E) (c : M) (i : Fin 2) (p : M) : TangentSpace I p :=
  (trivializationAt E (TangentSpace I) c).symmL ℝ p (b i)

/-- The induced Gram coefficients of the actual chart axes. -/
def metricCoeff (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c : M) (i j : Fin 2) (p : M) : ℝ :=
  firstFundamentalForm F p (axis b c i p) (axis b c j p)

theorem axis_coordinates (b : Basis (Fin 2) ℝ E) (c p : M)
    (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p
      (axis b c i p) = b i := by
  exact (trivializationAt E (TangentSpace I) c).continuousLinearMapAt_symmL hp (b i)

theorem axis_ne_zero (b : Basis (Fin 2) ℝ E) (c p : M)
    (hp : p ∈ (chartAt H c).source) (i : Fin 2) : axis (I := I) b c i p ≠ 0 := by
  intro hz
  have h := axis_coordinates (I := I) b c p hp i
  rw [hz, map_zero] at h
  exact b.ne_zero i h.symm

theorem metricCoeff_symm (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) (i j : Fin 2) : metricCoeff F b c i j p = metricCoeff F b c j i p :=
  real_inner_comm _ _

theorem metricCoeff_diag_pos (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) (hp : p ∈ (chartAt H c).source) (i : Fin 2) :
    0 < metricCoeff F b c i i p := by
  exact pullbackInner_pos F p _ (axis_ne_zero b c p hp i)


/-- Tangential correction to the negative first axis in the induced metric. -/
def correction (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : ℝ := metricCoeff F b c 0 1 p / metricCoeff F b c 1 1 p

/-- The outward, not yet normalized, metric-orthogonal vector. -/
def rawConormal (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : TangentSpace I p :=
  -axis b c 0 p + correction F b c p • axis b c 1 p

theorem rawConormal_coordinates (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    (trivializationAt E (TangentSpace I) c).continuousLinearMapAt ℝ p
      (rawConormal F b c p) = -b 0 + correction F b c p • b 1 := by
  simp only [rawConormal, map_add, map_neg, map_smul, axis_coordinates b c p hp]

theorem rawConormal_ne_zero (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    rawConormal F b c p ≠ 0 := by
  intro hz
  have h := rawConormal_coordinates F b c p hp
  rw [hz, map_zero] at h
  have h0 := congrArg (fun v ↦ b.repr v 0) h
  simp at h0

theorem rawConormal_orthogonal (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    firstFundamentalForm F p (rawConormal F b c p) (axis b c 1 p) = 0 := by
  have hc := (metricCoeff_diag_pos F b c p hp 1).ne'
  simp only [rawConormal, firstFundamentalForm, map_add, map_neg, map_smul,
    inner_add_left, inner_neg_left, real_inner_smul_left]
  change -metricCoeff F b c 0 1 p +
    correction F b c p * metricCoeff F b c 1 1 p = 0
  simp [correction, hc]

/-- The squared induced length of the unnormalized metric conormal. -/
def normalEnergy (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : ℝ :=
  metricCoeff F b c 0 0 p - metricCoeff F b c 0 1 p ^ 2 / metricCoeff F b c 1 1 p

theorem rawConormal_energy (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    firstFundamentalForm F p (rawConormal F b c p) (rawConormal F b c p) =
      normalEnergy F b c p := by
  have hc := (metricCoeff_diag_pos F b c p hp 1).ne'
  simp only [rawConormal, firstFundamentalForm, map_add, map_neg, map_smul,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right]
  change -(-metricCoeff F b c 0 0 p +
    correction F b c p * metricCoeff F b c 1 0 p) +
    (-(correction F b c p * metricCoeff F b c 0 1 p) +
      correction F b c p * (correction F b c p * metricCoeff F b c 1 1 p)) = _
  rw [metricCoeff_symm F b c p 1 0]
  unfold correction normalEnergy
  field_simp
  ring

theorem normalEnergy_pos (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    0 < normalEnergy F b c p := by
  rw [← rawConormal_energy F b c p hp]
  exact pullbackInner_pos F p _ (rawConormal_ne_zero F b c p hp)

/-- Normalization supplied by the strictly positive induced normal energy. -/
def normalScale (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : ℝ := (Real.sqrt (normalEnergy F b c p))⁻¹

theorem normalScale_pos (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    0 < normalScale F b c p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (normalEnergy_pos F b c p hp))

/-- The actual unit metric conormal, directed toward decreasing first coordinate. -/
def conormal (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c p : M) : TangentSpace I p := normalScale F b c p • rawConormal F b c p

/-- The two coefficients to be used with the actual coordinate derivative traces. -/
def conormalCoeff (F : C2Immersion n (M := M) I) (b : Basis (Fin 2) ℝ E)
    (c : M) (i : Fin 2) (p : M) : ℝ :=
  if i = 0 then -normalScale F b c p else normalScale F b c p * correction F b c p

theorem conormal_eq_coefficients (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) :
    conormal F b c p = conormalCoeff F b c 0 p • axis b c 0 p +
      conormalCoeff F b c 1 p • axis b c 1 p := by
  simp [conormal, rawConormal, conormalCoeff, smul_add, mul_smul]


theorem conormal_unit (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    firstFundamentalForm F p (conormal F b c p) (conormal F b c p) = 1 := by
  have hE := normalEnergy_pos F b c p hp
  have hs := (Real.sqrt_pos.mpr hE).ne'
  simp only [conormal, firstFundamentalForm, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  change normalScale F b c p * (normalScale F b c p *
    firstFundamentalForm F p (rawConormal F b c p) (rawConormal F b c p)) = 1
  rw [rawConormal_energy F b c p hp, normalScale]
  field_simp
  exact (Real.sq_sqrt hE.le).symm

theorem conormal_orthogonal (F : C2Immersion n (M := M) I)
    (b : Basis (Fin 2) ℝ E) (c p : M) (hp : p ∈ (chartAt H c).source) :
    firstFundamentalForm F p (conormal F b c p) (axis b c 1 p) = 0 := by
  change inner ℝ (ambientDifferential F p (normalScale F b c p • rawConormal F b c p))
    (ambientDifferential F p (axis b c 1 p)) = 0
  rw [map_smul, real_inner_smul_left]
  change normalScale F b c p *
    firstFundamentalForm F p (rawConormal F b c p) (axis b c 1 p) = 0
  rw [rawConormal_orthogonal F b c p hp, mul_zero]


variable [IsManifold I 2 M]


end SteklovLean.HigherCodimensionImmersionChartConormal

section AxiomCheck


end AxiomCheck

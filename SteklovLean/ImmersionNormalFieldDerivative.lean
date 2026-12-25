module

public import SteklovLean.ImmersionAmbientFieldDerivative

@[expose] public section

/-! Weingarten identity for a genuine normal field along an immersion. -/

noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace SteklovLean.ImmersionNormalFieldDerivative

open ImmersionCoordinates ImmersionGaussFormula
open ImmersionInducedMetric
open ImmersionNormalProjection ImmersionExtrinsicConnection
open ImmersionAmbientFieldDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold I 2 M] [IsManifold I 1 M]

set_option maxHeartbeats 800000

/-- Differentiating the actual ambient orthogonality of a normal field and
an immersed tangent field gives the Weingarten identity. The normal field
may vary; only its differentiability at the point is required. -/
theorem inner_normalDerivative_pushforward
    (F : C2Immersion (M := M) I)
    (N : M → Ambient3)
    (hNnormal : ∀ q, N q ∈ (tangentImage F q)ᗮ)
    (Y : ∀ q : M, TangentSpace I q)
    (p : M)
    (hNdiff : MDifferentiableAt I 𝓘(ℝ, Ambient3) N p)
    (hYdiff : MDifferentiableAt I I.tangent (T% Y) p)
    (X : TangentSpace I p) :
    inner ℝ (mvfderiv I N p X) (ambientDifferential F p (Y p)) =
      - inner ℝ (N p) (secondFundamentalForm F Y p X) := by
  have hpair : (fun q : M => inner ℝ (N q) (ambientPushforward F Y q)) =
      (fun _ => (0 : ℝ)) := by
    funext q
    have hz : inner ℝ (ambientDifferential F q (Y q)) (N q) = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self (ambientDifferential F q).toLinearMap (Y q))
        (hNnormal q)
    exact (real_inner_comm (ambientDifferential F q (Y q)) (N q)).trans hz
  have hprod := mvfderiv_inner_ambientField_ambientPushforward
    F p N Y hNdiff hYdiff X
  rw [hpair, mvfderiv_const] at hprod
  simp only [zero_apply] at hprod
  have htangent : inner ℝ (N p)
      (ambientDifferential F p (extrinsicTangentDerivative F Y p X)) = 0 := by
    have hz : inner ℝ
        (ambientDifferential F p (extrinsicTangentDerivative F Y p X))
        (N p) = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (LinearMap.mem_range_self (ambientDifferential F p).toLinearMap
          (extrinsicTangentDerivative F Y p X)) (hNnormal p)
    exact (real_inner_comm
      (ambientDifferential F p (extrinsicTangentDerivative F Y p X)) (N p)).trans hz
  change 0 = inner ℝ (N p) (ambientDirectionalDerivative F Y p X) +
    inner ℝ (mvfderiv I N p X) (ambientPushforward F Y p) at hprod
  rw [gauss_decomposition F Y p X, inner_add_right, htangent, zero_add] at hprod
  change 0 = inner ℝ (N p) (secondFundamentalForm F Y p X) +
    inner ℝ (mvfderiv I N p X) (ambientDifferential F p (Y p)) at hprod
  linarith

end SteklovLean.ImmersionNormalFieldDerivative



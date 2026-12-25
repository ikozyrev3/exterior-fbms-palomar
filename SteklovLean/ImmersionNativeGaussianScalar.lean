module

public import SteklovLean.ImmersionNativeFrameIndependence

@[expose] public section

/-! An invariant continuous intrinsic Gaussian curvature scalar on the full source. -/

noncomputable section
open Bundle Manifold Filter Module
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace SteklovLean.ImmersionNativeGaussianScalar

open ImmersionCoordinates ImmersionLocalSmoothGerm
open ImmersionNativeFrameIndependence ImmersionGlobalNativeSectionalQuotient
open ImmersionPullbackMetric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- A global C2 representative of the local tangent frame at a point. -/
def chosenFrame (p : M) (e : Basis (Fin 2) ℝ E) :
    Fin 2 → (∀ q : M, TangentSpace I q) :=
  (exists_global_tangent_frame_at (I := I) p e).choose

theorem chosenFrame_smooth (p : M) (e : Basis (Fin 2) ℝ E) (i : Fin 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% (chosenFrame (I := I) p e i)) :=
  (exists_global_tangent_frame_at (I := I) p e).choose_spec.1 i

theorem chosenFrame_linearIndependent (p : M) (e : Basis (Fin 2) ℝ E) :
    LinearIndependent ℝ (fun i : Fin 2 => chosenFrame (I := I) p e i p) :=
  (exists_global_tangent_frame_at (I := I) p e).choose_spec.2.2

/-- Pointwise intrinsic Gaussian curvature of the actual immersion-induced
Levi--Civita connection. The chosen local frame affects only its definition,
not its value. -/
def nativeGaussianScalar (F : C2Immersion (M := M) I)
    (e : Basis (Fin 2) ℝ E) (p : M) : ℝ :=
  nativeSectionalQuotient F (chosenFrame (I := I) p e 0)
    (chosenFrame (I := I) p e 1) p

theorem nativeGaussianScalar_eq_quotient
    (F : C2Immersion (M := M) I)
    (hF : ContMDiff I 𝓘(ℝ, Ambient3) ∞ F.toFun)
    (e : Basis (Fin 2) ℝ E) (p : M)
    (U V : ∀ q : M, TangentSpace I q)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U))
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% V))
    (hli : LinearIndependent ℝ ![U p, V p]) :
    nativeGaussianScalar F e p = nativeSectionalQuotient F U V p := by
  exact nativeSectionalQuotient_frame_independent F hF p e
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


end SteklovLean.ImmersionNativeGaussianScalar



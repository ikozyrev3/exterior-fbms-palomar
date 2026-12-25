module

public import SteklovLean.ImmersionNativeGaussianScalar

@[expose] public section

/-! Global C2 tangent extensions with a prescribed pointwise value.
This uses the previously proved globalized local frame and actual finite
dimensional tangent-bundle rank. -/

noncomputable section
set_option linter.style.haveILetI false
open Bundle Manifold Module
open scoped ContDiff Manifold
namespace SteklovLean.ImmersionGlobalTangentValue
open ImmersionCoordinates ImmersionNativeGaussianScalar
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [T2Space M]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every tangent vector on the genuine two-dimensional source is attained at its base point by a globally C2 tangent field. -/
theorem exists_global_C2_tangent_with_value
    (p : M) (e : Basis (Fin 2) ℝ E)
    (hE : Module.finrank ℝ E = 2)
    (v : TangentSpace I p) :
    ∃ U : ∀ q : M, TangentSpace I q,
      ContMDiff I (I.prod 𝓘(ℝ, E)) 2 (T% U) ∧ U p = v := by
  let X := chosenFrame (I := I) p e
  letI : FiniteDimensional ℝ (TangentSpace I p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) p
  have hli : LinearIndependent ℝ (fun i : Fin 2 => X i p) :=
    chosenFrame_linearIndependent (I := I) p e
  have hfin : Module.finrank ℝ (TangentSpace I p) = 2 :=
    (VectorBundle.finrank_eq ℝ E (TangentSpace I) p).trans hE
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin 2 => X i p)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, hfin]
  let b : Basis (Fin 2) ℝ (TangentSpace I p) := Basis.mk hli hspan.ge
  let U : ∀ q : M, TangentSpace I q :=
    fun q => ∑ i : Fin 2, b.repr v i • X i q
  refine ⟨U, ?_, ?_⟩
  · exact ContMDiff.sum_section (s := Finset.univ) (fun i _ =>
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) 2
        (fun _ : M => b.repr v i)).smul_section
        (chosenFrame_smooth (I := I) p e i))
  · simpa only [U, b, Basis.mk_apply] using b.sum_repr v

end SteklovLean.ImmersionGlobalTangentValue



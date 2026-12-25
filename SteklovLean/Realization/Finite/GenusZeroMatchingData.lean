module

public import SteklovLean.Realization.Finite.BoundaryUniformAngleSeparation
public import SteklovLean.Realization.Finite.PolygonLogRegularValue

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite

/-- The dihedral family satisfies the physical-chart hypotheses with
unit weights, no interior poles and exactly zero tangential force. -/
theorem genusZero_matching_data (b : ℕ) [NeZero b] :
    ∃ L l₀ bnd : ℝ, 0 < L ∧ 0 < l₀ ∧ bnd < 2*Real.pi ∧
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      0 < d ∧ d < 1/2 ∧ genusZeroGamma b/2 ≤ d*|Real.log τ| ∧
      |A.background| ≤ L ∧
      (∀ j, finiteDoublingBoundaryHeightResidual (d*Real.log τ) d A j = 0) ∧
      ∀ j : ZMod b, finiteDoublingBoundaryForce d A j = 0 ∧
        1+(∑ l ∈ Finset.univ.erase j, |A.boundaryWeight l|) ≤ 4+2*L ∧
        ∃ angles : ZMod b → ℝ, ∀ l ∈ Finset.univ.erase j,
          (angles l : Real.Angle) = A.boundaryAngle j-A.boundaryAngle l ∧
          angles l ∈ Icc l₀ bnd := by
  classical
  let y := regularPolygonDoublingCoordinates 1 b
  obtain ⟨ε,l₀,bnd,hε,hl,hb,hsep⟩ :=
    finiteBoundaryAngles_uniform_positive_representatives y (regularPolygonPhase_injective b)
  let L := |-(genusZeroGamma b)|+b+1
  have hL : |-(genusZeroGamma b)| < L := by unfold L; linarith [(Nat.cast_nonneg (α := ℝ) b)]
  refine ⟨L,l₀,bnd,(abs_nonneg _).trans_lt hL,hl,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds,
    (genusZeroBackground_tendsto b).abs.eventually_lt_const hL] with d hd hdhalf hbg
  have hd' : d ∈ Ioo (0:ℝ) (1/2) := ⟨hd,hdhalf⟩
  intro A τ
  have hlog : d*Real.log τ = -genusZeroGamma b := by
    rw [genusZeroWaist_log]
    field_simp [hd'.1.ne']
  refine ⟨hd'.1,hdhalf,?_,hbg.le,?_,?_⟩
  · rw [← abs_of_pos hd'.1,← abs_mul,hlog,abs_neg,abs_of_pos (genusZeroGamma_pos b)]
    linarith [genusZeroGamma_pos b]
  · rw [hlog]
    exact genusZeroNativeData_boundary_height_zero b hd'
  intro j
  refine ⟨genusZeroNativeData_boundary_force_zero b hd' j,?_,?_⟩
  · have hcard : ((Finset.univ.erase j).card : ℝ) ≤ b := by
      exact_mod_cast (show (Finset.univ.erase j).card ≤ b by
        simp)
    simp only [A,genusZeroNativeData,abs_one,Finset.sum_const,nsmul_eq_mul,mul_one]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b),Nat.cast_nonneg (α := ℝ) b]
  · obtain ⟨angles,ha⟩ := hsep y (by simpa using hε.le) j
    refine ⟨angles,?_⟩
    intro l hl
    have hh := ha l (Finset.mem_erase.mp hl).1.symm
    exact ⟨hh.1,hh.2.1⟩


end SteklovLean.Realization.Finite

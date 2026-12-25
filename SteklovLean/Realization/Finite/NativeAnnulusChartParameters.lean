module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.HolderNorm
public import SteklovLean.Realization.Finite.ActualAnnulusVerticalGraph

@[expose] public section

/-! Smooth dependence of the actual marked annulus chart on its parameters. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite

theorem articleAnnulusAzimuthRotation_inverse (θ : ℝ) (X : ExteriorAmbient) :
    (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).symm X =
      articleAnnulusAzimuthRotation ((-θ : ℝ) : Real.Angle) X := by
  apply (articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change X = articleAnnulusAzimuthRotation (θ : Real.Angle)
    (articleAnnulusAzimuthRotation ((-θ : ℝ) : Real.Angle) X)
  ext i
  fin_cases i <;> simp [articleAnnulusAzimuthRotation, Real.Angle.cos_coe,
    Real.Angle.sin_coe, Real.cos_neg, Real.sin_neg]
  · linear_combination - (X.ofLp 0) * Real.sin_sq_add_cos_sq θ
  · linear_combination - (X.ofLp 1) * Real.sin_sq_add_cos_sq θ

theorem articleAnnulusHalfCenterFrame_inverse_apply (c θ p : ℝ) (X : ExteriorAmbient) :
    (articleAnnulusHalfCenterFrame c θ p).symm X =
      articleHalfRecenteringQTranspose (articleAnnulusBoundaryChartDisplacement c) p
        (articleAnnulusAzimuthRotation ((-θ : ℝ) : Real.Angle) X) := by
  let m := articleAnnulusBoundaryChartDisplacement c
  let R := articleAnnulusAzimuthRotationLinearIsometryEquiv (θ : Real.Angle)
  let Q := articleHalfRecenteringQTransposeLinearIsometryEquiv m p
  have he : (articleAnnulusHalfCenterFrame c θ p).symm X = Q (R.symm X) := by
    change (Q.symm.trans R).symm X = Q (R.symm X)
    rfl
  rw [he, articleAnnulusAzimuthRotation_inverse]
  rfl

theorem articleAnnulusAzimuthRotation_joint_contDiff :
    ContDiff ℝ ∞ (fun z : ℝ × ExteriorAmbient =>
      articleAnnulusAzimuthRotation (z.1 : Real.Angle) z.2) := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i <;> simp [articleAnnulusAzimuthRotation, Real.Angle.cos_coe,
    Real.Angle.sin_coe] <;> fun_prop

theorem articleHalfRecenteringQTranspose_joint_contDiff :
    ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ExteriorAmbient =>
      articleHalfRecenteringQTranspose z.1.1 z.1.2 z.2) := by
  have h0 : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ExteriorAmbient =>
      articleHalfRecenteringQColumn0 z.1.1) := by
    unfold articleHalfRecenteringQColumn0 articleHalfRecenteringCandidateFirst
      articleHalfRecenteringCandidateSine
    fun_prop (disch := (first | positivity | intro x; positivity))
  have h1 : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ExteriorAmbient =>
      articleHalfRecenteringQColumn1 z.1.1 z.1.2) := by
    unfold articleHalfRecenteringQColumn1 articleHalfRecenteringQMeridian
      articleHalfRecenteringCandidateFirst articleHalfRecenteringCandidateSine
    fun_prop (disch := (first | positivity | intro x; positivity))
  have h2 : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ExteriorAmbient =>
      articleHalfRecenteringQColumn2 z.1.1 z.1.2) := by
    unfold articleHalfRecenteringQColumn2 articleHalfRecenteringQMeridian
      articleHalfRecenteringCandidateFirst articleHalfRecenteringCandidateSine
    fun_prop (disch := (first | positivity | intro x; positivity))
  exact ((contDiff_snd.inner ℝ h0).smul contDiff_const |>.add
    ((contDiff_snd.inner ℝ h1).smul contDiff_const)).add
      ((contDiff_snd.inner ℝ h2).smul contDiff_const)

theorem articleAnnulusBoundaryChartDisplacement_contDiffAt {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    ContDiffAt ℝ ∞ articleAnnulusBoundaryChartDisplacement c := by
  unfold articleAnnulusBoundaryChartDisplacement
  have hp : 1 - c ^ 2 ≠ 0 := by nlinarith
  fun_prop (disch := (first | positivity | intro x; positivity))

/-- The literal marked chart is jointly smooth in the annulus parameter,
marked angle, frame slope and original cylinder coordinates. -/
theorem articleActualAnnulusChart_joint_contDiffAt {c θ p t φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : t = Real.artanh c) (hφ : φ = θ) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
      articleActualAnnulusChart z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
      ((c,θ),(p,(t,φ))) := by
  let A := fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => annulusPosition z.1.1 z.2.2.1 z.2.2.2
  have hA : ContDiffAt ℝ ∞ A ((c,θ),(p,(t,φ))) := by
    have hs : 1-c^2 ≠ 0 := by nlinarith
    have hrat : (1+c)/(1-c) ≠ 0 := by
      apply div_ne_zero <;> linarith
    have hpos : 0 < (1+c)/(1-c) := by positivity
    have hart : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
        Real.artanh z.1.1) ((c,θ),(p,(t,φ))) := by
      unfold Real.artanh
      apply ContDiffAt.log
      · exact ((show ContDiffAt ℝ ∞
          (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => (1+z.1.1)/(1-z.1.1))
            ((c,θ),(p,(t,φ))) by
              apply ContDiffAt.div <;> try fun_prop
              change 1-c ≠ 0
              linarith).sqrt hrat)
      · exact (Real.sqrt_pos.2 hpos).ne'
    have hsq : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
        Real.sqrt (1-z.1.1^2)) ((c,θ),(p,(t,φ))) :=
      (show ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
        1-z.1.1^2) ((c,θ),(p,(t,φ))) by fun_prop).sqrt hs
    dsimp [A, annulusPosition, annulusCoordinates, annulusRadius, annulusHeight, neckScale]
    apply (contDiffAt_piLp 2).2
    intro i
    fin_cases i <;> simp <;> fun_prop (disch := assumption)
  have hm := (articleAnnulusBoundaryChartDisplacement_contDiffAt hc hc1).comp
    ((c,θ),(p,(t,φ))) (show ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => z.1.1)
      ((c,θ),(p,(t,φ))) by fun_prop)
  have hR := articleAnnulusAzimuthRotation_joint_contDiff.contDiffAt.comp
    ((c,θ),(p,(t,φ))) (show ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => (-z.1.2, A z))
      ((c,θ),(p,(t,φ))) from
        (show ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => -z.1.2)
          ((c,θ),(p,(t,φ))) by fun_prop).prodMk hA)
  have hQ := articleHalfRecenteringQTranspose_joint_contDiff.contDiffAt.comp
    ((c,θ),(p,(t,φ))) ((hm.prodMk (show ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) => z.2.1) ((c,θ),(p,(t,φ))) by fun_prop)).prodMk hR)
  have he : (articleAnnulusHalfCenterFrame c θ p).symm (annulusPosition c t φ) +
      sphereChartXAxis ≠ 0 := by
    rw [ht,hφ, articleAnnulusHalfCenterFrame_symm_center hc hc1 θ p]
    intro hh
    have hh' := congrArg (fun X : ExteriorAmbient => X.ofLp 0) hh
    norm_num [sphereChartXAxis] at hh'
  have hi := ((sphereChartInverse_contDiffAt_of_not_southPole _ he).of_le
    (show (∞ : ℕ∞ω) ≤ ω by simp)).comp
    ((c,θ),(p,(t,φ))) (show ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
        (articleAnnulusHalfCenterFrame z.1.1 z.1.2 z.2.1).symm (A z)) ((c,θ),(p,(t,φ))) by
          simp only [articleAnnulusHalfCenterFrame_inverse_apply]
          exact hQ)
  exact hi

/-- Compact families of smooth chart germs have uniform finite-order jet
bounds on a common neighbourhood. -/
theorem compact_chart_jet_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (K : Set E) (hK : IsCompact K) (n : ℕ)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ x ∈ Metric.thickening ε K,
      ContDiffAt ℝ (n+1) f x ∧ ‖iteratedFDeriv ℝ n f x‖ ≤ C := by
  let U : Set E := {x | ContDiffAt ℝ (n+1) f x}
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change ContDiffAt ℝ (n+1) f x at hx
    exact hx.eventually (by simp)
  have hKU : K ⊆ U := by
    intro x hx
    change ContDiffAt ℝ (n+1) f x
    exact (hf x hx).of_le (by exact_mod_cast (show n+1 ≤ (⊤ : ℕ∞) from le_top))
  obtain ⟨ε,hε,hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hcompact : IsCompact (Metric.cthickening ε K) := hK.cthickening
  have hcont : ContinuousOn (iteratedFDeriv ℝ n f) (Metric.cthickening ε K) := by
    intro x hx
    have hx' : ContDiffAt ℝ (n+1) f x := hsub hx
    exact (hx'.continuousAt_iteratedFDeriv (by exact_mod_cast Nat.le_succ n)).continuousWithinAt
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn hcont
  refine ⟨ε, max C 0 + 1, hε, by positivity, ?_⟩
  intro x hx
  have hx' : x ∈ Metric.cthickening ε K := Metric.thickening_subset_cthickening ε K hx
  exact ⟨hsub hx', (hC x hx').trans (by linarith [le_max_left C 0])⟩


/-- The horizontal projection and its conformal factor are smooth in the
same joint parameters as the original marked chart. -/
theorem articleActualAnnulusChart_factor_joint_contDiffAt {c θ p t φ : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (ht : t = Real.artanh c) (hφ : φ = θ) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
      (articleAnnulusVerticalCoordinates
        (articleActualAnnulusChart z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)).1) ((c,θ),(p,(t,φ))) ∧
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × (ℝ × ℝ)) =>
      sphereChartDenom (articleActualAnnulusChart z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2))
        ((c,θ),(p,(t,φ))) := by
  have hh := articleActualAnnulusChart_joint_contDiffAt (θ := θ) (p := p) hc hc1 ht hφ
  exact ⟨(articleAnnulusVerticalCoordinates_contDiff.contDiffAt.comp _ hh).fst,
    (sphereChartDenom_contDiff.of_le (by simp : (∞ : ℕ∞ω) ≤ ω)).contDiffAt.comp _ hh⟩

end SteklovLean.Realization.Finite



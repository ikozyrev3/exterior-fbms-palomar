module

public import SteklovLean.Realization.Finite.BoundaryTraceSmoothness

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false
variable {c : ℝ} {I J : Type*} [Fintype I] [Fintype J]
local instance localInstance_c6c528ee_1 : DecidableEq J := Classical.decEq J

/-- Exact derivative of the ORIGINAL other-source boundary trace. The own
even cusp is absent and every summand is genuinely differentiable. -/
theorem finiteDoublingBoundaryOtherTrace_deriv_expansion
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (d : ℝ) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective A.boundaryAngle)
    (ht : ∀ i, Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ)) (j : J) :
    deriv (finiteDoublingBoundaryOtherTrace d A j) 0 =
      (∑ k ∈ Finset.univ.erase j, A.boundaryWeight k*deriv (fun phi : ℝ =>
        boundaryCylinderPoleFieldExtension c (A.boundaryAngle k)
          (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0)+
      (∑ i, A.fullWeight i*deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension c (A.fullPole i)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0) := by
  have hcpos : 0 < c := by linarith
  have hBterms : ∀ k ∈ Finset.univ.erase j, DifferentiableAt ℝ (fun phi : ℝ =>
      A.boundaryWeight k*boundaryCylinderPoleFieldExtension c (A.boundaryAngle k)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0 := by
    intro k hk
    have hne : A.boundaryAngle j ≠ A.boundaryAngle k := fun he =>
      (Finset.mem_erase.mp hk).1 (hinj he).symm
    exact ((boundaryCylinderPoleFieldExtension_boundary_contDiffAt hcpos hc1 _ _ hne).differentiableAt
      (by simp)).const_mul _
  have hFterms : ∀ i ∈ (Finset.univ : Finset I), DifferentiableAt ℝ (fun phi : ℝ =>
      A.fullWeight i*interiorCylinderPoleFieldExtension c (A.fullPole i)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0 := by
    intro i _
    exact (interiorCylinderPoleFieldExtension_boundary_hasDerivAt hc hc1 (A.fullPole i) (ht i)
      (A.boundaryAngle j)).differentiableAt.const_mul _
  have hB := DifferentiableAt.fun_sum hBterms
  have hF := DifferentiableAt.fun_sum hFterms
  have hbase : DifferentiableAt ℝ (fun _ : ℝ => A.background/d*upsilon c (Real.artanh c)) 0 :=
    differentiableAt_const _
  have hd := ((hbase.hasDerivAt.fun_add hB.hasDerivAt).fun_add hF.hasDerivAt).deriv
  unfold finiteDoublingBoundaryOtherTrace
  dsimp only [boundaryCylinderPoint] at hd hBterms hFterms ⊢
  rw [hd,deriv_fun_sum hBterms,deriv_fun_sum hFterms]
  simp only [deriv_const,deriv_const_mul_field,zero_add]

/-- The ORIGINAL boundary force is exactly the normalized sum of OTHER
source derivatives, using the proven derivative of its prescribed odd part. -/
theorem finiteDoublingBoundaryForce_derivative_sum
    (hc : (1/2 : ℝ) ≤ c) (hc1 : c < 1) (d : ℝ) (A : FiniteDoublingData c I J)
    (hinj : Function.Injective A.boundaryAngle)
    (ht : ∀ i, Real.artanh c+1 ≤ ((A.fullPole i).1.1 : ℝ)) (j : J) :
    finiteDoublingBoundaryForce d A j =
      ((∑ k ∈ Finset.univ.erase j, A.boundaryWeight k*deriv (fun phi : ℝ =>
        boundaryCylinderPoleFieldExtension c (A.boundaryAngle k)
          (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0)+
      (∑ i, A.fullWeight i*deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension c (A.fullPole i)
        (boundaryCylinderPoint c (A.boundaryAngle j+(phi : AddCircle (2*Real.pi))))) 0))/A.boundaryWeight j := by
  rw [finiteDoublingBoundaryForce_eq_deriv_otherTrace hc hc1 d A hinj ht j,
    finiteDoublingBoundaryOtherTrace_deriv_expansion hc hc1 d A hinj ht j]

/-- Every actual interior-source boundary angular derivative has a uniform
linear rate on bounded critical offsets and ALL native angles. -/
theorem criticalInteriorSourceBoundaryForce_linear_rate {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ p : InteriorCylinderPole (realizationCriticalParameter d),
      |(p.1.1 : ℝ)-realizationCriticalHeight d| ≤ M → ∀ w : AddCircle (2*Real.pi),
      |deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension (realizationCriticalParameter d) p
        (boundaryCylinderPoint (realizationCriticalParameter d) (w+(phi : AddCircle (2*Real.pi))))) 0| ≤ C*d := by
  obtain ⟨C,hC,hbound⟩ := boundaryPoleJetSeries_far_bound 0 1
  obtain ⟨D,hD,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨2*C*Real.exp M,by positivity,?_⟩
  filter_upwards [hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hgeom hdpos hdhalf
  intro p hp w
  have hd : 0 < d := hdpos
  let x := (p.1.1 : ℝ)-realizationCriticalHeight d
  have hx : |x| ≤ M := hp
  have ht : (p.1.1 : ℝ) = realizationCriticalHeight d+x := by dsimp [x]; ring
  have hc := realizationCriticalParameter_ge_half hdhalf.le
  have hc1 := (realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0 : ℝ) 1 from ⟨hd,by linarith⟩)).2
  have hfar : Real.artanh (realizationCriticalParameter d)+1 ≤ (p.1.1 : ℝ) := by
    rw [ht]
    exact (hgeom x hx).1.le
  rw [(interiorCylinderPoleFieldExtension_boundary_hasDerivAt hc hc1 p hfar w).deriv,
    abs_mul,abs_neg,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hb := hbound _ hc hc1 (p.1.1 : ℝ)
    (Real.Angle.toReal ((p.1.2 : Real.Angle)-(w : Real.Angle))) hfar
  rw [ht,realizationCriticalHeight_exp_one_shift hd x] at hb
  have he : Real.exp (-x) ≤ Real.exp M := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).1])
  have hpow : d^(10 : ℕ) ≤ d := by
    calc
      d^10 = d*d^9 := by ring
      _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd.le (by linarith : d ≤ 1)) hd.le
      _ = d := mul_one d
  rw [← ht] at hb
  have hh := mul_le_mul hpow he (Real.exp_pos (-x)).le hd.le
  have hhh := mul_le_mul_of_nonneg_left hh hC.le
  nlinarith

/-- The ENTIRE weighted interior-source contribution to the ORIGINAL
boundary force is uniformly O(d), before original boundary-waist division. -/
theorem criticalInteriorSourceBoundaryForce_finite_sum_linear_rate {T : Type*} [Fintype T]
    {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      ∀ p : T → InteriorCylinderPole (realizationCriticalParameter d),
      (∀ i, |((p i).1.1 : ℝ)-realizationCriticalHeight d| ≤ M) →
      ∀ weight : T → ℝ, (∀ i, |weight i| ≤ W) → ∀ w : AddCircle (2*Real.pi),
      |∑ i, weight i*deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension
        (realizationCriticalParameter d) (p i)
        (boundaryCylinderPoint (realizationCriticalParameter d) (w+(phi : AddCircle (2*Real.pi))))) 0| ≤ C*d := by
  obtain ⟨B,hB,hbound⟩ := criticalInteriorSourceBoundaryForce_linear_rate hM
  refine ⟨((Fintype.card T : ℝ)*W+1)*B,by positivity,?_⟩
  filter_upwards [hbound,self_mem_nhdsWithin] with d hd hdpos
  intro p hp weight hw w
  have hd0 : 0 < d := hdpos
  calc
    _ ≤ ∑ i, |weight i*deriv (fun phi : ℝ => interiorCylinderPoleFieldExtension
        (realizationCriticalParameter d) (p i)
        (boundaryCylinderPoint (realizationCriticalParameter d) (w+(phi : AddCircle (2*Real.pi))))) 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : T, W*(B*d) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hw i) (hd (p i) (hp i) w) (abs_nonneg _) hW
    _ = (Fintype.card T : ℝ)*(W*(B*d)) := by simp
    _ ≤ ((Fintype.card T : ℝ)*W+1)*B*d := by nlinarith [mul_pos hB hd0]

end SteklovLean.Realization.Finite



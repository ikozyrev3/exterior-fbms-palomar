module

public import SteklovLean.Realization.Analytic.PhysicalNearLogPotential

@[expose] public section

/-! Moving Euclidean logarithmic potentials for arbitrary observation points,
with explicit logarithmic growth at infinity. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Set MeasureTheory

theorem physical_far_log_source_end_mass_le_global {α : ℝ≥0} (q : Source ℂ α)
    (hint : Integrable (fun z : ℂ => |values q z|) volume)
    {S : Set ℂ} (hS : MeasurableSet S) {R M : ℝ} (hR : 0<R)
    (x : ℂ) (hmass : (∫ z in S, |values q z| ∂volume)≤M) :
    let D := {z : ℂ | z∈S ∧ ‖z‖≤2 ∧ R≤‖x-z‖}
    IntegrableOn (fun z : ℂ => (1+|Real.log ‖x-z‖|)*|values q z|) D volume ∧
      (∫ z in D, (1+|Real.log ‖x-z‖|)*|values q z| ∂volume)≤
        (1+|Real.log R|+Real.log (‖x‖+2))*M := by
  let D := {z : ℂ | z∈S ∧ ‖z‖≤2 ∧ R≤‖x-z‖}
  have hm0 : MeasurableSet {z : ℂ | ‖z‖≤2} := (isClosed_le continuous_norm continuous_const).measurableSet
  have hm1 : MeasurableSet {z : ℂ | R≤‖x-z‖} :=
    (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet
  have hD : MeasurableSet D := hS.inter (hm0.inter hm1)
  obtain ⟨hi,hb⟩ := physical_far_log_source_integrable_mass_le q hint hR (by linarith [norm_nonneg x] : (1:ℝ)≤‖x‖+2) x hD (by
    intro z hz
    refine ⟨hz.2.2,?_⟩
    have h := norm_sub_le x z
    linarith [hz.2.1])
  have hm : (∫ z in D, |values q z| ∂volume)≤M := by
    apply LE.le.trans _ hmass
    exact setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall (fun z : ℂ => abs_nonneg (values q z)))
      (Filter.Eventually.of_forall (fun z hz => hz.1))
  refine ⟨hi,hb.trans (mul_le_mul_of_nonneg_left hm ?_)⟩
  have h := Real.log_nonneg (by linarith [norm_nonneg x] : (1:ℝ)≤‖x‖+2)
  positivity


theorem physical_log_source_potential_bound_global {α : ℝ≥0} (q : Source ℂ α)
    (hint : Integrable (fun z : ℂ => |values q z|) volume)
    {S : Set ℂ} (hS : MeasurableSet S) {R C N M : ℝ} (hR : 0<R) (hC : 0≤C) (hN : 0≤N)
    (hq : ∀ z : ℂ, |values q z|≤(C/R)*N)
    (hz : ∀ z∈S, 2≤‖z‖ → values q z=0)
    (hmass : (∫ z in S, |values q z| ∂volume)≤M) (x : ℂ) :
    IntegrableOn (fun z : ℂ => (1+|Real.log ‖x-z‖|)*|values q z|) S volume ∧
      (∫ z in S, (1+|Real.log ‖x-z‖|)*|values q z| ∂volume)≤
        Real.pi*C*R*(3+|Real.log R|)*N+(1+|Real.log R|+Real.log (‖x‖+2))*M := by
  let F : ℂ → ℝ := fun z => (1+|Real.log ‖x-z‖|)*|values q z|
  let D := {z : ℂ | z∈S ∧ ‖z‖≤2}
  let A := {z : ℂ | z∈S ∧ ‖z‖≤2 ∧ ‖x-z‖<R}
  let B := {z : ℂ | z∈S ∧ ‖z‖≤2 ∧ R≤‖x-z‖}
  have hD : MeasurableSet D := hS.inter (isClosed_le continuous_norm continuous_const).measurableSet
  have hB : MeasurableSet B := hS.inter
    ((isClosed_le continuous_norm continuous_const).measurableSet.inter
      (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet)
  obtain ⟨hiNear,hn⟩ := physical_near_log_source_inverse_radius_bound q hR hC hN x hq
  obtain ⟨hiFar,hf⟩ := physical_far_log_source_end_mass_le_global q hint hS hR x hmass
  have hsub : A⊆Metric.ball x R := by
    intro z hz
    simpa only [Metric.mem_ball,dist_eq_norm'] using hz.2.2
  have hiA : IntegrableOn F A volume := hiNear.mono_set hsub
  have hiB : IntegrableOn F B volume := hiFar
  have heD : D=A∪B := by
    ext z
    constructor
    · intro hz
      by_cases h : ‖x-z‖<R
      · exact Or.inl ⟨hz.1,hz.2,h⟩
      · exact Or.inr ⟨hz.1,hz.2,le_of_not_gt h⟩
    · rintro (hz|hz) <;> exact ⟨hz.1,hz.2.1⟩
  have hdis : Disjoint A B := Set.disjoint_left.mpr (by intro z ha hb; exact not_lt_of_ge hb.2.2 ha.2.2)
  have hiD : IntegrableOn F D volume := by rw [heD]; exact hiA.union hiB
  have hout : ∀ z∈S\D, F z=0 := by
    intro z hzD
    have hzn : 2≤‖z‖ := by
      by_contra h
      exact hzD.2 ⟨hzD.1,le_of_lt (lt_of_not_ge h)⟩
    change (1+|Real.log ‖x-z‖|)*|values q z|=0
    rw [hz z hzD.1 hzn,abs_zero,mul_zero]
  have hiOut : IntegrableOn F (S\D) volume := by
    apply integrableOn_zero.congr_fun _ (hS.diff hD)
    intro z hzD
    exact (hout z hzD).symm
  have hiS : IntegrableOn F S volume := by
    have h := hiD.union hiOut
    have he : D∪(S\D)=S := by
      ext z
      constructor
      · rintro (hz|hz)
        · exact hz.1
        · exact hz.1
      · intro hz
        by_cases hd : z∈D
        · exact Or.inl hd
        · exact Or.inr ⟨hz,hd⟩
    rw [he] at h
    exact h
  have heS : (∫ z in S, F z ∂volume)=∫ z in D, F z ∂volume :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS (fun _ hz => hz.1) hout
  have hNear : (∫ z in A, F z ∂volume)≤Real.pi*C*R*(3+|Real.log R|)*N := by
    apply LE.le.trans _ hn
    exact setIntegral_mono_set hiNear (Filter.Eventually.of_forall (fun z : ℂ => by
      change 0≤(1+|Real.log ‖x-z‖|)*|values q z|
      positivity)) (Filter.Eventually.of_forall hsub)
  refine ⟨hiS,?_⟩
  change (∫ z in S, F z ∂volume)≤_
  rw [heS,heD,setIntegral_union hdis hB hiA hiB]
  exact add_le_add hNear hf


end Steklov.Realization.Analytic

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.OperatorNorm
public import SteklovLean.Realization.Finite.BoundaryHalfAnnulusJetEstimate
public import SteklovLean.Realization.Finite.BridgeHeightJets
public import SteklovLean.Realization.Finite.GraphEquationDivergence

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A common quadratic estimate for slices of a jointly C⁵ family
whose value and spatial differential vanish along the centre section. -/
theorem joint_zero_jet_halfAnnulus {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {F : P × ℂ → ℝ} (hf : ContDiffAt ℝ 5 F (p,0))
    (hz : ∀ᶠ q in 𝓝 p, F (q,0) = 0 ∧ fderiv ℝ (fun z => F (q,z)) 0 = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ᶠ q in 𝓝 p, ∀ r : ℝ, 0 < r → r < t →
      let S := complexHalfAnnulus r (2*r)
      let f := fun z => F (q,z)
      MemScaledHolder S 4 α r f ∧ scaledHolderNorm S 4 α r f ≤ C*r^2 := by
  let B := 1+∑ j ∈ Finset.range 6, ‖iteratedFDeriv ℝ j F (p,0)‖
  have hB : 0 < B := by unfold B; positivity
  have hb : ∀ᶠ x in 𝓝 (p,(0:ℂ)), ∀ j ∈ Finset.range 6, ‖iteratedFDeriv ℝ j F x‖ ≤ B := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hj5 : j ≤ 5 := by simp at hj; omega
    have hc := (hf.continuousAt_iteratedFDeriv (by exact_mod_cast hj5)).norm
    have hlt : ‖iteratedFDeriv ℝ j F (p,0)‖ < B := by
      unfold B
      exact lt_add_of_pos_of_le zero_lt_one
        (Finset.single_le_sum (fun i _ => norm_nonneg (iteratedFDeriv ℝ i F (p,0))) hj)
    exact (hc.eventually_lt_const hlt).mono fun _ h => h.le
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((hf.eventually (by norm_num)).and hb)
  refine ⟨min 1 (δ/3),((4:ℝ)+1+(1+Real.pi)*(2*2:ℝ)^(1-α))*(4*B),by positivity,
    by positivity,?_⟩
  filter_upwards [hz,Metric.ball_mem_nhds p hδ] with q hq hqd r hr hrt
  intro S f
  let D := Metric.closedBall (0:ℂ) (2*r)
  have hcv : Convex ℝ D := convex_closedBall _ _
  have hzero : (0:ℂ) ∈ D := mem_closedBall_self (by positivity)
  have hsub : S ⊆ D := fun z hz => mem_closedBall.mpr (by rw [dist_zero_right]; exact hz.1.2)
  have hloc (z : ℂ) (h : z ∈ D) : ContDiffAt ℝ 5 f z ∧
      ∀ j ≤ 5, ‖iteratedFDeriv ℝ j f z‖ ≤ B := by
    have hm : (q,z) ∈ Metric.ball (p,(0:ℂ)) δ := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨hqd,(mem_closedBall.mp h).trans_lt (by linarith [lt_min_iff.mp hrt])⟩
    obtain ⟨hc,hj⟩ := hball hm
    refine ⟨hc.comp z (contDiffAt_const.prodMk contDiffAt_id),?_⟩
    intro j hj5
    exact (finite_slice_norm_le q z j (hc.of_le (by exact_mod_cast hj5))).trans
      (hj j (Finset.mem_range.mpr (by omega)))
  have hg (z : ℂ) (hz : z ∈ D) : ‖fderiv ℝ f z‖ ≤ B*(2*r) := by
    have h := hcv.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ f)
      (fun x hx => ((hloc x hx).1.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
      (C := B) (fun x hx => by
        rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
        exact (hloc x hx).2 2 (by norm_num)) hzero hz
    have hd : fderiv ℝ f 0 = 0 := hq.2
    rw [hd,sub_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa [dist_zero_right] using mem_closedBall.mp hz) hB.le)
  have hv (z : ℂ) (hz : z ∈ D) : ‖f z‖ ≤ 4*B*r^2 := by
    have h := hcv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hloc x hx).1.differentiableAt (by norm_num)) hg hzero hz
    rw [show f 0 = 0 from hq.1,sub_zero,sub_zero] at h
    have hn : ‖z‖ ≤ 2*r := by simpa [dist_zero_right] using mem_closedBall.mp hz
    exact h.trans ((mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ B*(2*r))).trans_eq (by ring))
  have hu := complexHalfAnnulus_uniqueDiffOn hr (by linarith : r < 2*r)
  have hc : ContDiffOn ℝ 5 f S := fun z hz => (hloc z (hsub hz)).1.contDiffWithinAt
  have hj : ∀ j ≤ 4+1, ∀ z ∈ S, r^j*‖iteratedFDerivWithin ℝ j f S z‖ ≤ 4*B*r^2 := by
    intro j hj z hz
    obtain ⟨hs,hb⟩ := hloc z (hsub hz)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hs.of_le (by exact_mod_cast hj)) hz]
    rcases j with _|_|j
    · simpa using hv z (hsub hz)
    · rw [pow_one,norm_iteratedFDeriv_one]
      nlinarith [mul_le_mul_of_nonneg_left (hg z (hsub hz)) hr.le,mul_nonneg hB.le (sq_nonneg r)]
    · have hp := pow_le_pow_of_le_one hr.le (lt_min_iff.mp hrt).1.le (show 2 ≤ j+2 by omega)
      nlinarith [mul_le_mul hp (hb (j+2) hj) (norm_nonneg _) (sq_nonneg r),mul_nonneg hB.le (sq_nonneg r)]
  obtain ⟨hm,hn⟩ := wide_halfAnnulus_scaled_holder_from_jets (k := 4) (Λ := 2)
    (by norm_num) hα hα1 hr (by positivity : 0 ≤ 4*B*r^2) hc hj
  exact ⟨hm,hn.trans_eq (by push_cast; ring)⟩


/-- Uniform area defect of horizontal graphs as the base parameter moves. -/
theorem joint_area_halfAnnulus {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {H : P × ℂ → ℝ} (hf : ContDiffAt ℝ 6 H (p,0))
    (hz : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun z => H (q,z)) 0 = 0)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ᶠ q in 𝓝 p, ∀ r : ℝ, 0 < r → r < t →
      let S := complexHalfAnnulus r (2*r)
      let Q := fun z => heightGraphAreaDensity (fun w => H (q,w)) z-1
      MemScaledHolder S 4 α r Q ∧ scaledHolderNorm S 4 α r Q ≤ C*r^2 := by
  let D := fun (u : ℂ) (x : P × ℂ) => fderiv ℝ (fun z => H (x.1,z)) x.2 u
  have hd (u : ℂ) : ContDiffAt ℝ 5 (D u) (p,0) := by
    have h := (hf.fderiv_right (m := 5) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0,u) : P × ℂ)))
    apply h.congr_of_eventuallyEq
    filter_upwards [hf.eventually (by norm_num)] with x hx
    have hmap := (hasFDerivAt_const x.1 x.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id x.2 (𝕜 := ℝ))
    have hh := ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp x.2 hmap).fderiv
    change fderiv ℝ (fun z => H (x.1,z)) x.2 = _ at hh
    simp [D,hh]
  let F := fun x : P × ℂ => heightGraphAreaDensity (fun w => H (x.1,w)) x.2-1
  have hF : ContDiffAt ℝ 5 F (p,0) := by
    exact (((contDiffAt_const.add ((hd 1).pow 2)).add ((hd Complex.I).pow 2)).sqrt
      (by positivity)).sub contDiffAt_const
  apply joint_zero_jet_halfAnnulus hF _ hα hα1
  have he := (continuous_id.prodMk (continuous_const (y := (0:ℂ)))).continuousAt
    (x := p)
  filter_upwards [hz,he.eventually ((hd 1).eventually (by norm_num)),
    he.eventually ((hd Complex.I).eventually (by norm_num))] with q hq h1 hI
  let B := fun z => H (q,z)
  have h0 : fderiv ℝ B 0 = 0 := hq
  refine ⟨by simp [F,heightGraphAreaDensity,hq],?_⟩
  have hd2 (u : ℂ) (hu : ContDiffAt ℝ 5 (D u) (q,0)) :
      HasFDerivAt (fun z => (fderiv ℝ B z u)^2) (0 : ℂ →L[ℝ] ℝ) 0 := by
    have hc : ContDiffAt ℝ 5 (fun z => fderiv ℝ B z u) 0 :=
      hu.comp (0:ℂ) (contDiffAt_const.prodMk contDiffAt_id)
    have h := (hc.differentiableAt (by norm_num)).hasFDerivAt
    simpa [pow_two,h0,Pi.mul_def] using h.mul h
  have h := ((((hasFDerivAt_const (1:ℝ) (0:ℂ) (𝕜 := ℝ)).add (hd2 1 h1)).add
    (hd2 Complex.I hI)).sqrt (by simp [h0,Pi.add_apply])).sub_const 1
  simpa [F,heightGraphAreaDensity,Pi.add_def,B] using h.fderiv

end SteklovLean.Realization.Finite

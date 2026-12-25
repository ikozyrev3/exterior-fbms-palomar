module

public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Topology.ContinuousMap.Units
public import SteklovLean.Realization.Finite.BridgeHeightJets

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Area density in the two orthonormal tangent coordinates, using the
coordinate partials even though the product carries the maximum norm. -/
def fullBaseDensity (B : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  Real.sqrt (1+(fderiv ℝ B x (1,0))^2+(fderiv ℝ B x (0,1))^2)

theorem fullBaseDensity_zero_jet {B : ℝ × ℝ → ℝ} (hs : ContDiffAt ℝ 2 B 0)
    (h0 : fderiv ℝ B 0 = 0) :
    fullBaseDensity B 0 = 1 ∧ fderiv ℝ (fun z => fullBaseDensity B z-1) 0 = 0 := by
  refine ⟨by simp [fullBaseDensity,h0],?_⟩
  have hd2 (u : ℝ × ℝ) :
      HasFDerivAt (fun z => (fderiv ℝ B z u)^2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have hd : ContDiffAt ℝ 1 (fun z => fderiv ℝ B z u) 0 :=
      (hs.fderiv_right (by norm_num)).clm_apply contDiffAt_const
    have h := hd.differentiableAt_one.hasFDerivAt
    simpa [pow_two,h0,Pi.mul_def] using h.mul h
  have h := ((((hasFDerivAt_const (1:ℝ) (0:ℝ × ℝ) (𝕜 := ℝ)).add (hd2 (1,0))).add
    (hd2 (0,1))).sqrt (by simp [h0,Pi.add_apply])).sub_const 1
  simpa [fullBaseDensity,Pi.add_def] using h.fderiv

/-- A uniform estimate for the graph factor of a moving full centre. -/
theorem fullBaseDensity_slices {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (H : P × (ℝ × ℝ) → ℝ) (p₀ : P) (hf : ContDiffAt ℝ 6 H (p₀,0))
    {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ p ∈ Metric.ball p₀ η, ∀ r : ℝ, 0 < r → r < η →
        let B := fun w => H (p,w)
        fderiv ℝ B 0 = 0 →
        let Q := fun x => fullBaseDensity B x - 1
        MemScaledHolder (Metric.ball 0 r) 4 α r Q ∧
        scaledHolderNorm (Metric.ball 0 r) 4 α r Q ≤ C*r^2 := by
  let D := fun (u : ℝ × ℝ) (x : P × (ℝ × ℝ)) => fderiv ℝ (fun z => H (x.1,z)) x.2 u
  have hd (u : ℝ × ℝ) : ContDiffAt ℝ 5 (D u) (p₀,0) := by
    have h := (hf.fderiv_right (m := 5) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((0,u) : P × (ℝ × ℝ))))
    apply h.congr_of_eventuallyEq
    filter_upwards [hf.eventually (by norm_num)] with x hx
    have hmap := (hasFDerivAt_const x.1 x.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id x.2 (𝕜 := ℝ))
    have hh := ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp x.2 hmap).fderiv
    change fderiv ℝ (fun z => H (x.1,z)) x.2 = _ at hh
    simp [D,hh]
  let F := fun x : P × (ℝ × ℝ) => fullBaseDensity (fun w => H (x.1,w)) x.2-1
  have hF : ContDiffAt ℝ 5 F (p₀,0) :=
    (((contDiffAt_const.add ((hd (1,0)).pow 2)).add ((hd (0,1)).pow 2)).sqrt
      (by positivity)).sub contDiffAt_const
  obtain ⟨t,C,ht,hC,hbound⟩ := flat_slices F p₀ 4 (by decide) ha ha1 hF
  obtain ⟨s,hs,hreg⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by norm_num))
  refine ⟨min t s,C,by positivity,hC,?_⟩
  intro p hp r hr hrt B h0 Q
  have hmem : (p,(0:ℝ × ℝ)) ∈ Metric.ball (p₀,0) s := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨(lt_min_iff.mp (Metric.mem_ball.mp hp)).2,hs⟩
  have hregp : ContDiffAt ℝ 6 H (p,0) := hreg hmem
  have hB : ContDiffAt ℝ 2 B 0 := (hregp.of_le (by norm_num : (2:ℕ∞ω) ≤ 6)).comp
    (0:ℝ × ℝ) (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨hz,hdz⟩ := fullBaseDensity_zero_jet hB h0
  exact hbound p (ball_subset_ball (min_le_left _ _) hp) r hr (lt_min_iff.mp hrt).1
    (sub_eq_zero.mpr hz) hdz

end SteklovLean.Realization.Finite.BridgeScale

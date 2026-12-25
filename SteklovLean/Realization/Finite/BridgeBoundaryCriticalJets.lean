module

public import SteklovLean.Realization.Finite.BoundaryKernelFrechetRate
public import SteklovLean.Realization.Finite.BoundaryPoleJointJets
public import SteklovLean.Realization.Finite.CriticalBackgroundLimits

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- Every positive-order target jet of the actual boundary pole in a
bounded critical-height window has the improved uniform d^9 rate. -/
theorem boundaryCylinderPolePullback_positive_critical_jets (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x : ℝ, |x| ≤ M →
      ∀ v : AddCircle (2*Real.pi), ∀ φ : ℝ,
      ‖iteratedFDeriv ℝ (n+1) (fun q : ℝ × ℝ =>
        boundaryCylinderPolePullback (realizationCriticalParameter d) v
          (realizationCriticalHeight d+q.1) q.2) (x,φ)‖ ≤ C*d^9 := by
  obtain ⟨Cs,hCs,hseries⟩ := boundaryPoleJetSeries_joint_allOrders_critical_compact_bound (n+1) 0 0 (K := Icc (-M) M) isCompact_Icc
  obtain ⟨Cw,hCw,hw⟩ := radialW_critical_positive_allOrders_bound n
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  let C := Cs + Cw*Real.exp (2*M)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hseries,hgeometry M hM,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
      with d hser hgeom hd hdhalf x hx v φ
  change 0 < d at hd
  have hd1 : d ≤ 1 := by linarith
  have hc := realizationCriticalParameter_mem_Ioo (d := d) ⟨hd,by linarith⟩
  have hcHalf := realizationCriticalParameter_ge_half hdhalf.le
  let c := realizationCriticalParameter d
  let T := realizationCriticalHeight d
  let P : ℝ × ℝ → ℝ := fun q => boundaryCylinderPolePullback c v (T+q.1) q.2
  let S : ℝ × ℝ → ℝ := fun q => boundaryPoleJetSeries 0 0 c (T+q.1) q.2
  let W : ℝ × ℝ → ℝ := fun q => (1/(2*d))*radialW (T+q.1)
  have hfar : Real.artanh c + 1 < T+x := (hgeom x hx).1
  have hcrit : criticality c = d := realizationCriticalParameter_criticality (by linarith : d ≤ 1)
  have heq : P =ᶠ[𝓝 (x,φ)] fun q => S q + W q := by
    have hnear : {q : ℝ × ℝ | Real.artanh c+1 < T+q.1} ∈ 𝓝 (x,φ) :=
      (isOpen_Ioi.preimage (continuous_const.add continuous_fst)).mem_nhds hfar
    filter_upwards [hnear] with q hq
    have hv := boundaryCylinderPolePullback_centered_eq_jetSeries hcHalf hc.2 (le_of_lt hq) v q.2
    rw [hcrit] at hv
    dsimp [P,S,W,c]
    have he : radialW (T+q.1)/(2*d) = (1/(2*d))*radialW (T+q.1) := by ring
    rw [← he]
    linarith
  have hS : ContDiffAt ℝ ∞ S (x,φ) := by
    have hraw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => boundaryPoleJetSeries 0 0 c q.1 q.2) (T+x,φ) := by
      apply (boundaryPoleJetSeries_joint_contDiffOn 0 0 hcHalf hc.2).contDiffAt
      exact (isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hfar,mem_univ _⟩
    have hm : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (T+q.1,q.2)) (x,φ) := by fun_prop
    exact hraw.comp (x,φ) hm
  have hW0 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => radialW (T+q.1)) (x,φ) := by fun_prop
  have hW : ContDiffAt ℝ ∞ W (x,φ) := by dsimp [W]; exact contDiffAt_const.mul hW0
  have hSjet : ‖iteratedFDeriv ℝ (n+1) S (x,φ)‖ ≤ Cs*d^10 := by
    exact hser x (abs_le.mp hx) φ
  have hWjet : ‖iteratedFDeriv ℝ (n+1) (fun q : ℝ × ℝ => radialW (T+q.1)) (x,φ)‖ ≤
      Cw*Real.exp (2*M)*d^20 := by
    let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let g : ℝ → ℝ := fun u => radialW (T+u)
    have hg : ContDiff ℝ ∞ g := radialW_contDiff.comp (contDiff_const.add contDiff_id)
    have hh := scalarLinearPullback_iteratedFDeriv_bound L isOpen_univ hg.contDiffOn (n+1)
      (x := (x,φ)) (mem_univ (x,φ))
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ..
    have hLn : ‖L‖^(n+1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hL
    have hg' := hw d M x hd hx
    calc
      _ ≤ |iteratedDeriv (n+1) g x| *‖L‖^(n+1) := hh
      _ ≤ Cw*Real.exp (2*M)*d^20 :=
        (mul_le_mul_of_nonneg_right hg' (pow_nonneg (norm_nonneg L) _)).trans
          (mul_le_of_le_one_right (by positivity) hLn)
  have hWjet' : ‖iteratedFDeriv ℝ (n+1) W (x,φ)‖ ≤ (Cw*Real.exp (2*M))*d^19 := by
    change ‖iteratedFDeriv ℝ (n+1) (fun q : ℝ × ℝ => (1/(2*d)) • radialW (T+q.1)) (x,φ)‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hW0.of_le (by simp)),norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/(2*d))]
    calc
      _ ≤ (1/(2*d))*(Cw*Real.exp (2*M)*d^20) := mul_le_mul_of_nonneg_left hWjet (by positivity)
      _ = (Cw*Real.exp (2*M)*d^19)/2 := by
        rw [show d^20 = d^19*d by ring]
        field_simp
      _ ≤ _ := by nlinarith [show 0 ≤ Cw*Real.exp (2*M)*d^19 by positivity]
  have hmain : ‖iteratedFDeriv ℝ (n+1) P (x,φ)‖ ≤ Cs*d^10 + (Cw*Real.exp (2*M))*d^19 := by
    rw [(heq.iteratedFDeriv ℝ (n+1)).eq_of_nhds,
      fun_iteratedFDeriv_add_apply (f := S) (g := W) (hS.of_le (by simp)) (hW.of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add hSjet hWjet')
  have h10 : d^10 ≤ d^9 := by nlinarith [pow_nonneg hd.le 9, mul_nonneg (pow_nonneg hd.le 9) (sub_nonneg.mpr hd1), pow_succ d 9]
  have h19 : d^19 ≤ d^9 := by
    have hrest : d^10 ≤ 1 := pow_le_one₀ hd.le hd1
    have hh := mul_le_mul_of_nonneg_left hrest (pow_nonneg hd.le 9)
    nlinarith [show d^19 = d^9*d^10 by ring]
  change ‖iteratedFDeriv ℝ (n+1) P (x,φ)‖ ≤ C*d^9
  dsimp [C]
  nlinarith [mul_le_mul_of_nonneg_left h10 hCs.le,
    mul_le_mul_of_nonneg_left h19 (show 0 ≤ Cw*Real.exp (2*M) by positivity)]

end SteklovLean.Realization.Finite



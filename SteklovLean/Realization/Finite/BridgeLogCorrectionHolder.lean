module

public import SteklovLean.Realization.Finite.BridgeLocalHolderAssembly

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField

/-- The exact removable logarithmic correction has a quadratic scaled
Holder bound, including all derivatives up to any prescribed order. -/
theorem smooth_log_correction_scaled_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      MemScaledHolder (Metric.ball (0 : ℝ × ℝ) r) k α r smoothLogarithmicPoleCorrection ∧
      scaledHolderNorm (Metric.ball (0 : ℝ × ℝ) r) k α r smoothLogarithmicPoleCorrection ≤ C*r^2 := by
  classical
  have hex (j : Fin (k+1)) := exists_smoothLogarithmicPoleCorrection_iteratedFDeriv_bound_on_compact_strip (j.1+2) 1
  choose B hB hbound using hex
  let D := 1+∑ j : Fin (k+1), B j
  have hD : 0 < D := by
    have hh : 0 ≤ ∑ j : Fin (k+1), B j := Finset.sum_nonneg (fun j _ => (hB j).le)
    dsimp [D]; linarith
  have hBD (j : Fin (k+1)) : B j ≤ D := by
    have hh : B j ≤ ∑ l : Fin (k+1), B l := Finset.single_le_sum (fun l _ => (hB l).le) (Finset.mem_univ j)
    dsimp [D]; linarith
  let K := (k:ℝ)+1+(2:ℝ)^(1-α)
  refine ⟨K*D,by dsimp [K]; positivity,?_⟩
  have hx (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall (0 : ℝ × ℝ) 1) :
      |x.1| ≤ 1 ∧ |x.2| ≤ Real.pi := by
    have hn : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    have h1 : |x.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_fst_le x
    have h2 : |x.2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_snd_le x
    constructor <;> linarith [Real.pi_gt_three]
  have hs (x : ℝ × ℝ) (hx' : x ∈ Metric.closedBall (0 : ℝ × ℝ) 1) :
      ContDiffAt ℝ ∞ smoothLogarithmicPoleCorrection x :=
    (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip x (hx x hx').2).of_le (by simp)
  have hj (j : ℕ) (hj2 : 2 ≤ j) (hjk : j ≤ k+2) (x : ℝ × ℝ)
      (hx' : x ∈ Metric.closedBall (0 : ℝ × ℝ) 1) :
      ‖iteratedFDeriv ℝ j smoothLogarithmicPoleCorrection x‖ ≤ D := by
    let l : Fin (k+1) := ⟨j-2,by omega⟩
    have he : l.1+2 = j := by dsimp [l]; omega
    have hh := hbound l x (hx x hx').1 (hx x hx').2
    rw [he] at hh
    exact hh.trans (hBD l)
  intro r hr hr1
  have hh := centered_remainder_scaled_holder k hα hα1 smoothLogarithmicPoleCorrection
    (0 : ℝ × ℝ) hD.le (by norm_num : (0:ℝ)<1) hs hj r hr hr1 hr1
  have he : (fun x : ℝ × ℝ => smoothLogarithmicPoleCorrection x-
      smoothLogarithmicPoleCorrection 0-fderiv ℝ smoothLogarithmicPoleCorrection 0 (x-0)) =
      smoothLogarithmicPoleCorrection := by
    funext x
    have hd : fderiv ℝ smoothLogarithmicPoleCorrection (0 : ℝ × ℝ) = 0 := by
      change fderiv ℝ smoothLogarithmicPoleCorrection (0,0) = 0
      exact smoothLogarithmicPoleCorrection_hasFDerivAt_zero.fderiv
    rw [show smoothLogarithmicPoleCorrection (0 : ℝ × ℝ) = 0 from smoothLogarithmicPoleCorrection_zero, hd]
    simp
  rw [he] at hh
  exact hh

/-- The literal correction in the selected weighted pole expansion is
quadratic in every puncture-centred local scaled Holder norm. -/
theorem weighted_smooth_log_correction_local_holder (k : ℕ) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r δ : ℝ) (w : ℝ × ℝ), 0 ≤ q →
      0 < r → r ≤ 1/2 → 0 < δ → δ ≤ r → ‖w‖ ≤ r →
      let D := Metric.ball w δ
      MemScaledHolder D k α r (fun x => q*smoothLogarithmicPoleCorrection x) ∧
      scaledHolderNorm D k α r (fun x => q*smoothLogarithmicPoleCorrection x) ≤ C*q*r^2 := by
  obtain ⟨C,hC,hbound⟩ := smooth_log_correction_scaled_holder k hα hα1
  refine ⟨4*C,by positivity,?_⟩
  intro q r δ w hq hr hr1 hδ hδr hw D
  have hf := hbound (2*r) (by positivity) (by linarith)
  have hsub : D ⊆ Metric.ball (0 : ℝ × ℝ) (2*r) := by
    intro x hx
    have hx' : ‖x-w‖ < δ := by simpa [D,Metric.mem_ball,dist_eq_norm] using hx
    have hh : ‖x‖ ≤ ‖x-w‖+‖w‖ := by simpa using norm_add_le (x-w) w
    change dist x 0 < 2*r
    rw [dist_zero_right]
    linarith
  have hrest := hf.1.restrict_open Metric.isOpen_ball Metric.isOpen_ball hsub
  have hrestB := (scaledHolderNorm_restrict_le Metric.isOpen_ball Metric.isOpen_ball hsub hf.1).trans hf.2
  have hm := hrest.change_radius hr
  have hn : scaledHolderNorm D k α r smoothLogarithmicPoleCorrection ≤ C*(2*r)^2 := by
    have hh := scaledHolderNorm_radius_le hrest hr (Λ := 1) (by norm_num) (by linarith : r ≤ 1*(2*r))
    have hh' : scaledHolderNorm D k α r smoothLogarithmicPoleCorrection ≤
        scaledHolderNorm D k α (2*r) smoothLogarithmicPoleCorrection := by simpa using hh
    exact hh'.trans hrestB
  have hu : UniqueDiffOn ℝ D := Metric.isOpen_ball.uniqueDiffOn
  have hqm := hm.const_smul hu q
  refine ⟨hqm,?_⟩
  change scaledHolderNorm D k α r (q • smoothLogarithmicPoleCorrection) ≤ _
  rw [scaledHolderNorm_smul D hu hm,Real.norm_eq_abs,abs_of_nonneg hq]
  nlinarith [mul_le_mul_of_nonneg_left hn hq]

/-- Joint local bound including the exact smooth logarithmic correction. -/
theorem forceBall_full_local_with_log_correction (γ b k : ℕ) [NeZero γ] [NeZero b]
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ T C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < T ∧ 0 < C ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
        ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
          z.1 = input γ b r₀ d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
          doublingSourceGamma γ b / 2 ≤ d * scale γ b r₀ d F ∧
          let A := criticalFiniteDoublingData d z.1 z.2.2.2
          let τ := waist γ b r₀ d F
          (∀ i, 1/2 ≤ A.fullWeight i) ∧
          (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) ∧
          (∀ i j : ZMod γ, i ≠ j → ∀ θ t : ℝ, |θ| ≤ T →
            0 < articlePoleNativeChordSeparation
              (finitePoleTargetSourceCoordinates t ((A.fullPole j).1.1 : ℝ)
                (doublingAngle z.1 i+θ) ((A.fullPole j).1.2))) ∧
          ∀ i : ZMod γ, ∀ w : ℝ × ℝ,
            let a := ((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d
            let p := (a,doublingAngle z.1 i)
            let r := ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖
            0 < r → r ≤ T →
            let δ := r / (4*(1+‖articlePoleRelativePlaneCLM‖))
            let bg := fun x : ℝ × ℝ => τ*(A.background/d * upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+x.1))
            let bd := fun x : ℝ × ℝ => τ*finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x
            let rest := finiteInteriorCylinderPolePullbackSumLift d
              (fun j : {j : ZMod γ // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
              (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
            let rem := fun f : (ℝ × ℝ → ℝ) => fun x => f x-f p-fderiv ℝ f p (x-p)
            let g := fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+
              (τ*A.fullWeight i)*nativeForceCentredError d a x+
              (τ*A.fullWeight i)*smoothLogarithmicPoleCorrection x
            let D := Metric.ball w δ
            MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
              C*(τ*A.fullWeight i)*(1+|Real.log r|)*r^2 := by
  obtain ⟨r₀,T₀,C₀,hr₀,hchosen,hT₀,hC₀,hbranch⟩ := forceBall_full_local_scaled_holder γ b k hα hα1
  obtain ⟨C₁,hC₁,hcorrection⟩ := weighted_smooth_log_correction_local_holder k hα hα1
  refine ⟨r₀,min T₀ (1/2),C₀+C₁,hr₀,hchosen,by positivity,by positivity,?_⟩
  filter_upwards [hbranch] with d hb F hF
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hfull⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (hθ.trans (min_le_left _ _))),?_⟩
  intro i w a p r hr hrT δ bg bd rest rem g D
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let q := τ*A.fullWeight i
  let u := fun x => rem bg (p+x)+rem bd (p+x)+τ*rem rest (p+x)+q*nativeForceCentredError d a x
  let v := fun x => q*smoothLogarithmicPoleCorrection x
  have hq : 0 ≤ q := by
    dsimp [q,τ]
    have hh := hw i
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 4*(1+‖articlePoleRelativePlaneCLM‖))).2
    have hh := norm_nonneg articlePoleRelativePlaneCLM
    nlinarith
  have hwr : ‖w‖ ≤ r := nativeFixedSource_radius_bounds a w |>.1
  have hu := hfull i w hr (hrT.trans (min_le_left _ _))
  have hv := hcorrection q r δ w hq hr (hrT.trans (min_le_right _ _)) hδ hδr hwr
  have hd : UniqueDiffOn ℝ D := Metric.isOpen_ball.uniqueDiffOn
  have hm : MemScaledHolder D k α r (fun x => u x+v x) := hu.1.add hv.1 hd
  have hn := scaledHolderNorm_add_le hd hu.1 hv.1
  have he : g = fun x => u x+v x := by funext x; dsimp [g,u,v,q]
  rw [he]
  refine ⟨hm,hn.trans ?_⟩
  have hlog : 1 ≤ 1+|Real.log r| := by linarith [abs_nonneg (Real.log r)]
  have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ C₁*q*r^2 by positivity)
  dsimp [q] at *
  nlinarith [hu.2,hv.2]

end SteklovLean.Realization.Finite.BridgeScale



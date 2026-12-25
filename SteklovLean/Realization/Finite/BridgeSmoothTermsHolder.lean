module

public import SteklovLean.Realization.Finite.BridgeBackgroundScaledHolder
public import SteklovLean.Realization.Finite.BridgeBalancedOtherHolder
public import SteklovLean.Realization.Finite.BridgeBoundaryScaledHolder
public import SteklovLean.Realization.Finite.ShiftNormAlgebra

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder ForceBallField

/-- The actual background, boundary poles and all nonselected full poles
have a joint waist-scaled Holder remainder on one balanced branch. -/
theorem forceBall_smooth_terms_scaled_holder (γ b k : ℕ) [NeZero γ] [NeZero b]
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ r₀ L T C : ℝ, 0 < r₀ ∧ r₀ = ForceBallField.branchRadius γ b ∧ 0 < L ∧ 0 < T ∧ 0 < C ∧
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
          ∀ i : ZMod γ, ∀ r : ℝ, 0 < r → r ≤ T →
            let p := (((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d,doublingAngle z.1 i)
            let bg := fun x : ℝ × ℝ => τ*(A.background/d * upsilon (realizationCriticalParameter d) (realizationCriticalHeight d+x.1))
            let bd := fun x : ℝ × ℝ => τ*finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x
            let rest := finiteInteriorCylinderPolePullbackSumLift d
              (fun j : {j : ZMod γ // j ≠ i} => ((A.fullPole j.1).1.1 : ℝ)-realizationCriticalHeight d)
              (fun j => (A.fullPole j.1).1.2) (fun j => A.fullWeight j.1)
            let rem := fun f : (ℝ × ℝ → ℝ) => fun x => f x-f p-fderiv ℝ f p (x-p)
            let g := fun x => rem bg x+rem bd x+τ*rem rest x
            let D := Metric.ball p r
            MemScaledHolder D k α r g ∧ scaledHolderNorm D k α r g ≤
              C*(τ*A.fullWeight i)*r^2 := by
  classical
  obtain ⟨r₀,L,T₀,Co,hr₀,hchosen,hL,hT₀,hCo,hbranch⟩ := forceBall_weighted_other_poles_scaled_holder γ b k hα hα1
  obtain ⟨Cb,hCb,hbackground⟩ := critical_background_weighted_scaled_holder k hα hα1 2 (by norm_num)
  obtain ⟨Cp,hCp,hboundary⟩ := boundaryPole_native_weighted_scaled_holder (J := ZMod b) k hα hα1 2 (by norm_num)
  let T := min T₀ 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hT0 : T ≤ T₀ := min_le_left _ _
  have hT1 : T ≤ 1 := min_le_right _ _
  let C := 2*L*(Cb+Cp)+Co*L
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨_,_,hgeometry⟩ := selfForceR1_allOrders_critical_eventually_uniform_bound 0
  refine ⟨r₀,L,T,C,hr₀,hchosen,hL,hT,hC,?_⟩
  filter_upwards [hbranch,hbackground,hboundary,hgeometry 2 (by norm_num),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d hb hbg hbd hgeo hdpos hdhalf F hF
  have hd1 : d < 1 := by linarith
  change 0 < d at hdpos
  have hlog : 0 ≤ Real.log (1/d) := Real.log_nonneg (by apply (le_div_iff₀ hdpos).2; linarith)
  have hrate : d*Real.log (1/d) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0 < 1/d by positivity)) hdpos.le
    have he : d*(1/d-1) = 1-d := by field_simp
    rw [he] at hh
    linarith
  have hd9 : d^9 ≤ 1 := pow_le_one₀ hdpos.le hd1.le
  obtain ⟨z,hz,hres,hscale,hw,hpos,hgap,hbg0,hbd0,hfull,hother⟩ := hb F hF
  refine ⟨z,hz,hres,hscale,hw,hpos,(fun i j hij θ t hθ => hgap i j hij θ t (hθ.trans hT0)),?_⟩
  intro i r hr hrT p bg bd rest rem g D
  let A := criticalFiniteDoublingData d z.1 z.2.2.2
  let τ := waist γ b r₀ d F
  let a := τ*A.fullWeight i
  have hτ : 0 ≤ τ := (Real.exp_pos _).le
  have hwi : 1/2 ≤ A.fullWeight i := hw i
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hr0 : r ≤ T₀ := hrT.trans hT0
  have hr1 : r ≤ 1 := hrT.trans hT1
  have htarget (x : ℝ × ℝ) (hx : x ∈ Metric.closedBall p T) : |x.1| ≤ (2:ℝ) := by
    have hn : ‖x-p‖ ≤ T := by simpa [Metric.mem_closedBall,dist_eq_norm] using hx
    have hfst : |x.1-p.1| ≤ T := (by simpa [Real.norm_eq_abs] using norm_fst_le (x-p) : |x.1-p.1| ≤ ‖x-p‖) |>.trans hn
    have hp : |p.1| ≤ 1 := hpos i
    have hh := abs_add_le (x.1-p.1) p.1
    have he : x.1-p.1+p.1 = x.1 := by ring
    rw [he] at hh
    linarith
  have hpT : p ∈ Metric.closedBall p T := Metric.mem_closedBall_self hT.le
  have hraw := finiteBoundaryPoleSumLift_contDiffAt_far d A.boundaryAngle A.boundaryWeight p hdpos hdhalf (hgeo p.1 (htarget p hpT)).1
  have hdiff : DifferentiableAt ℝ (finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight) p := hraw.differentiableAt (by simp)
  have hbdEq : rem bd = fun x => τ*(finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight x-
      finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight p-
        fderiv ℝ (finiteDoublingBoundaryPoleSumLift d A.boundaryAngle A.boundaryWeight) p (x-p)) := by
    funext x
    dsimp [rem,bd]
    rw [fderiv_const_mul hdiff τ,smul_apply]
    ring
  have hbg' := hbg A.background τ p T hτ hT htarget r hr hr1 hrT
  have hbd' := hbd A.boundaryAngle A.boundaryWeight p T τ hT hτ htarget r hr hr1 hrT
  have ho := hother i r hr hr0
  have hu : UniqueDiffOn ℝ D := Metric.isOpen_ball.uniqueDiffOn
  have hgm : MemScaledHolder D k α r (rem bg) := hbg'.1
  have hpm : MemScaledHolder D k α r (rem bd) := by rw [hbdEq]; exact hbd'.1
  have hom : MemScaledHolder D k α r (fun x => τ*rem rest x) := ho.1
  have hm : MemScaledHolder D k α r g := (hgm.add hpm hu).add hom hu
  refine ⟨hm,?_⟩
  have hn := scaledHolderNorm_add_le hu (hgm.add hpm hu) hom
  have hn' := scaledHolderNorm_add_le hu hgm hpm
  have hbgB : scaledHolderNorm D k α r (rem bg) ≤ (2*L*Cb)*a*r^2 := by
    have hh1 : τ*|A.background| * Cb*d*Real.log (1/d)*r^2 ≤ τ*L*Cb*r^2 := by
      have hh := mul_le_mul_of_nonneg_right hbg0 (show 0 ≤ τ*Cb*(d*Real.log (1/d))*r^2 by positivity)
      have hh' := mul_le_mul_of_nonneg_left hrate (show 0 ≤ τ*L*Cb*r^2 by positivity)
      nlinarith
    have hh2 : τ*L*Cb*r^2 ≤ (2*L*Cb)*a*r^2 := by
      have hh := mul_nonneg (show 0 ≤ 2*A.fullWeight i-1 by linarith) (show 0 ≤ τ*L*Cb*r^2 by positivity)
      dsimp [a]; nlinarith
    exact hbg'.2.trans (hh1.trans hh2)
  have hbdB : scaledHolderNorm D k α r (rem bd) ≤ (2*L*Cp)*a*r^2 := by
    have hh1 : τ*Cp*d^9*(∑ j, |A.boundaryWeight j|)*r^2 ≤ τ*L*Cp*r^2 := by
      have hh := mul_le_mul_of_nonneg_right hbd0 (show 0 ≤ τ*Cp*d^9*r^2 by positivity)
      have hh' := mul_le_mul_of_nonneg_left hd9 (show 0 ≤ τ*L*Cp*r^2 by positivity)
      nlinarith
    have hh2 : τ*L*Cp*r^2 ≤ (2*L*Cp)*a*r^2 := by
      have hh := mul_nonneg (show 0 ≤ 2*A.fullWeight i-1 by linarith) (show 0 ≤ τ*L*Cp*r^2 by positivity)
      dsimp [a]; nlinarith
    rw [hbdEq]
    exact hbd'.2.trans (hh1.trans hh2)
  have hoB : scaledHolderNorm D k α r (fun x => τ*rem rest x) ≤ Co*L*a*r^2 := ho.2
  have hsum : scaledHolderNorm D k α r g ≤ (2*L*Cb)*a*r^2+(2*L*Cp)*a*r^2+Co*L*a*r^2 := by linarith
  exact hsum.trans_eq (by dsimp [C]; ring)

end SteklovLean.Realization.Finite.BridgeScale



module

public import SteklovLean.Realization.Finite.BoundaryCriticalBackgroundPhysicalJets
public import SteklovLean.Realization.Finite.StackingRobinHolder
public import SteklovLean.Realization.Finite.StackingSeparatedJets

@[expose] public section

noncomputable section
open Set Filter Metric Function Asymptotics
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Uniform physical estimate for any signed sum of separated sources.
The bound is proportional to the total absolute mass even when the
source set is empty or all coefficients vanish. -/
theorem fixedAnnulus_separated_physical_holder {c a b η α : ℝ}
    (hc : 1/2 ≤ c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ha : 0 < a) (hb : b < 2*Real.pi) (hα : 0 < α) (hα1 : α < 1)
    (hη : 0 < η) (W : ℝ × ℝ → ℝ × ℝ) (hsmooth : ContDiffAt ℝ ∞ W 0)
    (hinv : ∀ x ∈ Metric.closedBall (0:ℝ × ℝ) η,
      nativeBoundaryHorizontal c 0 (W x) = x ∧ ‖W x‖ ≤ 4*‖x‖ ∧ (0 ≤ (W x).1 ↔ 0 ≤ x.1)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ θ : Real.Angle,
      ∀ {I : Type} [Fintype I] (v : I → AddCircle (2*Real.pi)) (ψ z : I → ℝ),
      (∀ i, v i+(ψ i : AddCircle (2*Real.pi)) = θ) → (∀ i, ψ i ∈ Icc a b) →
      let F := nativeSeparatedBoundarySum (c := c) θ v z
      let β := ∑ i, z i*deriv (fun y => boundaryCylinderPolePullback c (v i) (Real.artanh c) y) (ψ i)
      let mass := ∑ i, |z i|
      let Q := fun ξ : ℂ => nativeBoundaryVerticalDenom c (Real.Angle.toReal θ) (W (ξ.re,ξ.im))*
        F (W (ξ.re,ξ.im))-(F 0+(c⁻¹*β)*ξ.im)
      ∀ r : ℝ, 0 < r → r < δ/8 →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ C*mass*r^2 := by
  obtain ⟨ρ,A,hρ,hA,hsum⟩ := fixedAnnulus_separated_disk_jets hc hc1 hd ha hb
  obtain ⟨δ,K,hδ,hK,hvert⟩ := fixedAnnulus_verticalRobin_disk_holder
    (by linarith : 0 < c) hc1 hα hα1 hρ hη W hsmooth hinv
  refine ⟨δ,K*A,hδ,by positivity,?_⟩
  intro θ I inst v ψ z hphase hsep F β mass Q r hr hr'
  let S := complexHalfAnnulus r (2*r)
  obtain ⟨hF,hFb⟩ := hsum θ v ψ z hphase hsep
  have hjet := nativeSeparatedBoundarySum_explicit_quadratic_log hc hc1 hd θ v ψ z hphase
    (fun i => separatedAngle_nonzero ha hb (hsep i)) (fun i => by
      rw [abs_of_pos (ha.trans_le (hsep i).1)]
      exact (hsep i).2.trans_lt hb)
  have hm : 0 ≤ mass := Finset.sum_nonneg fun i _ => by positivity
  have hest (e : ℝ) (he : 0 < e) :
      MemScaledHolder S 4 α r Q ∧ scaledHolderNorm S 4 α r Q ≤ K*(A*mass+e)*r^2 :=
    hvert θ F β (A*mass+e) (by positivity) hF
      (fun q hq i hi => (hFb q hq i hi).trans (le_add_of_nonneg_right he.le))
      hjet r hr hr'
  refine ⟨(hest 1 one_pos).1,?_⟩
  rw [mul_assoc K A mass]
  have htend : Tendsto (fun e : ℝ => K*(A*mass+e)*r^2) (𝓝[>] 0) (𝓝 (K*(A*mass)*r^2)) := by
    simpa using (show Continuous (fun e : ℝ => K*(A*mass+e)*r^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  exact ge_of_tendsto htend (eventually_mem_nhdsWithin.mono (fun e he => (hest e he).2))

/-- The normalized radial background loses its complete first jet at
the marked centre, uniformly over the angle. -/
theorem fixedAnnulus_background_physical_holder {c α : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hα : 0 < α) (hα1 : α < 1)
    (W : ℝ × ℝ → ℝ × ℝ) (hsmooth : ContDiffAt ℝ ∞ W 0) (hw : W 0 = 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ φ : Real.Angle,
      let Q : ℂ → ℝ := fun z => nativeBoundaryVerticalDenom c φ.toReal (W (z.re,z.im))*
        upsilon c (Real.artanh c+(W (z.re,z.im)).1)-1
      ∀ r : ℝ, 0 < r → r < δ →
        MemScaledHolder (complexHalfAnnulus r (2*r)) 4 α r Q ∧
        scaledHolderNorm (complexHalfAnnulus r (2*r)) 4 α r Q ≤ C*r^2 := by
  let F := fun w : ℝ × ℝ => nativeBoundaryVerticalDenom c 0 w * upsilon c (Real.artanh c+w.1)
  let P := F ∘ W
  have hf : ContDiffAt ℝ ∞ F 0 := (nativeBoundaryVerticalDenom_smooth hc hc1 0).mul
    ((upsilon_contDiff c).contDiffAt.comp 0 (by fun_prop))
  have hp : ContDiffAt ℝ ∞ P 0 := (show ContDiffAt ℝ ∞ F (W 0) by rw [hw]; exact hf).comp 0 hsmooth
  obtain ⟨h0,hder⟩ := native_verticalBackground_center_jet hc hc1 0
  have hp0 : P 0 = 1 := by unfold P; rw [comp_apply,hw]; exact h0
  have hd : HasFDerivAt P (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    have hdF : HasFDerivAt F (0 : (ℝ × ℝ) →L[ℝ] ℝ) (W 0) := by rw [hw]; exact hder
    simpa [P] using hdF.comp 0 (hsmooth.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨ε,B,hε,hB,hjets⟩ := smoothGerm_finite_jets_bound P hp 4
  let δ₀ := ε/2
  have hδ₀ : 0 < δ₀ := by unfold δ₀; positivity
  have hinc : Metric.closedBall (0:ℝ × ℝ) δ₀ ⊆ Metric.ball 0 ε :=
    closedBall_subset_ball (by unfold δ₀; linarith)
  let T := Metric.closedBall (0:ℝ × ℝ) δ₀ ∩ {x | 0 ≤ x.1}
  have hTU : UniqueDiffOn ℝ T := nativeClosedHalfDisk_uniqueDiffOn hδ₀
  have h0T : (0:ℝ × ℝ) ∈ T := by simp [T,hδ₀.le]
  have hP : ContDiffOn ℝ 5 P T := fun x hx => (hjets x (hinc hx.1)).1.contDiffWithinAt
  have hL : fderivWithin ℝ P T 0 = 0 := hd.hasFDerivWithinAt.fderivWithin (hTU 0 h0T)
  have hbound (x : ℝ × ℝ) (hx : x ∈ T) (j : ℕ) (hj : j ≤ 5) :
      ‖iteratedFDerivWithin ℝ j P T x‖ ≤ B := by
    have hp := (hjets x (hinc hx.1))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hTU (hp.1.of_le (by exact_mod_cast hj)) hx]
    exact hp.2 j hj
  let R : ℝ × ℝ → ℝ := fun x => P x-(P 0+fderivWithin ℝ P T 0 x)
  have hR := closedHalfDisk_centered_weighted_jets hδ₀ hB.le P hP hbound
  change ContDiffOn ℝ 5 R T ∧ ∀ x ∈ T, ‖x‖ ≤ 1 → ∀ j ≤ 5,
    ‖x‖^j*‖iteratedFDerivWithin ℝ j R T x‖ ≤ B*‖x‖^2 at hR
  have heq : R = fun x => P x-1 := by funext x; simp [R,hp0,hL]
  have hh := closedHalfDisk_weightedJets_complex_holder hδ₀ hB hα hα1 R hR.1 hR.2
  refine ⟨min (δ₀/8) (1/4),(5+(1+Real.pi)*(4:ℝ)^(1-α))*(128*B),by positivity,by positivity,?_⟩
  intro φ Q r hr hr'
  have h := hh r hr hr'
  rw [heq] at h
  unfold Q
  rw [nativeBoundaryVerticalDenom_rotate]
  exact h


end SteklovLean.Realization.Finite

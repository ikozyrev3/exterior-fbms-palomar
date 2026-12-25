module

public import SteklovLean.Realization.Finite.BridgeForceNormalized
public import SteklovLean.Realization.Finite.BridgeLogTail
public import SteklovLean.Realization.Finite.BridgeRadialProfile

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

def ringForceParams (a k b c K R : ℝ) : ForceParams :=
  ((a/R,a,a*k/4,b),c,(a/R)^2*(K-Real.log (a/R)))

def ringForceArgs (half : Bool) (z : ForceParams × ℂ) : ForceParams :=
  let x := z.2
  let p := z.1.1
  ((p.1/‖x‖,if half then p.2.1*articleBridgeHalfA x.arg else 0,
      if half then p.2.1*articleBridgeHalfE x.arg else 0,p.2.2.1*harmonic x),
    (p.2.2.2*x.re+z.1.2.1*x.im)/‖x‖,(z.1.2.2+p.1^2*Real.log ‖x‖)/‖x‖^2)

theorem matching_compact (half : Bool) : IsCompact (matchingRing half 1) := by
  have h : IsCompact (closedAnnulus 1 4 (E := ℂ)) := by
    apply (isCompact_closedBall (0:ℂ) 4).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · intro x hx
      simpa [Metric.mem_closedBall] using hx.2
  cases half
  · simpa [matchingRing] using h
  · simpa [matchingRing,complexHalfAnnulus] using
      h.inter_right (isClosed_le continuous_const Complex.continuous_re)

theorem matching_norm {half : Bool} {x : ℂ} (hx : x ∈ matchingRing half 1) :
    1 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 := by
  cases half <;> simp [matchingRing] at hx
  · exact hx
  · exact hx.1

theorem ring_args_smooth {half : Bool} (p : ForceParams) {x : ℂ}
    (hx : x ∈ matchingRing half 1) :
    ContDiffAt ℝ ∞ (ringForceArgs half) (p,x) := by
  have hn : 0 < ‖x‖ := lt_of_lt_of_le one_pos (matching_norm hx).1
  have hm : ContDiffAt ℝ ∞ (fun z : ForceParams × ℂ => ‖z.2‖) (p,x) :=
    contDiffAt_snd.norm ℝ (norm_pos_iff.mp hn)
  have hre : ContDiffAt ℝ ∞ (fun z : ForceParams × ℂ => z.2.re) (p,x) :=
    Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
  have him : ContDiffAt ℝ ∞ (fun z : ForceParams × ℂ => z.2.im) (p,x) :=
    Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
  have hh : ContDiffAt ℝ ∞ (fun z : ForceParams × ℂ => harmonic z.2) (p,x) :=
    ((hre.pow 2).sub (him.pow 2)).div (hm.pow 2) (pow_ne_zero _ hn.ne')
  unfold ringForceArgs
  cases half
  · simp only [Bool.false_eq_true,ite_false]
    fun_prop (disch := first | exact hn.ne' | exact pow_ne_zero _ hn.ne')
  · have ht : ContDiffAt ℝ ∞ (fun z : ForceParams × ℂ => z.2.arg) (p,x) :=
      (angle_smooth (by simpa [matchingRing] using hx)).comp (p,x) contDiffAt_snd
    simp only [ite_true]
    unfold articleBridgeHalfA articleBridgeHalfE
    fun_prop (disch := first | exact hn.ne' | exact pow_ne_zero _ hn.ne')

theorem ring_args_eq (half : Bool) (a k b c K R : ℝ) (ha : 0 < a) (hr : 0 < R)
    {x : ℂ} (hx : x ∈ matchingRing half 1) :
    ringForceArgs half (ringForceParams a k b c K R,x) =
      forceInputs half a k b c K (a/‖R • x‖) (R • x).arg := by
  have hn : 0 < ‖x‖ := lt_of_lt_of_le one_pos (matching_norm hx).1
  have hh := harmonic_angle hn
  rw [← Real.Angle.coe_nsmul,Real.Angle.cos_coe,two_nsmul,← two_mul] at hh
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,← div_div,
    Complex.real_smul,Complex.arg_real_mul _ hr]
  unfold ringForceArgs ringForceParams forceInputs
  dsimp only
  rw [hh,Real.log_div (div_pos ha hr).ne' hn.ne']
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · dsimp only
      rw [Complex.cos_arg (norm_pos_iff.mp hn),Complex.sin_arg]
      ring
    · dsimp only
      ring

theorem ring_args_small (half : Bool) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Metric.closedBall (0:ForceParams) δ,
      ∀ x ∈ matchingRing half 1, ‖ringForceArgs half (p,x)‖ < ε := by
  let S := {z | ‖ringForceArgs half z‖ < ε}
  have hi : ({0} : Set ForceParams) ×ˢ matchingRing half 1 ⊆ interior S := by
    rintro ⟨p,x⟩ ⟨hp,hx⟩
    obtain rfl : p = 0 := hp
    have hz : ringForceArgs half (0,x) = 0 := by
      cases half <;> simp [ringForceArgs]
    exact mem_interior_iff_mem_nhds.mpr
      ((ring_args_smooth 0 hx).continuousAt.norm.eventually_lt_const (by simpa [hz] using he))
  obtain ⟨U,V,hu,_,h0,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    (matching_compact half) isOpen_interior hi
  obtain ⟨δ,hd,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (h0 (mem_singleton 0)))
  exact ⟨δ,hd,fun p hp x hx => show (p,x) ∈ S from interior_subset (h (show (p,x) ∈ U ×ˢ V from ⟨hb hp,hv hx⟩))⟩

end SteklovLean.Realization.Finite.BridgeScale



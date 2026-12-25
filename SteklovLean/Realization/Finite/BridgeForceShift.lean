module

public import SteklovLean.Realization.Finite.BridgeForceCorrection

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1400000

/-- Separate the active coefficients from the parameters that determine the inverse. -/
def forceProfile (half : Bool) (Y : ForceParams → ℝ) (z : (ForceParams × ForceParams) × ℂ) : ℝ :=
  let w := ringForceArgs half (z.1.1,z.2)
  let v := ringForceArgs half (z.1.2,z.2)
  forceCorrection (fun _ => Y w) ((w.1.1,v.1.2),v.2.1,w.2.2)

def forceShift (half : Bool) (Y : ForceParams → ℝ)
    (w : (ForceParams × ForceParams) × ℝ × ℂ) : ℝ × ℝ :=
  let x := w.2.2
  let r := (‖x‖ + w.2.1 * forceProfile half Y (w.1,x))/16
  (r*(x.re/‖x‖),r*(x.im/‖x‖))

theorem force_shift_bounds {ε : ℝ} {Y : ForceParams → ℝ} (half : Bool)
    (he : 0 < ε) (hu : ε ≤ 1/4)
    (hY : ∀ p : ForceParams, ‖p‖ < ε → ContDiffAt ℝ 6 Y p ∧ 1/2 < Y p) :
    ∃ d δ D : ℝ, 0 < d ∧ 0 < δ ∧ 1 ≤ D ∧
      ∀ p ∈ Metric.closedBall (0:ForceParams) d ×ˢ Metric.closedBall (0:ForceParams) 1,
      ∀ t ∈ Icc (-δ) δ, ∀ x ∈ matchingRing half 1,
        let f := fun z => forceShift half Y (p,z)
        ‖f (t,x)‖ < 1 ∧ ContDiffAt ℝ 6 f (t,x) ∧
          ∀ i : ℕ, 1 ≤ i → i ≤ 6 → ‖iteratedFDeriv ℝ i f (t,x)‖ ≤ D := by
  obtain ⟨d,hd,h⟩ := ring_args_small half he
  refine ⟨d,?_⟩
  let S := matchingRing half 1
  have hS := matching_compact half
  let P := Metric.closedBall (0:ForceParams) d ×ˢ Metric.closedBall (0:ForceParams) 1
  have hK : IsCompact P := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hP (p) (hp : p ∈ P) (x) (hx : x ∈ S) :
      ContDiffAt ℝ 6 (forceProfile half Y) (p,x) := by
    let w := ringForceArgs half (p.1,x)
    have hw : ‖w‖ < ε := h p.1 hp.1 x hx
    obtain ⟨hy,hy'⟩ := hY w hw
    have hq : |w.1.1| < ε := by
      simp only [Prod.norm_def,max_lt_iff,Real.norm_eq_abs] at hw
      exact hw.1.1
    have hs : 0 < (Y w)^2-w.1.1^2 := by nlinarith [sq_abs w.1.1,abs_nonneg w.1.1]
    have hl : 0 < Y w+Real.sqrt ((Y w)^2-w.1.1^2) := by linarith [Real.sqrt_nonneg ((Y w)^2-w.1.1^2)]
    have hy0 : Y w ≠ 0 := by linarith
    have hw' : ContDiffAt ℝ 6 (fun z : (ForceParams × ForceParams) × ℂ =>
        ringForceArgs half (z.1.1,z.2)) (p,x) :=
      ((ring_args_smooth p.1 hx).of_le (by simp)).comp (p,x) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hv : ContDiffAt ℝ 6 (fun z : (ForceParams × ForceParams) × ℂ =>
        ringForceArgs half (z.1.2,z.2)) (p,x) :=
      ((ring_args_smooth p.2 hx).of_le (by simp)).comp (p,x) (contDiffAt_fst.snd.prodMk contDiffAt_snd)
    have hyw := hy.comp (p,x) hw'
    unfold forceProfile forceCorrection
    dsimp only
    fun_prop (disch := first | exact hs.ne' | exact hl.ne' | exact hy0 | exact pow_ne_zero _ hy0)
  obtain ⟨M,hM⟩ := (hK.prod hS).exists_bound_of_continuousOn
    (show ContinuousOn (forceProfile half Y) (P ×ˢ S) from
      fun z hz => (hP _ hz.1 _ hz.2).continuousAt.continuousWithinAt)
  let K := P ×ˢ (Icc (-1:ℝ) 1 ×ˢ S)
  have hs (w : (ForceParams × ForceParams) × ℝ × ℂ) (hw : w ∈ K) : ContDiffAt ℝ 6 (forceShift half Y) w := by
    have hn : 0 < ‖w.2.2‖ := lt_of_lt_of_le one_pos (matching_norm hw.2.2).1
    have hm : ContDiffAt ℝ 6 (fun z : (ForceParams × ForceParams) × ℝ × ℂ => ‖z.2.2‖) w :=
      contDiffAt_snd.snd.norm ℝ (norm_pos_iff.mp hn)
    have hre := (Complex.reCLM.contDiff (n := 6)).contDiffAt.comp w
      (show ContDiffAt ℝ 6 (fun z : (ForceParams × ForceParams) × ℝ × ℂ => z.2.2) w from contDiffAt_snd.snd)
    have him := (Complex.imCLM.contDiff (n := 6)).contDiffAt.comp w
      (show ContDiffAt ℝ 6 (fun z : (ForceParams × ForceParams) × ℝ × ℂ => z.2.2) w from contDiffAt_snd.snd)
    have hh : ContDiffAt ℝ 6 (fun z : (ForceParams × ForceParams) × ℝ × ℂ => forceProfile half Y (z.1,z.2.2)) w :=
      (hP _ hw.1 _ hw.2.2).comp w (contDiffAt_fst.prodMk contDiffAt_snd.snd)
    unfold forceShift
    dsimp only
    have hr := (hm.add (contDiffAt_snd.fst.mul hh)).div_const 16
    exact (hr.mul (hre.div hm hn.ne')).prodMk (hr.mul (him.div hm hn.ne'))
  let J := fun w => ∑ j ∈ Finset.range 7, ‖iteratedFDeriv ℝ j (forceShift half Y) w‖
  have hJ : ContinuousOn J K := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    unfold J ContinuousAt
    apply tendsto_finsetSum
    intro i hi
    exact ((hs w hw).continuousAt_iteratedFDeriv (by
      exact_mod_cast (show i ≤ 6 from Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).norm
  obtain ⟨N,hN⟩ := (hK.prod (isCompact_Icc.prod hS)).exists_bound_of_continuousOn hJ
  refine ⟨min 1 (1/(|M|+1)),|N|+1,hd,by positivity,by linarith [abs_nonneg N],?_⟩
  intro p hp t ht x hx f
  have hw : (p,t,x) ∈ K := ⟨hp,⟨(neg_le_neg (min_le_left _ _)).trans ht.1,(le_min_iff.mp ht.2).1⟩,hx⟩
  refine ⟨?_,(hs _ hw).comp (t,x) (contDiffAt_const.prodMk contDiffAt_id),?_⟩
  · have hb : |t * forceProfile half Y (p,x)| ≤ 1 := by
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (show |forceProfile half Y (p,x)| ≤ |M|+1 from
        (hM (p,x) ⟨hp,hx⟩).trans (by linarith [le_abs_self M])) (abs_nonneg t)).trans
      exact (le_div_iff₀ (by positivity : 0 < |M|+1)).mp (le_min_iff.mp (abs_le.mpr ht)).2
    have hr : |(‖x‖ + t * forceProfile half Y (p,x))/16| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,
        show ‖x‖ ≤ 4 from (matching_norm hx).2,norm_nonneg x]
    unfold f forceShift
    dsimp only
    rw [← Complex.cos_arg (norm_pos_iff.mp (lt_of_lt_of_le one_pos (matching_norm hx).1)),← Complex.sin_arg,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul]
    exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans_lt hr,
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans_lt hr⟩
  · intro i _ hi
    apply (finite_slice_norm_le (f := forceShift half Y) p (t,x) i
      ((hs _ hw).of_le (by exact_mod_cast hi))).trans
    apply le_trans _ ((le_abs_self (J (p,t,x))).trans ((hN _ hw).trans
      (by linarith [le_abs_self N])))
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j (forceShift half Y) (p,t,x)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))

theorem force_profile_scale (half : Bool) (Y : ForceParams → ℝ) (p : ForceParams) :
    ∃ v : ForceParams, ‖v‖ ≤ 1 ∧ ∀ x : ℂ,
      ‖p-passive p‖ * forceProfile half Y ((p,v),x) =
        forceCorrection Y (ringForceArgs half (p,x)) := by
  let t := ‖p-passive p‖
  let v := t⁻¹ • (p-passive p)
  have ht : 0 ≤ t := norm_nonneg _
  have hv : t • v = p-passive p := by
    by_cases h : t = 0
    · have he := norm_eq_zero.mp h
      rw [h,zero_smul,he]
    exact smul_inv_smul₀ h _
  refine ⟨v,?_,?_⟩
  · unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht)]
    change t⁻¹*t ≤ 1
    rcases ht.eq_or_lt with h|h
    · rw [← h]; norm_num
    rw [inv_mul_cancel₀ h.ne']
  intro x
  have ha : t*v.1.2.1 = p.1.2.1 := by
    simpa [passive] using congrArg (fun y : ForceParams => y.1.2.1) hv
  have hk : t*v.1.2.2.1 = p.1.2.2.1 := by
    simpa [passive] using congrArg (fun y : ForceParams => y.1.2.2.1) hv
  have hb : t*v.1.2.2.2 = p.1.2.2.2 := by
    simpa [passive] using congrArg (fun y : ForceParams => y.1.2.2.2) hv
  have hc : t*v.2.1 = p.2.1 := by
    simpa [passive] using congrArg (fun y : ForceParams => y.2.1) hv
  let y := Y (ringForceArgs half (p,x))
  change t * forceProfile half Y ((p,v),x) = forceCorrection (fun _ => y) (ringForceArgs half (p,x))
  unfold forceProfile forceCorrection
  dsimp only
  rw [show Y (ringForceArgs half (p,x)) = y from rfl]
  cases half <;> simp only [ringForceArgs,ite_true,Bool.false_eq_true,ite_false] <;>
    simp only [← ha,← hk,← hb,← hc] <;> ring



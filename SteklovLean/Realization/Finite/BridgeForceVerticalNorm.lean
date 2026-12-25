module

public import SteklovLean.Realization.Finite.BridgeForceCorrection
public import SteklovLean.Realization.Finite.BridgeForceVertical

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

def verticalArgs (half : Bool) (Y : ForceParams → ℝ) (z : (ForceParams × ℝ) × ℂ) :
    ℝ × ℝ × ℝ :=
  let w := ringForceArgs half (z.1.1,z.2)
  (w.1.1,Y w,(z.1.2+z.1.1.1.1*Real.log ‖z.2‖)/‖z.2‖)

theorem vertical_args_eq (half : Bool) (Y : ForceParams → ℝ) (a k b c K R : ℝ)
    (ha : 0 < a) (hr : 0 < R) {x : ℂ} (hx : x ∈ matchingRing half 1) :
    let p := ringForceParams a k b c K R
    let q := a/‖R • x‖
    verticalArgs half Y ((p,a/R*(K-Real.log (a/R))),x) =
      (q,Y (ringForceArgs half (p,x)),q*(K-Real.log q)) := by
  intro p q
  have hn := one_pos.trans_le (matching_norm hx).1
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change (ringForceArgs half (ringForceParams a k b c K R,x)).1.1 = _
    rw [ring_args_eq _ _ _ _ _ _ _ ha hr hx]
    rfl
  · change (a/R*(K-Real.log (a/R))+a/R*Real.log ‖x‖)/‖x‖ = q*(K-Real.log q)
    unfold q
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,← div_div,
      Real.log_div (div_pos ha hr).ne' hn.ne']
    ring

theorem vertical_norm {Y : ForceParams → ℝ} {ε α : ℝ} (half : Bool)
    (he : 0 < ε) (hu : ε ≤ 1/4) (ha : 0 < α) (ha1 : α < 1)
    (hY : ∀ p : ForceParams, ‖p‖ < ε → ContDiffAt ℝ 6 Y p ∧ 1/2 < Y p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p ∈ Metric.closedBall (0:ForceParams × ℝ) δ,
      let f := fun x => tailVertical (verticalArgs half Y (p,x))
      MemScaledHolder (matchingRing half 1) 4 α 1 f ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 f ≤ C*‖p‖ := by
  obtain ⟨δ,hd,h⟩ := ring_args_small half he
  let f := tailVertical ∘ verticalArgs half Y
  have hf (p) (hp : p ∈ Metric.closedBall (0:ForceParams × ℝ) δ)
      (x) (hx : x ∈ matchingRing half 1) : ContDiffAt ℝ 6 f (p,x) := by
    have hp' : p.1 ∈ Metric.closedBall (0:ForceParams) δ := by
      simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hp ⊢
      exact hp.1
    let w := ringForceArgs half (p.1,x)
    have hw : ‖w‖ < ε := h _ hp' x hx
    obtain ⟨hy,hy'⟩ := hY w hw
    have hq : |w.1.1| < ε := by
      simp only [Prod.norm_def,max_lt_iff,Real.norm_eq_abs] at hw
      exact hw.1.1
    have hn := one_pos.trans_le (matching_norm hx).1
    have hm : ContDiffAt ℝ 6 (fun z : (ForceParams × ℝ) × ℂ => ‖z.2‖) (p,x) :=
      contDiffAt_snd.norm ℝ (norm_pos_iff.mp hn)
    have hr : ContDiffAt ℝ 6 (fun z : (ForceParams × ℝ) × ℂ =>
        ringForceArgs half (z.1.1,z.2)) (p,x) :=
      ((ring_args_smooth p.1 hx).of_le (by simp)).comp (p,x)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hv : ContDiffAt ℝ 6 (verticalArgs half Y) (p,x) := by
      refine hr.fst.fst.prodMk ((hy.comp (p,x) hr).prodMk ?_)
      exact (contDiffAt_fst.snd.add (contDiffAt_fst.fst.fst.fst.mul
        (hm.log hn.ne'))).div hm hn.ne'
    have ht : ContDiffAt ℝ ∞ tailVertical (verticalArgs half Y (p,x)) :=
      tail_vertical_smooth _ (show |w.1.1| < Y w by linarith)
    exact (ht.of_le (by simp)).comp (p,x) hv
  have hz (x : ℂ) : f (0,x) = 0 := by
    simp [f,tailVertical,verticalArgs,ringForceArgs]
  obtain ⟨C,hC,hb⟩ := matching_comparison (fun _ => 0) (by simp) half ha ha1 hf (fun _ => hz)
  refine ⟨δ,C,hd,hC,?_⟩
  simpa only [sub_zero,f,Function.comp_apply] using hb



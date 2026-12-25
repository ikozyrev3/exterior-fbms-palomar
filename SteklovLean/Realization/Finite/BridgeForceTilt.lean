module

public import SteklovLean.Realization.Finite.BridgeForceVerticalNorm
public import SteklovLean.Realization.Finite.BridgeHalfHeight
public import SteklovLean.Realization.Finite.BridgeRingProduct

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option maxHeartbeats 1800000

def tilt (u : ℝ × ℝ) (x : ℂ) : ℝ := (u.1*x.re+u.2*x.im)/‖x‖

theorem tilt_norm {α : ℝ} (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Metric.closedBall (0:ℝ × ℝ) 1,
      MemScaledHolder (matchingRing half 1) 4 α 1 (tilt u) ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 (tilt u) ≤ C*‖u‖ := by
  let f := fun z : (ℝ × ℝ) × ℂ => tilt z.1 z.2
  have hf (p) (_ : p ∈ Metric.closedBall (0:ℝ × ℝ) 1)
      (x) (hx : x ∈ matchingRing half 1) : ContDiffAt ℝ 6 f (p,x) := by
    have hn := one_pos.trans_le (matching_norm hx).1
    have hm : ContDiffAt ℝ 6 (fun z : (ℝ × ℝ) × ℂ => ‖z.2‖) (p,x) :=
      contDiffAt_snd.norm ℝ (norm_pos_iff.mp hn)
    exact ((contDiffAt_fst.fst.mul (Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd)).add
      (contDiffAt_fst.snd.mul (Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_snd))).div hm hn.ne'
  simpa only [sub_zero,f] using matching_comparison (fun _ => 0) (by simp) half ha ha1 hf
    (by simp [f,tilt])

def tiltError (half : Bool) (Y : ForceParams → ℝ) (p : ForceParams × ℝ) (u : ℝ × ℝ)
    (x : ℂ) : ℝ :=
  tilt u x * (forceCorrection Y (ringForceArgs half (p.1,x)) +
    tailVertical (verticalArgs half Y (p,x)))

theorem tilt_error_bound {Y : ForceParams → ℝ} {ε α : ℝ} (half : Bool)
    (he : 0 < ε) (hu : ε ≤ 1/4) (ha : 0 < α) (ha1 : α < 1)
    (hY : ∀ p : ForceParams, ‖p‖ < ε → ContDiffAt ℝ 6 Y p ∧ 1/2 < Y p) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ p : ForceParams × ℝ, ‖p‖ ≤ δ →
      ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 →
      MemScaledHolder (matchingRing half 1) 4 α 1 (tiltError half Y p u) ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 (tiltError half Y p u) ≤ C*‖u‖*‖p‖ := by
  obtain ⟨δ,L,hd,hl,h⟩ := force_correction_bound half he hu ha ha1 hY
  obtain ⟨d,M,hd',hm,h'⟩ := vertical_norm half he hu ha ha1 hY
  obtain ⟨N,hn,ht⟩ := tilt_norm half ha ha1
  obtain ⟨B,hb,hp⟩ := matching_product
  refine ⟨min δ d,B*N*(2*L+M),by positivity,by positivity,?_⟩
  intro p hq u hu'
  have h1 : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  obtain ⟨hf,hf'⟩ := h p.1 (by simpa using h1.trans (hq.trans (min_le_left _ _)))
  obtain ⟨hg,hg'⟩ := h' p (by simpa using hq.trans (min_le_right _ _))
  obtain ⟨hi,hi'⟩ := ht u (by simpa using hu')
  have hs := matching_unique half one_pos
  obtain ⟨hj,hj'⟩ := hp half 1 α one_pos _ _ hi (hf.add hg hs)
  have hdif : ‖p.1-passive p.1‖ ≤ 2*‖p‖ := by
    apply (norm_sub_le _ _).trans
    linarith [(passive_bounds p.1).1]
  have hsum := (add_estimate hs hf hg).trans
    (add_le_add (hf'.trans (mul_le_mul_of_nonneg_left hdif hl.le)) hg')
  refine ⟨hj,hj'.trans ?_⟩
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hi' hb.le) hsum
    (scaledHolderNorm_nonneg _ _ _ _ _) (by positivity)).trans_eq
  ring



module

public import SteklovLean.Realization.Analytic.FilledRadialCutoff
public import SteklovLean.Realization.Analytic.Holder.BoundedLipschitzLift
public import SteklovLean.Realization.Analytic.Holder.LipschitzSourcePullback

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace Steklov.Realization.Analytic.Neck
end Steklov.Realization.Analytic.Neck

@[expose] public section

/-! A compact radial cutoff with a uniform genuine scale-R Holder norm. -/
noncomputable section
open scoped NNReal ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set
local instance localInstance_c7fc5423_1 : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem filledRadialCutoffProfile_real_lipschitz (x y : ℝ) :
    |filledRadialCutoffProfile x-filledRadialCutoffProfile y|≤filledRadialCutoffBound 1*|x-y| := by
  have h := filledRadialCutoffDerivative_lipschitz 0 0
    ((⟨x,min_le_left x y⟩,0) : FilledCylinder (min x y))
    ((⟨y,min_le_right x y⟩,0) : FilledCylinder (min x y))
  simpa [filledRadialCutoffDerivative,Prod.dist_eq,Subtype.dist_eq,Real.dist_eq] using h

def holeCompactCutoffProfileSource {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source ℝ α :=
  boundedLipschitzHolderSource hα1 ⟨filledRadialCutoffProfile,(filledRadialCutoffProfile.contDiff : ContDiff ℝ ∞ _).continuous⟩
    1 (filledRadialCutoffBound 1)
    (fun x => by
      change |filledRadialCutoffProfile x|≤1
      rw [abs_of_nonneg filledRadialCutoffProfile.nonneg]
      exact filledRadialCutoffProfile.le_one)
    (filledRadialCutoffBound_nonneg 1) filledRadialCutoffProfile_real_lipschitz

theorem norm_holeCompactCutoffProfileSource_le {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    ‖holeCompactCutoffProfileSource hα1‖≤max 2 (filledRadialCutoffBound 1) := by
  simpa only [mul_one] using! norm_boundedLipschitzHolderSource_le hα1
    ⟨filledRadialCutoffProfile,(filledRadialCutoffProfile.contDiff : ContDiff ℝ ∞ _).continuous⟩
    1 (filledRadialCutoffBound 1) (by norm_num)
    (fun x => by change |filledRadialCutoffProfile x|≤1; rw [abs_of_nonneg filledRadialCutoffProfile.nonneg]; exact filledRadialCutoffProfile.le_one)
    (filledRadialCutoffBound_nonneg 1) filledRadialCutoffProfile_real_lipschitz

def holeCompactCutoffRadialMap {R : ℝ} (hR : 0<R) : C(ℂ,ℝ) :=
  ⟨fun z => ‖z‖/(2*R),continuous_norm.div_const _⟩

theorem holeCompactCutoffRadialMap_lipschitz {R : ℝ} (hR : 0<R) :
    LipschitzWith ⟨1/(2*R),by positivity⟩ (holeCompactCutoffRadialMap hR) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change |‖z‖/(2*R)-‖w‖/(2*R)|≤(1/(2*R))*dist z w
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0<2*R)]
  exact (div_le_div_of_nonneg_right (abs_norm_sub_norm_le z w) (by positivity : 0≤2*R)).trans_eq (by rw [dist_eq_norm]; ring)

def holeCompactCutoffSource {R : ℝ} (hR : 0<R) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) : Source ℂ α :=
  lipschitzSourcePullback (holeCompactCutoffRadialMap hR) (holeCompactCutoffRadialMap_lipschitz hR)
    (holeCompactCutoffProfileSource hα1)

theorem holeCompactCutoffSource_one {R : ℝ} (hR : 0<R) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    {z : ℂ} (hz : ‖z‖≤2*R) : values (holeCompactCutoffSource hR hα1) z=1 := by
  change filledRadialCutoffProfile (‖z‖/(2*R))=1
  apply filledRadialCutoffProfile.one_of_mem_closedBall
  change |‖z‖/(2*R)-0|≤1
  rw [sub_zero,abs_of_nonneg (by positivity : 0≤‖z‖/(2*R))]
  exact (div_le_one (by positivity : 0<2*R)).mpr hz

theorem holeCompactCutoffSource_zero {R : ℝ} (hR : 0<R) {α : ℝ≥0} (hα1 : (α : ℝ)≤1)
    {z : ℂ} (hz : 4*R≤‖z‖) : values (holeCompactCutoffSource hR hα1) z=0 := by
  change filledRadialCutoffProfile (‖z‖/(2*R))=0
  apply filledRadialCutoffProfile.zero_of_le_dist
  change 2≤|‖z‖/(2*R)-0|
  rw [sub_zero,abs_of_nonneg (by positivity : 0≤‖z‖/(2*R))]
  exact (le_div_iff₀ (by positivity : 0<2*R)).mpr (by linarith)


theorem holeCompactCutoffSource_scaled_norm_le {R : ℝ} (hR : 0<R) {α : ℝ≥0} (hα1 : (α : ℝ)≤1) :
    sourceScaledHolderNorm R (holeCompactCutoffSource hR hα1)≤2*max 2 (filledRadialCutoffBound 1) := by
  have h := lipschitzSourcePullback_scaled_norm_le (holeCompactCutoffRadialMap hR)
    (holeCompactCutoffRadialMap_lipschitz hR) (holeCompactCutoffProfileSource hα1) hR.le
    (show R*(1/(2*R))≤(1:ℝ) by field_simp; linarith)
  apply h.trans
  rw [sourceScaledHolderNorm_eq,Real.one_rpow,one_mul]
  have hv := (norm_fst_le (holeCompactCutoffProfileSource hα1).val).trans (norm_holeCompactCutoffProfileSource_le hα1)
  have hq := (norm_snd_le (holeCompactCutoffProfileSource hα1).val).trans (norm_holeCompactCutoffProfileSource_le hα1)
  change ‖(holeCompactCutoffProfileSource hα1).val.1‖+‖(holeCompactCutoffProfileSource hα1).val.2‖≤_
  linarith

end Steklov.Realization.Analytic

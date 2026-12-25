module

public import SteklovLean.Realization.Analytic.NeckArcoshLengthBounds

@[expose] public section

/-! The actual cut length for tau=exp(-s), R=(5/2)*sqrt(tau) and waist
w*tau. Uniform positive waist comparability gives S/s -> 1/2. -/
noncomputable section
namespace Steklov.Realization.Analytic.Neck
open Filter

def stackingCutLength (s w : ℝ) : ℝ :=
  Real.arcosh (((5/2 : ℝ)*Real.exp (-s/2))/(w*Real.exp (-s)))

theorem stackingCutLength_eq_geometric_scale (s w : ℝ) :
    stackingCutLength s w=
      Real.arcosh (((5/2 : ℝ)*Real.sqrt (Real.exp (-s)))/(w*Real.exp (-s))) := by
  rw [← Real.exp_half]
  rfl

theorem stackingCutLength_abs_log {τ : ℝ} (hτ : 0<τ) (hτ1 : τ≤1) (w : ℝ) :
    stackingCutLength |Real.log τ| w=Real.arcosh (((5/2 : ℝ)*Real.sqrt τ)/(w*τ)) := by
  rw [stackingCutLength_eq_geometric_scale]
  have he : Real.exp (-|Real.log τ|)=τ := by
    rw [abs_of_nonpos (Real.log_nonpos hτ.le hτ1),neg_neg,Real.exp_log hτ]
  rw [he]

theorem stackingCutLength_eq_exp_offset (s : ℝ) {w : ℝ} (hw : 0<w) :
    stackingCutLength s w=Real.arcosh (Real.exp (s/2+Real.log (5/(2*w)))) := by
  unfold stackingCutLength
  congr 1
  rw [Real.exp_add,Real.exp_log (by positivity : 0<(5 : ℝ)/(2*w))]
  have he : Real.exp (-s/2)=Real.exp (s/2)*Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  field_simp

theorem waist_log_offset_bound {m M w : ℝ} (hm : 0<m) (hw : m≤w ∧ w≤M) :
    |Real.log (5/(2*w))|≤max |Real.log (5/(2*m))| |Real.log (5/(2*M))| := by
  have hw0 : 0<w := hm.trans_le hw.1
  have hM : 0<M := hw0.trans_le hw.2
  have hlo : (5 : ℝ)/(2*M)≤5/(2*w) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [hw.2]
  have hhi : (5 : ℝ)/(2*w)≤5/(2*m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [hw.1]
  have hll := Real.log_le_log (by positivity : 0<(5 : ℝ)/(2*M)) hlo
  have hlh := Real.log_le_log (by positivity : 0<(5 : ℝ)/(2*w)) hhi
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans hll)
  · exact hlh.trans ((le_abs_self _).trans (le_max_left _ _))

theorem stackingCutLength_offset_bound {s m M w : ℝ} (hm : 0<m)
    (hw : m≤w ∧ w≤M)
    (hs : 2*max |Real.log (5/(2*m))| |Real.log (5/(2*M))|≤s) :
    |stackingCutLength s w-s/2|≤
      max |Real.log (5/(2*m))| |Real.log (5/(2*M))|+Real.log 2 := by
  rw [stackingCutLength_eq_exp_offset s (hm.trans_le hw.1)]
  exact catenoidLength_offset_bound (waist_log_offset_bound hm hw) hs


end Steklov.Realization.Analytic.Neck

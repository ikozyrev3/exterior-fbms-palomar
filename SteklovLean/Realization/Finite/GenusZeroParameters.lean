module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import SteklovLean.Realization.Finite.SelfForceFarHeight

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology
namespace SteklovLean.Realization.Finite
set_option backward.isDefEq.respectTransparency false

/-- The real restriction of Mathlib's actual logarithmic derivative of Gamma. -/
def realizationRealDigamma (x : ℝ) : ℝ := (Complex.digamma (x : ℂ)).re

/-- Genuine continuity of the actual digamma function on the positive real axis. -/
theorem realizationRealDigamma_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt realizationRealDigamma x := by
  let S := {z : ℂ | 0 < z.re}
  have ho : IsOpen S := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hG : DifferentiableOn ℂ Complex.Gamma S := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have hh := congrArg Complex.re hm
    simp only [Complex.neg_re,Complex.natCast_re] at hh
    change 0 < z.re at hz
    have hn : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hg := hG.continuousOn.continuousAt (ho.mem_nhds (show (x:ℂ) ∈ S from hx))
  have hd := (hG.deriv ho).continuousOn.continuousAt (ho.mem_nhds (show (x:ℂ) ∈ S from hx))
  have hpsi : ContinuousAt Complex.digamma (x:ℂ) := by
    exact hd.div hg (Complex.Gamma_ne_zero_of_re_pos hx)
  exact Complex.continuous_re.continuousAt.comp
    (hpsi.comp Complex.continuous_ofReal.continuousAt)

/-- The exact source Gamma_0 for genus-zero dihedral data. -/
def genusZeroGamma (b : ℕ) : ℝ := (b:ℝ)*realizationCriticalParameter 0/4

theorem genusZeroGamma_pos (b : ℕ) [NeZero b] : 0 < genusZeroGamma b := by
  have hb : (0:ℝ) < b := by exact_mod_cast NeZero.pos b
  have hc := realizationCriticalParameter_ge_half (by norm_num : (0:ℝ) ≤ 1/2)
  unfold genusZeroGamma
  positivity

/-- The literal source E_b(c), using the actual Gamma logarithmic derivative. -/
def genusZeroCorrection (b : ℕ) (c : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + (1/2:ℝ)*
    (realizationRealDigamma (1+(c-Real.sqrt (1-c^2))/(b:ℝ))+
      realizationRealDigamma (1+(c+Real.sqrt (1-c^2))/(b:ℝ)))

/-- Both digamma arguments stay in their genuine regular domain near c_*. -/
theorem genusZeroCorrection_continuousAt (b : ℕ) [NeZero b] :
    ContinuousAt (genusZeroCorrection b) (realizationCriticalParameter 0) := by
  let c := realizationCriticalParameter 0
  have hc : 0 < c := by have hh := realizationCriticalParameter_ge_half (by norm_num : (0:ℝ) ≤ 1/2); dsimp [c]; linarith
  have hs : c^2 = (1:ℝ)/2 := by
    dsimp [c,realizationCriticalParameter]
    norm_num [Real.sq_sqrt]
  have hr : Real.sqrt (1-c^2) = c := by
    rw [show 1-c^2=c^2 by linarith]
    exact Real.sqrt_sq hc.le
  have hm : 0 < 1+(c-Real.sqrt (1-c^2))/(b:ℝ) := by rw [hr]; simp
  have hp : 0 < 1+(c+Real.sqrt (1-c^2))/(b:ℝ) := by
    have hb : (0:ℝ) < b := by exact_mod_cast NeZero.pos b
    rw [hr]; positivity
  have hcm : Continuous (fun z : ℝ => 1+(z-Real.sqrt (1-z^2))/(b:ℝ)) := by fun_prop
  have hcp : Continuous (fun z : ℝ => 1+(z+Real.sqrt (1-z^2))/(b:ℝ)) := by fun_prop
  have hdm := (realizationRealDigamma_continuousAt hm).comp (f := fun z : ℝ => 1+(z-Real.sqrt (1-z^2))/(b:ℝ)) (hcm.continuousAt (x := c))
  have hdp := (realizationRealDigamma_continuousAt hp).comp (f := fun z : ℝ => 1+(z+Real.sqrt (1-z^2))/(b:ℝ)) (hcp.continuousAt (x := c))
  exact continuousAt_const.add (continuousAt_const.mul (hdm.add hdp))

/-- The actual source common waist, not a formal scale variable. -/
def genusZeroWaist (b : ℕ) (d : ℝ) : ℝ := Real.exp (-genusZeroGamma b/d)

theorem genusZeroWaist_pos (b : ℕ) (d : ℝ) : 0 < genusZeroWaist b d := Real.exp_pos _

/-- Literal U_0 from the source, including its digamma correction. -/
def genusZeroMeanBoundaryValue (b : ℕ) (d : ℝ) : ℝ :=
  genusZeroWaist b d*(Real.log (2*realizationCriticalParameter d/genusZeroWaist b d)-
    Real.log (b:ℝ)-genusZeroCorrection b (realizationCriticalParameter d))

/-- Literal source background for the genus-zero field. -/
def genusZeroBackground (b : ℕ) (d : ℝ) : ℝ :=
  d*genusZeroMeanBoundaryValue b d/genusZeroWaist b d-(b:ℝ)*realizationCriticalParameter d/2

theorem genusZeroWaist_log (b : ℕ) (d : ℝ) :
    Real.log (genusZeroWaist b d) = -genusZeroGamma b/d := Real.log_exp _

/-- Exact source cancellation before any limiting argument. -/
theorem genusZeroMeanBoundaryValue_scaled_identity (b : ℕ) {d : ℝ}
    (hd : d ≠ 0) (hc : 0 < realizationCriticalParameter d) :
    d*genusZeroMeanBoundaryValue b d/genusZeroWaist b d = genusZeroGamma b+
      d*(Real.log (2*realizationCriticalParameter d)-Real.log (b:ℝ)-
        genusZeroCorrection b (realizationCriticalParameter d)) := by
  unfold genusZeroMeanBoundaryValue
  rw [Real.log_div (by positivity : 2*realizationCriticalParameter d ≠ 0)
    (genusZeroWaist_pos b d).ne',genusZeroWaist_log]
  field_simp [hd,(genusZeroWaist_pos b d).ne']
  ring

/-- The exact source critical parameter tends to c_* on the actual d>0 track. -/
theorem genusZeroCriticalParameter_tendsto :
    Tendsto realizationCriticalParameter (𝓝[>] (0:ℝ)) (𝓝 (realizationCriticalParameter 0)) := by
  have hc : Continuous realizationCriticalParameter := by unfold realizationCriticalParameter; fun_prop
  exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem genusZeroCorrection_critical_tendsto (b : ℕ) [NeZero b] :
    Tendsto (fun d : ℝ => genusZeroCorrection b (realizationCriticalParameter d))
      (𝓝[>] 0) (𝓝 (genusZeroCorrection b (realizationCriticalParameter 0))) :=
  (genusZeroCorrection_continuousAt b).tendsto.comp genusZeroCriticalParameter_tendsto

/-- The exact source mean value has the claimed leading scale. -/
theorem genusZeroMeanBoundaryValue_scaled_tendsto (b : ℕ) [NeZero b] :
    Tendsto (fun d : ℝ => d*genusZeroMeanBoundaryValue b d/genusZeroWaist b d)
      (𝓝[>] 0) (𝓝 (genusZeroGamma b)) := by
  have hc0 : 0 < realizationCriticalParameter 0 := by
    have hh := realizationCriticalParameter_ge_half (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  have hlog : Tendsto (fun d : ℝ => Real.log (2*realizationCriticalParameter d))
      (𝓝[>] 0) (𝓝 (Real.log (2*realizationCriticalParameter 0))) :=
    (Real.continuousAt_log (by positivity : 2*realizationCriticalParameter 0 ≠ 0)).tendsto.comp
      (genusZeroCriticalParameter_tendsto.const_mul 2)
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id : Tendsto (fun d : ℝ => d) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hrem := (hlog.sub_const (Real.log (b:ℝ))).sub (genusZeroCorrection_critical_tendsto b)
  have hmain : Tendsto (fun d : ℝ => genusZeroGamma b+
      d*(Real.log (2*realizationCriticalParameter d)-Real.log (b:ℝ)-
        genusZeroCorrection b (realizationCriticalParameter d))) (𝓝[>] 0) (𝓝 (genusZeroGamma b)) := by
    simpa only [zero_mul,add_zero] using (hid.mul hrem).const_add (genusZeroGamma b)
  apply hmain.congr'
  filter_upwards [self_mem_nhdsWithin,
    genusZeroCriticalParameter_tendsto.eventually (Ioi_mem_nhds hc0)] with d hd hc
  have hdp : 0 < d := hd
  exact (genusZeroMeanBoundaryValue_scaled_identity b hdp.ne' hc).symm

/-- The literal background tends to the source negative Gamma_0. -/
theorem genusZeroBackground_tendsto (b : ℕ) [NeZero b] :
    Tendsto (genusZeroBackground b) (𝓝[>] 0) (𝓝 (-genusZeroGamma b)) := by
  have ht := (genusZeroMeanBoundaryValue_scaled_tendsto b).sub
    ((genusZeroCriticalParameter_tendsto.const_mul (b:ℝ)).div_const 2)
  have heq : genusZeroGamma b-(b:ℝ)*realizationCriticalParameter 0/2 = -genusZeroGamma b := by
    unfold genusZeroGamma
    ring
  rw [heq] at ht
  exact ht


/-- Eventual negative background is DERIVED from the actual digamma formula. -/
theorem genusZeroBackground_eventually_neg (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, genusZeroBackground b d < 0 :=
  (genusZeroBackground_tendsto b).eventually_lt_const (neg_neg_of_pos (genusZeroGamma_pos b))


/-- The actual exponential waist tends to zero for EVERY positive b. -/
theorem genusZeroWaist_tendsto_zero (b : ℕ) [NeZero b] :
    Tendsto (genusZeroWaist b) (𝓝[>] 0) (𝓝 0) := by
  have harg : Tendsto (fun d : ℝ => -genusZeroGamma b/d) (𝓝[>] 0) atBot := by
    simpa only [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero : Tendsto (fun d : ℝ => d⁻¹) (𝓝[>] 0) atTop).const_mul_atTop_of_neg
        (neg_neg_of_pos (genusZeroGamma_pos b))
  exact Real.tendsto_exp_atBot.comp harg

/-- Eventual positivity of the prescribed mean boundary value is a proved
consequence of its actual digamma asymptotics. -/
theorem genusZeroMeanBoundaryValue_eventually_pos (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < genusZeroMeanBoundaryValue b d := by
  filter_upwards [(genusZeroMeanBoundaryValue_scaled_tendsto b).eventually
    (Ioi_mem_nhds (genusZeroGamma_pos b)),self_mem_nhdsWithin] with d hd hdpos
  have hdp : 0 < d := hdpos
  have hh := (lt_div_iff₀ (genusZeroWaist_pos b d)).mp hd
  simp only [zero_mul] at hh
  nlinarith

end SteklovLean.Realization.Finite



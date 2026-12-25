module

public import Mathlib.Analysis.Complex.OperatorNorm
public import SteklovLean.Realization.Finite.BoundaryHalfAnnulusJetEstimate
public import SteklovLean.Realization.Finite.BridgeScaledLogWideAnnulus

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder BridgeScale
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem linear_pullback_jet_bound {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F) {f : F → G} (n : ℕ) (x : E)
    (hf : ContDiffAt ℝ n f (L x)) :
    ‖iteratedFDeriv ℝ n (fun y => f (L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖*‖L‖^n := by
  obtain ⟨V,hV,hfV⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U,hUV,hU,hxU⟩ := _root_.mem_nhds_iff.mp hV
  have hp := hU.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right (hfV.mono hUV) hU.uniqueDiffOn hp.uniqueDiffOn hxU
    (le_rfl : (n : ℕ∞ω) ≤ n)
  rw [iteratedFDerivWithin_of_isOpen n hp hxU,iteratedFDerivWithin_of_isOpen n hU hxU] at he
  change iteratedFDeriv ℝ n (fun y => f (L y)) x = _ at he
  rw [he]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (L x)).norm_compContinuousLinearMap_le (fun _ => L)

/-- Transfer scaled Hölder control from a real coordinate ball to the
physical complex half-annulus. The extra derivative controls its Hölder seminorm. -/
theorem complexHalfAnnulus_coordinate_pullback_holder
    (f : ℝ × ℝ → ℝ) (k : ℕ) {α ρ M : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hf : MemScaledHolder (Metric.ball 0 (3*ρ)) (k+1) α (3*ρ) f)
    (hbound : scaledHolderNorm (Metric.ball 0 (3*ρ)) (k+1) α (3*ρ) f ≤ M) :
    MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => f (z.re,z.im)) ∧
    scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) k α ρ (fun z => f (z.re,z.im)) ≤
      ((k:ℝ)+1+(1+Real.pi)*(4:ℝ)^(1-α))*M := by
  let L : ℂ →L[ℝ] (ℝ × ℝ) := Complex.equivRealProdCLM.toContinuousLinearMap
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    simpa [L, Prod.norm_def, Real.norm_eq_abs] using
      (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
  let S := complexHalfAnnulus ρ (2*ρ)
  let T : Set (ℝ × ℝ) := Metric.ball 0 (3*ρ)
  have huniq : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hρ (by linarith)
  have hT (z : ℂ) (hz : z ∈ S) : L z ∈ T := by
    have hh : ‖L z‖ ≤ ‖z‖ := by
      calc
        _ ≤ ‖L‖*‖z‖ := L.le_opNorm z
        _ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ = _ := one_mul _
    simpa [T,Metric.mem_ball,dist_zero_right] using (show ‖L z‖ < 3*ρ by linarith [hz.1.2])
  have hat (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) f (L z) :=
    (hf.2.2.2.1 (L z) (hT z hz)).contDiffAt (Metric.isOpen_ball.mem_nhds (hT z hz))
  have hcomp (z : ℂ) (hz : z ∈ S) : ContDiffAt ℝ (k+1) (fun z => f (L z)) z :=
    (hat z hz).comp z L.contDiff.contDiffAt
  have hjet (j : ℕ) (hj : j ≤ k+1) (z : ℂ) (hz : z ∈ S) :
      ρ^j*‖iteratedFDerivWithin ℝ j (fun z => f (L z)) S z‖ ≤ M := by
    have hjat : ContDiffAt ℝ j f (L z) := (hat z hz).of_le (by exact_mod_cast hj)
    have hh := scaled_jet_le_norm_of_contDiffAt Metric.isOpen_ball.uniqueDiffOn hf hj (hT z hz) hjat
    have hjb : (3*ρ)^j*‖iteratedFDeriv ℝ j f (L z)‖ ≤ M := hh.trans hbound
    have hp : ‖L‖^j ≤ 1 := by simpa using pow_le_one₀ (norm_nonneg L) hL
    have hr : ρ^j ≤ (3*ρ)^j := pow_le_pow_left₀ hρ.le (by linarith) _
    rw [iteratedFDerivWithin_eq_iteratedFDeriv huniq ((hcomp z hz).of_le (by exact_mod_cast hj)) hz]
    calc
      _ ≤ ρ^j*(‖iteratedFDeriv ℝ j f (L z)‖*‖L‖^j) :=
        mul_le_mul_of_nonneg_left (linear_pullback_jet_bound L j z hjat) (pow_nonneg hρ.le _)
      _ ≤ ρ^j*‖iteratedFDeriv ℝ j f (L z)‖ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hp) (pow_nonneg hρ.le _)
      _ ≤ (3*ρ)^j*‖iteratedFDeriv ℝ j f (L z)‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ ≤ M := hjb
  have hu : ContDiffOn ℝ (k+1) (fun z => f (L z)) S := fun z hz => (hcomp z hz).contDiffWithinAt
  have hh := wide_halfAnnulus_scaled_holder_from_jets (u := fun z => f (L z)) (k := k) (Λ := 2)
    (by norm_num) hα hα1 hρ hM (by simpa [S] using hu) (by simpa [S] using hjet)
  norm_num at hh ⊢
  simpa [L] using hh


end SteklovLean.Realization.Finite

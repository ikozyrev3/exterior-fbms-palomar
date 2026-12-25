module

public import SteklovLean.Realization.Analytic.FilledNativeCorrectionNeumann
public import SteklovLean.Realization.Analytic.LogPoleHalfNeumann
public import SteklovLean.Realization.Analytic.LogPoleHomogeneousField

@[expose] public section

/-! Actual one-sided physical Neumann data for the corrected boundary-centre
logarithmic field, including equality at the cut corners. -/
noncomputable section
open scoped NNReal
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter

theorem logPolePeriodizedSeed_boundary_hasDerivAt {d R : ℝ}
    (hd0 : FilledRange d) (hd : d ≤ 1/2) (hR : 0 < R) (θ0 θ : ℝ)
    (hout : ∀ n : ℤ, R ≤ |filledDoublingScale d (filledDoublingA d)*
      (θ+(n : ℝ)*(2*Real.pi)-θ0)|) :
    let t0 : Ici (filledDoublingA d) :=
      ⟨filledDoublingA d,by change filledDoublingA d ≤ filledDoublingA d; exact le_rfl⟩
    HasDerivAt (fun t => logPolePhysicalPeriodizedSeed t0 θ0 (t,θ)) 0 (filledDoublingA d) := by
  let a := filledDoublingA d
  let k := filledDoublingScale d a
  let t0 : Ici (filledDoublingA d) := ⟨a,by change filledDoublingA d ≤ a; exact le_rfl⟩
  let L := 2*Real.pi*k
  let φ : C(ℝ×ℝ,ℂ) :=
    ⟨fun p => Complex.equivRealProdCLM.symm (filledDoublingCentreCoordinates k (a,θ0) p),
      Complex.equivRealProdCLM.symm.continuous.comp (contDiff_filledDoublingCentreCoordinates k (a,θ0)).continuous⟩
  have hL : 0 < L := mul_pos (mul_pos (by norm_num) Real.pi_pos) (filledDoublingScale_pos_all hd0 hd a)
  obtain ⟨s,hs⟩ := vertical_shift_family_locally_finite hL logPoleComplexSeed
    (fun z hz => logPoleComplexSeed_zero_outer z hz) φ (a,θ)
  let F := fun (n : ℤ) (t : ℝ) => logPoleComplexSeed (φ (t,θ)+(((n : ℝ)*L : ℝ) : ℂ)*Complex.I)
  have hterm (n : ℤ) : HasDerivAt (F n) 0 a := by
    let y := k*(θ+(n : ℝ)*(2*Real.pi)-θ0)
    have hy : y ≠ 0 := (abs_pos.mp (hR.trans_le (hout n)))
    have he : F n = (fun t => logPoleCartesianSeed (k*(t-a),y)) := by
      funext t
      apply congrArg logPoleCartesianSeed
      apply Prod.ext <;> change _ = _ <;> simp [F,φ,filledDoublingCentreCoordinates,L,y] <;> ring
    rw [he]
    have hi : HasDerivAt (fun t : ℝ => k*(t-a)) k a := by
      simpa only [mul_one,id_eq] using ((hasDerivAt_id a).sub_const a).const_mul k
    have ho : HasDerivAt (fun x => logPoleCartesianSeed (x,y)) 0 (k*(a-a)) := by
      simpa only [sub_self,mul_zero] using logPoleCartesianSeed_half_hasDerivAt y hy
    simpa only [Function.comp_def,zero_mul] using ho.comp a hi
  have hsum : HasDerivAt (fun t => ∑ n∈s,F n t) 0 a := by
    simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum (fun n (_ : n∈s) => hterm n)
  have he : (fun t => logPolePhysicalPeriodizedSeed t0 θ0 (t,θ)) =ᶠ[nhds a]
      (fun t => ∑ n∈s,F n t) := by
    have ht := ((continuous_id.prodMk continuous_const).tendsto a).eventually hs
    filter_upwards [ht] with t ht
    exact tsum_eq_sum (fun n hn => ht n hn)
  exact hsum.congr_of_eventuallyEq he

theorem logPoleHomogeneousField_physical_neumann_closed {d δ R : ℝ} {α : ℝ≥0}
    (hd0 : FilledPole d) (hd : d ≤ 1/2) (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hR : 0 < R) (hR1 : R ≤ 1) (θ0 θ : ℝ)
    (hout : ∀ n : ℤ, R ≤ |filledDoublingScale d (filledDoublingA d)*
      (θ+(n : ℝ)*(2*Real.pi)-θ0)|) :
    let t0 : Ici (filledDoublingA d) :=
      ⟨filledDoublingA d,by change filledDoublingA d ≤ filledDoublingA d; exact le_rfl⟩
    HasDerivWithinAt (fun s => logPoleHomogeneousField hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1
      (filledDoublingA d+s/filledDoublingC d,θ)) 0 (Ici 0) 0 := by
  let t0 : Ici (filledDoublingA d) :=
    ⟨filledDoublingA d,by change filledDoublingA d ≤ filledDoublingA d; exact le_rfl⟩
  let z := logPoleFilledCorrection hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1
  have hRobin := (logPoleFilledCorrection_spec hd0 hd hα hα1 hδ hδ1 t0 θ0 hR hR1).2.1
  have hs := logPolePeriodizedSeed_boundary_hasDerivAt hd0.le hd hR θ0 θ hout
  have hg : HasDerivAt (fun s : ℝ => filledDoublingA d+s/filledDoublingC d)
      (1/filledDoublingC d) 0 :=
    ((hasDerivAt_id 0).div_const (filledDoublingC d)).const_add (filledDoublingA d)
  have hseed : HasDerivAt (fun s => logPolePhysicalPeriodizedSeed t0 θ0
      (filledDoublingA d+s/filledDoublingC d,θ)) 0 0 := by
    simpa only [Function.comp_def,zero_mul] using hs.comp_of_eq 0 hg (by simp)
  have hc := filledNativeOmegaCorrection_physical_neumann hd0.le hd hα1.le hδ.le hδ1.le
    z.1 z.2 θ (hRobin (θ : AddCircle (2*Real.pi)))
  exact (hseed.hasDerivWithinAt.sub hc).congr_deriv (by ring)

end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Finite.GreenZeroLogGlobalC1
public import SteklovLean.Realization.Finite.GreenZeroPoleSecondJet

@[expose] public section

/-! Actual zero/log Green regular parts are C² away from their pole on the
physical angular strip, with the original radial branches retained. -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite


/-- The actual radial mean, composed with the radial projection, has a
uniform operator-norm bound for its second two-coordinate Frechet derivative
at every physical point, including the source. -/
theorem greenZeroRegularizedMean_comp_fst_iteratedFDeriv_two_norm_le_all
    {c : ℝ} (hd : criticality c ≠ 0) (s : ℝ) (p : ℝ × ℝ)
    (hs : 0 ≤ s) (hp : 0 ≤ p.1) :
    ‖iteratedFDeriv ℝ 2 (greenZeroRegularizedMean c s ∘ Prod.fst) p‖ ≤ 12 := by
  let m : ℝ → ℝ := greenZeroRegularizedMean c s
  have hm : ContDiff ℝ 2 m := by
    simpa [m] using greenZeroRegularizedMean_contDiff_two hd
  have hMnorm : ‖iteratedFDeriv ℝ 2 m p.1‖ ≤ 12 := by
    rw [norm_iteratedFDeriv_two_real_eq_abs_deriv_deriv hm.contDiffAt]
    simpa [m] using greenZeroRegularizedMean_secondJet_abs_le_nonneg hd hs hp
  let Fst : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hFst : ‖Fst‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa [Fst] using norm_fst_le x
  have hprod : ∏ i : Fin 2, ‖Fst‖ ≤ 1 := by
    have hsq : ‖Fst‖ * ‖Fst‖ ≤ 1 := by
      nlinarith [norm_nonneg Fst, hFst]
    simpa only [Fin.prod_univ_two] using hsq
  have hcompFormula : iteratedFDeriv ℝ 2 (m ∘ Fst) p =
      (iteratedFDeriv ℝ 2 m (Fst p)).compContinuousLinearMap
        (fun _ : Fin 2 => Fst) :=
    ContinuousLinearMap.iteratedFDeriv_comp_right (g := Fst) hm p (by norm_num)
  have hcompJet : iteratedFDeriv ℝ 2
      (greenZeroRegularizedMean c s ∘ Prod.fst) p =
        iteratedFDeriv ℝ 2 (m ∘ Fst) p := by rfl
  calc
    _ = ‖iteratedFDeriv ℝ 2 (m ∘ Fst) p‖ := congrArg norm hcompJet
    _ = ‖(iteratedFDeriv ℝ 2 m (Fst p)).compContinuousLinearMap
          (fun _ : Fin 2 => Fst)‖ := by rw [hcompFormula]
    _ ≤ ‖iteratedFDeriv ℝ 2 m (Fst p)‖ * ∏ i : Fin 2, ‖Fst‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ 12 * 1 := by
      calc
        _ ≤ ‖iteratedFDeriv ℝ 2 m (Fst p)‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
        _ ≤ 12 * 1 := by simpa [Fst] using hMnorm
    _ = 12 := by norm_num


/-- The actual zero-mode plus logarithmic Green regular part is C² on the
physical angular strip, including its original source. The proof uses the
global radial C² cancellation and the exact local cancellation of the
half-modulus with the original logarithmic pole correction. -/
theorem greenZeroLogRegularPart_contDiffAt_two
    {c : ℝ} (hd : criticality c ≠ 0) (s t θ : ℝ)
    (hθ : |θ| ≤ Real.pi) :
    ContDiffAt ℝ 2 (greenZeroLogRegularPart c s) (t, θ) := by
  let p : ℝ × ℝ := (t, θ)
  let q : ℝ × ℝ := (t - s, θ)
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-(2 * Real.pi)) (2 * Real.pi)
  have hUopen : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hpU : p ∈ U := by
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Set.mem_Ioo]
    have hpi := Real.pi_pos
    constructor <;> dsimp [p] <;> have := abs_le.mp hθ <;> nlinarith
  have hqθ : |q.2| ≤ Real.pi := by simpa [q] using hθ
  have hEq : greenZeroLogRegularPart c s =ᶠ[𝓝 p]
      (fun x : ℝ × ℝ => greenZeroRegularizedMean c s x.1 +
        smoothLogarithmicPoleCorrection (x.1 - s, x.2)) := by
    filter_upwards [hUopen.mem_nhds hpU] with x hx
    rw [greenZeroLogRegularPart_eq_parts]
    have hxθ : |x.2| < 2 * Real.pi := by
      rw [abs_lt]
      exact hx.2
    rw [logarithmicPoleCorrection_add_half_abs_eq_smooth_two_pi
      (x.1 - s, x.2) hxθ]
  have hfst : ContDiffAt ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) p := by fun_prop
  have hmeanAt : ContDiffAt ℝ 2 (greenZeroRegularizedMean c s) t :=
    (greenZeroRegularizedMean_contDiff_two hd).contDiffAt
  have hmeanComp : ContDiffAt ℝ 2
      (greenZeroRegularizedMean c s ∘ Prod.fst) p :=
    hmeanAt.comp p hfst
  have hmean : ContDiffAt ℝ 2
      (fun x : ℝ × ℝ => greenZeroRegularizedMean c s x.1) p := by
    simpa [Function.comp_def] using hmeanComp
  have hdisp : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => (x.1 - s, x.2)) p := by fun_prop
  have hlog : ContDiffAt ℝ 2 smoothLogarithmicPoleCorrection q :=
    (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip q hqθ).of_le (by simp)
  have hlogComp : ContDiffAt ℝ 2
      (smoothLogarithmicPoleCorrection ∘ fun x : ℝ × ℝ => (x.1 - s, x.2)) p :=
    hlog.comp p hdisp
  exact (hmean.add hlogComp).congr_of_eventuallyEq hEq


/-- The actual zero/log Green regular part has a uniform operator-norm C²
bound on the physical half-cylinder, including its pole, whenever the actual
centered correction has the stated global Hessian bound. The radial zero-mode
constant is explicit and independent of its source and criticality parameter. -/
theorem greenZeroLogRegularPart_iteratedFDeriv_two_norm_le_of_correction_bound
    {c : ℝ} (hd : criticality c ≠ 0) {C₀ : ℝ}
    (hcorrection : ∀ x : ℝ × ℝ, |x.2| ≤ Real.pi →
      ‖iteratedFDeriv ℝ 2 smoothLogarithmicPoleCorrection x‖ ≤ C₀)
    (s t θ : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hθ : |θ| ≤ Real.pi) :
    ‖iteratedFDeriv ℝ 2 (greenZeroLogRegularPart c s) (t, θ)‖ ≤ 12 + C₀ := by
  let p : ℝ × ℝ := (t, θ)
  let q : ℝ × ℝ := (t - s, θ)
  let F : ℝ × ℝ → ℝ := greenZeroRegularizedMean c s ∘ Prod.fst
  let G : ℝ × ℝ → ℝ := fun x => smoothLogarithmicPoleCorrection (x.1 - s, x.2)
  have hqθ : |q.2| ≤ Real.pi := by simpa [q] using hθ
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioo (-(2 * Real.pi)) (2 * Real.pi)
  have hUopen : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hpU : p ∈ U := by
    refine ⟨Set.mem_univ _, ?_⟩
    rw [Set.mem_Ioo]
    have hpi := Real.pi_pos
    constructor <;> dsimp [p] <;> have := abs_le.mp hθ <;> nlinarith
  have hEq : greenZeroLogRegularPart c s =ᶠ[𝓝 p] (F + G) := by
    filter_upwards [hUopen.mem_nhds hpU] with x hx
    rw [greenZeroLogRegularPart_eq_parts]
    have hxθ : |x.2| < 2 * Real.pi := by
      rw [abs_lt]
      exact hx.2
    rw [logarithmicPoleCorrection_add_half_abs_eq_smooth_two_pi
      (x.1 - s, x.2) hxθ]
    rfl
  have hmeanAt : ContDiffAt ℝ 2 (greenZeroRegularizedMean c s) t :=
    (greenZeroRegularizedMean_contDiff_two hd).contDiffAt
  have hfst : ContDiffAt ℝ 2 (Prod.fst : ℝ × ℝ → ℝ) p := by fun_prop
  have hFAt : ContDiffAt ℝ 2 F p := by
    simpa [F] using hmeanAt.comp p hfst
  have hdisp : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => (x.1 - s, x.2)) p := by fun_prop
  have hlogAt : ContDiffAt ℝ 2 smoothLogarithmicPoleCorrection q :=
    (smoothLogarithmicPoleCorrection_contDiffAt_physical_strip q hqθ).of_le (by simp)
  have hGAt : ContDiffAt ℝ 2 G p := by
    change ContDiffAt ℝ 2
      (smoothLogarithmicPoleCorrection ∘ fun x : ℝ × ℝ => (x.1 - s, x.2)) p
    exact hlogAt.comp p hdisp
  have hEqJet : iteratedFDeriv ℝ 2 (greenZeroLogRegularPart c s) p =
      iteratedFDeriv ℝ 2 (F + G) p := hEq.iteratedFDeriv ℝ 2 |>.self_of_nhds
  have hAddJet : iteratedFDeriv ℝ 2 (F + G) p =
      iteratedFDeriv ℝ 2 F p + iteratedFDeriv ℝ 2 G p :=
    iteratedFDeriv_add_apply hFAt hGAt
  have hFbound := greenZeroRegularizedMean_comp_fst_iteratedFDeriv_two_norm_le_all
    hd s p hs ht
  have hGtranslation : G = smoothLogarithmicPoleCorrection ∘
      (fun x : ℝ × ℝ => x - (s, (0 : ℝ))) := by
    funext x
    rcases x with ⟨x₁, x₂⟩
    simp [G]
  have hGjet : iteratedFDeriv ℝ 2 G p =
      iteratedFDeriv ℝ 2 smoothLogarithmicPoleCorrection (p - (s, (0 : ℝ))) := by
    rw [hGtranslation]
    exact iteratedFDeriv_comp_sub 2 (s, (0 : ℝ)) p
  have hGbound : ‖iteratedFDeriv ℝ 2 G p‖ ≤ C₀ := by
    rw [hGjet]
    simpa [p, q] using hcorrection q hqθ
  calc
    _ = ‖iteratedFDeriv ℝ 2 (F + G) p‖ := congrArg norm hEqJet
    _ = ‖iteratedFDeriv ℝ 2 F p + iteratedFDeriv ℝ 2 G p‖ :=
      congrArg norm hAddJet
    _ ≤ ‖iteratedFDeriv ℝ 2 F p‖ + ‖iteratedFDeriv ℝ 2 G p‖ := norm_add_le _ _
    _ ≤ 12 + C₀ := add_le_add hFbound hGbound


end SteklovLean.Realization.Finite

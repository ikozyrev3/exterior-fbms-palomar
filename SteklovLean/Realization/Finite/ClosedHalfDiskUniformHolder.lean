module

public import SteklovLean.Realization.Finite.BoundaryHalfAnnulusJetEstimate
public import SteklovLean.Realization.Finite.NativeCenteredQuadratic

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- Explicit transfer of five genuine weighted half-disk jets to a scaled
C⁴,α bound on complex closed half-annuli. The radius and constant depend
only on the supplied numerical bounds, not on the function. -/
theorem closedHalfDisk_weightedJets_complex_holder {δ₀ B α : ℝ}
    (hδ₀ : 0 < δ₀) (hB : 0 < B) (hα : 0 < α) (hα1 : α < 1)
    (Q : ℝ × ℝ → ℝ)
    (hQ : ContDiffOn ℝ 5 Q (Metric.closedBall 0 δ₀ ∩ {x | 0 ≤ x.1}))
    (hjets : ∀ x ∈ Metric.closedBall 0 δ₀ ∩ {x : ℝ × ℝ | 0 ≤ x.1}, ‖x‖ ≤ 1 → ∀ j ≤ 5,
      ‖x‖^j*‖iteratedFDerivWithin ℝ j Q (Metric.closedBall 0 δ₀ ∩ {x | 0 ≤ x.1}) x‖ ≤ B*‖x‖^2) :
    let δ := min (δ₀/8) (1/4)
    let N := (128:ℝ)*B
    let C := (5+(1+Real.pi)*(4:ℝ)^(1-α))*N
    ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      MemScaledHolder (complexHalfAnnulus ρ (2*ρ)) 4 α ρ (fun z : ℂ => Q (z.re,z.im)) ∧
      scaledHolderNorm (complexHalfAnnulus ρ (2*ρ)) 4 α ρ (fun z : ℂ => Q (z.re,z.im)) ≤ C*ρ^2 := by
  dsimp only
  let δ := min (δ₀/8) (1/4)
  let N := (128:ℝ)*B
  let C := (5+(1+Real.pi)*(4:ℝ)^(1-α))*N
  let T₀ : Set (ℝ × ℝ) := Metric.closedBall (0:ℝ × ℝ) δ₀ ∩ {x | 0 ≤ x.1}
  let Q₀ := Q
  let e := Complex.equivRealProdCLM
  let U : Set ℂ := e ⁻¹' T₀
  have hT₀U : UniqueDiffOn ℝ T₀ := nativeClosedHalfDisk_uniqueDiffOn hδ₀
  have hh : ContDiffOn ℝ 5 Q₀ T₀ ∧ ∀ x ∈ T₀, ‖x‖ ≤ 1 → ∀ j ≤ 5,
      ‖x‖^j*‖iteratedFDerivWithin ℝ j Q₀ T₀ x‖ ≤ B*‖x‖^2 := ⟨hQ,hjets⟩
  have heN : ‖e.toContinuousLinearMap‖ ≤ 1 := by
    apply e.toContinuousLinearMap.opNorm_le_bound zero_le_one
    intro z
    simpa [e,Prod.norm_def,Real.norm_eq_abs] using
      (max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z))
  have heUpper (z : ℂ) : ‖e z‖ ≤ ‖z‖ :=
    (e.toContinuousLinearMap.le_opNorm z).trans (by nlinarith [norm_nonneg z])
  have heLower (z : ℂ) : ‖z‖ ≤ 2*‖e z‖ := by
    have hr : |z.re| ≤ ‖e z‖ := by simpa [e,Real.norm_eq_abs] using norm_fst_le (e z)
    have hi : |z.im| ≤ ‖e z‖ := by simpa [e,Real.norm_eq_abs] using norm_snd_le (e z)
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hUU : UniqueDiffOn ℝ U := e.uniqueDiffOn_preimage_iff.2 hT₀U
  have hQU : ContDiffOn ℝ 5 (Q₀ ∘ e) U := hh.1.comp e.contDiff.contDiffOn (fun _ hz => hz)
  intro ρ hρ hρδ
  let S := complexHalfAnnulus ρ (2*ρ)
  have hSU : UniqueDiffOn ℝ S := complexHalfAnnulus_uniqueDiffOn hρ (by linarith)
  have hsub : S ⊆ U := by
    intro z hz
    have hzNorm : ‖e z‖ ≤ δ₀ := by
      have hhδ : δ ≤ δ₀/8 := min_le_left _ _
      have hz' := (heUpper z).trans hz.1.2
      linarith
    refine ⟨?_,?_⟩
    · simpa [Metric.mem_closedBall,dist_zero_right] using hzNorm
    · exact hz.2
  have hu : ContDiffOn ℝ 5 (Q₀ ∘ e) S := hQU.mono hsub
  have hjets (j : ℕ) (hj : j ≤ 5) (z : ℂ) (hz : z ∈ S) :
      ρ^j*‖iteratedFDerivWithin ℝ j (Q₀ ∘ e) S z‖ ≤ N*ρ^2 := by
    have hzU : z ∈ U := hsub hz
    have hq : ‖e z‖ ≤ 1 := by
      have hδ1 : δ ≤ 1/4 := min_le_right _ _
      have hh' := (heUpper z).trans hz.1.2
      linarith
    have hP := hh.2 (e z) hzU hq j hj
    have hrestr := iteratedFDerivWithin_subset hsub hSU hUU (hQU.of_le (by exact_mod_cast hj)) hz
    have he := e.iteratedFDerivWithin_comp_right Q₀ hT₀U hzU j
    have hnorm : ‖iteratedFDerivWithin ℝ j (Q₀ ∘ e) S z‖ ≤
        ‖iteratedFDerivWithin ℝ j Q₀ T₀ (e z)‖ := by
      rw [hrestr,he]
      have hp := (iteratedFDerivWithin ℝ j Q₀ T₀ (e z)).norm_compContinuousLinearMap_le
        (fun _ => e.toContinuousLinearMap)
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
      have hpow : ‖e.toContinuousLinearMap‖^j ≤ 1 := pow_le_one₀ (norm_nonneg _) heN
      exact hp.trans (mul_le_of_le_one_right (norm_nonneg _) hpow)
    have hρj : ρ^j ≤ (2:ℝ)^5*‖e z‖^j := by
      have hρle : ρ ≤ 2*‖e z‖ := hz.1.1.trans (heLower z)
      have hp := pow_le_pow_left₀ hρ.le hρle j
      rw [mul_pow] at hp
      have h2 : (2:ℝ)^j ≤ 2^5 := pow_le_pow_right₀ (by norm_num) hj
      exact hp.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _))
    have hq2 : ‖e z‖^2 ≤ 4*ρ^2 := by
      have hp := pow_le_pow_left₀ (norm_nonneg _) ((heUpper z).trans hz.1.2) 2
      nlinarith
    calc
      _ ≤ ((2:ℝ)^5*‖e z‖^j)*‖iteratedFDerivWithin ℝ j Q₀ T₀ (e z)‖ :=
        mul_le_mul hρj hnorm (norm_nonneg _) (by positivity)
      _ = (2:ℝ)^5*(‖e z‖^j*‖iteratedFDerivWithin ℝ j Q₀ T₀ (e z)‖) := by ring
      _ ≤ (2:ℝ)^5*(B*‖e z‖^2) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ N*ρ^2 := by dsimp [N]; nlinarith [mul_le_mul_of_nonneg_left hq2 hB.le]
  have hres := wide_halfAnnulus_scaled_holder_from_jets (u := Q₀ ∘ e) (k := 4) (Λ := 2)
    (by norm_num) hα hα1 hρ (by positivity : 0 ≤ N*ρ^2) hu hjets
  have heq : (fun z : ℂ => Q (z.re,z.im)) = Q₀ ∘ e := by funext z; rfl
  rw [heq]
  refine ⟨hres.1,?_⟩
  convert hres.2 using 1 <;> dsimp [C,N] <;> norm_num <;> ring


end SteklovLean.Realization.Finite

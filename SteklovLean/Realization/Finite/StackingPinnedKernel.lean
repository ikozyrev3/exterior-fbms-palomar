module

public import SteklovLean.Realization.Finite.StackingFirstPolygon
public import SteklovLean.Realization.Finite.StackingKernelCurvature

@[expose] public section

noncomputable section
open scoped BigOperators
namespace SteklovLean.Realization.Finite

/-- Maximum principle with the source rotational gauge fixed and its row
omitted. Only actual negative off-diagonal weights are hypotheses. -/
theorem negativeWeightLaplacian_pinned_nonpos {I : Type*} [Fintype I]
    (w : I → I → ℝ) (hw : ∀ i k, i ≠ k → w i k < 0)
    (p : I) (x : I → ℝ) (hp : x p = 0)
    (hx : ∀ i, i ≠ p → ∑ k, w i k * (x i-x k) = 0) : ∀ i, x i ≤ 0 := by
  classical
  have hn : (Finset.univ : Finset I).Nonempty := ⟨p,Finset.mem_univ p⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image Finset.univ x hn
  have hmax (k : I) : x k ≤ x i := hm k (Finset.mem_univ k)
  by_cases hip : i=p
  · intro k
    simpa only [hip,hp] using hmax k
  · have hterm (k : I) (_ : k ∈ Finset.univ) : w i k * (x i-x k) ≤ 0 := by
      by_cases hik : i=k
      · subst k
        simp
      · exact mul_nonpos_of_nonpos_of_nonneg (hw i k hik).le (sub_nonneg.mpr (hmax k))
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp (hx i hip) p (Finset.mem_univ p)
    have hd : x i-x p = 0 := (mul_eq_zero.mp hz).resolve_left (hw i p hip).ne
    intro k
    have h0 : x i = 0 := by rw [hp] at hd; linarith
    simpa only [h0] using hmax k

/-- Fixing one phase and omitting its equation kills exactly the rotation
kernel, without assuming the omitted equation or a target isomorphism. -/
theorem negativeWeightLaplacian_pinned_kernel_zero {I : Type*} [Fintype I]
    (w : I → I → ℝ) (hw : ∀ i k, i ≠ k → w i k < 0)
    (p : I) (x : I → ℝ) (hp : x p = 0)
    (hx : ∀ i, i ≠ p → ∑ k, w i k * (x i-x k) = 0) : x = 0 := by
  have hpos := negativeWeightLaplacian_pinned_nonpos w hw p x hp hx
  have hneg := negativeWeightLaplacian_pinned_nonpos w hw p (fun i => -x i)
    (by simp only [hp,neg_zero]) (by
      intro i hi
      have hh := hx i hi
      have he : (∑ k, w i k * (-x i-(-x k))) = -(∑ k, w i k * (x i-x k)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      rw [he,hh,neg_zero])
  funext i
  have hp' := hpos i
  have hn' := hneg i
  change x i = 0
  linarith

/-- Actual source first-interface coefficients, using ORIGINAL c=4/5
kernel curvature at the genuine native phase differences. -/
def stackingFirstPhaseWeight (n : ℕ) [NeZero n] (i k : Fin n) : ℝ :=
  deriv (deriv (boundaryArticleKernel (4/5)))
    (Real.Angle.toReal (stackingFirstPolygon n i)-Real.Angle.toReal (stackingFirstPolygon n k))

theorem stackingFirstPhaseWeight_neg (n : ℕ) [NeZero n] (i k : Fin n) (hik : i ≠ k) :
    stackingFirstPhaseWeight n i k < 0 := by
  apply boundaryArticleKernel_four_fifths_second_neg_native
  rw [Real.Angle.coe_sub,Real.Angle.coe_toReal,Real.Angle.coe_toReal]
  exact sub_ne_zero.mpr (fun h => hik (stackingFirstPolygon_injective n h))

/-- Actual first phase block has zero kernel after fixing phase zero and
omitting its equation, including the single-centre case. -/
theorem stackingFirstPhase_pinned_kernel_zero (n : ℕ) [NeZero n]
    (x : Fin n → ℝ) (hp : x 0 = 0)
    (hx : ∀ i, i ≠ 0 → ∑ k, stackingFirstPhaseWeight n i k * (x i-x k) = 0) : x = 0 :=
  negativeWeightLaplacian_pinned_kernel_zero (stackingFirstPhaseWeight n)
    (stackingFirstPhaseWeight_neg n) 0 x hp hx

end SteklovLean.Realization.Finite



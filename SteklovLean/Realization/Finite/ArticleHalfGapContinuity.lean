module

public import SteklovLean.Realization.Finite.ArticleForcedTailSeparation
public import SteklovLean.Realization.Finite.ArticleHalfGapLower

@[expose] public section

/-! Continuity through the common closed semicircle of the two expansion annuli. -/
noncomputable section
open Set
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder

theorem halfGapEstimate_continuous {K t a b α : ℝ} {v : ℂ → ℝ}
    (ht : 0 < t) (hs : 2*Real.sqrt t ≤ 1) (ha : 0 < a)
    (hv : halfGapEstimate K t a b α v) :
    ContinuousOn (gapPlane v) (halfCollar (Real.sqrt t)) := by
  let ρ := Real.sqrt t
  have hp : 0 < ρ := Real.sqrt_pos.mpr ht
  have closed (r : ℝ) : IsClosed (complexHalfAnnulus r (2*r)) :=
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)).inter
      (isClosed_le continuous_const Complex.continuous_re)
  have cont (r : ℝ) (hr : r ∈ Icc ρ (2*ρ)) : ContinuousOn v (complexHalfAnnulus r (2*r)) := by
    have h := (hv r hr).1
    obtain ⟨_,_,H⟩ := articleHalfGapPrincipal_holder 4 h.1 h.2.1
    have P := (H a b r ha (hp.trans_le hr.1) (hr.2.trans hs)).1.2.2.2.1.continuousOn
    exact (h.2.2.2.1.continuousOn.add P).congr (fun z _ => (sub_add_cancel _ _).symm)
  have H := (cont ρ ⟨le_rfl,by linarith⟩).union_of_isClosed
    (cont (2*ρ) ⟨by linarith,le_rfl⟩) (closed _) (closed _)
  apply H.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
  intro x hx
  let z := Complex.equivRealProdCLM.symm x
  have he : ‖z‖^2 = articlePregluingRadiusSq x := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change x.1*x.1 + x.2*x.2 = _
    simp [articlePregluingRadiusSq,sq]
  have hl : ρ ≤ ‖z‖ := (sq_le_sq₀ hp.le (norm_nonneg _)).mp (hx.2.1.trans_eq he.symm)
  have hu : ‖z‖ ≤ 4*ρ := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (he.trans_le hx.2.2)
  rcases le_total ‖z‖ (2*ρ) with h|h
  · exact Or.inl ⟨⟨hl,h⟩,hx.1⟩
  · exact Or.inr ⟨⟨h,show ‖z‖ ≤ 2*(2*ρ) by linarith⟩,hx.1⟩

end SteklovLean.Realization.Finite.BridgeScale

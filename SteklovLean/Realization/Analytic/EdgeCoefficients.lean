module

public import SteklovLean.Realization.Analytic.AuxiliaryCoefficients
public import SteklovLean.Realization.Analytic.AuxiliaryConormalTraces

@[expose] public section

/-! **lem:conormal at one edge point.** The local form of `HalfStrip.edge`, for the factor `Ω` itself: at a point of the edge `{φ = const}` where the surface meets the unit sphere orthogonally the
coefficient `Ω⁻¹ con₂` of the auxiliary conormal vanishes, and so does the derivative of `Ω⁻¹ con₁` along the cut. Only the relations `IsJet` on a set with unique derivatives along the two
lines through the point are used, so the statement applies to the jets extended to the closure of a patch. -/
noncomputable section
open Set
namespace Steklov.Realization.Analytic.Jets
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem edge_aux {Q : Set (ℝ × ℝ)} {X : Fin 3 → Fin 6 → ℝ × ℝ → ℝ} {w : Fin 6 → ℝ × ℝ → ℝ} {v φ : ℝ} (hX : ∀ k, IsJet Q (X k)) (hw : IsJet Q w) (hp : (v, φ) ∈ Q)
    (U₁ : UniqueDiffWithinAt ℝ {t | (t, φ) ∈ Q} v) (U₂ : UniqueDiffWithinAt ℝ {t | (v, t) ∈ Q} φ) (hn : ∀ p ∈ Q, w 0 p ^ 2 * sp X 0 0 p = 1) (hs : ∀ t, (t, φ) ∈ Q → w 0 (t, φ) = 1)
    (ho : ∀ t, (t, φ) ∈ Q → ∃ m : ℝ, ∀ k, X k 2 (t, φ) = m * X k 0 (t, φ)) (hdet : 0 < gdet (entries X w (v, φ))) (hi : 0 < i11 (entries X w (v, φ))) :
    aux2 (entries X w (v, φ)) = 0 ∧ daux1 (entries X w (v, φ)) = 0 := by
  have one (t) (ht : (t, φ) ∈ Q) : sp X 0 0 (t, φ) = 1 := by have := hn _ ht; rwa [hs t ht, one_pow, one_mul] at this
  have mu (t) (ht : (t, φ) ∈ Q) (k) : X k 2 (t, φ) = sp X 2 0 (t, φ) * X k 0 (t, φ) := by
    obtain ⟨m, hm⟩ := ho t ht
    have h2 : sp X 2 0 (t, φ) = m := by
      have : sp X 2 0 (t, φ) = m * sp X 0 0 (t, φ) := by simp only [sp, hm]; ring
      rw [this, one t ht, mul_one]
    exact h2.symm ▸ hm k
  have un {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivWithinAt f f' {t | (t, φ) ∈ Q} v) (hg : HasDerivWithinAt g g' {t | (t, φ) ∈ Q} v) (h : ∀ t, (t, φ) ∈ Q → f t = g t) : f' = g' :=
    U₁.eq_deriv _ hf (hg.congr h (h v hp))
  have d0 := fun k => (hX k).d1 _ hp
  have d2 := fun k => (hX k).d21 _ hp
  -- `X · X_v = 0`
  have o : sp X 0 1 (v, φ) = 0 := by
    have h1 := un ((((d0 0).mul (d0 0)).add ((d0 1).mul (d0 1))).add ((d0 2).mul (d0 2))) (hasDerivWithinAt_const _ _ 1) fun t ht => one t ht
    dsimp only at h1
    unfold sp
    linarith
  -- `X_vφ = μ' X + μ X_v`
  have dm := (((d2 0).mul (d0 0)).add ((d2 1).mul (d0 1))).add ((d2 2).mul (d0 2))
  obtain ⟨c, x4⟩ : ∃ c : ℝ, ∀ k, X k 4 (v, φ) = c * X k 0 (v, φ) + sp X 2 0 (v, φ) * X k 1 (v, φ) :=
    ⟨_, fun k => un (d2 k) (dm.mul (d0 k)) fun t ht => mu t ht k⟩
  have hs0 := hs v hp
  -- differentiate `Ω² |X|² = 1` in `φ`
  have hw2 : w 2 (v, φ) = -sp X 2 0 (v, φ) := by
    have e0 := fun k => (hX k).d2 _ hp
    have h1 := (hw.d2 _ hp).mul (hw.d2 _ hp)
    have h2 := (((e0 0).mul (e0 0)).add ((e0 1).mul (e0 1))).add ((e0 2).mul (e0 2))
    have h3 := U₂.eq_deriv _ (h1.mul h2) ((hasDerivWithinAt_const φ _ (1 : ℝ)).congr (fun t ht => by
      have := hn _ ht
      simp only [sp] at this
      simp only [Pi.mul_apply, Pi.add_apply]
      linarith) (by
      have := hn _ hp
      simp only [sp] at this
      simp only [Pi.mul_apply, Pi.add_apply]
      linarith))
    have h4 := one v hp
    simp only [Pi.mul_apply, Pi.add_apply, hs0] at h3
    simp only [sp] at h4 ⊢
    linear_combination (1 / 2 : ℝ) * h3 - w 2 (v, φ) * h4
  have m0 := mu v hp
  set a := entries X w (v, φ) with ha
  have hF : dot a 0 1 = 0 := by
    have : dot a 0 1 = sp X 2 0 (v, φ) * sp X 0 1 (v, φ) := by
      change X 0 1 (v, φ) * X 0 2 (v, φ) + X 1 1 (v, φ) * X 1 2 (v, φ) + X 2 1 (v, φ) * X 2 2 (v, φ) = _
      rw [m0 0, m0 1, m0 2]
      simp only [sp]
      ring
    rw [this, o, mul_zero]
  have hE : dot a 0 3 = -w 2 (v, φ) * dot a 0 0 := by
    rw [hw2, neg_neg]
    change X 0 1 (v, φ) * X 0 4 (v, φ) + X 1 1 (v, φ) * X 1 4 (v, φ) + X 2 1 (v, φ) * X 2 4 (v, φ) =
      _ * (X 0 1 (v, φ) * X 0 1 (v, φ) + X 1 1 (v, φ) * X 1 1 (v, φ) + X 2 1 (v, φ) * X 2 1 (v, φ))
    rw [x4 0, x4 1, x4 2]
    simp only [sp] at o ⊢
    linear_combination c * o
  have h12 : i12 a = 0 := by rw [i12, hF]; ring
  refine ⟨by rw [aux2, con2, h12]; ring, ?_⟩
  have hdi : di11 a = 2 * w 2 (v, φ) * i11 a := by
    have hd := hdet.ne'
    have hg : gdet a = dot a 0 0 * dot a 1 1 := by rw [gdet, hF]; ring
    simp only [di11, i11, ddet, dE, hF, hE]
    field_simp
    rw [hg]
    ring
  have hr := (Real.sqrt_pos.mpr hi).ne'
  have hq := Real.mul_self_sqrt hi.le
  have hc : dcon1 a = w 2 (v, φ) * con1 a := by
    unfold dcon1 con1
    rw [hdi]
    field_simp
    linear_combination (-w 2 (v, φ)) * hq
  have w0 : a (.inr 0) = 1 := hs0
  have w2 : a (.inr 2) = w 2 (v, φ) := rfl
  rw [daux1, hc, w0, w2]
  ring


end Steklov.Realization.Analytic.Jets

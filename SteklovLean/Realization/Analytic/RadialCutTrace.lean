module

public import SteklovLean.Realization.Analytic.LiftCornerCondition
public import SteklovLean.Realization.Analytic.MixedSheetTrace

@[expose] public section

/-! The derivative trace `𝒩 = -R ∂_r` of the article on the cuts of a sheet, `r` the physical radius in the flat conformal coordinate
at the centre. It differs from the conormal derivative of the induced metric (`rayConormal`) by the factor `λ(t)/λ(t₁)`. At a half cut
the trace `-R ∂_r u` of a Neumann height has zero angular derivative at both endpoints, that is, it lies in `T¹_H`; for the conormal
derivative of the induced metric this fails in general, because `λ'(a) = λ(a) tanh a ≠ 0` (compare lem:conormal). -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_ee129d57_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The derivative trace `-R ∂_r u` at the point of angle `φ` of the cut. -/
def rayRadial (d t1 θ1 R : ℝ) (φ : AddCircle (2 * Real.pi)) (u : ℝ × ℝ → ℝ) : ℝ :=
  -R * derivWithin (fun r => u (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) φ r)) (Ici R) R

/-- The factor `λ(t)/λ(t₁)` on the cut. -/
def cutScaleFactor (d t1 R : ℝ) (φ : AddCircle (2 * Real.pi)) : ℝ :=
  filledDoublingScale d (t1 + R * circleCosine (2 * Real.pi) 1 φ / filledDoublingScale d t1) / filledDoublingScale d t1

theorem rayRadial_eq_factor {d : ℝ} (hd0 : FilledRange d) (hd : d ≤ 1 / 2) (t1 θ1 R : ℝ) (φ : AddCircle (2 * Real.pi))
    (u : ℝ × ℝ → ℝ) : rayRadial d t1 θ1 R φ u = cutScaleFactor d t1 R φ * rayConormal d t1 θ1 R φ u := by
  have h1 := (filledDoublingScale_pos_all hd0 hd t1).ne'
  have e : (filledPhysicalRadialCurve (filledDoublingScale d t1) (t1, θ1) φ R).1 =
      t1 + R * circleCosine (2 * Real.pi) 1 φ / filledDoublingScale d t1 := by
    change t1 + R * 1 * circleCosine (2 * Real.pi) 1 φ / filledDoublingScale d t1 = _
    rw [mul_one]
  have h2 := (filledDoublingScale_pos_all hd0 hd (t1 + R * circleCosine (2 * Real.pi) 1 φ / filledDoublingScale d t1)).ne'
  have alg (X L k : ℝ) (hL : L ≠ 0) (hk : k ≠ 0) : -R * X = L / k * (-(R * k / L) * X) := by field_simp
  refine (alg _ _ _ h2 h1).trans ?_
  unfold rayConormal filledPhysicalCutScaledConormalTrace cutScaleFactor
  rw [e]

/-- In log-polar coordinates `-R ∂_r` is the derivative in the first variable. -/
theorem rayRadial_eq_patch {d t1 θ1 R r1 x : ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {G : Fin 6 → ℝ × ℝ → ℝ}
    (hk : 0 < filledDoublingScale d t1) (hR : 0 < R) (hr1 : R < r1) (hG : IsPatchJet D (fun z => u (centrePolar t1 θ1 z)) G)
    (hD : ∀ r, R ≤ r → r < r1 → (-Real.log (r / filledDoublingScale d t1), x) ∈ D) :
    rayRadial d t1 θ1 R (x : AddCircle (2 * Real.pi)) u = G 1 (-Real.log (R / filledDoublingScale d t1), x) := by
  set k := filledDoublingScale d t1 with hkdef
  let c : ℝ → ℝ × ℝ := fun r => (-Real.log (r / k), x)
  have hc : HasDerivAt c (-R⁻¹, 0) R := by
    have h1 : HasDerivAt (fun r : ℝ => Real.log (r / k)) R⁻¹ R := by
      have h := ((hasDerivAt_id R).div_const k).log (div_pos hR hk).ne'
      refine h.congr_deriv ?_
      dsimp only [id]
      field_simp
    exact h1.neg.prodMk (hasDerivAt_const _ _)
  have h1 := (hG.2.1 _ (hD R le_rfl hr1)).comp_hasDerivWithinAt R (hc.hasDerivWithinAt (s := Ico R r1))
    (fun r hr => hD r hr.1 hr.2)
  have h2 := h1.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hr1)
  have h3 : HasDerivWithinAt (fun r => u (filledPhysicalRadialCurve k (t1, θ1) (x : AddCircle (2 * Real.pi)) r))
      (realCoordinateDifferential (G 1 (c R)) (G 2 (c R)) (-R⁻¹, 0)) (Ici R) R := by
    refine h2.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE hr1] with r hr
      refine Eq.trans ?_ (hG.1 _ (hD r hr.1 hr.2)).symm
      exact congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk (hR.trans_le hr.1) _ _ _)
    · refine Eq.trans ?_ (hG.1 _ (hD R le_rfl hr1)).symm
      exact congrArg u (filledPhysicalRadialCurve_eq_centrePolar hk hR _ _ _)
  unfold rayRadial
  rw [h3.derivWithin (uniqueDiffWithinAt_Ici R)]
  simp only [realCoordinateDifferential, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, add_zero, c]
  field_simp

/-- **The mixed derivative vanishes at the corners.** The Neumann condition holds on the flat side for all radii slightly larger than
the cut radius, so the angular derivative vanishes there, and with it its derivative along the side. -/
theorem patchJet_mixed_corner {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {G : Fin 6 → ℝ × ℝ → ℝ} {a θ1 x0 y0 ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hG : IsPatchJet D (fun z => u (centrePolar a θ1 z)) G) (hy : y0 < x0)
    (hseg : ∀ x ∈ Ioc y0 x0, (x, ε * (Real.pi / 2)) ∈ D)
    (hD : ∀ x ∈ Ioo y0 x0, ∀ᶠ η in 𝓝[Ici (0 : ℝ)] 0, cornerPath x ε η ∈ D)
    (hN : ∀ x ∈ Ioo y0 x0, HasDerivWithinAt (fun s => u (s, θ1 + ε * Real.exp (-x))) 0 (Ici a) a) :
    G 4 (x0, ε * (Real.pi / 2)) = 0 := by
  have h0 : ∀ x ∈ Ioo y0 x0, G 2 (x, ε * (Real.pi / 2)) = 0 := fun x hx => patchJet_angular_corner hε hG (hD x hx) (hN x hx)
  have hl : HasDerivAt (fun x : ℝ => ((x, ε * (Real.pi / 2)) : ℝ × ℝ)) (1, 0) x0 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have hx0 : x0 ∈ Ioc y0 x0 := ⟨hy, le_rfl⟩
  have h1 := (hG.2.2.2 _ (hseg x0 hx0)).comp_hasDerivWithinAt x0 (hl.hasDerivWithinAt (s := Ioc y0 x0)) hseg
  have hne : (𝓝[Ioo y0 x0] x0).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hy]
    infer_instance
  have h2 : G 2 (x0, ε * (Real.pi / 2)) = 0 := by
    have ht := (h1.continuousWithinAt.mono Ioo_subset_Ioc_self).tendsto
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx using (h0 x hx).symm
  have h3 : HasDerivWithinAt (fun x : ℝ => G 2 (x, ε * (Real.pi / 2))) 0 (Ioc y0 x0) x0 := by
    refine (hasDerivWithinAt_const x0 _ (0 : ℝ)).congr (fun x hx => ?_) h2
    rcases hx.2.lt_or_eq with h | h
    · exact h0 x ⟨hx.1, h⟩
    · rw [h, h2]
  have h4 := (uniqueDiffOn_Ioc y0 x0 x0 hx0).eq_deriv _ h1 h3
  simpa [realCoordinateDifferential] using h4

/-- **The derivative trace on a half cut lies in the Neumann trace space.** `W` reads `G₁` up to a constant. -/
theorem halfCut_normal_mem_neumann {α : ℝ≥0} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {G : Fin 6 → ℝ × ℝ → ℝ} {a θ1 x0 y0 c : ℝ}
    (hG : IsPatchJet D (fun z => u (centrePolar a θ1 z)) G) (hy : y0 < x0)
    (hsub : ∀ x ∈ Ioc y0 x0, ∀ y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), (x, y) ∈ D)
    (hD : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ x ∈ Ioo y0 x0, ∀ᶠ η in 𝓝[Ici (0 : ℝ)] 0, cornerPath x ε η ∈ D)
    (hN : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ x ∈ Ioo y0 x0,
      HasDerivWithinAt (fun s => u (s, θ1 + ε * Real.exp (-x))) 0 (Ici a) a)
    (W : HalfIntervalC1Jet α) (hW : ∀ x : NeckHalfAngle, W.val.1 x = G 1 (x0, x.val) + c) :
    W ∈ halfNeumannC1Submodule α := by
  have hlt : -(Real.pi / 2) < Real.pi / 2 := by linarith [Real.pi_pos]
  have hx0 : x0 ∈ Ioc y0 x0 := ⟨hy, le_rfl⟩
  have key : ∀ x : NeckHalfAngle, values W.val.2 x = G 4 (x0, x.val) := by
    intro x
    have h1 := intervalC1Jet_hasDerivWithinAt W x
    have hl : HasDerivAt (fun y : ℝ => ((x0, y) : ℝ × ℝ)) (0, 1) x.val := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h2 := ((hG.2.2.1 _ (hsub x0 hx0 x.val x.property)).comp_hasDerivWithinAt x.val
      (hl.hasDerivWithinAt (s := Icc (-(Real.pi / 2)) (Real.pi / 2))) (fun w hw => hsub x0 hx0 w hw)).add_const c
    have he : ∀ w ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), intervalC1JetFunction W w = G 1 (x0, w) + c := fun w hw =>
      (intervalExtension_on_interval hlt.le W.val.1 ⟨w, hw⟩).trans (hW ⟨w, hw⟩)
    have h3 := h2.congr he (he _ x.property)
    refine ((uniqueDiffOn_Icc hlt x.val x.property).eq_deriv _ h1 h3).trans ?_
    simp [realCoordinateDifferential]
  have hcorner (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : G 4 (x0, ε * (Real.pi / 2)) = 0 := by
    refine patchJet_mixed_corner hε hG hy (fun x hx => hsub x hx _ ?_) (hD ε hε) (hN ε hε)
    rcases hε with h | h <;> rw [h] <;> constructor <;> linarith [Real.pi_pos]
  rw [mem_halfNeumannC1Submodule_iff]
  intro right
  rw [key]
  cases right
  · have h := hcorner _ (Or.inr rfl)
    rwa [neg_one_mul] at h
  · have h := hcorner _ (Or.inl rfl)
    rwa [one_mul] at h


end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Analytic.SheetLemmaRadial
public import SteklovLean.Realization.Analytic.TransmissionReduction

@[expose] public section

/-! The transmission equations of thm:reference on the trace spaces of the article, for a finite family of full and half incidences.
`MixT` is the space `T¹` of derivative traces (`f'(±π/2) = 0` at a half cut), `MixY` its zero-mean part, `mixD = |∂_φ|`. -/
noncomputable section
open scoped NNReal Topology
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_0b223987_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The projection `t ↦ t - m(t) o` to the kernel of `m`, for `m(o) = 1`. -/
def kernelProjection {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (m : T →L[ℝ] ℝ) (o : T) (h : m o = 1) :
    T →L[ℝ] m.ker :=
  (ContinuousLinearMap.id ℝ T - m.smulRight o).codRestrict m.ker fun f => by
    change m (f - m f • o) = 0
    rw [map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self]

theorem kernelProjection_split {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] (m : T →L[ℝ] ℝ) (o : T) (h : m o = 1) (t : T) :
    t = m t • o + (kernelProjection m o h t).val := (add_sub_cancel (m t • o) t).symm

theorem circleC2ModeJet_zero_value {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) (θ : AddCircle (2 * Real.pi)) :
    (circleC2ModeJet hα1 0 false).val.1 θ = 1 := by
  change realAngularMode (2 * Real.pi) false (0 : ℤ) θ = 1
  simp only [realAngularMode, Bool.false_eq_true, ite_false, circleCosine, fourier_zero, Complex.one_re]

section spaces
variable (κF κH : Type) (α : ℝ≥0)

def MixT : κF ⊕ κH → Type
  | .inl _ => CircleC1Jet α
  | .inr _ => HalfNeumannC1Jet α
def MixY : κF ⊕ κH → Type
  | .inl _ => CircleMeanZeroC1Jet α
  | .inr _ => HalfMeanZeroC1Jet α

instance : ∀ j, NormedAddCommGroup (MixT κF κH α j)
  | .inl _ => inferInstanceAs (NormedAddCommGroup (CircleC1Jet α))
  | .inr _ => inferInstanceAs (NormedAddCommGroup (HalfNeumannC1Jet α))
instance : ∀ j, NormedSpace ℝ (MixT κF κH α j)
  | .inl _ => inferInstanceAs (NormedSpace ℝ (CircleC1Jet α))
  | .inr _ => inferInstanceAs (NormedSpace ℝ (HalfNeumannC1Jet α))
instance : ∀ j, NormedAddCommGroup (MixY κF κH α j)
  | .inl _ => inferInstanceAs (NormedAddCommGroup (CircleMeanZeroC1Jet α))
  | .inr _ => inferInstanceAs (NormedAddCommGroup (HalfMeanZeroC1Jet α))
instance : ∀ j, NormedSpace ℝ (MixY κF κH α j)
  | .inl _ => inferInstanceAs (NormedSpace ℝ (CircleMeanZeroC1Jet α))
  | .inr _ => inferInstanceAs (NormedSpace ℝ (HalfMeanZeroC1Jet α))

variable {κF κH}

/-- The inclusion of `T¹` in the space of all derivative traces. -/
def mixTW : ∀ j, MixT κF κH α j →ₗᵢ[ℝ] MixW κF κH α j
  | .inl _ => (LinearIsometry.id : CircleC1Jet α →ₗᵢ[ℝ] CircleC1Jet α)
  | .inr _ => (halfNeumannC1Submodule α).subtypeₗᵢ
def mixYT : ∀ j, MixY κF κH α j →L[ℝ] MixT κF κH α j
  | .inl _ => (circleMeanZeroC1Submodule α).subtypeL
  | .inr _ => (halfMeanZeroC1Submodule α).subtypeL
def mixXV : ∀ j, MixX κF κH α j →L[ℝ] MixV κF κH α j
  | .inl _ => (circleMeanZeroC2Submodule α).subtypeL
  | .inr _ => (halfMeanZeroC2Submodule α).subtypeL
def mixTmean : ∀ j, MixT κF κH α j →L[ℝ] ℝ
  | .inl _ => circleC1MeanCLM α
  | .inr _ => halfNeumannC1MeanCLM α

def halfNeumannOne : HalfNeumannC1Jet α := ⟨halfOneC1Jet α, (mem_halfNeumannC1Submodule_iff α _).mpr fun _ => rfl⟩

theorem halfNeumannC1MeanCLM_one : halfNeumannC1MeanCLM α (halfNeumannOne α) = 1 := halfConstantC2Jet_mean α 1

def mixTone : ∀ j, MixT κF κH α j
  | .inl _ => circleConstantC1Jet α 1
  | .inr _ => halfNeumannOne α

theorem mixTmean_one : ∀ j : κF ⊕ κH, mixTmean α j (mixTone α j) = 1
  | .inl _ => circleC1MeanCLM_constant α 1
  | .inr _ => halfNeumannC1MeanCLM_one α

def circleC1Pr : CircleC1Jet α →L[ℝ] CircleMeanZeroC1Jet α :=
  kernelProjection (circleC1MeanCLM α) (circleConstantC1Jet α 1) (circleC1MeanCLM_constant α 1)
def halfC1Pr : HalfNeumannC1Jet α →L[ℝ] HalfMeanZeroC1Jet α :=
  kernelProjection (halfNeumannC1MeanCLM α) (halfNeumannOne α) (halfNeumannC1MeanCLM_one α)

/-- The zero-mean part of a derivative trace. -/
def mixTpr : ∀ j, MixT κF κH α j →L[ℝ] MixY κF κH α j
  | .inl _ => circleC1Pr α
  | .inr _ => halfC1Pr α

theorem mixT_split : ∀ (j : κF ⊕ κH) (t : MixT κF κH α j), t = mixTmean α j t • mixTone α j + mixYT α j (mixTpr α j t)
  | .inl _ => kernelProjection_split (circleC1MeanCLM α) (circleConstantC1Jet α 1) (circleC1MeanCLM_constant α 1)
  | .inr _ => kernelProjection_split (halfNeumannC1MeanCLM α) (halfNeumannOne α) (halfNeumannC1MeanCLM_one α)
theorem mixTmean_mixYT : ∀ (j : κF ⊕ κH) (y : MixY κF κH α j), mixTmean α j (mixYT α j y) = 0
  | .inl _ => fun y => (show CircleMeanZeroC1Jet α from y).property
  | .inr _ => fun y => (show HalfMeanZeroC1Jet α from y).property
theorem mixYT_injective : ∀ j : κF ⊕ κH, Function.Injective (mixYT α j)
  | .inl _ => Subtype.val_injective
  | .inr _ => Subtype.val_injective

/-- The components of `c • 1 + y` are `c` and `y`. -/
theorem mixT_components (j : κF ⊕ κH) (c : ℝ) (y : MixY κF κH α j) (t : MixT κF κH α j) :
    c • mixTone α j + mixYT α j y = t ↔ c = mixTmean α j t ∧ y = mixTpr α j t := by
  constructor
  · intro h
    have h1 : c = mixTmean α j t := by
      rw [← h, map_add, map_smul, mixTmean_one, mixTmean_mixYT, smul_eq_mul, mul_one, add_zero]
    refine ⟨h1, mixYT_injective α j ?_⟩
    have h2 := h.trans (mixT_split α j t)
    rw [h1] at h2
    exact add_left_cancel h2
  · rintro ⟨rfl, rfl⟩
    exact (mixT_split α j t).symm

variable {α}

def mixVone (hα1 : (α : ℝ) ≤ 1) : ∀ j, MixV κF κH α j
  | .inl _ => circleC2ModeJet hα1 0 false
  | .inr _ => halfConstantC2Jet α 1
theorem norm_mixVone_le (hα1 : (α : ℝ) ≤ 1) : ∀ j : κF ⊕ κH, ‖(mixVone hα1 j : MixV κF κH α j)‖ ≤ 1
  | .inl _ => norm_circleC2ModeJet_zero_le hα1
  | .inr _ => (norm_halfConstantC2Jet_le α 1).trans_eq norm_one
theorem mixMean_one (hα1 : (α : ℝ) ≤ 1) : ∀ j : κF ⊕ κH, mixMean α j (mixVone hα1 j) = 1
  | .inl _ => circleC2MeanCLM_zeroMode hα1
  | .inr _ => halfConstantC2Jet_mean α 1
theorem mixMean_mixXV : ∀ (j : κF ⊕ κH) (f : MixX κF κH α j), mixMean α j (mixXV α j f) = 0
  | .inl _ => fun f => (show CircleMeanZeroC2Jet α from f).property
  | .inr _ => fun f => (show HalfMeanZeroC2Jet α from f).property
theorem mixXV_injective : ∀ j : κF ⊕ κH, Function.Injective (mixXV (α := α) j)
  | .inl _ => Subtype.val_injective
  | .inr _ => Subtype.val_injective
theorem norm_mixXV : ∀ (j : κF ⊕ κH) (f : MixX κF κH α j), ‖mixXV α j f‖ = ‖f‖
  | .inl _ => fun _ => rfl
  | .inr _ => fun _ => rfl
theorem mixVone_value (hα1 : (α : ℝ) ≤ 1) : ∀ (j : κF ⊕ κH) (x : MixA κF κH j), mixV α j (mixVone hα1 j) x = 1
  | .inl _ => circleC2ModeJet_zero_value hα1
  | .inr _ => fun _ => rfl
theorem mixXV_value : ∀ (j : κF ⊕ κH) (f : MixX κF κH α j) x, mixV α j (mixXV α j f) x = mixX α j f x
  | .inl _ => fun _ _ => rfl
  | .inr _ => fun _ _ => rfl

theorem mixV_split (hα1 : (α : ℝ) ≤ 1) (j : κF ⊕ κH) (v : MixV κF κH α j) :
    v = mixMean α j v • mixVone hα1 j + mixXV α j (mixPr hα1 j v) := by
  refine mixV_injective j (funext fun x => ?_)
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, mixVone_value, mixXV_value, smul_eq_mul, mul_one]
  exact mix_split hα1 j v x

/-- `|∂_φ| : T²₀ ≃ T¹₀`. -/
def mixD (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ∀ j, MixX κF κH α j ≃L[ℝ] MixY κF κH α j
  | .inl _ => meanZeroPoissonNormalEquiv hα hα1
  | .inr _ => halfMeanZeroAbsDerivativeEquiv hα hα1

theorem mixTW_mixD (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ∀ (j : κF ⊕ κH) (f : MixX κF κH α j),
    mixTW α j (mixYT α j (mixD hα hα1 j f)) = mixP hα hα1 j f
  | .inl _ => fun _ => rfl
  | .inr _ => fun f => (halfCircleC1Restriction_extension hα hα1.le (halfMeanZeroAbsDerivativeCLM hα hα1 f).val).symm

theorem mixTW_one : ∀ j : κF ⊕ κH, mixTW α j (mixTone α j) = mixOne j
  | .inl _ => rfl
  | .inr _ => rfl

theorem mixNeumann_iff : ∀ (j : κF ⊕ κH) (W : MixW κF κH α j), MixNeumann j W ↔ ∃ t, mixTW α j t = W
  | .inl _ => fun W => ⟨fun _ => ⟨W, rfl⟩, fun _ => trivial⟩
  | .inr _ => fun W => ⟨fun h => ⟨⟨W, h⟩, rfl⟩, fun ⟨t, h⟩ => h ▸ (show HalfNeumannC1Jet α from t).property⟩

/-- A constant that depends on `α` only: bounds for `|∂_φ|`, its inverse, and the projections in `T¹`. -/
def mixTConstant (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : ℝ :=
  1 + ‖(meanZeroPoissonNormalEquiv hα hα1).toContinuousLinearMap‖ + ‖(halfMeanZeroAbsDerivativeEquiv hα hα1).toContinuousLinearMap‖ +
    ‖(meanZeroPoissonNormalEquiv hα hα1).symm.toContinuousLinearMap‖ + ‖(halfMeanZeroAbsDerivativeEquiv hα hα1).symm.toContinuousLinearMap‖ +
    ‖circleC1MeanCLM α‖ + ‖halfNeumannC1MeanCLM α‖ + ‖circleC1Pr α‖ + ‖halfC1Pr α‖

theorem mixTConstant_bounds (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) : 1 ≤ mixTConstant hα hα1 ∧ ∀ j : κF ⊕ κH,
    (∀ f, ‖mixD hα hα1 j f‖ ≤ mixTConstant hα hα1 * ‖f‖) ∧ (∀ y, ‖(mixD hα hα1 j).symm y‖ ≤ mixTConstant hα hα1 * ‖y‖) ∧
    (∀ t, ‖mixTmean α j t‖ ≤ mixTConstant hα hα1 * ‖t‖) ∧ ∀ t, ‖mixTpr α j t‖ ≤ mixTConstant hα hα1 * ‖t‖ := by
  have n1 := norm_nonneg (meanZeroPoissonNormalEquiv hα hα1).toContinuousLinearMap
  have n2 := norm_nonneg (halfMeanZeroAbsDerivativeEquiv hα hα1).toContinuousLinearMap
  have n3 := norm_nonneg (meanZeroPoissonNormalEquiv hα hα1).symm.toContinuousLinearMap
  have n4 := norm_nonneg (halfMeanZeroAbsDerivativeEquiv hα hα1).symm.toContinuousLinearMap
  have n5 := norm_nonneg (circleC1MeanCLM α)
  have n6 := norm_nonneg (halfNeumannC1MeanCLM α)
  have n7 := norm_nonneg (circleC1Pr α)
  have n8 := norm_nonneg (halfC1Pr α)
  have key {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y)
      (h : ‖T‖ ≤ mixTConstant hα hα1) (x : X) : ‖T x‖ ≤ mixTConstant hα hα1 * ‖x‖ :=
    (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  refine ⟨by unfold mixTConstant; linarith, fun j => ?_⟩
  match j with
  | .inl _ =>
    exact ⟨key (meanZeroPoissonNormalEquiv hα hα1).toContinuousLinearMap (by unfold mixTConstant; linarith),
      key (meanZeroPoissonNormalEquiv hα hα1).symm.toContinuousLinearMap (by unfold mixTConstant; linarith),
      key (circleC1MeanCLM α) (by unfold mixTConstant; linarith), key (circleC1Pr α) (by unfold mixTConstant; linarith)⟩
  | .inr _ =>
    exact ⟨key (halfMeanZeroAbsDerivativeEquiv hα hα1).toContinuousLinearMap (by unfold mixTConstant; linarith),
      key (halfMeanZeroAbsDerivativeEquiv hα hα1).symm.toContinuousLinearMap (by unfold mixTConstant; linarith),
      key (halfNeumannC1MeanCLM α) (by unfold mixTConstant; linarith), key (halfC1Pr α) (by unfold mixTConstant; linarith)⟩
end spaces

section system
variable {κF κH : Type} [Fintype κF] [Fintype κH] {α : ℝ≥0}

/-- The value trace with means `m` and zero-mean parts `f`. -/
def mixRec (hα1 : (α : ℝ) ≤ 1) : ((κF ⊕ κH → ℝ) × (∀ j, MixX κF κH α j)) →L[ℝ] (∀ j, MixV κF κH α j) :=
  ContinuousLinearMap.pi fun j =>
    (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight (mixVone hα1 j)) +
      (mixXV α j).comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))

omit [Fintype κF] [Fintype κH] in
theorem mixRec_apply (hα1 : (α : ℝ) ≤ 1) (w : (κF ⊕ κH → ℝ) × (∀ j, MixX κF κH α j)) (j : κF ⊕ κH) :
    mixRec hα1 w j = w.1 j • mixVone hα1 j + mixXV α j (w.2 j) := rfl

theorem norm_mixRec_le (hα1 : (α : ℝ) ≤ 1) (w : (κF ⊕ κH → ℝ) × (∀ j, MixX κF κH α j)) : ‖mixRec hα1 w‖ ≤ 2 * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [mixRec_apply]
  have h1 : ‖w.1 j • (mixVone hα1 j : MixV κF κH α j)‖ ≤ ‖w‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_mixVone_le hα1 j)).trans ((norm_le_pi_norm w.1 j).trans (norm_fst_le w))
  have h2 : ‖mixXV α j (w.2 j)‖ ≤ ‖w‖ := by
    rw [norm_mixXV]
    exact (norm_le_pi_norm w.2 j).trans (norm_snd_le w)
  exact (norm_add_le _ _).trans (by linarith)

omit [Fintype κF] [Fintype κH] in
theorem mixMean_mixRec (hα1 : (α : ℝ) ≤ 1) (w : (κF ⊕ κH → ℝ) × (∀ j, MixX κF κH α j)) (j : κF ⊕ κH) :
    mixMean α j (mixRec hα1 w j) = w.1 j := by
  rw [mixRec_apply, map_add, map_smul, mixMean_one, mixMean_mixXV, smul_eq_mul, mul_one, add_zero]

theorem mixPr_mixRec (hα1 : (α : ℝ) ≤ 1) (w : (κF ⊕ κH → ℝ) × (∀ j, MixX κF κH α j)) (j : κF ⊕ κH) :
    mixPr hα1 j (mixRec hα1 w j) = w.2 j := by
  have h := mixV_split hα1 j (mixRec hα1 w j)
  rw [mixMean_mixRec] at h
  exact (mixXV_injective j (add_left_cancel h)).symm

omit [Fintype κF] [Fintype κH] in
theorem mixRec_split (hα1 : (α : ℝ) ≤ 1) (v : ∀ j, MixV κF κH α j) :
    mixRec hα1 (fun j => mixMean α j (v j), fun j => mixPr hα1 j (v j)) = v := funext fun j => (mixV_split hα1 j (v j)).symm

/-- **The transmission equations.** The unknowns are the radial coefficients `ξ` and the zero-mean neck values `f`. The neck has values
`A ξ + f` and outgoing derivatives `B ξ + |∂_φ| f + E f`; the sheet has the values `Y = A ξ + f - j₀` and the outgoing derivatives
`-𝒢⁻¹(means of Y) + |∂_φ|(zero-mean part of Y) + N Y`; the sum of the derivatives is `j₁`. -/
def IsMixTransmission (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) (A B : (κF ⊕ κH → ℝ) →L[ℝ] (κF ⊕ κH → ℝ))
    (G : (κF ⊕ κH → ℝ) ≃L[ℝ] (κF ⊕ κH → ℝ)) (E : (∀ j, MixX κF κH α j) →L[ℝ] (∀ j, MixY κF κH α j))
    (N : (∀ j, MixV κF κH α j) →L[ℝ] (∀ j, MixT κF κH α j)) (j0 : ∀ j, MixV κF κH α j) (j1 : ∀ j, MixT κF κH α j)
    (x : (κF ⊕ κH → ℝ) × (∀ j, MixX κF κH α j)) : Prop :=
  ∃ Y : ∀ j, MixV κF κH α j, Y = mixRec hα1.le (A x.1, x.2) - j0 ∧ ∀ j,
    (B x.1 j • mixTone α j + mixYT α j (mixD hα hα1 j (x.2 j) + E x.2 j)) +
      (-(G.symm (fun i => mixMean α i (Y i)) j) • mixTone α j + mixYT α j (mixD hα hα1 j (mixPr hα1.le j (Y j))) + N Y j) = j1 j

/-- **Solution of the transmission equations**, for couplings at most `ε` with `2 K³ (1 + 2 C_α) ε ≤ 1`. -/
theorem existsUnique_mix_transmission (hα : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) {A B : (κF ⊕ κH → ℝ) →L[ℝ] (κF ⊕ κH → ℝ)}
    {G M : (κF ⊕ κH → ℝ) ≃L[ℝ] (κF ⊕ κH → ℝ)} (hM : ∀ ξ, M ξ = A ξ - G (B ξ))
    {E : (∀ j, MixX κF κH α j) →L[ℝ] (∀ j, MixY κF κH α j)} {N : (∀ j, MixV κF κH α j) →L[ℝ] (∀ j, MixT κF κH α j)} {K ε : ℝ}
    (hK : mixTConstant hα hα1 ≤ K) (hε : 0 ≤ ε) (hA : ∀ ξ, ‖A ξ‖ ≤ K * ‖ξ‖) (hG : ∀ v, ‖G v‖ ≤ K * ‖v‖)
    (hMi : ∀ v, ‖M.symm v‖ ≤ K * ‖v‖) (hE : ∀ f, ‖E f‖ ≤ ε * ‖f‖) (hN : ∀ Y, ‖N Y‖ ≤ ε * ‖Y‖)
    (hs : 2 * K ^ 3 * ((1 + 2 * mixTConstant hα hα1) * ε) ≤ 1) (j0 : ∀ j, MixV κF κH α j) (j1 : ∀ j, MixT κF κH α j) {J : ℝ}
    (hj0 : ‖j0‖ ≤ J) (hj1 : ‖j1‖ ≤ J) :
    ∃ x, IsMixTransmission hα hα1 A B G E N j0 j1 x ∧ ‖x‖ ≤ 6 * K ^ 2 * ((2 + mixTConstant hα hα1) * J) ∧
      ∀ y, IsMixTransmission hα hα1 A B G E N j0 j1 y → y = x := by
  obtain ⟨hc1, hc⟩ := mixTConstant_bounds (κF := κF) (κH := κH) hα hα1
  set c := mixTConstant hα hα1
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hJ : 0 ≤ J := (norm_nonneg _).trans hj0
  let D : (∀ j, MixX κF κH α j) ≃L[ℝ] (∀ j, MixY κF κH α j) := ContinuousLinearEquiv.piCongrRight fun j => mixD hα hα1 j
  let Tm : (∀ j, MixT κF κH α j) →L[ℝ] (κF ⊕ κH → ℝ) :=
    ContinuousLinearMap.pi fun j => (mixTmean α j).comp (ContinuousLinearMap.proj j)
  let Tp : (∀ j, MixT κF κH α j) →L[ℝ] (∀ j, MixY κF κH α j) :=
    ContinuousLinearMap.pi fun j => (mixTpr α j).comp (ContinuousLinearMap.proj j)
  have hTm (t) : ‖Tm t‖ ≤ c * ‖t‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    ((hc j).2.2.1 (t j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm t j) hc0)
  have hTp (t) : ‖Tp t‖ ≤ c * ‖t‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    ((hc j).2.2.2 (t j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm t j) hc0)
  have hD (f) : ‖D f‖ ≤ K * ‖f‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg (hc0.trans hK) (norm_nonneg f))).mpr fun j =>
    ((hc j).1 (f j)).trans (mul_le_mul hK (norm_le_pi_norm f j) (norm_nonneg _) (hc0.trans hK))
  have hDi (y) : ‖D.symm y‖ ≤ K * ‖y‖ := (pi_norm_le_iff_of_nonneg (mul_nonneg (hc0.trans hK) (norm_nonneg y))).mpr fun j =>
    ((hc j).2.1 (y j)).trans (mul_le_mul hK (norm_le_pi_norm y j) (norm_nonneg _) (hc0.trans hK))
  have hNr (w) : ‖N (mixRec hα1.le w)‖ ≤ ε * (2 * ‖w‖) := (hN _).trans (mul_le_mul_of_nonneg_left (norm_mixRec_le hα1.le w) hε)
  have hcoup {a : ℝ} {w : (κF ⊕ κH → ℝ) × (∀ j, MixX κF κH α j)} (ha : a ≤ c * (ε * (2 * ‖w‖))) :
      a ≤ (1 + 2 * c) * ε * ‖w‖ := by
    have := mul_nonneg hε (norm_nonneg w)
    linarith
  let p : κF ⊕ κH → ℝ := fun j => mixMean α j (j0 j)
  let p0 : ∀ j, MixX κF κH α j := fun j => mixPr hα1.le j (j0 j)
  have hp : ‖p‖ ≤ J := (pi_norm_le_iff_of_nonneg hJ).mpr fun j =>
    (((mixMean α j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_mixMean_le j))).trans
      ((norm_le_pi_norm j0 j).trans hj0)
  have hp0 : ‖p0‖ ≤ 2 * J := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j =>
    ((mixPr hα1.le j).le_opNorm _).trans (mul_le_mul (norm_mixPr_le hα1.le j) ((norm_le_pi_norm j0 j).trans hj0) (norm_nonneg _)
      zero_le_two)
  have hcJ : 0 ≤ c * J := mul_nonneg hc0 hJ
  have hq : ‖Tm j1‖ ≤ c * J := (hTm _).trans (mul_le_mul_of_nonneg_left hj1 hc0)
  have hq0 : ‖Tp j1‖ ≤ c * J := (hTp _).trans (mul_le_mul_of_nonneg_left hj1 hc0)
  have habs := existsUnique_transmission (A := A) (B := B) (G := G) (M := M) hM (D := D) (E := E)
    (Nm := Tm.comp (N.comp (mixRec hα1.le))) (N0 := Tp.comp (N.comp (mixRec hα1.le))) (K := K) (ε := (1 + 2 * c) * ε)
    (hc1.trans hK) (by positivity) hA hG hMi hD hDi
    (fun f => (hE f).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hε (by linarith)) (norm_nonneg f)))
    (fun w => hcoup ((hTm _).trans (mul_le_mul_of_nonneg_left (hNr w) hc0)))
    (fun w => hcoup ((hTp _).trans (mul_le_mul_of_nonneg_left (hNr w) hc0))) hs p (Tm j1) p0 (Tp j1) (J := (2 + c) * J)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hiff (x) : IsMixTransmission hα hα1 A B G E N j0 j1 x ↔
      IsTransmissionSolution A B G D E (Tm.comp (N.comp (mixRec hα1.le))) (Tp.comp (N.comp (mixRec hα1.le))) p (Tm j1) p0 (Tp j1) x := by
    have hY : mixRec hα1.le (A x.1, x.2) - j0 = mixRec hα1.le (A x.1 - p, x.2 - p0) := by
      have h1 := mixRec_split hα1.le j0
      have h2 : ((A x.1 - p, x.2 - p0) : (κF ⊕ κH → ℝ) × (∀ j, MixX κF κH α j)) = (A x.1, x.2) - (p, p0) := rfl
      rw [h2, map_sub]
      exact congrArg _ h1.symm
    have hm : (fun i => mixMean α i (mixRec hα1.le (A x.1 - p, x.2 - p0) i)) = A x.1 - p := funext fun i => mixMean_mixRec _ _ i
    have hj (j : κF ⊕ κH) : (B x.1 j • mixTone α j + mixYT α j (mixD hα hα1 j (x.2 j) + E x.2 j)) +
        (-(G.symm (A x.1 - p) j) • mixTone α j + mixYT α j (mixD hα hα1 j ((x.2 - p0) j)) + N (mixRec hα1.le (A x.1 - p, x.2 - p0)) j) =
        j1 j ↔ B x.1 j - G.symm (A x.1 - p) j + mixTmean α j (N (mixRec hα1.le (A x.1 - p, x.2 - p0)) j) = mixTmean α j (j1 j) ∧
          (mixD hα hα1 j (x.2 j) + E x.2 j) + (mixD hα hα1 j ((x.2 - p0) j) + mixTpr α j (N (mixRec hα1.le (A x.1 - p, x.2 - p0)) j)) =
            mixTpr α j (j1 j) := by
      rw [← mixT_components]
      have hs := mixT_split α j (N (mixRec hα1.le (A x.1 - p, x.2 - p0)) j)
      set n := N (mixRec hα1.le (A x.1 - p, x.2 - p0)) j
      have e : (B x.1 j • mixTone α j + mixYT α j (mixD hα hα1 j (x.2 j) + E x.2 j)) +
          (-(G.symm (A x.1 - p) j) • mixTone α j + mixYT α j (mixD hα hα1 j ((x.2 - p0) j)) + n) =
          (B x.1 j - G.symm (A x.1 - p) j + mixTmean α j n) • mixTone α j +
            mixYT α j ((mixD hα hα1 j (x.2 j) + E x.2 j) + (mixD hα hα1 j ((x.2 - p0) j) + mixTpr α j n)) := by
        conv_lhs => rw [hs]
        simp only [map_add, add_smul, sub_smul, neg_smul]
        abel
      rw [e]
    constructor
    · rintro ⟨Y, rfl, h⟩
      rw [hY] at h
      simp only [hm, mixPr_mixRec] at h
      exact ⟨funext fun j => ((hj j).mp (h j)).1, funext fun j => ((hj j).mp (h j)).2⟩
    · intro h
      refine ⟨_, rfl, ?_⟩
      rw [hY]
      simp only [hm, mixPr_mixRec]
      exact fun j => (hj j).mpr ⟨congrFun h.mean j, congrFun h.osc j⟩
  obtain ⟨x, h1, h2, h3⟩ := habs
  exact ⟨x, (hiff x).mpr h1, h2, fun y hy => h3 y ((hiff y).mp hy)⟩
end system


end Steklov.Realization.Analytic

module

public import SteklovLean.Realization.Finite.ArticleRimCuts

@[expose] public section

/-! Uniform smallness at square-root waist scale up to the start of the ends. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

def windowFactor : ℝ := 4 * Real.exp (Real.artanh (Real.sqrt (1/2)) + 2)

theorem window_position {d : ℝ} (hd : 0 < d) (hd1 : d < 1/2)
    (q : HalfCylinder (Real.artanh (realizationCriticalParameter d)))
    (hq : (q.1 : ℝ) ≤ realizationCriticalHeight d + 2) :
    ‖annulusCylinderPosition (realizationCriticalParameter d) q‖ ≤ windowFactor * d⁻¹ ^ 10 := by
  let c := realizationCriticalParameter d
  let B := Real.exp (Real.artanh (Real.sqrt (1/2)) + 2) * d⁻¹ ^ 10
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  unfold realizationCriticalHeight at hq
  rw [one_div] at hq
  obtain ⟨_,hr,he⟩ := finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl
    q.1.property hq
  rw [one_mul] at he
  have ht : 0 ≤ (q.1 : ℝ) := (Real.artanh_nonneg hc.1.le).trans q.1.property
  have hB : 1 + (q.1 : ℝ) ≤ B := (add_comm _ _).le.trans ((Real.add_one_le_exp _).trans he)
  have hn := neckScale_pos hc.1 hc.2
  have ha : Real.sqrt (1-c^2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
  have hn1 : neckScale c ≤ 1 := by
    unfold neckScale
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hc.2.le).trans ha
  have hu : 0 ≤ (q.1 : ℝ) - Real.artanh c := sub_nonneg.mpr q.1.property
  have hh : annulusHeight c q.1 ≤ B := by
    unfold annulusHeight
    linarith [Real.artanh_nonneg hc.1.le,mul_le_of_le_one_left hu hn1]
  have hh0 : 0 ≤ annulusHeight c q.1 := by unfold annulusHeight; positivity
  have E : annulusCylinderPosition c q = annulusPosition c q.1 (Real.Angle.toReal q.2) := by
    have H := annulusCylinderPosition_coe c q.1 (Real.Angle.toReal q.2)
    rw [show ((Real.Angle.toReal q.2) : AddCircle (2*Real.pi)) = q.2 from
      Real.Angle.coe_toReal _] at H
    exact H
  unfold windowFactor
  rw [mul_assoc]
  change ‖annulusCylinderPosition c q‖ ≤ 4 * B
  rw [E]
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
  rw [annulusPosition_norm_sq c hc.1 hc.2]
  nlinarith [pow_le_pow_left₀ hh0 hh 2,
    pow_le_pow_left₀ (annulusRadius_pos hc.1 hc.2 q.1).le
      (show annulusRadius c q.1 ≤ B from hr) 2]

theorem window_coefficient {G L κ : ℝ} (hg : 0 < G) (hl : 0 < L) (hk : 0 < κ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      τ ≤ 1 ∧ |τ| * (L * (34/d + 3*(|Real.log τ| + modeConstant))) *
        (windowFactor * d⁻¹ ^ 10) ≤ κ * Real.sqrt τ := by
  have hw : 0 < windowFactor := by unfold windowFactor; positivity
  filter_upwards [relative_small (show 0 < G/4 by positivity) (show 0 < 4*L by positivity) hk,
    exp_reciprocal_eventually_le_pow 10 (show 0 < G/2 by positivity) hw,
    self_mem_nhdsWithin] with d H hp hd v hv τ
  change 0 < d at hd
  let t := finiteDoublingWaistScale (v/4) d
  have ht : 0 < t := finiteDoublingWaistScale_pos _ _
  have eq : τ = t^4 := by
    unfold τ t finiteDoublingWaistScale
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hpow : t * (windowFactor * d⁻¹ ^ 10) ≤ 1 := by
    have h : t ≤ Real.exp ((-(G/2)/2)/d) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith : v/4 ≤ -(G/2)/2) hd.le)
    rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_one (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_left h hw.le).trans hp
  obtain ⟨ht1,h⟩ := H (v/4) (by linarith)
  change |t| * (4*L * (34/d + 3*(|Real.log t| + modeConstant))) ≤ κ at h
  rw [abs_of_pos ht] at h
  have hm := modeConstant_nonneg
  have h' : t * (L * (34/d + 3*(|Real.log τ| + modeConstant))) ≤ κ := by
    rw [eq,Real.log_pow,abs_mul,Nat.cast_ofNat,abs_of_pos (by norm_num : (0:ℝ)<4)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) h
    rw [mul_comm 4 L,mul_assoc L 4]
    apply mul_le_mul_of_nonneg_left _ hl.le
    linarith [show 0 < 34/d by positivity]
  refine ⟨eq.le.trans (pow_le_one₀ ht.le ht1),?_⟩
  have hs : Real.sqrt τ = t^2 := by
    rw [eq,show t^4 = (t^2)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [abs_of_pos (show 0 < τ from finiteDoublingWaistScale_pos _ _),hs]
  calc
    _ = t^2 * (t * (L * (34/d + 3*(|Real.log τ| + modeConstant))) *
        (t * (windowFactor * d⁻¹ ^ 10))) := by rw [eq]; ring
    _ ≤ t^2 * (κ*1) := by gcongr
    _ = _ := by ring

variable {U V : Type} [Fintype U] [Fintype V]

theorem window_height {G L κ : ℝ} (hg : 0 < G) (hl : 0 < L) (hk : 0 < κ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L →
      (∑ i, |A.fullWeight i|) ≤ L →
      ∀ q : HalfCylinder (Real.artanh (realizationCriticalParameter d)), (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 → poleSeparated A τ q →
        |finiteDoublingField τ d A q| ≤ κ * Real.sqrt τ := by
  filter_upwards [window_coefficient hg hl hk,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d H hd hd1 v hv τ A hbg hb hf q hq hs
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨ht,h⟩ := H v hv
  have hm := modeConstant_nonneg
  exact (doubling_relative (realizationCriticalParameter_ge_half hd1.le) hc.2
    (critical_neck_lower hd hd1) (finiteDoublingWaistScale_pos _ _) ht q τ hd
    (realizationCriticalParameter_criticality (by linarith)) A hbg hb hf hs).trans
    ((mul_le_mul_of_nonneg_left (window_position hd hd1 q hq) (by positivity)).trans h)

theorem waist_eventually_small {G δ : ℝ} (hg : 0 < G) (hδ : 0 < δ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      Real.sqrt (finiteDoublingWaistScale v d) ≤ δ := by
  filter_upwards [exp_reciprocal_eventually_le_pow 0 hg (inv_pos.mpr hδ),
    self_mem_nhdsWithin] with d h hd v hv
  change 0 < d at hd
  rw [pow_zero,inv_mul_le_iff₀ hδ,mul_one] at h
  apply le_trans _ h
  apply Real.sqrt_le_iff.mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  rw [sq,← Real.exp_add,← add_div,add_halves]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hv hd.le)

def smallWindow (d τ κ : ℝ) (A : FiniteDoublingData (realizationCriticalParameter d) U V) :=
  ∀ q : HalfCylinder (Real.artanh (realizationCriticalParameter d)),
    (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 → poleSeparated A τ q →
    |finiteDoublingField τ d A q| ≤ κ * Real.sqrt τ

theorem matched_window_height (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∃ r : ℝ, r = ForceBallField.branchRadius γ b ∧ 0 < r ∧ ∀ δ κ : ℝ, 0 < δ → 0 < κ →
      ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = ForceBallField.input γ b r d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        Real.sqrt τ ≤ δ ∧ rimCutEnds A τ d ∧ smallWindow d τ κ A ∧
        doublingVarsigma (ForceBallField.input γ b (ForceBallField.branchRadius γ b) d 0) ≤ -(doublingSourceGamma γ b / 2) ∧
        ∀ i, ((A.fullPole i).val.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
  obtain ⟨r,L,er,hr,hL,H⟩ := matched_proper_cuts_weights γ b
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨r,er,hr,fun δ κ hδ hk => ?_⟩
  filter_upwards [H,window_height (U := ZMod γ) (V := ZMod b) gp hL hk,
    waist_eventually_small gp hδ,rimCutEnds_of_window (U := ZMod γ) (V := ZMod b) gp]
    with d h hh hs he F hF
  obtain ⟨z,hz,heq,hpos,hp,hv,hg,hb,hf,hw⟩ := h F hF
  exact ⟨z,hz,heq,hs _ hv,he _ hv _ hw hpos hp,hh _ hv _ hg hb hf,hv,hw⟩

theorem genusZero_window_height (b : ℕ) [NeZero b] {δ κ : ℝ} (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Real.sqrt (genusZeroWaist b d) ≤ δ ∧
      rimCutEnds (genusZeroNativeData b d) (genusZeroWaist b d) d ∧
      smallWindow d (genusZeroWaist b d) κ (genusZeroNativeData b d) := by
  let L := |(-genusZeroGamma b)| + b + 1
  have hl : 0 < L := by unfold L; positivity
  have hlim := (genusZeroBackground_tendsto b).abs.eventually_lt_const
    (show |(-genusZeroGamma b)| < L by unfold L; linarith [Nat.cast_nonneg (α := ℝ) b])
  have gp := genusZeroGamma_pos b
  filter_upwards [genusZero_rim_cut_ends b,hlim,waist_eventually_small gp hδ,
    window_height (U := Fin 0) (V := ZMod b) gp hl hk] with d he hbg hs hh
  refine ⟨hs _ le_rfl,he,hh _ le_rfl (genusZeroNativeData b d) hbg.le ?_ ?_⟩
  · simp [genusZeroNativeData,ZMod.card]
    unfold L
    linarith [abs_nonneg (-genusZeroGamma b)]
  · simpa [genusZeroNativeData] using hl.le

end SteklovLean.Realization.Finite.BridgeScale

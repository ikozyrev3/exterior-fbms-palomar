module

public import SteklovLean.Realization.Finite.DoublingEnds
public import SteklovLean.Realization.Finite.DoublingFullPoints
public import SteklovLean.Realization.Finite.DoublingSheetCases

@[expose] public section

/-!
# The norm of the source space on a doubling

`doublingNormLE` is the norm of the source space: on the bridges and on the sheets below the height `T+2` the Hölder norm
in patches of the size of the scale function, on the ends the weighted Hölder norm in the coordinates `(t,θ)`.
`doubling_norm` bounds the norm of the initial error in the window of the doubling parameters by the estimates at the
bridges and at the sheets.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError BridgeCurvature FieldChord
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega
variable {U V : Type} [Fintype U] [Fintype V]

/-- The function `q` has norm at most `B` in the source space of the doubling: scale `R`, exponent `α`, patches of
size `κR`, weight `e^{δt}` on the ends `t ≥ T+2`. -/
def doublingNormLE {c : ℝ} (A : FiniteDoublingData c U V) (τ d : ℝ) (P : U ⊕ V → Set ExteriorAmbient)
    (R : ExteriorAmbient → ℝ) (α κ δ B : ℝ) (q : ExteriorAmbient → ℝ) : Prop :=
  (∀ e, ∀ X ∈ P e, sourceBoundAt (doublingSurface A τ d P) (R X) α κ B q X) ∧
  (∀ i, ∀ x ∈ verticalSheets A τ d i, (x.1 : ℝ) ≤ realizationCriticalHeight d+2 →
    let X := outerSheet c (doublingSheets τ d A i) x
    sourceBoundAt (doublingSurface A τ d P) (R X) α κ B q X) ∧
  ∀ i, endNormFrom (realizationCriticalHeight d+2)
    (fun x => outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) x)) α δ B q


theorem doublingNormLE.mono {c τ d α κ δ B B' : ℝ} {A : FiniteDoublingData c U V} {P : U ⊕ V → Set ExteriorAmbient}
    {R : ExteriorAmbient → ℝ} {q : ExteriorAmbient → ℝ} (h : doublingNormLE A τ d P R α κ δ B q)
    (hR : ∀ X ∈ doublingSurface A τ d P, 0 < R X) (hB : B ≤ B') : doublingNormLE A τ d P R α κ δ B' q :=
  ⟨fun e X hX => (h.1 e X hX).mono (hR X (.inr (mem_iUnion.mpr ⟨e,hX⟩))) le_rfl hB,
    fun i x hx hx' => (h.2.1 i x hx hx').mono (hR _ (.inl (mem_iUnion.mpr ⟨i,x,hx,rfl⟩))) le_rfl hB,
    fun i => (h.2.2 i).mono hB⟩

theorem one_le_abs_log {τ : ℝ} (ht : 0 < τ) (h : Real.sqrt τ ≤ 1/10) : 1 ≤ |Real.log τ| := by
  have h₁ : τ ≤ Real.exp (-1) := by
    have h₂ : τ = Real.sqrt τ*Real.sqrt τ := (Real.mul_self_sqrt ht.le).symm
    have h₃ : (1/3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have h₄ := mul_le_mul h h (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have h₂ := Real.log_le_log ht h₁
  rw [Real.log_exp] at h₂
  linarith [neg_le_abs (Real.log τ)]

/-- **The norm of the initial error of a doubling**, from the data of its bridges. -/
theorem doubling_norm {G L δ C₀ α δ' S ε S' ε' r r' : ℝ} (hg : 0 < G) (hL : 0 < L) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (ha : 0 < α) (ha1 : α < 1) (hδ' : δ' < 1) (hS : 0 < S) (hε : 0 < ε) (hε1 : ε ≤ 1/16)
    (hε' : 0 < ε') (hε1' : ε' ≤ 1/16) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, mass A ≤ L →
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → separateShells A τ → centresApart A δ →
      ∀ {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ} {E₁ E₂ : ℝ},
      0 ≤ E₁ → 0 ≤ E₂ → doublingSetting A τ d P → nearCentres A τ d → doublingScale A τ d δ P s R →
      doublingScaleEnds A τ δ C₀ R →
      -- the half bridges
      ∀ (_ : wideAtlas A τ d r') (a : collarAtlas A τ d r) (D : HalfInputs V),
      (∀ (j : V) (i : Fin 2), ∀ q ∈ baseAway A (Real.sqrt τ),
        centreDistance (boundaryCylinderPoint c (A.boundaryAngle j)) q < 16*Real.sqrt τ →
        q ∈ collarPatch A τ r' (A.boundaryAngle j) ∧
          0 ≤ (collarCoord c (A.boundaryAngle j) (outerSheet c (doublingSheets τ d A i) q)).1) →
      (∀ j, P (.inr j) = range (D.patch a j) ∧ halfBridgeScale D a j (s (.inr j)) ∧
        halfRings (D.chartBridge a j) τ α S ε E₁) →
      -- the full bridges
      ∀ (hc : 0 < c) (hc1 : c < 1) (h : fullGraphs A τ d) (B gap : U → ℝ × ℝ → ℝ) (χ : ℝ → ℝ),
      (∀ k, (∀ i : Fin 2, fullSheetBounds (A.fullPole k).val (Real.sqrt τ) (doublingSheets τ d A i)) ∧
        P (.inl k) = (fun X => centrePoint A (.inl k)+fullAxesAt A hc hc1 k X) ''
          (fullModel h hc hc1 k (B k) (gap k) χ).patch (Real.sqrt τ) ∧
        fullBridgeScale h hc hc1 k (B k) (gap k) χ (P (.inl k)) (s (.inl k)) ∧
        fullRings (fullModel h hc hc1 k (B k) (gap k) χ) τ α S' ε' E₂) →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      doublingNormLE A τ d P R α κ δ' (C*(E₁+E₂+|Real.log τ|^23*τ^2)) (fun X => Ω X*R X^2*H X) := by
  obtain ⟨κ₀,C₁,hκ₀,hC₁,sheet⟩ := doubling_sheet_window (U := U) (V := V) hg hL hδ hδ1 ha ha1
  obtain ⟨κ₁,C₂,ε₁,hκ₁,hC₂,hε₁,half⟩ := doubling_half_points (U := U) (V := V) hδ ha ha1 hL.le hS hε hε1
  obtain ⟨κ₂,C₃,ε₂,hκ₂,hC₃,hε₂,full⟩ := doubling_full_points (U := U) (V := V) (S := S') hδ ha ha1 hL.le hε' hε1'
  obtain ⟨C₄,hC₄,ends⟩ := doubling_end_window (U := U) (V := V) (δ₁ := δ) (C₀ := C₀) hg hL hδ' ha ha1
  let κ := min κ₀ (min κ₁ κ₂)
  have k₀ : κ ≤ κ₀ := min_le_left _ _
  have k₁ : κ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have k₂ : κ ≤ κ₂ := (min_le_right _ _).trans (min_le_right _ _)
  let K := C₂+C₃+1
  have hK : 0 < K := by positivity
  let W := (1/G)^20*(K*(1/G+1))^3
  have hW : 0 < W := by positivity
  let e₀ := min ε₁ ε₂
  have he₀ : 0 < e₀ := by positivity
  have pp : 0 < e₀/K := by positivity
  refine ⟨κ,C₁+(C₂+C₃)*(1+W)+C₄,by positivity,by positivity,?_⟩
  filter_upwards [sheet,half,full,ends,waist_eventually_small hg (show 0 < min e₀ (1/10000000) by positivity),
    waist_power hg pp 1 10,waist_power hg one_pos 0 1,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d sheet half full ends small pw pw₁ hd hd1 u hu τ c A hm hp hsep apart P s R E₁ E₂ hE₁ hE₂ set N hR hRe w a D loc hV
      hc hc1 h B gap χ hU ν H hν hH
  change 0 < d at hd
  have hn : 1/4 ≤ neckScale c := critical_neck_lower hd hd1
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have low : d⁻¹ ≤ |Real.log τ|/G := (waist_log_lower hg hd hu).2
  have l0 : 0 ≤ |Real.log τ| := abs_nonneg _
  obtain ⟨s₁,s₂⟩ := le_min_iff.mp (small u hu)
  change Real.sqrt τ ≤ e₀ at s₁
  change Real.sqrt τ ≤ _ at s₂
  let M := K*(d⁻¹+|Real.log τ|)
  have pw' : Real.sqrt τ*((d⁻¹+|Real.log τ|)^1*d⁻¹^10) ≤ e₀/K := pw u hu
  have hM : Real.sqrt τ*M ≤ e₀*d^10 := by
    have h := mul_le_mul_of_nonneg_left pw' (by positivity : 0 ≤ K*d^10)
    have e₁ : K*d^10*(e₀/K) = e₀*d^10 := by field_simp
    have e₂ : K*d^10*(Real.sqrt τ*((d⁻¹+|Real.log τ|)^1*d⁻¹^10)) = Real.sqrt τ*M := by
      unfold M; field_simp
    rwa [e₁,e₂] at h
  have M1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by unfold K; linarith) (by linarith)
  have sum0 : 0 ≤ d⁻¹+|Real.log τ| := by linarith
  have m₁ : C₂*(d⁻¹+|Real.log τ|) ≤ M := mul_le_mul_of_nonneg_right (by unfold K; linarith) sum0
  have m₂ : C₃*(d⁻¹+|Real.log τ|) ≤ M := mul_le_mul_of_nonneg_right (by unfold K; linarith) sum0
  have d0 : 0 ≤ d^10 := by positivity
  have p₁ : Real.sqrt τ*M ≤ ε₁*d^10 := hM.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) d0)
  have p₂ : Real.sqrt τ*M ≤ ε₂*d^10 := hM.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) d0)
  have B0 : 0 ≤ |Real.log τ|^23*τ^2 := by positivity
  have bM : d⁻¹^20*(τ^2*M^3) ≤ W*(|Real.log τ|^23*τ^2) := by
    have b₁ : d⁻¹^20 ≤ (|Real.log τ|/G)^20 := pow_le_pow_left₀ (by positivity) low 20
    have b₂ : M^3 ≤ (K*((1/G+1)*|Real.log τ|))^3 := by
      refine pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_left ?_ hK.le) 3
      have : |Real.log τ|/G = 1/G*|Real.log τ| := by ring
      linarith
    calc d⁻¹^20*(τ^2*M^3) ≤ (|Real.log τ|/G)^20*(τ^2*(K*((1/G+1)*|Real.log τ|))^3) := by gcongr
      _ = _ := by unfold W; ring
  let T := E₁+E₂+|Real.log τ|^23*τ^2
  have hT : 0 ≤ T := by positivity
  have eT : E₁+d⁻¹^20*(τ^2*M^3) ≤ (1+W)*T := by
    have : 0 ≤ W*(E₁+E₂) := by positivity
    unfold T
    linarith
  have eT' : E₂+d⁻¹^20*(τ^2*M^3) ≤ (1+W)*T := by
    have : 0 ≤ W*(E₁+E₂) := by positivity
    unfold T
    linarith
  have c₂ : C₂*(E₁+d⁻¹^20*(τ^2*M^3)) ≤ (C₁+(C₂+C₃)*(1+W)+C₄)*T := by
    refine (mul_le_mul_of_nonneg_left eT hC₂.le).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hT
    have : 0 ≤ C₃*(1+W) := by positivity
    linarith
  have c₃ : C₃*(E₂+d⁻¹^20*(τ^2*M^3)) ≤ (C₁+(C₂+C₃)*(1+W)+C₄)*T := by
    refine (mul_le_mul_of_nonneg_left eT' hC₃.le).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hT
    have : 0 ≤ C₂*(1+W) := by positivity
    linarith
  have c₁ : C₁*|Real.log τ|^23*τ^2 ≤ (C₁+(C₂+C₃)*(1+W)+C₄)*T := by
    rw [mul_assoc]
    refine mul_le_mul ?_ (by unfold T; linarith) B0 (by positivity)
    have : 0 ≤ (C₂+C₃)*(1+W) := by positivity
    linarith
  have pos {X : ExteriorAmbient} (hX : X ∈ doublingSurface A τ d P) : 0 < R X := (hR.1 X hX).2
  have H₁ (j : V) := half A hp hm (M := M) (E := E₁) ht (s₁.trans (min_le_left _ _)) M1 m₁ p₁ hE₁ set hR apart hsep w a D j
    (loc j) (hV j).1 (hV j).2.1 (hV j).2.2 hν hH
  have H₂ (k : U) := full A hp hm (M := M) (E := E₂) ht (s₁.trans (min_le_right _ _)) M1 m₂ p₂ hE₂ set hR apart hsep
    hc hc1 h k (B k) (gap k) χ (hU k).1 (hU k).2.1 (hU k).2.2.1 (hU k).2.2.2 hν hH
  simp only [← mul_assoc] at H₁ H₂
  simp only [← mul_assoc] at c₂ c₃
  refine ⟨?_,fun i x hx top => ?_,fun i => (ends u hu A hm hp set N hRe hν hH i).mono ?_⟩
  · rintro (k | j) X hX
    · exact ((H₂ k).1 X hX).mono (pos (.inr (mem_iUnion.mpr ⟨_,hX⟩))) k₂ c₃
    · exact ((H₁ j).1 X hX).mono (pos (.inr (mem_iUnion.mpr ⟨_,hX⟩))) k₁ c₂
  · have mem := pos (.inl (mem_iUnion.mpr ⟨i,x,hx,rfl⟩))
    rcases set.sheet_cases hc hc1 hn hρ s₂ i hx.1 (by linarith) with cl | ⟨k | j,h₁,h₂⟩
    · exact (sheet u hu A hm hp set N hR hν hH i x cl top).2.mono mem k₀ c₁
    · exact ((H₂ k).2 i x hx h₁ h₂).mono mem k₂ c₃
    · exact ((H₁ j).2 i x hx h₁ h₂).mono mem k₁ c₂
  · rw [mul_assoc]
    have l1 : 1 ≤ |Real.log τ| := one_le_abs_log ht (s₂.trans (by norm_num))
    have h₁ : |Real.log τ|^2*τ^2 ≤ |Real.log τ|^23*τ^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ l1 (by norm_num)) (sq_nonneg _)
    refine mul_le_mul ?_ (h₁.trans (le_add_of_nonneg_left (add_nonneg hE₁ hE₂))) (by positivity) (by positivity)
    have : 0 ≤ (C₂+C₃)*(1+W) := by positivity
    linarith

end SteklovLean.Realization.Finite.StackOuter

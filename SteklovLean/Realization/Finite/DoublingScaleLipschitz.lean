module

public import SteklovLean.Realization.Finite.BridgeScaleLipschitz
public import SteklovLean.Realization.Finite.FieldPatch
public import SteklovLean.Realization.Finite.StackScaleLipschitz

@[expose] public section

/-!
# The scale function of a doubling is Lipschitz on the sheets

The scale of a sheet is `δ` up to the height `T+5/4`, grows to `λ(t)` until `T+2`, and is corrected near the
centres by one fixed cutoff. Its Lipschitz constant on the sheets with respect to the ambient distance and
to `λ(t)|dt|` depends only on `δ`, although `λ` is as large as `d^{-10}` at the full centres.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open StackOuter (radius_near)
variable {U V : Type} [Fintype U] [Fintype V]

theorem centreCut_lipschitz {δ : ℝ} (hδ : 0 < δ) : ∃ L : ℝ, 0 ≤ L ∧ ∀ p X Y : ExteriorAmbient,
    |centreCut δ p X-centreCut δ p Y| ≤ L*‖X-Y‖ := by
  have hs : HasCompactSupport (centreCut δ 0) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ExteriorAmbient) (2*δ)) fun X hX =>
      centreCut_zero hδ (by
        rw [mem_closedBall,dist_eq_norm] at hX
        exact (not_le.mp hX).le)
  obtain ⟨C,hC⟩ := (centreCut_smooth δ 0).lipschitzWith_of_hasCompactSupport hs (by simp)
  refine ⟨C,C.2,fun p X Y => ?_⟩
  have h := hC.dist_le_mul (X-p) (Y-p)
  have e (Z : ExteriorAmbient) : centreCut δ 0 (Z-p) = centreCut δ p Z := by
    unfold centreCut
    rw [sub_zero]
  rwa [e,e,Real.dist_eq,dist_eq_norm,sub_sub_sub_cancel_right] at h

/-- The radius around a centre is bounded and Lipschitz near the centre. -/
theorem centreRadius_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ {c : ℝ}, 0 < c → c < 1 →
    ∀ (A : FiniteDoublingData c U V) (e : U ⊕ V) (X Y : ExteriorAmbient),
    ‖X-centrePoint A e‖ ≤ 1/4 → ‖Y-centrePoint A e‖ ≤ 1/4 →
    |centreRadius A e X| ≤ 1 ∧ |centreRadius A e X-centreRadius A e Y| ≤ L*‖X-Y‖ := by
  obtain ⟨L,hL,h⟩ := stackRadius_lipschitz
  refine ⟨L+1,by linarith,?_⟩
  intro c hc hc1 A e X Y hX hY
  cases e with
  | inl k =>
    have lip (Z W : ExteriorAmbient) := fullHorizontalRadius_lipschitz (A.fullPole k).val Z W
    have z : fullHorizontalRadius (A.fullPole k).val (centrePoint A (.inl k)) = 0 := by
      unfold fullHorizontalRadius centrePoint seamPole
      simp
    have b := lip X (centrePoint A (.inl k))
    rw [z,sub_zero] at b
    have n : 0 ≤ fullHorizontalRadius (A.fullPole k).val X := norm_nonneg _
    constructor
    · change |fullHorizontalRadius (A.fullPole k).val X| ≤ 1
      rw [abs_of_nonneg n]
      linarith
    · change |fullHorizontalRadius (A.fullPole k).val X-fullHorizontalRadius (A.fullPole k).val Y| ≤ _
      have h₁ := lip X Y
      have h₂ := lip Y X
      rw [norm_sub_rev] at h₂
      have h₃ := mul_nonneg hL (norm_nonneg (X-Y))
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  | inr j =>
    let G := halfFrame c (A.boundaryAngle j)
    let S := stackFrame 0 0 0
    have near (Z : ExteriorAmbient) :
        ‖S (G.symm Z)-stackPoint 0 0 0‖ = ‖Z-centrePoint A (.inr j)‖ := by
      change ‖S (G.symm Z)-S sphereChartXAxis‖ = _
      rw [← map_sub,S.norm_map]
      exact (halfFrame_height hc hc1 (A.boundaryAngle j) Z).2
    obtain ⟨h₁,h₂⟩ := h 0 0 0 (S (G.symm X)) (S (G.symm Y)) ((near X).trans_le hX) ((near Y).trans_le hY)
    rw [← map_sub,← map_sub,S.norm_map,G.symm.norm_map] at h₂
    have r (Z : ExteriorAmbient) : stackRadius 0 0 0 (S (G.symm Z)) = centreRadius A (.inr j) Z := by
      change flatRadius (chartPlane (S.symm (S (G.symm Z)))) = _
      rw [S.symm_apply_apply]
      rfl
    rw [r] at h₁
    rw [r,r] at h₂
    refine ⟨h₁,h₂.trans ?_⟩
    linarith [norm_nonneg (X-Y)]

/-- The scale of the sheets is Lipschitz with respect to `λ(t)|dt|`. -/
theorem baseScale_lipschitz : ∃ L : ℝ, 0 ≤ L ∧ ∀ {c T δ t s : ℝ}, 0 < c → c < 1 → 0 < δ →
    (∀ x, δ ≤ annulusRadius c x) → |s-t| ≤ 1 →
    |baseScale c T δ t-baseScale c T δ s| ≤ L*(annulusRadius c t*|s-t|) := by
  obtain ⟨L,hL,h⟩ := transition_lipschitz
  refine ⟨2*L+6,by positivity,?_⟩
  intro c T δ t s hc hc1 hδ low hst
  let r := |s-t|
  have r0 : 0 ≤ r := abs_nonneg _
  have h₁ := radius_near hc hc1 hst (le_refl r)
  have h₂ := radius_near hc hc1 hst (show |t-s| ≤ r by rw [abs_sub_comm])
  have p₁ := annulusRadius_pos hc hc1 t
  have p₂ := annulusRadius_pos hc hc1 s
  have h₃ : annulusRadius c s ≤ 3*annulusRadius c t :=
    h₁.trans (mul_le_mul_of_nonneg_right (by linarith) p₁.le)
  have d₁ : |annulusRadius c t-annulusRadius c s| ≤ 6*(annulusRadius c t*r) := by
    have k₁ := mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ 2*r)
    have k₂ : 0 ≤ annulusRadius c t*r := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have q := h (4/3*(t-(T+5/4))) (4/3*(s-(T+5/4)))
  have q₁ : |4/3*(t-(T+5/4))-4/3*(s-(T+5/4))| = 4/3*r := by
    rw [show 4/3*(t-(T+5/4))-4/3*(s-(T+5/4)) = -(4/3*(s-t)) by ring,abs_neg,abs_mul,abs_of_pos (by norm_num)]
  rw [q₁] at q
  have u₀ := Real.smoothTransition.nonneg (4/3*(s-(T+5/4)))
  have u₁ := Real.smoothTransition.le_one (4/3*(s-(T+5/4)))
  unfold baseScale
  generalize Real.smoothTransition (4/3*(t-(T+5/4))) = β at q ⊢
  generalize Real.smoothTransition (4/3*(s-(T+5/4))) = β' at q u₀ u₁ ⊢
  have e : δ+β*(annulusRadius c t-δ)-(δ+β'*(annulusRadius c s-δ)) =
      (β-β')*(annulusRadius c t-δ)+β'*(annulusRadius c t-annulusRadius c s) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg u₀,abs_of_nonneg (sub_nonneg.mpr (low t))]
  have m₁ := mul_le_mul q (show annulusRadius c t-δ ≤ annulusRadius c t by linarith)
    (sub_nonneg.mpr (low t)) (by positivity)
  have m₂ := (mul_le_of_le_one_left (abs_nonneg _) u₁).trans d₁
  have m₃ : 0 ≤ L*(annulusRadius c t*r) := by positivity
  change _ ≤ (2*L+6)*(annulusRadius c t*r)
  linarith

/-- **Lipschitz bound for the scale function of a doubling on one sheet.** -/
theorem doublingScale_lipschitz {δ : ℝ} (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c τ d : ℝ} {A : FiniteDoublingData c U V}
      {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      0 < c → c < 1 → 1/4 ≤ neckScale c → nearCentres A τ d →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) → doublingScale A τ d δ P s R →
      ∀ i, ∀ q ∈ verticalSheets A τ d i, ∀ q' ∈ verticalSheets A τ d i, |(q'.1 : ℝ)-q.1| ≤ 1 →
        |R (outerSheet c (doublingSheets τ d A i) q)-R (outerSheet c (doublingSheets τ d A i) q')| ≤
          K*(‖outerSheet c (doublingSheets τ d A i) q-outerSheet c (doublingSheets τ d A i) q'‖+
            annulusRadius c q.1*|(q'.1 : ℝ)-q.1|) := by
  obtain ⟨B,hB,cut⟩ := centreCut_lipschitz hδ
  obtain ⟨L,hL,rad⟩ := centreRadius_lipschitz (U := U) (V := V)
  obtain ⟨M,hM,base⟩ := baseScale_lipschitz
  refine ⟨1+4*B+L+M,by linarith,?_⟩
  intro c τ d A P s R hc hc1 hn N top hR i q hq q' hq' hqq
  obtain ⟨_,_,H⟩ := hR
  let E := outerSheet c (doublingSheets τ d A i)
  let l := fun p : HalfCylinder (Real.artanh c) => baseScale c (realizationCriticalHeight d) δ p.1
  have low (x : ℝ) : δ ≤ annulusRadius c x :=
    (by linarith : δ ≤ 1/4).trans (hn.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_cosh _)))
  have flat (p) (hp : p ∈ verticalSheets A τ d i) (e) (h : ‖E p-centrePoint A e‖ ≤ 2*δ) : l p = δ := by
    refine baseScale_low ?_
    have h4 := ((N i p hp e).1 (h.trans hδ1)).2.1
    have h5 := ambient_chord_lower hn (seamPole A e) p
    have h6 : |(p.1 : ℝ)-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e) p :=
      le_add_of_nonneg_right (norm_nonneg _)
    change dist _ _ ≤ _ at h4
    linarith [(abs_le.mp (h6.trans h5)).2,top e]
  have d0 : 0 ≤ ‖E q-E q'‖ := norm_nonneg _
  have z0 : 0 ≤ annulusRadius c q.1*|(q'.1 : ℝ)-q.1| :=
    mul_nonneg (annulusRadius_pos hc hc1 _).le (abs_nonneg _)
  have goal {x : ℝ} (h : x ≤ (4*B+L)*‖E q-E q'‖+M*(annulusRadius c q.1*|(q'.1 : ℝ)-q.1|)) :
      x ≤ (1+4*B+L+M)*(‖E q-E q'‖+annulusRadius c q.1*|(q'.1 : ℝ)-q.1|) := by
    have w₁ := mul_nonneg hM d0
    have w₂ : 0 ≤ (4*B+L)*(annulusRadius c q.1*|(q'.1 : ℝ)-q.1|) := by positivity
    linarith
  by_cases both : ∃ e, ‖E q-centrePoint A e‖ ≤ 2*δ ∧ ‖E q'-centrePoint A e‖ ≤ 2*δ
  · obtain ⟨e,h₁,h₂⟩ := both
    have e₁ := (H i q hq).2.2.2 e h₁
    have e₂ := (H i q' hq').2.2.2 e h₂
    have f₁ : baseScale c (realizationCriticalHeight d) δ q.1 = δ := flat q hq e h₁
    have f₂ : baseScale c (realizationCriticalHeight d) δ q'.1 = δ := flat q' hq' e h₂
    rw [f₁] at e₁
    rw [f₂] at e₂
    obtain ⟨_,r₂⟩ := rad hc hc1 A e (E q) (E q') (by linarith) (by linarith)
    obtain ⟨r₃,_⟩ := rad hc hc1 A e (E q') (E q') (by linarith) (by linarith)
    have b := cut (centrePoint A e) (E q) (E q')
    obtain ⟨b₀,b₁⟩ := centreCut_mem δ (centrePoint A e) (E q)
    refine goal ?_
    change |R (E q)-R (E q')| ≤ _
    change R (E q) = δ*(1-centreCut δ (centrePoint A e) (E q))+
      centreCut δ (centrePoint A e) (E q)*centreRadius A e (E q) at e₁
    change R (E q') = δ*(1-centreCut δ (centrePoint A e) (E q'))+
      centreCut δ (centrePoint A e) (E q')*centreRadius A e (E q') at e₂
    rw [e₁,e₂]
    generalize centreCut δ (centrePoint A e) (E q) = β at b b₀ b₁ ⊢
    generalize centreCut δ (centrePoint A e) (E q') = β' at b ⊢
    generalize centreRadius A e (E q) = r at r₂ ⊢
    generalize centreRadius A e (E q') = r' at r₂ r₃ ⊢
    have t₂ : |(β-β')*(r'-δ)| ≤ B*‖E q-E q'‖*2 := by
      rw [abs_mul]
      refine mul_le_mul b ?_ (abs_nonneg _) (by positivity)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos hδ]
      linarith
    have t₃ : |β*(r-r')| ≤ L*‖E q-E q'‖ := by
      rw [abs_mul,abs_of_nonneg b₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) b₁).trans r₂
    have e : δ*(1-β)+β*r-(δ*(1-β')+β'*r') = (β-β')*(r'-δ)+β*(r-r') := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := mul_nonneg hM z0
    have := mul_nonneg hB d0
    linarith
  · have one (x y) (hx : x ∈ verticalSheets A τ d i)
        (no : ∀ e, ‖E x-centrePoint A e‖ ≤ 2*δ → 2*δ ≤ ‖E y-centrePoint A e‖) :
        |R (E x)-l x| ≤ 2*B*‖E x-E y‖ := by
      by_cases ex : ∃ e, ‖E x-centrePoint A e‖ ≤ 2*δ
      · obtain ⟨e,h₁⟩ := ex
        have e₁ : R (E x) = l x*(1-centreCut δ (centrePoint A e) (E x))+
          centreCut δ (centrePoint A e) (E x)*centreRadius A e (E x) := (H i x hx).2.2.2 e h₁
        have b := cut (centrePoint A e) (E x) (E y)
        rw [centreCut_zero hδ (no e h₁),sub_zero] at b
        obtain ⟨r₁,_⟩ := rad hc hc1 A e (E x) (E x) (by linarith) (by linarith)
        rw [e₁,flat x hx e h₁]
        generalize centreCut δ (centrePoint A e) (E x) = β at b ⊢
        generalize centreRadius A e (E x) = r at r₁ ⊢
        have e : δ*(1-β)+β*r-δ = β*(r-δ) := by ring
        rw [e,abs_mul]
        refine (mul_le_mul b (c := |r-δ|) (d := 2) ?_ (abs_nonneg _) (by positivity)).trans
          (le_of_eq (by ring))
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos hδ]
        linarith
      · have h : R (E x) = l x := (H i x hx).2.1 fun e => by
          by_contra! h
          exact ex ⟨e,h.le⟩
        rw [h,sub_self,abs_zero]
        positivity
    have h₁ := one q q' hq fun e h => by
      by_contra! h'
      exact both ⟨e,h,h'.le⟩
    have h₂ := one q' q hq' fun e h => by
      by_contra! h'
      exact both ⟨e,h'.le,h⟩
    rw [norm_sub_rev] at h₂
    have h₃ : |l q-l q'| ≤ M*(annulusRadius c q.1*|(q'.1 : ℝ)-q.1|) := base hc hc1 hδ low hqq
    refine goal ?_
    change |R (E q)-R (E q')| ≤ _
    have e : R (E q)-R (E q') = (R (E q)-l q)+(l q-l q')+(-(R (E q')-l q')) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    have := mul_nonneg hL d0
    linarith

end SteklovLean.Realization.Finite.BridgeScale

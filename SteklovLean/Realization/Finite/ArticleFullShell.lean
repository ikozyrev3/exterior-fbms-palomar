module

public import SteklovLean.Realization.Finite.ArticleMatchedChord
public import SteklovLean.Realization.Finite.ArticleRimCrossing

@[expose] public section

/-! Uniform field bounds down to half the matching radius about full centres. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField

variable {U V : Type} [Fintype U] [Fintype V] {c τ : ℝ}

def fullShell (p : HalfCylinder (Real.artanh c)) (ρ : ℝ) :=
  {q | ρ/2 ≤ centreDistance p q ∧ centreDistance p q ≤ 15*ρ}

theorem fullShell_closed (hc : 0 < c) (hc1 : c < 1)
    (p : HalfCylinder (Real.artanh c)) (ρ : ℝ) : IsClosed (fullShell p ρ) :=
  isClosed_Icc.preimage (centreDistance_continuous hc hc1 p)

theorem halfScale_chord {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      let c := realizationCriticalParameter d
      ∀ p q : HalfCylinder (Real.artanh c), (p.1 : ℝ) ≤ realizationCriticalHeight d + 2 →
      Real.sqrt τ / 2 ≤ centreDistance p q →
      τ ≤ cylinderPoleChordSeparation p q := by
  filter_upwards [chordCutoff_ambient hg,waist_eventually_small (G := G/2) (by positivity)
    (show (0:ℝ) < 1/2 by norm_num),self_mem_nhdsWithin] with d H E hd v hv τ c p q hp hq
  change 0 < d at hd
  have hl : τ ≤ chordCutoff (v + v/2) d := by
    unfold τ chordCutoff finiteDoublingWaistScale
    rw [Real.exp_le_exp]
    field_simp
    linarith
  apply hl.trans (H _ (show v + v/2 ≤ -G by linarith) p q hp ?_)
  have e : finiteDoublingWaistScale (v+v/2) d = τ * finiteDoublingWaistScale (v/2) d := by
    unfold τ finiteDoublingWaistScale
    rw [add_div,Real.exp_add]
  rw [e,Real.sqrt_mul (finiteDoublingWaistScale_pos _ _).le]
  exact (mul_le_mul_of_nonneg_left (E (v/2) (by linarith))
    (Real.sqrt_nonneg τ)).trans (by linarith)

omit [Fintype U] [Fintype V] in
theorem fullShell_separated {G : ℝ} (hg : 0 < G) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ (A : FiniteDoublingData (realizationCriticalParameter d) U V) (ε : ℝ),
      seamGap A ε → separateShells A τ → ∀ j : U,
      ∀ q ∈ fullShell (A.fullPole j).val (Real.sqrt τ), poleSeparated A τ q ∧
        |(q.1 : ℝ) - ((A.fullPole j).val.1 : ℝ)| ≤ 120*Real.sqrt τ := by
  filter_upwards [halfScale_chord hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d H hd hd1 v hv τ A ε ha hs j q hq
  change 0 < d at hd
  have hr : 0 < Real.sqrt τ := Real.sqrt_pos.mpr (finiteDoublingWaistScale_pos _ _)
  let p := (A.fullPole j).val
  have hu : centreDistance p q ≤ 15*Real.sqrt τ := hq.2
  have h (k : U ⊕ V) : τ ≤ cylinderPoleChordSeparation (seamPole A k) q := by
    apply H _ hv _ _ (by linarith [ha.1 k])
    by_cases e : Sum.inl j = k
    · subst k
      exact hq.1
    · exact le_of_not_gt fun hk => disjoint_left.mp (hs e)
        (show centreDistance p q ≤ 16*Real.sqrt τ by linarith)
        (show centreDistance (seamPole A k) q ≤ 16*Real.sqrt τ by linarith)
  refine ⟨⟨fun i => h (.inl i),fun k => h (.inr k)⟩,?_⟩
  have hl := ambient_chord_lower (critical_neck_lower hd hd1) p q
  unfold centreDistance at hu
  unfold cylinderPoleChordSeparation at hl
  have hx : 0 ≤ angleChord (q.2-p.2) := norm_nonneg _
  change |(q.1 : ℝ) - p.1| ≤ _
  linarith

theorem fullShell_high {d : ℝ} (hd : 0 < d) (hd1 : d < 1/2)
    (hh : 24 ≤ realizationCriticalHeight d)
    (p q : HalfCylinder (Real.artanh (realizationCriticalParameter d)))
    (hp : |(p.1 : ℝ) - realizationCriticalHeight d| ≤ 1)
    (hq : |(q.1 : ℝ) - p.1| ≤ 1) :
    (q.1 : ℝ) ≤ realizationCriticalHeight d + 2 ∧
      5 ≤ ‖annulusCylinderPosition (realizationCriticalParameter d) q‖ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hp
  obtain ⟨h₃,h₄⟩ := abs_le.mp hq
  refine ⟨by linarith,?_⟩
  let c := realizationCriticalParameter d
  have H := tube_radius_le c q 0
  rw [articleEndNormalTubeMap_eq_position_add_normal,zero_smul,add_zero,
    articleEndNormalTubeRadius,zero_div,sub_zero] at H
  apply le_trans _ H
  have hcosh : 20 ≤ Real.cosh q.1 := by
    have h := Real.self_le_sinh_iff.mpr (show 0 ≤ (q.1 : ℝ) by linarith)
    linarith [Real.sinh_lt_cosh q.1]
  unfold annulusRadius
  exact le_trans (by norm_num : (5:ℝ) ≤ 1/4*20)
    (mul_le_mul (critical_neck_lower hd hd1) hcosh (by norm_num)
      (by linarith [critical_neck_lower hd hd1]))

def fullShellControl (A : FiniteDoublingData c U V) (τ d κ : ℝ) :=
  ∀ (i : Fin 2) (j : U),
    let p := (A.fullPole j).val
    let ρ := Real.sqrt τ
    let f := doublingSheets τ d A i
    let S := fullShell p ρ
    400*ρ < (p.1 : ℝ)-Real.artanh c ∧
    ContinuousOn (outerSheet c f) S ∧
    (∀ q ∈ S, 3+2*|f q| < ‖annulusCylinderPosition c q‖) ∧
    (∀ q ∈ S, |f q| ≤ 1/6400) ∧
    (∀ q ∈ S, |f q| ≤ κ*ρ)

theorem window_fullShellControl {G L κ : ℝ} (hg : 0 < G) (hl : 0 < L) (hk : 0 < κ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let τ := finiteDoublingWaistScale v d
      ∀ (A : FiniteDoublingData (realizationCriticalParameter d) U V) (ε : ℝ),
      seamGap A ε → separateShells A τ → properCutPair τ d A →
      |A.background| ≤ L → (∑ j, |A.boundaryWeight j|) ≤ L → (∑ j, |A.fullWeight j|) ≤ L →
      (∀ j, |((A.fullPole j).val.1 : ℝ) - realizationCriticalHeight d| ≤ 1) →
      fullShellControl A τ d κ := by
  filter_upwards [fullShell_separated (U := U) (V := V) hg,
    window_height (U := U) (V := V) hg hl (lt_min hk one_pos),
    high_centres one_pos,criticalHeight_atTop.eventually (eventually_ge_atTop 24),
    waist_eventually_small hg (show 0 < (1:ℝ)/6400 by norm_num),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d E H hh hhigh hs hd hd1 v hv τ A ε hgap hsep hproper hbg hb hf ha i j p ρ f S
  change 0 < d at hd
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have hρ : ρ ≤ 1/6400 := hs v hv
  have hρ' : 0 ≤ ρ := Real.sqrt_nonneg _
  have h := E v hv A ε hgap hsep j
  have hq (q) (hq : q ∈ S) : |f q| ≤ min κ 1 * ρ ∧
      5 ≤ ‖annulusCylinderPosition (realizationCriticalParameter d) q‖ := by
    obtain ⟨he,ht⟩ := h q hq
    have hw : |(q.1 : ℝ) - p.1| ≤ 120*ρ := ht
    obtain ⟨hu,hn⟩ := fullShell_high hd hd1 hhigh p q (ha j) (by linarith)
    have H' := H v hv A hbg hb hf q hu he
    refine ⟨?_,hn⟩
    unfold f doublingSheets
    split <;> simpa only [abs_neg] using H'
  have hb' (q) (hq' : q ∈ S) : |f q| ≤ 1/6400 :=
    (hq q hq').1.trans ((mul_le_of_le_one_left hρ' (min_le_right _ _)).trans hρ)
  have hm : Real.artanh (realizationCriticalParameter d) + 1 < (p.1 : ℝ) := (hh _ (ha j)).1
  exact ⟨by linarith,(hproper i S (fullShell_closed hc.1 hc.2 _ _) (fun q hq => (h q hq).1)).1,
    fun q hq' => by linarith [hb' q hq',(hq q hq').2],hb',
    fun q hq' => (hq q hq').1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ')⟩

theorem matched_fullShellControl (γ b : ℕ) [NeZero γ] [NeZero b] {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = input γ b (branchRadius γ b) d F ∧ criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        fullShellControl A τ d κ := by
  obtain ⟨ε,_,_,E⟩ := matched_seam_gap γ b
  obtain ⟨_,L,rfl,_,hL,H⟩ := matched_proper_cuts_weights γ b
  obtain ⟨_,_,_,e,he,hdata⟩ := Classical.choose_spec (estimates γ b)
  filter_upwards [E,H,matched_rimIncidence γ b,hdata,he.eventually_lt_const one_pos,
    window_fullShellControl (U := ZMod γ) (V := ZMod b)
      (half_pos (doublingSourceGamma_pos γ b)) hL hk] with d h g r a he' W F hF
  obtain ⟨z,hz,heq,_,hp,hv,hbg,hb,hf,_⟩ := g F hF
  obtain ⟨w,hw,_,hinc⟩ := r F hF
  have ew : w = z := Subtype.ext (hw.trans hz.symm)
  subst w
  refine ⟨z,hz,heq,W _ hv _ ε (h F hF z hz).1 hinc.1 hp hbg hb hf ?_⟩
  intro j
  have hdev : ‖z.val - regularPolygonDoublingCoordinates γ b‖ ≤ e d := by
    rw [hz]
    exact (a F hF).2.1
  have ho := ((doublingCoordinateDifference_abs_le z.val
    (regularPolygonDoublingCoordinates γ b)).2.2.2.2.1 j).trans (hdev.trans he'.le)
  change |doublingOffset z.val j - 0| ≤ 1 at ho
  change |realizationCriticalHeight d + doublingOffset z.val j - realizationCriticalHeight d| ≤ 1
  simpa using ho

end SteklovLean.Realization.Finite.BridgeScale

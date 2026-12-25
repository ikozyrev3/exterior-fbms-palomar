module

public import SteklovLean.Realization.Finite.InitialHalfBase

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The height of the outer sheets at a half centre

The outer graph used in the half bridges of the doubling is defined by inverting the horizontal
projection of the retained sheets. Whenever a point `(y,H)` of the chart lies on the auxiliary normal
exponential graph over a retained point near the mark, `H` is the value of this outer graph.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
open FraserSargentProperEmbedding (HalfCylinder)
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ
local notation "EPlane" => EuclideanSpace ℝ (Fin 2)

theorem collarSource_position {c : ℝ} (hc : 0 < c) (θ : Real.Angle) {w : Plane} (hw : 0 ≤ w.1) :
    annulusCylinderPosition c (collarSource c θ (c • w)) =
        annulusPosition c (Real.artanh c+w.1) (θ.toReal+w.2) ∧
      articleAnnulusCylinderNormal c (collarSource c θ (c • w)) =
        annulusNormal (Real.artanh c+w.1) (θ.toReal+w.2) ∧
      collarSource c θ (c • w) = (⟨Real.artanh c+w.1,le_add_of_nonneg_right hw⟩,
        ((θ.toReal+w.2 : ℝ) : AddCircle (2*Real.pi))) := by
  have e : collarSource c θ (c • w) = (⟨Real.artanh c+w.1,le_add_of_nonneg_right hw⟩,
      ((θ.toReal+w.2 : ℝ) : AddCircle (2*Real.pi))) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change Real.artanh c+max (c*w.1/c) 0 = _
      rw [mul_div_cancel_left₀ _ hc.ne',max_eq_left hw]
    · change θ+((c*w.2/c : ℝ) : Real.Angle) = ((θ.toReal+w.2 : ℝ) : Real.Angle)
      rw [mul_div_cancel_left₀ _ hc.ne',Real.Angle.coe_add,Real.Angle.coe_toReal]
  rw [e]
  exact ⟨annulusCylinderPosition_coe c _ _,articleAnnulusCylinderNormal_coe _ _,rfl⟩

/-- **Identification of the outer height.** -/
theorem outer_height {U V : Type} [Fintype U] [Fintype V] {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {d τ : ℝ}, 0 < d → d ≤ 1/2 → 0 < τ → Real.sqrt τ ≤ δ →
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, separateShells A τ →
      ∀ (h : collarAtlas A τ d r) (i : Fin 2) (j : V) (y : EPlane),
        ((y 0,y 1) : Plane) ∈ halfAnnulus (Real.sqrt τ) →
      ∀ w : Plane, 0 ≤ w.1 →
        realizationCriticalParameter d • w ∈ halfBox (y 0,y 1) (Real.sqrt τ/2) →
      let c := realizationCriticalParameter d
      let θ : Real.Angle := A.boundaryAngle j
      let q := collarSource c θ (c • w)
      |doublingSheets τ d A i q| ≤ δ → ∀ H : ℝ, |H| ≤ 1/2 →
        AnnulusGraph.ExpEndpoint (annulusPosition c (Real.artanh c+w.1) (θ.toReal+w.2))
          (annulusNormal (Real.artanh c+w.1) (θ.toReal+w.2)) (doublingSheets τ d A i q)
          ((markInverse c θ.toReal).symm (sphereChart (AuxGraph.emb y H))) →
        h.height i j (y 0,y 1) = H := by
  obtain ⟨δ₁,h₁,box⟩ := wideHalfBox_mem_collar (U := U) (V := V)
  obtain ⟨ε,hε,proper⟩ := outerSheet_proper
  refine ⟨min (min δ₁ ε) (min (r/20) (1/32)),by positivity,?_⟩
  intro d τ hd hd1 ht hs A sep h i j y hy w hw hbox c θ q hf H hH hE
  simp only [le_min_iff] at hs hf
  obtain ⟨⟨s₁,_⟩,s₃,s₄⟩ := hs
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1
  have hρ := Real.sqrt_pos.mpr ht
  obtain ⟨n₁,n₂⟩ := halfAnnulus_norm hy
  obtain ⟨m₁,m₂,_⟩ := box hc2 hc.2 ht s₁ A sep j (y 0,y 1) n₁ (by linarith) _ hbox
  obtain ⟨e₁,e₂,_⟩ := collarSource_position hc.1 θ hw
  have pos : 1 ≤ ‖annulusCylinderPosition c q‖ := annulusCylinderPosition_exterior hc.1 hc.2 q
  obtain ⟨_,_,_,uniq⟩ := proper hc.1 hc.2 {q} (doublingSheets τ d A i) isClosed_singleton
    (continuousOn_singleton _ _) (fun p hp => by
      rw [mem_singleton_iff] at hp
      rw [hp]
      exact hf.1.2.trans (le_mul_of_one_le_right hε.le pos))
  have eZ : outerSheet c (doublingSheets τ d A i) q =
      (markInverse c θ.toReal).symm (sphereChart (AuxGraph.emb y H)) :=
    (uniq q rfl _).mp (by rw [e₁,e₂]; exact hE)
  -- the chart coordinates of this point
  have ny : ‖y‖ ≤ 2*‖((y 0,y 1) : Plane)‖ := by
    have a₁ := norm_fst_le ((y 0,y 1) : Plane)
    have a₂ := norm_snd_le ((y 0,y 1) : Plane)
    have e := EuclideanSpace.norm_sq_eq y
    rw [Fin.sum_univ_two] at e
    simp only at a₁ a₂
    have b₁ := pow_le_pow_left₀ (norm_nonneg _) a₁ 2
    have b₂ := pow_le_pow_left₀ (norm_nonneg _) a₂ 2
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    nlinarith [sq_nonneg ‖((y 0,y 1) : Plane)‖]
  have small : ‖AuxGraph.emb y H‖ < 1 := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]
    linarith
  have den : 0 < sphereChartDenom (AuxGraph.emb y H) := sphereChartDenom_pos_of_norm_lt_one _ small
  have back : sphereChartInverse (rimFrame c θ (outerSheet c (doublingSheets τ d A i) q)) =
      AuxGraph.emb y H := by
    rw [eZ]
    change sphereChartInverse (markInverse c θ.toReal ((markInverse c θ.toReal).symm _)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact sphereChartInverse_leftInverse_of_denom_pos _ den
  have coords : collarCoord c θ (outerSheet c (doublingSheets τ d A i) q) = (y 0,y 1) := by
    unfold collarCoord
    rw [back]
    simp [articleAnnulusVerticalCoordinates,AuxGraph.emb,sphereChartHorizontalInclusion,
      sphereChartVertical]
  have mem : q ∈ collarPatch A τ r θ := ⟨m₁,m₂.trans_lt (by linarith)⟩
  obtain ⟨p₁,_,p₃⟩ := h.source_spec i j hy
  have eq := h.1.injOn i θ p₁ mem (p₃.trans coords.symm)
  unfold collarAtlas.height collarAtlas.sheet rimHeight
  rw [eq,back]
  simp [AuxGraph.emb,sphereChartHorizontalInclusion,sphereChartVertical]

end SteklovLean.Realization.Finite.InitialError

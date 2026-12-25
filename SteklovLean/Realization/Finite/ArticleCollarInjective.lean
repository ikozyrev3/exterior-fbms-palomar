module

public import SteklovLean.Realization.Finite.ArticleCollarChart
public import SteklovLean.Realization.Finite.ArticleCollarDifference

@[expose] public section

/-! Uniform lower distance bound on the actual sheets in a half-centre chart. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open ForceBallField
variable {c : ℝ} {U V : Type}

def collarLift (θ : Real.Angle) (q : HalfCylinder (Real.artanh c)) : ℝ × ℝ :=
  ((q.1 : ℝ)-Real.artanh c,Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ)))

def collarCoord (c : ℝ) (θ : Real.Angle) (Z : ExteriorAmbient) : ℝ × ℝ :=
  (articleAnnulusVerticalCoordinates (sphereChartInverse (rimFrame c θ Z))).1

theorem collarChart_graph (θ : Real.Angle) (q : HalfCylinder (Real.artanh c))
    (f : HalfCylinder (Real.artanh c) → ℝ) :
    (collarChart (edgeMark c θ.toReal,(collarLift θ q,f q))).1 =
      collarCoord c θ (outerSheet c f q) := by
  let u := θ.toReal+Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))
  have hu : (u : AddCircle (2*Real.pi)) = q.2 := by
    unfold u
    rw [AddCircle.coe_add,show (θ.toReal : AddCircle (2*Real.pi)) = θ from Real.Angle.coe_toReal _,
      show ((Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))) : AddCircle (2*Real.pi)) = q.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,
      add_sub_cancel]
  have h : (annulusCylinderPosition c q,articleAnnulusCylinderNormal c q) =
      collarPhase (edgeMark c θ.toReal,(collarLift θ q,f q)) := by
    change (_,_) = AnnulusGraph.normalPhase c (Real.artanh c+((q.1 : ℝ)-Real.artanh c),u)
    rw [add_sub_cancel]
    have eq : q = (q.1,(u : AddCircle (2*Real.pi))) := Prod.ext rfl hu.symm
    conv_lhs => rw [eq,annulusCylinderPosition_coe,articleAnnulusCylinderNormal_coe]
    rfl
  change _ = collarCoord c θ (AnnulusGraph.endpoint ((annulusCylinderPosition c q,
    articleAnnulusCylinderNormal c q),f q))
  rw [h]
  rfl

theorem collarLift_difference (θ : Real.Angle) (p q : HalfCylinder (Real.artanh c))
    (hp : ‖collarLift θ p‖ < 1) (hq : ‖collarLift θ q‖ < 1) :
    collarMetric p q ≤ 2 * ‖collarLift θ q-collarLift θ p‖ := by
  let x := Real.Angle.toReal (p.2-(show AddCircle (2*Real.pi) from θ))
  let y := Real.Angle.toReal (q.2-(show AddCircle (2*Real.pi) from θ))
  have hx : |x| < 1 := by simpa only [Real.norm_eq_abs,collarLift,x] using (norm_snd_le _).trans_lt hp
  have hy : |y| < 1 := by simpa only [Real.norm_eq_abs,collarLift,y] using (norm_snd_le _).trans_lt hq
  have he : ((y-x : ℝ) : Real.Angle) = q.2-p.2 := by
    rw [Real.Angle.coe_sub,show (x : Real.Angle) = p.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,
      show (y : Real.Angle) = q.2-(show AddCircle (2*Real.pi) from θ) from Real.Angle.coe_toReal _,sub_sub_sub_cancel_right]
  have ht : Real.Angle.toReal (q.2-p.2) = y-x := by
    rw [← he,Real.Angle.toReal_coe_eq_self_iff]
    constructor <;> linarith [abs_lt.mp hx,abs_lt.mp hy,Real.pi_gt_three]
  unfold collarMetric
  rw [ht,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  simp only [collarLift,sub_sub_sub_cancel_right]
  change _ ≤ 2*max |(q.1 : ℝ)-p.1| |y-x|
  rw [two_mul (max _ _)]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

variable [Fintype U] [Fintype V]

def collarPatch (A : FiniteDoublingData c U V) (τ r : ℝ) (θ : Real.Angle) :=
  {q ∈ collarSet A (Real.sqrt τ) | ‖collarLift θ q‖ < r}

def collarLower (A : FiniteDoublingData c U V) (τ d r : ℝ) :=
  ∀ (i : Fin 2) (θ : Real.Angle), ∀ p ∈ collarPatch A τ r θ, ∀ q ∈ collarPatch A τ r θ,
    collarMetric p q / 8 ≤
      ‖collarCoord c θ (outerSheet c (doublingSheets τ d A i) q) -
        collarCoord c θ (outerSheet c (doublingSheets τ d A i) p)‖

theorem collarLower.injOn {A : FiniteDoublingData c U V} {τ d r : ℝ}
    (h : collarLower A τ d r) (i : Fin 2) (θ : Real.Angle) :
    InjOn (collarCoord c θ ∘ outerSheet c (doublingSheets τ d A i)) (collarPatch A τ r θ) := by
  intro p hp q hq he
  have hl := h i θ p hp q hq
  simp only [Function.comp_apply] at he
  rw [he,sub_self,norm_zero,collarMetric] at hl
  have ha := abs_nonneg ((q.1 : ℝ)-p.1)
  have hb := abs_nonneg (Real.Angle.toReal (q.2-p.2))
  apply Prod.ext
  · exact Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp (by linarith :
      |(q.1 : ℝ)-p.1| = 0))).symm
  · have e : Real.Angle.toReal (q.2-p.2) = 0 := abs_eq_zero.mp (by linarith)
    have hh := Real.Angle.coe_toReal (q.2-p.2)
    rw [e,Real.Angle.coe_zero] at hh
    exact (sub_eq_zero.mp hh.symm).symm

theorem window_collarLower {G : ℝ} (hg : 0 < G) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ k, ((A.fullPole k).val.1 : ℝ) ≤ realizationCriticalHeight d + 2) →
      smallWindow d τ 1 A → collarBound A τ d (1/2) → collarLower A τ d r := by
  obtain ⟨ε,hε,H⟩ := uniform_collarChart
  refine ⟨min ε 1,by positivity,?_⟩
  filter_upwards [baseAway_separated (U := U) (V := V) hg,waist_eventually_small hg (half_pos hε),
    self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d b hs hd hd1 u hu τ A ha hw hb i θ p hp q hq
  change 0 < d at hd
  let f := doublingSheets τ d A i
  have hsmall (z) (hz : z ∈ collarPatch A τ (min ε 1) θ) :
      ‖(collarLift θ z,f z)‖ < ε := by
    have ht : (z.1 : ℝ) ≤ realizationCriticalHeight d + 2 := by
      rw [realizationCriticalHeight]
      linarith [hz.1.2,Real.log_nonneg ((one_le_div hd).mpr (show d ≤ 1 by linarith))]
    have h := hw z ht (b u hu A ha z hz.1.1)
    have hl : |f z| ≤ Real.sqrt τ := by
      unfold f doublingSheets
      split <;> simpa only [abs_neg,one_mul] using h
    rw [Prod.norm_def,Real.norm_eq_abs]
    exact max_lt (lt_min_iff.mp hz.2).1 (hl.trans_lt ((hs u hu).trans_lt (half_lt_self hε)))
  have hm := collarLift_difference θ p q (lt_min_iff.mp hp.2).2 (lt_min_iff.mp hq.2).2
  have hf : |f q-f p| ≤ ‖collarLift θ q-collarLift θ p‖ :=
    (hb i p hp.1 q hq.1).trans (by linarith)
  have hl := H hd hd1.le θ _ _ (hsmall p hp) (hsmall q hq) hf
  rw [collarChart_graph,collarChart_graph] at hl
  exact le_trans (by dsimp only; linarith) hl


theorem genusZero_collarLower (b : ℕ) [NeZero b] :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      collarLower (genusZeroNativeData b d) (genusZeroWaist b d) d r := by
  obtain ⟨r,hr,H⟩ := window_collarLower (U := Fin 0) (V := ZMod b) (genusZeroGamma_pos b)
  refine ⟨r,hr,?_⟩
  filter_upwards [H,genusZero_window_height b one_pos one_pos,
    genusZero_collarBound b (half_pos one_pos)] with d h w e
  exact h _ le_rfl _ (fun k => Fin.elim0 k) w.2.2 e

end SteklovLean.Realization.Finite.BridgeScale

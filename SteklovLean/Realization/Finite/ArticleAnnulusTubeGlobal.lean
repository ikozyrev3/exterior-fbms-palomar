module

public import SteklovLean.Realization.Finite.ArticleAnnulusTubeCompact
public import SteklovLean.Realization.Finite.ArticlePolygonSheetExterior

@[expose] public section

/-! A relatively sized injective auxiliary tube on the complete critical annulus. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open AnnulusGraph
open FraserSargentProperEmbedding (HalfCylinder)
variable {c : ℝ}

theorem cylinder_norm_le_seven_radius (hc : 0 < c) (hc1 : c < 1)
    (hn : 1/4 ≤ neckScale c) (q : HalfCylinder (Real.artanh c)) :
    ‖annulusCylinderPosition c q‖ ≤ 7 * annulusRadius c q.1 := by
  obtain ⟨t,φ⟩ := q
  obtain ⟨θ,rfl⟩ := Quotient.exists_rep φ
  rw [annulusCylinderPosition_coe]
  have ht : Real.artanh c ≤ t.val := t.property
  have h0 := Real.artanh_nonneg hc.le
  have hc' : t.val ≤ 2 * Real.cosh t.val := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp t.val,Real.exp_pos (-t.val)]
  have hr : 1/4 ≤ annulusRadius c t.val :=
    hn.trans (le_mul_of_one_le_right (by linarith) (Real.one_le_cosh _))
  have hh : 0 ≤ annulusHeight c t.val := add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (by linarith : 0 ≤ neckScale c) (sub_nonneg.mpr ht))
  have hu : annulusHeight c t.val ≤ 6 * annulusRadius c t.val := by
    have hs : Real.sqrt (1-c^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    unfold annulusHeight
    have e : neckScale c * (t.val - Real.artanh c) ≤ 2 * annulusRadius c t.val := by
      unfold annulusRadius
      linarith [mul_le_mul_of_nonneg_left (show t.val - Real.artanh c ≤ 2*Real.cosh t.val
        by linarith) (neckScale_pos hc hc1).le]
    linarith
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (annulusRadius_pos hc hc1 t.val).le)).mp
  rw [annulusPosition_norm_sq c hc hc1]
  nlinarith [pow_le_pow_left₀ hh hu 2]

theorem annulusTube_far (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c)
    (q : HalfCylinder (Real.artanh c)) (u : ℝ)
    (hu : |u| ≤ 1/32 * ‖annulusCylinderPosition c q‖)
    (hf : 4 < ‖annulusCylinderPosition c q‖) :
    annulusTube c q u = articleEndNormalTubeMap c q u ∧
      |u / Real.cosh q.1| < 1/2 * annulusRadius c q.1 := by
  have hn' : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    have h := articleAnnulusCylinderNormal_unit c q
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c q)]
  constructor
  · rw [articleEndNormalTubeMap_eq_position_add_normal]
    exact (relative_flat (p := annulusCylinderPosition c q) (v := articleAnnulusCylinderNormal c q)
      (h := u) (by rw [hn']; linarith)).1
  rw [abs_div,abs_of_pos (Real.cosh_pos _)]
  exact (div_le_self (abs_nonneg _) (Real.one_le_cosh _)).trans_lt
    (by linarith [cylinder_norm_le_seven_radius hc hc1 hn q])

theorem annulusTube_global_wide :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 4/5 → 1/4 ≤ neckScale c →
      ∀ (p q : HalfCylinder (Real.artanh c)) (u v : ℝ),
      |u| ≤ ε * ‖annulusCylinderPosition c p‖ →
      |v| ≤ ε * ‖annulusCylinderPosition c q‖ →
      annulusTube c p u = annulusTube c q v → p = q ∧ u = v := by
  obtain ⟨η,hη,H⟩ := annulusTube_compact_wide 32
  obtain ⟨δ,C,hδ,hC,G⟩ := endpoint_displacement
  let ε := min (η/16) (min (1/32) (min (δ/4) (1/(4*C))))
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,hε,?_⟩
  intro c hc hc1 hn p q u v hu hv eq
  have h0 : 0 < c := by linarith
  have h1 : c < 1 := by linarith
  let X := annulusCylinderPosition c
  have hl : ε ≤ η/16 := min_le_left _ _
  obtain ⟨h32,hδ',hC'⟩ : ε ≤ 1/32 ∧ ε ≤ δ/4 ∧ ε ≤ 1/(4*C) := by
    simp only [← le_min_iff]
    exact min_le_right _ _
  have bound (x : HalfCylinder (Real.artanh c)) (s : ℝ) (hs : |s| ≤ ε*‖X x‖) :
      ‖annulusTube c x s - X x‖ ≤ 1 + ‖X x‖/32 := by
    have hN : ‖articleAnnulusCylinderNormal c x‖ = 1 := by
      have h := articleAnnulusCylinderNormal_unit c x
      rw [real_inner_self_eq_norm_sq] at h
      nlinarith [norm_nonneg (articleAnnulusCylinderNormal c x)]
    by_cases hx : ‖X x‖ ≤ 4
    · have h4 := hs.trans (mul_le_mul_of_nonneg_left hx hε.le)
      have hd : |s| ≤ δ := by linarith
      have hmul := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hC'
      exact (G _ _ s (annulusCylinderPosition_exterior h0 h1 x) hN hd).trans
        (by nlinarith [mul_le_mul_of_nonneg_left h4 hC.le,norm_nonneg (X x)])
    have h' := hs.trans (mul_le_mul_of_nonneg_right h32 (norm_nonneg _))
    rw [(annulusTube_far h0 h1 hn x s h' (lt_of_not_ge hx)).1,
      articleEndNormalTubeMap_eq_position_add_normal]
    change ‖X x + s • articleAnnulusCylinderNormal c x - X x‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hN,mul_one]
    linarith
  have hdist : ‖X p - X q‖ ≤ (1 + ‖X p‖/32) + (1 + ‖X q‖/32) := by
    have h := bound p u hu
    rw [eq,norm_sub_rev] at h
    exact (norm_sub_le_norm_sub_add_norm_sub _ (annulusTube c q v) _).trans
      (add_le_add h (bound q v hv))
  have core (x : HalfCylinder (Real.artanh c)) (s : ℝ) (hs : |s| ≤ ε*‖X x‖)
      (hx : ‖X x‖ ≤ 8) : (x.1 : ℝ) - Real.artanh c ≤ 32 ∧ |s| < η := by
    have h := cylinder_height_bound h0 h1 hn x
    change _ ≤ ‖X x‖^2 at h
    exact ⟨by nlinarith [norm_nonneg (X x)],by linarith [mul_le_mul_of_nonneg_left hx hε.le]⟩
  by_cases far : 4 < ‖X p‖ ∧ 4 < ‖X q‖
  · obtain ⟨ep,hp⟩ := annulusTube_far h0 h1 hn p u
      (hu.trans (mul_le_mul_of_nonneg_right h32 (norm_nonneg _))) far.1
    obtain ⟨eq',hq⟩ := annulusTube_far h0 h1 hn q v
      (hv.trans (mul_le_mul_of_nonneg_right h32 (norm_nonneg _))) far.2
    rw [ep,eq'] at eq
    exact Prod.mk.inj (articleEndNormalTubeMap_injective h0 h1 (by norm_num) (by norm_num) hp hq eq)
  have hab := abs_le.mp ((abs_norm_sub_norm_le (X p) (X q)).trans hdist)
  have hboth : ‖X p‖ ≤ 8 ∧ ‖X q‖ ≤ 8 := by
    rcases not_and_or.mp far with h|h <;> constructor <;> linarith
  obtain ⟨hp,hp'⟩ := core p u hu hboth.1
  obtain ⟨hq,hq'⟩ := core q v hv hboth.2
  exact H hc hc1 p q u v hp hq hp' hq' eq

theorem annulusTube_global :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℝ}, 1/2 ≤ c → c ≤ 3/4 → 1/4 ≤ neckScale c →
      ∀ (p q : HalfCylinder (Real.artanh c)) (u v : ℝ),
      |u| ≤ ε * ‖annulusCylinderPosition c p‖ →
      |v| ≤ ε * ‖annulusCylinderPosition c q‖ →
      annulusTube c p u = annulusTube c q v → p = q ∧ u = v := by
  obtain ⟨ε,hε,H⟩ := annulusTube_global_wide
  exact ⟨ε,hε,fun hc hc1 => H hc (by linarith)⟩

end SteklovLean.Realization.Finite.BridgeScale

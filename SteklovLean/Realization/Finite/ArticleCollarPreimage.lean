module

public import SteklovLean.Realization.Finite.ArticleCollarInjective

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Solving a horizontal projection equation on a closed half-plane, including its edge. -/
noncomputable section
open Set Filter Topology Metric
open scoped NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ

def halfBox (y : Plane) (r : ℝ) := {x : Plane | 0 ≤ x.1 ∧ ‖x-y‖ ≤ r}

def clip (x : Plane) : Plane := (max x.1 0,x.2)

theorem clip_nonexpanding (x z : Plane) : ‖clip x-clip z‖ ≤ ‖x-z‖ := by
  simp only [clip,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  exact max_le_max (abs_max_sub_max_le_abs _ _ _) le_rfl

theorem halfBox_preimage (P : Plane → Plane) {y : Plane} {r : ℝ} (hy : 0 ≤ y.1)
    (hr : 0 ≤ r) (hb : ∀ x ∈ halfBox y r, ‖P x-x‖ ≤ r)
    (hl : ∀ x ∈ halfBox y r, ∀ z ∈ halfBox y r,
      ‖P z-P x-(z-x)‖ ≤ 1/2*‖z-x‖)
    (he : ∀ x ∈ halfBox y r, x.1 = 0 → (P x).1 = 0) :
    ∃ x ∈ halfBox y r, P x = y := by
  let S := halfBox y r
  have hs : IsClosed S := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hys : y ∈ S := ⟨hy,by simpa using hr⟩
  let F := fun x => clip (y-(P x-x))
  have hm : MapsTo F S S := by
    intro x hx
    refine ⟨le_max_right _ _,?_⟩
    have h := clip_nonexpanding (y-(P x-x)) y
    rw [show clip y = y from Prod.ext (max_eq_left hy) rfl,
      sub_sub_cancel_left,norm_neg] at h
    exact h.trans (hb x hx)
  have hf : ContractingWith (1/2 : ℝ≥0) (hm.restrict F S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x z
    change dist (F x) (F z) ≤ _ * dist (x.val) (z.val)
    rw [dist_eq_norm,dist_eq_norm]
    refine (clip_nonexpanding _ _).trans ?_
    rw [show y-(P x-x.val)-(y-(P z-z.val)) = -(P x-P z-(x.val-z.val)) by abel,norm_neg]
    simpa using hl z z.property x x.property
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' hs.isComplete hm hf hys
    (edist_ne_top _ _)
  change clip (y-(P x-x)) = x at hfix
  have ha := congrArg Prod.fst hfix
  have hb' := congrArg Prod.snd hfix
  change max (y.1-((P x).1-x.1)) 0 = x.1 at ha
  change y.2-((P x).2-x.2) = x.2 at hb'
  refine ⟨x,hx,Prod.ext ?_ (by linarith)⟩
  rcases le_total 0 (y.1-((P x).1-x.1)) with h|h
  · rw [max_eq_left h] at ha
    linarith
  · rw [max_eq_right h] at ha
    linarith [he x hx ha.symm]

open FraserSargentProperEmbedding (HalfCylinder)
open AnnulusGraph (endpoint normalPhase)
variable {c : ℝ}

def collarSource (c : ℝ) (θ : Real.Angle) (x : Plane) : HalfCylinder (Real.artanh c) :=
  (⟨Real.artanh c + max (x.1/c) 0,mem_Ici.mpr (le_add_of_nonneg_right (le_max_right _ _))⟩,
    θ + ((x.2/c : ℝ) : Real.Angle))

theorem collarSource_lift (hc : 0 < c) (θ : Real.Angle) (x : Plane) (hx : 0 ≤ x.1)
    (hs : ‖x‖ ≤ c/2) :
    collarLift θ (collarSource c θ x) = c⁻¹ • x := by
  have hb : |x.2/c| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc]
    have h := (norm_snd_le x).trans hs
    rw [Real.norm_eq_abs] at h
    linarith
  have ha : Real.Angle.toReal ((x.2/c : ℝ) : Real.Angle) = x.2/c :=
    Real.Angle.toReal_coe_eq_self_iff.mpr (by constructor <;> linarith [abs_le.mp hb,Real.pi_gt_three])
  apply Prod.ext
  · change Real.artanh c + max (x.1/c) 0 - Real.artanh c = c⁻¹*x.1
    rw [add_sub_cancel_left,max_eq_left (div_nonneg hx hc.le),div_eq_inv_mul]
  · change Real.Angle.toReal (θ + ((x.2/c : ℝ) : Real.Angle) - θ) = c⁻¹*x.2
    rw [add_sub_cancel_left,ha,div_eq_inv_mul]

theorem collarSource_bounds :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c ρ : ℝ}, 1/2 ≤ c → c < 1 → 0 < ρ → ρ ≤ δ →
      ∀ (θ : Real.Angle) (x : Plane), 0 ≤ x.1 → 3*ρ/2 ≤ ‖x‖ → ‖x‖ ≤ 5*ρ →
      let p := boundaryCylinderPoint c θ
      let q := collarSource c θ x
      ‖collarLift θ q‖ ≤ 10*ρ ∧ (q.1 : ℝ) ≤ Real.artanh c + 1/2 ∧
      ρ ≤ centreDistance p q ∧ centreDistance p q ≤ 15*ρ := by
  obtain ⟨C,hC,H⟩ := physicalRadiusNormalizedCoordinates_uniform_quadratic
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp H
  refine ⟨min (r/20) (min (1/20) (1/(200*C))),by positivity,?_⟩
  intro c ρ hc hc1 hρ hs θ x hx hl hu p q
  obtain ⟨hs₁,hs'⟩ := le_min_iff.mp hs
  obtain ⟨hs₂,hs₃⟩ := le_min_iff.mp hs'
  rw [le_div_iff₀ (by positivity)] at hs₃
  have hc0 : 0 < c := by linarith
  let u := cylinderPoleCoordinates p q
  have he : u = c⁻¹ • x := collarSource_lift hc0 θ x hx (by linarith)
  have hn : c*‖u‖ = ‖x‖ := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hc0,mul_inv_cancel_left₀ hc0.ne']
  have hb : ‖u‖ ≤ 10*ρ := by nlinarith [norm_nonneg u]
  have ht := (norm_fst_le u).trans hb
  rw [Real.norm_eq_abs] at ht
  change |(q.1 : ℝ)-Real.artanh c| ≤ _ at ht
  refine ⟨hb,by linarith [abs_le.mp ht],?_,?_⟩
  · have e := hh (y := u) (by rw [show ((0,0) : Plane) = 0 by rfl,dist_zero_right]; linarith) p.1
    have hb' : C*‖u‖^2 ≤ ρ/2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hb 2) hC.le
      linarith [mul_le_mul_of_nonneg_right hs₃ hρ.le]
    have h := norm_sub_norm_le u (physicalRadiusNormalizedCoordinates p.1 u)
    rw [norm_sub_rev] at h
    have hf := (physicalRadiusFlatDisplacement_norm_bounds (physicalRadiusNormalizedCoordinates p.1 u)).1
    have hd : ρ ≤ annulusPhysicalPoleRadiusBetween p q := by
      rw [annulusPhysicalPoleRadiusBetween,annulusPhysicalPoleRadius_eq_normalized hc0 hc1,
        show annulusRadius c p.1 = c from annulusRadius_boundary hc0 hc1]
      change ρ ≤ c * physicalRadiusFlatDisplacement (physicalRadiusNormalizedCoordinates p.1 u)
      have hm : ‖u‖ - ρ/2 ≤ physicalRadiusFlatDisplacement (physicalRadiusNormalizedCoordinates p.1 u) :=
        by linarith
      nlinarith [mul_le_mul_of_nonneg_left hm hc0.le]
    rw [annulusPhysicalPoleRadiusBetween_eq_actual_projection] at hd
    change ρ ≤ fullHorizontalRadius p (annulusCylinderPosition c q) at hd
    have ha := fullHorizontalRadius_lipschitz p (annulusCylinderPosition c q) (annulusCylinderPosition c p)
    rw [show fullHorizontalRadius p (annulusCylinderPosition c p) = 0 by simp [fullHorizontalRadius],
      sub_zero,norm_sub_rev] at ha
    rw [centreDistance,dist_eq_norm]
    exact hd.trans ha
  · have h := centreDistance_flat_upper (neckScale_pos hc0 hc1) p q (by change ‖u‖ ≤ _; linarith)
    rw [show annulusRadius c p.1 = c from annulusRadius_boundary hc0 hc1] at h
    change centreDistance p q ≤ 3*c*‖u‖ at h
    linarith

theorem wideHalfBox_mem_collar {U V : Type} :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c τ : ℝ}, 1/2 ≤ c → c < 1 → 0 < τ → Real.sqrt τ ≤ δ →
      ∀ A : FiniteDoublingData c U V, separateShells A τ →
      ∀ (j : V) (y : Plane), 2*Real.sqrt τ ≤ ‖y‖ → ‖y‖ ≤ 9*Real.sqrt τ/2 →
      ∀ x ∈ halfBox y (Real.sqrt τ/2), let θ := A.boundaryAngle j
        let q := collarSource c θ x
        q ∈ collarSet A (Real.sqrt τ) ∧ ‖collarLift θ q‖ ≤ 10*Real.sqrt τ ∧
        collarLift θ q = c⁻¹ • x := by
  obtain ⟨δ,hδ,H⟩ := collarSource_bounds
  refine ⟨min δ (1/20),by positivity,?_⟩
  intro c τ hc hc1 ht hs A ha j y hl hu x hx θ q
  have hr := Real.sqrt_pos.mpr ht
  have h₁ := norm_sub_norm_le y x
  rw [norm_sub_rev] at h₁
  have h₂ := norm_sub_norm_le x y
  have hb : ‖x‖ ≤ 5*Real.sqrt τ := by linarith [hx.2]
  obtain ⟨hδ',hs'⟩ := le_min_iff.mp hs
  obtain ⟨hm,hq,hlo,hhi⟩ := H hc hc1 hr hδ' θ x hx.1 (by linarith [hx.2]) hb
  refine ⟨⟨?_,hq⟩,hm,collarSource_lift (by linarith) θ x hx.1 (by linarith)⟩
  intro k
  by_cases he : k = Sum.inr j
  · subst k
    exact hlo
  by_contra! h
  exact disjoint_left.mp (ha he) (show centreDistance (seamPole A k) q ≤ 16*Real.sqrt τ by linarith)
    (show centreDistance (boundaryCylinderPoint c θ) q ≤ 16*Real.sqrt τ by linarith)

theorem halfBox_mem_collar {U V : Type} :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c τ : ℝ}, 1/2 ≤ c → c < 1 → 0 < τ → Real.sqrt τ ≤ δ →
      ∀ A : FiniteDoublingData c U V, separateShells A τ →
      ∀ (j : V) (y : Plane), 2*Real.sqrt τ ≤ ‖y‖ → ‖y‖ ≤ 4*Real.sqrt τ →
      ∀ x ∈ halfBox y (Real.sqrt τ/2), let θ := A.boundaryAngle j
        let q := collarSource c θ x
        q ∈ collarSet A (Real.sqrt τ) ∧ ‖collarLift θ q‖ ≤ 10*Real.sqrt τ ∧
        collarLift θ q = c⁻¹ • x := by
  obtain ⟨δ,hδ,H⟩ := wideHalfBox_mem_collar (U := U) (V := V)
  refine ⟨δ,hδ,?_⟩
  intro c τ hc hc1 ht hs A ha j y hl hu
  exact H hc hc1 ht hs A ha j y hl (by linarith [Real.sqrt_pos.mpr ht])

end SteklovLean.Realization.Finite.BridgeScale

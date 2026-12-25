module

public import SteklovLean.Realization.Embedding.ChartTube

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition for graphs over a compact family of parametrized tubes. The family
`Γ (q,(x,v))` has the parameter `q`, the surface point `x` and the height `v`. At `v = 0` its
derivative in `(x,v)` has to be injective on the directions `x`; all constants are uniform on compact
sets of `(q,x)`. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient
variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The derivative of `x ↦ (q,(x,u x))`, when `u` has the derivative `l`. -/
def graphLift (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℝ Q] (l : Plane →L[ℝ] ℝ) :
    Plane →L[ℝ] Q × (Plane × ℝ) :=
  (0 : Plane →L[ℝ] Q).prod ((ContinuousLinearMap.id ℝ Plane).prod l)

theorem graphLift_apply (l : Plane →L[ℝ] ℝ) (w : Plane) : graphLift Q l w = (0,(w,l w)) := rfl

theorem graphLift_norm {l : Plane →L[ℝ] ℝ} (h : ‖l‖ ≤ 1) : ‖graphLift Q l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  rw [graphLift_apply,Prod.norm_mk,Prod.norm_mk,norm_zero,one_mul]
  refine max_le (norm_nonneg _) (max_le le_rfl ((l.le_opNorm w).trans ?_))
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem graphLift_sub (l l' : Plane →L[ℝ] ℝ) : ‖graphLift Q l-graphLift Q l'‖ ≤ ‖l-l'‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  have e : (graphLift Q l-graphLift Q l') w = (0,(0,(l-l') w)) := by
    change ((0:Q),(w,l w))-(0,(w,l' w)) = _
    simp
  rw [e,Prod.norm_mk,Prod.norm_mk,norm_zero,norm_zero]
  exact max_le (by positivity) (max_le (by positivity) ((l-l').le_opNorm w))

/-- The conclusion for the graphs near the point `x₁` at the parameter `q`. -/
def familyTube (Γ : Q × (Plane × ℝ) → E) (δ m C : ℝ) (p : Q × Plane) : Prop :=
  ∀ ⦃T : Set Plane⦄ ⦃u : Plane → ℝ⦄ ⦃l : Plane → Plane →L[ℝ] ℝ⦄ ⦃Λ : ℝ⦄, Convex ℝ T → 0 ≤ Λ →
    T ⊆ ball p.2 δ → (∀ x ∈ T, HasFDerivWithinAt u (l x) T x) → (∀ x ∈ T, |u x| < δ) →
    (∀ x ∈ T, ‖l x‖ ≤ δ) → (∀ x ∈ T, ∀ y ∈ T, ‖l x-l y‖ ≤ Λ*‖x-y‖) →
    let Φ := fun x => Γ (p.1,(x,u x))
    let D := fun x => (fderiv ℝ Γ (p.1,(x,u x))).comp (graphLift Q (l x))
    (∀ x ∈ T, HasFDerivWithinAt Φ (D x) T x) ∧
    ∀ x ∈ T, ∀ y ∈ T, m*‖x-y‖ ≤ ‖Φ x-Φ y‖ ∧
      tubeCondition (C*(1+Λ)) (Φ x) (Φ y) (unitCross (D x)) (unitCross (D y))

theorem familyTube.mono {Γ : Q × (Plane × ℝ) → E} {δ m C δ' m' C' : ℝ} {p : Q × Plane}
    (h : familyTube Γ δ m C p) (h₁ : δ' ≤ δ) (h₂ : m' ≤ m) (h₃ : C ≤ C') :
    familyTube Γ δ' m' C' p := by
  intro T u l Λ hT hΛ sub hd hu hl lip
  obtain ⟨a,b⟩ := h hT hΛ (sub.trans (ball_subset_ball h₁)) hd (fun x hx => (hu x hx).trans_le h₁)
    (fun x hx => (hl x hx).trans h₁) lip
  refine ⟨a,fun x hx y hy => ⟨?_,(b x hx y hy).2.mono (by gcongr)⟩⟩
  exact (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans (b x hx y hy).1

/-- The local statement. -/
theorem family_local {Γ : Q × (Plane × ℝ) → E} {q₀ : Q} {x₀ : Plane}
    (sm : ContDiffAt ℝ 2 Γ (q₀,(x₀,0)))
    (inj : Function.Injective ((fderiv ℝ Γ (q₀,(x₀,0))).comp (graphLift Q 0))) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 < C ∧ ∀ p ∈ ball (q₀,x₀) δ, familyTube Γ δ m C p := by
  let z₀ : Q × (Plane × ℝ) := (q₀,(x₀,0))
  let A := (fderiv ℝ Γ z₀).comp (graphLift Q 0)
  obtain ⟨M,hM,anti⟩ := LinearMap.exists_antilipschitzWith A.toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  have M0 : (0:ℝ) < M := hM
  have lowA (w : Plane) : 2*(1/(2*(M:ℝ)))*‖w‖ ≤ ‖A w‖ := by
    have h := anti.le_mul_dist w 0
    rw [dist_zero_right,map_zero,dist_zero_right] at h
    change ‖w‖ ≤ M*‖A w‖ at h
    rw [show 2*(1/(2*(M:ℝ)))*‖w‖ = ‖w‖/M by field_simp,div_le_iff₀ M0]
    linarith
  obtain ⟨K,t,ht,hK⟩ := (sm.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  have dif : ∀ᶠ X in 𝓝 z₀, DifferentiableAt ℝ Γ X :=
    (sm.eventually (by simp)).mono fun X h => h.differentiableAt (by simp)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht dif)
  have K0 : (0:ℝ) ≤ K := K.2
  let m := 1/(2*(M:ℝ))
  have hm : 0 < m := by positivity
  let b := ‖fderiv ℝ Γ z₀‖
  have hb : 0 ≤ b := norm_nonneg _
  let δ := min (min (r/2) (1/2)) (m/(2*(K+b+1)))
  have hδ : 0 < δ := by positivity
  have δr : δ ≤ r/2 := (min_le_left _ _).trans (min_le_left _ _)
  have δ1 : δ ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  have δm : δ*(2*(K+b+1)) ≤ m := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let L := K+b
  have hL : 0 ≤ L := by positivity
  refine ⟨δ,m,(1/m^2+4*L/m^3)*(K+L+1),hδ,hm,by positivity,?_⟩
  rintro ⟨q,x₁⟩ hp T u l Λ hT hΛ subT hd hu hl lip Φ D
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hp
  let Z : Plane → Q × (Plane × ℝ) := fun x => (q,(x,u x))
  have mem (x) (hx : x ∈ T) : dist (Z x) z₀ < 2*δ := by
    rw [Prod.dist_eq,Prod.dist_eq]
    refine max_lt (by linarith [hp.1]) (max_lt ?_ ?_)
    · have h₁ := mem_ball.mp (subT hx)
      have h₂ := hp.2
      exact (dist_triangle x x₁ x₀).trans_lt (by
        change dist x x₁ < δ at h₁; change dist x₁ x₀ < δ at h₂; linarith)
    · rw [Real.dist_eq,sub_zero]; linarith [hu x hx]
  have memr (x) (hx : x ∈ T) : Z x ∈ ball z₀ r := mem_ball.mpr ((mem x hx).trans_le (by linarith))
  have l1 (x) (hx : x ∈ T) : ‖l x‖ ≤ 1 := (hl x hx).trans (by linarith)
  have dZ (x) (hx : x ∈ T) : HasFDerivWithinAt Z (graphLift Q (l x)) T x :=
    (hasFDerivWithinAt_const q x T).prodMk ((hasFDerivWithinAt_id x T).prodMk (hd x hx))
  have lZ (x) (hx : x ∈ T) (y) (hy : y ∈ T) : ‖Z x-Z y‖ ≤ ‖x-y‖ := by
    have h := hT.norm_image_sub_le_of_norm_hasFDerivWithin_le dZ
      (fun z hz => graphLift_norm (l1 z hz)) hy hx
    rwa [one_mul] at h
  have near (x) (hx : x ∈ T) : ‖fderiv ℝ Γ (Z x)-fderiv ℝ Γ z₀‖ ≤ K*(2*δ) := by
    have h := hK.dist_le_mul _ (sub (memr x hx)).1 _ (sub (mem_ball_self hr)).1
    rw [dist_eq_norm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem x hx).le K0)
  have big (x) (hx : x ∈ T) : ‖fderiv ℝ Γ (Z x)‖ ≤ L := by
    have h := norm_add_le (fderiv ℝ Γ (Z x)-fderiv ℝ Γ z₀) (fderiv ℝ Γ z₀)
    rw [sub_add_cancel] at h
    have h' : K*(2*δ) ≤ K*1 := mul_le_mul_of_nonneg_left (by linarith) K0
    exact h.trans (by unfold L; linarith [near x hx])
  have dΦ (x) (hx : x ∈ T) : HasFDerivWithinAt Φ (D x) T x :=
    ((sub (memr x hx)).2 : DifferentiableAt ℝ Γ (Z x)).hasFDerivAt.comp_hasFDerivWithinAt x (dZ x hx)
  refine ⟨dΦ,?_⟩
  have key := patch_condition hT (Φ := Φ) (D := D) (A := A) (m := m) (L := L) (Λ := K+L*Λ) hm
    (by positivity) lowA dΦ (fun x hx => ?_) (fun x hx => ?_) (fun x hx y hy => ?_)
  · intro x hx y hy
    obtain ⟨k₁,k₂⟩ := key x hx y hy
    refine ⟨k₁,k₂.mono ?_⟩
    have e : (K+L*Λ)/m^2+4*L*(K+L*Λ)/m^3 = (1/m^2+4*L/m^3)*(K+L*Λ) := by ring
    rw [e,mul_assoc]
    have : K+L*Λ ≤ (K+L+1)*(1+Λ) := by
      have := mul_nonneg K0 hΛ
      linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · have e : D x-A = (fderiv ℝ Γ (Z x)-fderiv ℝ Γ z₀).comp (graphLift Q (l x))+
        (fderiv ℝ Γ z₀).comp (graphLift Q (l x)-graphLift Q 0) := by
      refine ContinuousLinearMap.ext fun w => ?_
      change fderiv ℝ Γ (Z x) (graphLift Q (l x) w)-fderiv ℝ Γ z₀ (graphLift Q 0 w) =
        (fderiv ℝ Γ (Z x) (graphLift Q (l x) w)-fderiv ℝ Γ z₀ (graphLift Q (l x) w))+
          fderiv ℝ Γ z₀ (graphLift Q (l x) w-graphLift Q 0 w)
      rw [map_sub]; abel
    rw [e]
    have i₁ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ Γ (Z x)-fderiv ℝ Γ z₀)
      (graphLift Q (l x))).trans (mul_le_mul (near x hx) (graphLift_norm (l1 x hx)) (norm_nonneg _)
        (by positivity))
    have i₃ := (graphLift_sub (Q := Q) (l x) 0).trans ((sub_zero (l x)).symm ▸ hl x hx)
    have i₂ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ Γ z₀)
      (graphLift Q (l x)-graphLift Q 0)).trans (mul_le_mul_of_nonneg_left i₃ hb)
    refine (norm_add_le _ _).trans ((add_le_add i₁ i₂).trans ?_)
    change K*(2*δ)*1+b*δ ≤ m
    nlinarith
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul (big x hx) (graphLift_norm (Q := Q) (l1 x hx)) (norm_nonneg _) hL
    rwa [mul_one] at this
  · have e : D x-D y = (fderiv ℝ Γ (Z x)-fderiv ℝ Γ (Z y)).comp (graphLift Q (l x))+
        (fderiv ℝ Γ (Z y)).comp (graphLift Q (l x)-graphLift Q (l y)) := by
      refine ContinuousLinearMap.ext fun w => ?_
      change fderiv ℝ Γ (Z x) (graphLift Q (l x) w)-fderiv ℝ Γ (Z y) (graphLift Q (l y) w) =
        (fderiv ℝ Γ (Z x) (graphLift Q (l x) w)-fderiv ℝ Γ (Z y) (graphLift Q (l x) w))+
          fderiv ℝ Γ (Z y) (graphLift Q (l x) w-graphLift Q (l y) w)
      rw [map_sub]; abel
    rw [e]
    have h := hK.dist_le_mul _ (sub (memr x hx)).1 _ (sub (memr y hy)).1
    rw [dist_eq_norm,dist_eq_norm] at h
    have i₁ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ Γ (Z x)-fderiv ℝ Γ (Z y))
      (graphLift Q (l x))).trans (mul_le_mul (h.trans (mul_le_mul_of_nonneg_left (lZ x hx y hy) K0))
        (graphLift_norm (l1 x hx)) (norm_nonneg _) (by positivity))
    have i₂ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ Γ (Z y))
      (graphLift Q (l x)-graphLift Q (l y))).trans (mul_le_mul (big y hy)
        ((graphLift_sub _ _).trans (lip x hx y hy)) (norm_nonneg _) hL)
    refine (norm_add_le _ _).trans ?_
    linarith

/-- **Uniform constants on a compact set of parameters and points.** -/
theorem family_tube {Γ : Q × (Plane × ℝ) → E} {K : Set (Q × Plane)} (hK : IsCompact K)
    (h : ∀ p ∈ K, ContDiffAt ℝ 2 Γ (p.1,(p.2,0)) ∧
      Function.Injective ((fderiv ℝ Γ (p.1,(p.2,0))).comp (graphLift Q 0))) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 < C ∧ ∀ p ∈ K, familyTube Γ δ m C p := by
  refine hK.induction_on (p := fun s => ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 < C ∧
    ∀ p ∈ s, familyTube Γ δ m C p) ⟨1,1,1,one_pos,one_pos,one_pos,fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro s t st ⟨δ,m,C,a,b,c,H⟩
    exact ⟨δ,m,C,a,b,c,fun p hp => H p (st hp)⟩
  · rintro s t ⟨δ,m,C,a,b,c,H⟩ ⟨δ',m',C',a',b',c',H'⟩
    refine ⟨min δ δ',min m m',max C C',lt_min a a',lt_min b b',lt_max_of_lt_left c,?_⟩
    rintro p (hp | hp)
    · exact (H p hp).mono (min_le_left _ _) (min_le_left _ _) (le_max_left _ _)
    · exact (H' p hp).mono (min_le_right _ _) (min_le_right _ _) (le_max_right _ _)
  · intro p hp
    obtain ⟨δ,m,C,a,b,c,H⟩ := family_local (h p hp).1 (h p hp).2
    exact ⟨ball p δ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ a),δ,m,C,a,b,c,H⟩

end SteklovLean.Realization.Embedding

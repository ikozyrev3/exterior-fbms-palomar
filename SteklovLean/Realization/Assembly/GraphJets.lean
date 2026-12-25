module

public import SteklovLean.Realization.Assembly.NormalTower

@[expose] public section

/-!
# Solutions of the equation of a graph are smooth up to the boundary

All derivatives of `W ∈ C²` on `B ∩ H`, with bounds which depend only on the equation, the order and the `C²` bound of `W`; and `W ∈ C^∞`.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Assembly
open Filter Set Topology Metric
open scoped ContDiff
set_option maxHeartbeats 1000000

local notation "Plane" => ℝ × ℝ
local notation "Form" => Plane →L[ℝ] Plane →L[ℝ] ℝ
local notation "Jet" => Plane × ℝ × (Plane →L[ℝ] ℝ)
local notation:max "D2" v:max => fderiv ℝ (fderiv ℝ v)

theorem c2On.mono {K : ℝ} {U V : Set Plane} {W : Plane → ℝ} (h : c2On K U W) (s : V ⊆ U) : c2On K V W :=
  ⟨h.smooth.mono s,fun y hy => h.value y (s hy),fun y hy => h.first y (s hy),fun y hy => h.second y (s hy)⟩

/-- **The bounds of all derivatives**, uniform in the solution and the point. -/
theorem graph_jets {G : Jet → ℝ} (hG : ContDiff ℝ ∞ G) {K R : ℝ} (hK : 0 ≤ K) (hR : 0 < R) (hR1 : R ≤ 1) {H : Set Plane}
    (hH : lines (0,1) H) (m : ℕ) : ∃ C r : ℝ, 0 < r ∧ r ≤ R ∧
    ∀ (x : Plane) (σ : Plane → Plane) (W : Plane → ℝ), ‖x‖ ≤ K → tame (0,1) x σ → (∀ y ∈ H, σ y = y) →
      c2On K (ball x R) W → graphEq G σ (ball x R) W → boundedJets (ball x r ∩ H) (m+2) ℝ C W := by
  obtain ⟨β,C,r,h₀,h1,hKC,hr,hrR,T⟩ := graph_tower hG hK hR hR1 m
  obtain ⟨C',l,N⟩ := normal_tower hG h₀ h1 hH m 0 C (by linarith)
  refine ⟨C',r,hr,hrR,fun x σ W hx hσ fix cW eq => ?_⟩
  have s := ball_subset_ball (x := x) hrR
  have c := cW.mono s
  have at' {y : Plane} (hy : y ∈ ball x r) : ContDiffAt ℝ 2 W y := c.smooth.contDiffAt (isOpen_ball.mem_nhds hy)
  have J := N x r W (hrR.trans hR1) (hx.trans (by linarith)) ⟨c.smooth,fun y hy => (c.value y hy).trans (by linarith),
    fun y hy => (c.first y hy).trans (by linarith),fun y hy => (c.second y hy).trans (by linarith)⟩
    (fun y hy => by have := eq y (s hy.1); rwa [fix y hy.2] at this)
    (by rw [zero_add]; exact T (0,1) x σ W (by simp) hx hσ cW eq)
  exact ⟨fun y hy => (c.value y hy.1).trans (by linarith),fderiv ℝ W,
    fun y hy => ((at' hy.1).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt,
    fun y hy => (c.first y hy.1).trans (by linarith),D2 W,
    fun y hy => (((at' hy.1).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt,J⟩

theorem norm_near {F : Type} [NormedAddCommGroup F] {g : Plane → F} {y : Plane} (h : ContinuousAt g y) :
    ∀ᶠ z in 𝓝 y, ‖g z‖ < ‖g y‖+1 := h.norm.eventually (gt_mem_nhds (lt_add_one _))

/-- A `C²` function has a `C²` bound on a small ball around every point. -/
theorem c2On_small {W : Plane → ℝ} {x : Plane} {R : ℝ} (hW : ContDiffOn ℝ 2 W (ball x R)) {y : Plane} (hy : y ∈ ball x R) :
    ∃ K r : ℝ, 0 ≤ K ∧ ‖y‖ ≤ K ∧ 0 < r ∧ r ≤ 1 ∧ ball y r ⊆ ball x R ∧ c2On K (ball y r) W := by
  have c₀ := hW.contDiffAt (isOpen_ball.mem_nhds hy)
  have c₁ : ContDiffAt ℝ 1 (fderiv ℝ W) y := c₀.fderiv_right (by norm_num)
  have c₂ : ContDiffAt ℝ 0 (D2 W) y := c₁.fderiv_right (by norm_num)
  let K := ‖y‖+(|W y|+1)+(‖fderiv ℝ W y‖+1)+(‖D2 W y‖+1)
  have p := norm_nonneg y
  have p₀ := abs_nonneg (W y)
  have p₁ := norm_nonneg (fderiv ℝ W y)
  have p₂ := norm_nonneg (D2 W y)
  have e₀ := c₀.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one |W y|))
  have e₁ := c₁.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ W y‖))
  have e₂ : ∀ᶠ z in 𝓝 y, ‖D2 W z‖ < ‖D2 W y‖+1 := by
    exact norm_near (F := Form) c₂.continuousAt
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp (e₀.and (e₁.and (e₂.and (isOpen_ball.mem_nhds hy))))
  have s : ball y (min r 1) ⊆ ball y r := ball_subset_ball (min_le_left _ _)
  have sub : ball y (min r 1) ⊆ ball x R := fun z hz => (h z (s hz)).2.2.2
  refine ⟨K,min r 1,by positivity,by simp only [K]; linarith,lt_min hr one_pos,min_le_right _ _,sub,hW.mono sub,fun z hz => ?_,fun z hz => ?_,
    fun z hz => ?_⟩
  · have := (h z (s hz)).1; simp only [K]; linarith
  · have := (h z (s hz)).2.1; simp only [K]; linarith
  · have := (h z (s hz)).2.2.1; simp only [K]; linarith

theorem smooth_at {G : Jet → ℝ} (hG : ContDiff ℝ ∞ G) {H : Set Plane} (hH : lines (0,1) H) (cH : Convex ℝ H) {σ : Plane → Plane}
    (fix : ∀ y ∈ H, σ y = y) {W : Plane → ℝ} {x : Plane} {R : ℝ} (hW : ContDiffOn ℝ 2 W (ball x R)) (eq : graphEq G σ (ball x R) W) {y : Plane}
    (hy : y ∈ ball x R) (hyH : y ∈ H) (hσ : tame (0,1) y σ) (hi : ∀ r > 0, (interior (ball y r ∩ H)).Nonempty) :
    ContDiffWithinAt ℝ ∞ W H y := by
  obtain ⟨K,r,hK,hyK,hr,hr1,sub,c⟩ := c2On_small hW hy
  refine contDiffWithinAt_infty.mpr fun m => ?_
  obtain ⟨C,r',hr',_,J⟩ := graph_jets hG hK hr hr1 hH m
  have j := J y σ W hyK hσ fix c fun z hz => eq z (sub hz)
  have d := (boundedJets.contDiffOn (m+2) (uniqueDiffOn_convex ((convex_ball y r').inter cH) (hi r' hr')) j) y ⟨mem_ball_self hr',hyH⟩
  refine ContDiffWithinAt.of_le ?_ (show ((m:ℕ):WithTop ℕ∞) ≤ ((m+2:ℕ):WithTop ℕ∞) by exact_mod_cast Nat.le_add_right m 2)
  rw [inter_comm] at d
  exact (contDiffWithinAt_inter (ball_mem_nhds y hr')).mp d

/-- **Interior regularity.** -/
theorem graph_smooth {G : Jet → ℝ} (hG : ContDiff ℝ ∞ G) {W : Plane → ℝ} {x : Plane} {R : ℝ} (hW : ContDiffOn ℝ 2 W (ball x R))
    (eq : graphEq G id (ball x R) W) : ContDiffOn ℝ ∞ W (ball x R) := fun y hy =>
  (smooth_at hG (H := univ) (fun _ _ _ => mem_univ _) convex_univ (fun _ _ => rfl) hW eq hy (mem_univ _) (tame_id _ _)
    fun r hr => ⟨y,by rw [inter_univ,isOpen_ball.interior_eq]; exact mem_ball_self hr⟩).mono (subset_univ _)

theorem half_interior {y : Plane} (hy : 0 ≤ y.1) {r : ℝ} (hr : 0 < r) : (interior (ball y r ∩ {z : Plane | 0 ≤ z.1})).Nonempty := by
  have o : IsOpen (ball y r ∩ {z : Plane | 0 < z.1}) := isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)
  refine ⟨(y.1+r/2,y.2),interior_maximal (show ball y r ∩ {z : Plane | 0 < z.1} ⊆ ball y r ∩ {z : Plane | 0 ≤ z.1} from
    fun z hz => ⟨hz.1,le_of_lt (show 0 < z.1 from hz.2)⟩) o ⟨?_,?_⟩⟩
  · rw [mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,add_sub_cancel_left,sub_self,abs_zero,abs_of_pos (by positivity)]
    exact max_lt (by linarith) hr
  · change 0 < y.1+r/2; positivity

/-- **Regularity up to the boundary.** `W` is a solution of the reflected equation. -/
theorem graph_smooth_boundary {G : Jet → ℝ} (hG : ContDiff ℝ ∞ G) {W : Plane → ℝ} {x : Plane} {R : ℝ} (hW : ContDiffOn ℝ 2 W (ball x R))
    (eq : graphEq G (fun y => (|y.1|,y.2)) (ball x R) W) : ContDiffOn ℝ ∞ W (ball x R ∩ {y : Plane | 0 ≤ y.1}) := by
  rintro y ⟨hy,h₀⟩
  have fix : ∀ z ∈ {z : Plane | 0 ≤ z.1}, (|z.1|,z.2) = z := fun z hz => by rw [abs_of_nonneg hz]
  rcases (show 0 ≤ y.1 from h₀).eq_or_lt with h | h
  · refine (smooth_at hG (H := {z : Plane | 0 ≤ z.1}) (fun z hz t => by simpa using hz) ?_ fix hW eq hy h₀ (tame_reflect h.symm)
      fun r hr => half_interior h₀ hr).mono inter_subset_right
    exact convex_halfSpace_ge (ContinuousLinearMap.fst ℝ ℝ ℝ).isLinear 0
  · obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter (isOpen_lt continuous_const continuous_fst) : IsOpen (ball x R ∩ {z : Plane | 0 < z.1}))
      y ⟨hy,h⟩
    have g := graph_smooth hG (hW.mono fun z hz => (s hz).1) fun z hz => by
      have := eq z (s hz).1
      dsimp only at this
      rw [fix z (le_of_lt (show 0 < z.1 from (s hz).2))] at this
      exact this
    exact (g.contDiffAt (ball_mem_nhds y hr)).contDiffWithinAt


end SteklovLean.Realization.Assembly

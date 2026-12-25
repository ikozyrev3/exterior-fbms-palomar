module

public import SteklovLean.Realization.Finite.StackCollarNhds
public import SteklovLean.Realization.Finite.StackGraphChart
public import SteklovLean.Realization.Finite.SurfaceContinuity

@[expose] public section

/-!
# The source on the tails and the matching annuli of a half bridge

The ring estimates for `R² H` on the forced tail, on the inner and on the outer matching annulus are given on open
half rings. The mean curvature is continuous on the surface, so they hold on the closed rings, and they are joined
across the circles between them. The result is the bound of `Ω 𝔯² H` in the scaled norm at the points of the graph.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "Ω" => articleSectionTwoAuxiliaryAmbientOmega

/-- The factor `Ω` does not change the scaled norm by more than a constant. -/
theorem source_omega : ∃ C : ℝ, 0 < C ∧ ∀ {M : Set ExteriorAmbient} {R α κ B : ℝ} {q : ExteriorAmbient → ℝ}
    {X : ExteriorAmbient}, sourceBoundAt M R α κ B q X → 0 < R → R ≤ 1 → κ ≤ 1 → 0 < α → α < 1 →
      sourceBoundAt M R α κ (C*B) (fun X => Ω X*q X) X := by
  obtain ⟨LΩ,hLΩ,lipΩ⟩ := omega_lipschitz
  obtain ⟨K₀,hK₀,cmp⟩ := omega_comparison
  have o₁ (X : ExteriorAmbient) : |Ω X| ≤ K₀ := by
    rw [abs_of_pos (articleSectionTwoAuxiliaryAmbientOmega_pos _)]
    exact (cmp X X).1
  refine ⟨LΩ+K₀,by positivity,?_⟩
  intro M R α κ B q X h hR hR1 hκ ha ha1
  have hB : 0 ≤ B := (abs_nonneg _).trans h.1
  constructor
  · rw [abs_mul]
    calc |Ω X| * |q X| ≤ K₀*B := mul_le_mul (o₁ _) h.1 (abs_nonneg _) (by linarith)
      _ ≤ (LΩ+K₀)*B := mul_le_mul_of_nonneg_right (by linarith) hB
  · intro Y hY
    have hd : ‖X-Y‖ ≤ κ*R := by
      have := (connectedComponentIn_subset _ _ hY).2
      rwa [mem_closedBall',dist_eq_norm] at this
    set t := ‖X-Y‖/R with ht
    have t0 : 0 ≤ t := by positivity
    have t1 : t ≤ 1 := by
      rw [ht,div_le_one hR]
      exact hd.trans (mul_le_of_le_one_left hR.le hκ)
    have t2 : ‖X-Y‖ ≤ t^α := by
      calc ‖X-Y‖ = t*R := by rw [ht]; field_simp
        _ ≤ t := mul_le_of_le_one_right t0 hR1
        _ = t^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ t^α := Real.rpow_le_rpow_of_exponent_ge' t0 t1 ha.le ha1.le
    have e : Ω X*q X-Ω Y*q Y = (Ω X-Ω Y)*q X+Ω Y*(q X-q Y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have p0 : 0 ≤ t^α := Real.rpow_nonneg t0 α
    have u₁ := mul_le_mul ((lipΩ X Y).trans (mul_le_mul_of_nonneg_left t2 hLΩ)) h.1 (abs_nonneg _) (by positivity)
    have u₂ := mul_le_mul (o₁ Y) (h.2 Y hY) (abs_nonneg _) (by linarith : 0 ≤ K₀)
    linarith

/-- The closed half ring. -/
def halfRing (r₁ r₂ : ℝ) : Set Plane := {y | 0 ≤ y.1 ∧ r₁ ≤ flatRadius y ∧ flatRadius y ≤ r₂}

/-- The open half ring. -/
def openRing (r₁ r₂ : ℝ) : Set Plane := {y | 0 < y.1 ∧ r₁ < flatRadius y ∧ flatRadius y < r₂}

theorem ring_ray {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h : r₁ < r₂) :
    IsPreconnected (openRing r₁ r₂) ∧ halfRing r₁ r₂ ⊆ closure (openRing r₁ r₂) := by
  let g : Plane → Plane := fun p => ray p.1 p.2
  have gc : Continuous g := by unfold g ray; fun_prop
  have e : openRing r₁ r₂ = g '' (Ioo (-(Real.pi/2)) (Real.pi/2) ×ˢ Ioo r₁ r₂) := by
    ext y
    constructor
    · rintro ⟨h0,a₁,a₂⟩
      have r0 : 0 < flatRadius y := h₁.trans a₁
      have es : flatRadius y^2 = articlePregluingRadiusSq y := Real.sq_sqrt (Real.sqrt_pos.mp r0).le
      obtain ⟨s,hs,φ,rfl⟩ := ray_surjective r0 (x := y) ⟨h0.le,es.le,by
        rw [← es]; exact pow_le_pow_left₀ r0.le (by linarith) 2⟩
      have s0 : 0 < s := r0.trans_le hs.1
      rw [flatRadius_ray s0.le] at a₁ a₂
      refine ⟨(φ.val,s),⟨?_,a₁,a₂⟩,rfl⟩
      have c : 0 < Real.cos φ.val := (mul_pos_iff_of_pos_left s0).mp h0
      constructor
      · refine lt_of_le_of_ne φ.property.1 fun h => ?_
        have h' : -(Real.pi/2) = φ.val := h
        rw [← h',Real.cos_neg,Real.cos_pi_div_two] at c
        exact lt_irrefl _ c
      · refine lt_of_le_of_ne φ.property.2 fun h => ?_
        have h' : φ.val = Real.pi/2 := h
        rw [h',Real.cos_pi_div_two] at c
        exact lt_irrefl _ c
    · rintro ⟨⟨φ,s⟩,⟨hφ,hs⟩,rfl⟩
      have s0 : 0 < s := h₁.trans hs.1
      exact ⟨mul_pos s0 (Real.cos_pos_of_mem_Ioo hφ),by rw [flatRadius_ray s0.le]; exact hs.1,
        by rw [flatRadius_ray s0.le]; exact hs.2⟩
  rw [e]
  refine ⟨((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _ gc.continuousOn,?_⟩
  rintro y ⟨h0,a₁,a₂⟩
  have r0 : 0 < flatRadius y := h₁.trans_le a₁
  have es : flatRadius y^2 = articlePregluingRadiusSq y := Real.sq_sqrt (Real.sqrt_pos.mp r0).le
  obtain ⟨s,hs,φ,rfl⟩ := ray_surjective r0 (x := y) ⟨h0,es.le,by
    rw [← es]; exact pow_le_pow_left₀ r0.le (by linarith) 2⟩
  have s0 : 0 < s := r0.trans_le hs.1
  rw [flatRadius_ray s0.le] at a₁ a₂
  refine image_closure_subset_closure_image gc ⟨(φ.val,s),?_,rfl⟩
  rw [closure_prod_eq,closure_Ioo (by linarith [Real.pi_pos]),closure_Ioo h.ne]
  exact ⟨φ.property,a₁,a₂⟩

/-- Pair bounds extend to the closure by continuity. -/
theorem pair_closure {T K : Set Plane} {u : Plane → ℝ} {E c α : ℝ} (hα : 0 < α) (hTK : T ⊆ K)
    (hK : K ⊆ closure T) (hu : ContinuousOn u K)
    (h : ∀ x ∈ T, |u x| ≤ E ∧ ∀ y ∈ T, |u x-u y| ≤ E*(c*dist x y)^α) :
    ∀ x ∈ K, |u x| ≤ E ∧ ∀ y ∈ K, |u x-u y| ≤ E*(c*dist x y)^α := by
  have ne (x : Plane) (hx : x ∈ K) : (𝓝[T] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hK hx)
  have tu (x : Plane) (hx : x ∈ K) : Tendsto u (𝓝[T] x) (𝓝 (u x)) := (hu x hx).mono hTK
  intro x hx
  have := ne x hx
  refine ⟨le_of_tendsto (tu x hx).abs (by filter_upwards [self_mem_nhdsWithin] with z hz using (h z hz).1),?_⟩
  intro y hy
  have := ne y hy
  have t₁ : Tendsto (fun p : Plane × Plane => |u p.1-u p.2|) (𝓝[T] x ×ˢ 𝓝[T] y) (𝓝 |u x-u y|) :=
    (((tu x hx).comp tendsto_fst).sub ((tu y hy).comp tendsto_snd)).abs
  have td : Tendsto (fun p : Plane × Plane => dist p.1 p.2) (𝓝[T] x ×ˢ 𝓝[T] y) (𝓝 (dist x y)) :=
    (tendsto_fst.mono_right nhdsWithin_le_nhds).dist (tendsto_snd.mono_right nhdsWithin_le_nhds)
  have t₂ : Tendsto (fun p : Plane × Plane => E*(c*dist p.1 p.2)^α) (𝓝[T] x ×ˢ 𝓝[T] y)
      (𝓝 (E*(c*dist x y)^α)) := ((td.const_mul c).rpow_const (.inr hα.le)).const_mul E
  refine le_of_tendsto_of_tendsto t₁ t₂ ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  exact (h p.1 hp.1).2 p.2 hp.2

theorem planeC_dist (x y : Plane) : dist (planeC x) (planeC y) ≤ 2*dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub,planeC_apply]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h₁ : |(x-y).1| ≤ ‖x-y‖ := norm_fst_le (x-y)
  have h₂ : |(x-y).2| ≤ ‖x-y‖ := norm_snd_le (x-y)
  change |(x-y).1|+|(x-y).2| ≤ _
  linarith

theorem planeC_norm (x : Plane) : ‖planeC x‖ = flatRadius x := by
  rw [planeC_apply,Complex.norm_def,Complex.normSq_apply]
  unfold flatRadius articlePregluingRadiusSq
  congr 1
  ring

/-- **A ring estimate read on the surface**, on the closed half ring. -/
theorem ring_values {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ X ∈ M, curvatureAt M (ν X) X (H X))
    (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) {h : Plane → ℝ} {f : ℂ → ℝ} {R E α r₁ r₂ : ℝ}
    (hα : 0 < α) (hR : 0 < R) (h₁ : R ≤ r₁) (h₁₂ : r₁ < r₂) (h₂ : r₂ ≤ 4*R) (h₃ : r₂ < 1)
    (sf : ContDiffOn ℝ ∞ f (BridgeTail.ringP true R))
    (bf : BridgeTail.RingBound true α R E (fun x => R^2*BridgeTail.graphCurv true f x))
    (ef : ∀ y ∈ openRing r₁ r₂, h y = f (planeC y))
    (cont : ContinuousOn (fun y => L (chartGraph h y)) (halfRing r₁ r₂))
    (mem : ∀ y ∈ halfRing r₁ r₂, L (chartGraph h y) ∈ M)
    (nh : ∀ y ∈ openRing r₁ r₂, map (fun y => L (chartGraph h y)) (𝓝 y) = 𝓝[M] (L (chartGraph h y))) :
    ∀ x ∈ halfRing r₁ r₂, |R^2*H (L (chartGraph h x))| ≤ E ∧ ∀ y ∈ halfRing r₁ r₂,
      |R^2*H (L (chartGraph h x))-R^2*H (L (chartGraph h y))| ≤ E*(2/R*dist x y)^α := by
  have r0 : 0 < r₁ := hR.trans_le h₁
  obtain ⟨pre,clo⟩ := ring_ray r0 h₁₂
  have op : IsOpen (openRing r₁ r₂) :=
    (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_const flatRadius_continuous).inter
      (isOpen_lt flatRadius_continuous continuous_const))
  have sub : openRing r₁ r₂ ⊆ halfRing r₁ r₂ := fun y hy => ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
  have ring (y : Plane) (hy : y ∈ openRing r₁ r₂) : planeC y ∈ BridgeTail.ringP true R := by
    refine ⟨?_,?_,fun _ => hy.1⟩
    · rw [planeC_norm]; exact h₁.trans_lt hy.2.1
    · rw [planeC_norm]; exact hy.2.2.trans_le h₂
  have opR : IsOpen (BridgeTail.ringP true R) := by
    have e : BridgeTail.ringP true R = {x : ℂ | R < ‖x‖ ∧ ‖x‖ < 4*R ∧ 0 < x.re} := by
      ext x; simp [BridgeTail.ringP]
    rw [e]
    exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_re))
  have eg (y : Plane) (hy : y ∈ openRing r₁ r₂) : graphMap f y = chartGraph h y := by
    unfold graphMap chartGraph
    refine congrArg sphereChart (graphPoint_ext ?_ ?_ ?_).symm
    · simp [horizontalEndGraphPoint,planeC_apply]
    · simp [horizontalEndGraphPoint,planeC_apply]
    · rw [ef y hy]; simp [horizontalEndGraphPoint]
  have egn (y : Plane) (hy : y ∈ openRing r₁ r₂) :
      (fun y => L (graphMap f y)) =ᶠ[𝓝 y] fun y => L (chartGraph h y) := by
    filter_upwards [op.mem_nhds hy] with z hz
    rw [eg z hz]
  obtain ⟨σ,hσ,val⟩ := graph_curvature hν hH L (f := f) pre
    (fun y hy => ((sf.contDiffAt (opR.mem_nhds (ring y hy))).of_le (by simp)))
    (fun y hy => by
      have y1 : y.1 < 1 := by
        have : y.1 ≤ flatRadius y := (le_abs_self _).trans (Real.abs_le_sqrt (by
          unfold articlePregluingRadiusSq; linarith [sq_nonneg y.2]))
        linarith [hy.2.2]
      have e : (horizontalEndGraphPoint f (planeC y)).ofLp 0 = y.1 := by
        simp [horizontalEndGraphPoint,planeC_apply]
      unfold sphereChartDenom
      rw [e]
      linarith [sq_nonneg ‖horizontalEndGraphPoint f (planeC y)‖])
    (fun y hy => by rw [map_congr (egn y hy),nh y hy,eg y hy])
  have cu : ContinuousOn (fun y => R^2*H (L (chartGraph h y))) (halfRing r₁ r₂) :=
    continuousOn_const.mul ((curvature_continuous hν hH).comp cont mem)
  refine pair_closure hα sub clo cu fun x hx => ?_
  have v (y : Plane) (hy : y ∈ openRing r₁ r₂) :
      R^2*H (L (chartGraph h y)) = σ*(R^2*BridgeTail.graphCurv true f (planeC y)) := by
    have := val y hy
    rw [eg y hy] at this
    rw [this]; ring
  obtain ⟨b₁,b₂⟩ := bf _ (ring x hx)
  have E0 : 0 ≤ E := (abs_nonneg _).trans b₁
  refine ⟨by rw [v x hx,abs_mul,hσ,one_mul]; exact b₁,fun y hy => ?_⟩
  rw [v x hx,v y hy,← mul_sub,abs_mul,hσ,one_mul]
  refine (b₂ _ (ring y hy)).trans (mul_le_mul_of_nonneg_left ?_ E0)
  refine Real.rpow_le_rpow (by positivity) ?_ hα.le
  calc dist (planeC x) (planeC y)/R ≤ 2*dist x y/R := by gcongr; exact planeC_dist x y
    _ = 2/R*dist x y := by ring

/-- A segment crosses a level. -/
theorem level_crossing {S : Set Plane} (hS : Convex ℝ S) {p : Plane → ℝ} (hp : Continuous p) {b : ℝ} {x y : Plane}
    (hx : x ∈ S) (hy : y ∈ S) (h₁ : p x ≤ b) (h₂ : b ≤ p y) :
    ∃ z ∈ S, p z = b ∧ dist x z ≤ dist x y ∧ dist z y ≤ dist x y := by
  obtain ⟨z,hz,he⟩ := (convex_segment x y).isPreconnected.intermediate_value
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) hp.continuousOn (show b ∈ Icc (p x) (p y) from ⟨h₁,h₂⟩)
  refine ⟨z,hS.segment_subset hx hy hz,he,?_,?_⟩
  · rw [dist_comm x z]
    exact mem_closedBall.mp (segment_subset_closedBall_left x y hz)
  · rw [dist_comm x y]
    exact mem_closedBall.mp (segment_subset_closedBall_left y x (by rwa [segment_symm]))

/-- Pair bounds on three consecutive strips give a pair bound. -/
theorem three_strips {S : Set Plane} (hS : Convex ℝ S) {p u : Plane → ℝ} (hp : Continuous p) {b₁ b₂ E c α : ℝ}
    (hb : b₁ ≤ b₂) (hα : 0 < α) (hc : 0 ≤ c) (hE : 0 ≤ E)
    (s₁ : ∀ x ∈ S, ∀ y ∈ S, p x ≤ b₁ → p y ≤ b₁ → |u x-u y| ≤ E*(c*dist x y)^α)
    (s₂ : ∀ x ∈ S, ∀ y ∈ S, b₁ ≤ p x → p x ≤ b₂ → b₁ ≤ p y → p y ≤ b₂ → |u x-u y| ≤ E*(c*dist x y)^α)
    (s₃ : ∀ x ∈ S, ∀ y ∈ S, b₂ ≤ p x → b₂ ≤ p y → |u x-u y| ≤ E*(c*dist x y)^α) :
    ∀ x ∈ S, ∀ y ∈ S, |u x-u y| ≤ 3*E*(c*dist x y)^α := by
  have grow {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : E*(c*a)^α ≤ E*(c*b)^α :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by gcongr) hα.le) hE
  have pos (x y : Plane) : 0 ≤ E*(c*dist x y)^α := by positivity
  have key : ∀ x ∈ S, ∀ y ∈ S, p x ≤ p y → |u x-u y| ≤ 3*E*(c*dist x y)^α := by
    intro x hx y hy hxy
    have q := pos x y
    rcases le_total (p y) b₁ with h | h
    · linarith [s₁ x hx y hy (hxy.trans h) h]
    have upper (z : Plane) (hz : z ∈ S) (h' : b₁ ≤ p z) (hzy : p z ≤ p y) :
        |u z-u y| ≤ 2*(E*(c*dist z y)^α) := by
      have q' := pos z y
      rcases le_total (p y) b₂ with k | k
      · linarith [s₂ z hz y hy h' (hzy.trans k) h k]
      rcases le_total b₂ (p z) with k' | k'
      · linarith [s₃ z hz y hy k' k]
      obtain ⟨w,hw,e,d₁,d₂⟩ := level_crossing hS hp hz hy k' k
      have a₁ := (s₂ z hz w hw h' k' (by rw [e]; exact hb) e.le).trans (grow dist_nonneg d₁)
      have a₂ := (s₃ w hw y hy e.ge k).trans (grow dist_nonneg d₂)
      linarith [abs_sub_le (u z) (u w) (u y)]
    rcases le_total b₁ (p x) with k | k
    · linarith [upper x hx k hxy]
    obtain ⟨w,hw,e,d₁,d₂⟩ := level_crossing hS hp hx hy k h
    have a₁ := (s₁ x hx w hw k e.le).trans (grow dist_nonneg d₁)
    have a₂ := upper w hw e.ge (by rw [e]; exact h)
    have a₃ := grow dist_nonneg d₂
    linarith [abs_sub_le (u x) (u w) (u y)]
  intro x hx y hy
  rcases le_total (p x) (p y) with h | h
  · exact key x hx y hy h
  · rw [abs_sub_comm,dist_comm]
    exact key y hy x hx h

end SteklovLean.Realization.Finite.StackOuter

module

public import SteklovLean.Realization.Finite.SurfaceCurvature
public import SteklovLean.Realization.Finite.SurfaceNorm

@[expose] public section

/-!
# From a chart estimate to the norm of the source on the surface

Let `H` be the mean curvature of an oriented surface `M`. If a chart of `M` around a point carries a
scaled Hölder estimate for `w r² tr`, computed with any continuous reference normal, then `w 𝔯² H` has the
same bound at this point, for every scale function `𝔯` comparable to `r` and Lipschitz in the chart.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- A plane in space has only two unit normals. -/
theorem unit_normal_sign {j : SurfaceJet} {N ν : ExteriorAmbient} (hd : 0 < detJet j)
    (hN : ‖N‖ = 1) (hν : ‖ν‖ = 1) (N₁ : ⟪N,j.2.1⟫ = 0) (N₂ : ⟪N,j.2.2.1⟫ = 0)
    (ν₁ : ⟪ν,j.2.1⟫ = 0) (ν₂ : ⟪ν,j.2.2.1⟫ = 0) : ν = N ∨ ν = -N := by
  have key {ν : ExteriorAmbient} (hν : ‖ν‖ = 1) (ν₁ : ⟪ν,j.2.1⟫ = 0) (ν₂ : ⟪ν,j.2.2.1⟫ = 0)
      (h : 0 < 1+⟪N,ν⟫) : ν = N := by
    let i : SurfaceJet := (N+ν,j.2)
    have a := oriented_unique (j := i) hN N₁ N₂ (by
      change 0 < ⟪N+ν,N⟫
      rw [inner_add_left,real_inner_self_eq_norm_sq,hN,real_inner_comm]; linarith) hd
    have b := oriented_unique (j := i) hν ν₁ ν₂ (by
      change 0 < ⟪N+ν,ν⟫
      rw [inner_add_left,real_inner_self_eq_norm_sq,hν]; linarith) hd
    exact b.symm.trans a
  by_cases h : 0 < 1+⟪N,ν⟫
  · exact .inl (key hν ν₁ ν₂ h)
  · right
    have h' := key (ν := -ν) (by rwa [norm_neg]) (by rw [inner_neg_left,ν₁,neg_zero])
      (by rw [inner_neg_left,ν₂,neg_zero]) (by rw [inner_neg_right]; linarith)
    rw [← h',neg_neg]

theorem secondTrace_neg (N : ExteriorAmbient) (Φ : Plane → ExteriorAmbient) (y : Plane) :
    secondTrace (-N) Φ y = -secondTrace N Φ y := by
  simp only [secondTrace,traceForm,inner_neg_left]
  ring

/-- The mean curvature of an oriented surface in a chart, up to one sign for the whole chart. -/
theorem curvature_in_chart {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ X ∈ M, curvatureAt M (ν X) X (H X))
    {Φ : Plane → ExteriorAmbient} {n : Plane → ExteriorAmbient} {D T : Set Plane} (hD : Convex ℝ D)
    (hD' : (interior D).Nonempty) (hT : IsPreconnected T) (hTD : T ⊆ D) (hn : ContinuousOn n T)
    (reg : ∀ y ∈ T, ContDiffAt ℝ 2 Φ y ∧ Function.Injective (fderiv ℝ Φ y) ∧
      0 < detJet (jet (n y) Φ y.1 y.2 1) ∧ 0 < ⟪oriented (jet (n y) Φ y.1 y.2 1),n y⟫)
    (nh : ∀ y ∈ T, map Φ (𝓝[D] y) = 𝓝[M] (Φ y)) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ y ∈ T, H (Φ y) = σ*jetTrace (jet (n y) Φ y.1 y.2 1) := by
  have mem (y : Plane) (hy : y ∈ T) : Φ y ∈ M := by
    have h : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M := by
      have : ∀ᶠ X in map Φ (𝓝[D] y), X ∈ M := by rw [nh y hy]; exact self_mem_nhdsWithin
      exact this
    exact h.self_of_nhdsWithin (hTD hy)
  have chart (y : Plane) (hy : y ∈ T) : surfaceChart M Φ D y :=
    ⟨(reg y hy).1,(reg y hy).2.1,hD,hD',hTD hy,nh y hy⟩
  have orth (y : Plane) (hy : y ∈ T) := (chart y hy).orthogonal (hν.2 _ (mem y hy)).2
  let N := fun y : Plane => oriented (jet (n y) Φ y.1 y.2 1)
  have hN (y : Plane) (hy : y ∈ T) : ‖N y‖ = 1 ∧ (∀ v, ⟪N y,fderiv ℝ Φ y v⟫ = 0) ∧
      (ν (Φ y) = N y ∨ ν (Φ y) = -N y) := by
    obtain ⟨r₁,_,r₃,r₄⟩ := reg y hy
    have je := jet_eq (t := y.1) (θ := y.2) r₁ (n y) 1
    have p : projected (jet (n y) Φ y.1 y.2 1) ≠ 0 := by
      intro h
      simp [oriented,h] at r₄
    obtain ⟨a,b,c⟩ := oriented_normal p
    have b' : ⟪N y,fderiv ℝ Φ y (1,0)⟫ = 0 := by
      have := b; rwa [show (jet (n y) Φ y.1 y.2 1).2.1 = fderiv ℝ Φ y (1,0) by rw [je]; rfl] at this
    have c' : ⟪N y,fderiv ℝ Φ y (0,1)⟫ = 0 := by
      have := c; rwa [show (jet (n y) Φ y.1 y.2 1).2.2.1 = fderiv ℝ Φ y (0,1) by rw [je]; rfl] at this
    refine ⟨a,fun v => ?_,?_⟩
    · have sp : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
      rw [sp,map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right,
        b',c']
      ring
    · refine unit_normal_sign r₃ a (hν.2 _ (mem y hy)).1 b c ?_ ?_
      · rw [je]; exact orth y hy (1,0)
      · rw [je]; exact orth y hy (0,1)
  let g := fun y : Plane => ⟪ν (Φ y),n y⟫
  have gc : ContinuousOn g T := by
    refine ContinuousOn.inner (𝕜 := ℝ) (hν.1.comp (fun y hy => ?_) mem) hn
    exact (reg y hy).1.continuousAt.continuousWithinAt
  have g0 (y : Plane) (hy : y ∈ T) : g y ≠ 0 := by
    have r₄ := (reg y hy).2.2.2
    change 0 < ⟪N y,n y⟫ at r₄
    rcases (hN y hy).2.2 with h | h
    · change ⟪ν (Φ y),n y⟫ ≠ 0
      rw [h]; exact r₄.ne'
    · change ⟪ν (Φ y),n y⟫ ≠ 0
      rw [h,inner_neg_left]; exact neg_ne_zero.mpr r₄.ne'
  have value (y : Plane) (hy : y ∈ T) :
      (0 < g y → H (Φ y) = jetTrace (jet (n y) Φ y.1 y.2 1)) ∧
      (g y < 0 → H (Φ y) = -jetTrace (jet (n y) Φ y.1 y.2 1)) := by
    obtain ⟨r₁,_,r₃,r₄⟩ := reg y hy
    obtain ⟨a,b,c⟩ := hN y hy
    have r₄' : 0 < ⟪n y,N y⟫ := by rw [real_inner_comm]; exact r₄
    have t := secondTrace_eq_jetTrace r₁ r₃ a b r₄'
    have u : H (Φ y) = secondTrace (ν (Φ y)) Φ y :=
      curvatureAt_unique (hν.2 _ (mem y hy)).2 (hH _ (mem y hy)) ⟨Φ,D,y,chart y hy,rfl,rfl⟩
    constructor <;> intro hg
    · have e : ν (Φ y) = N y := c.resolve_right fun h => by
        have : g y = -⟪N y,n y⟫ := by change ⟪ν (Φ y),n y⟫ = _; rw [h,inner_neg_left]
        have r₅ : 0 < ⟪N y,n y⟫ := r₄
        linarith
      rw [u,e,t]
    · have e : ν (Φ y) = -N y := c.resolve_left fun h => by
        have : g y = ⟪N y,n y⟫ := by change ⟪ν (Φ y),n y⟫ = _; rw [h]
        have r₅ : 0 < ⟪N y,n y⟫ := r₄
        linarith
      rw [u,e,secondTrace_neg,t]
  by_cases h : ∃ y ∈ T, 0 < g y
  · obtain ⟨z,hz,hg⟩ := h
    refine ⟨1,abs_one,fun y hy => ?_⟩
    rw [one_mul]
    refine (value y hy).1 ((g0 y hy).lt_or_gt.resolve_left fun h' => ?_)
    obtain ⟨w,hw,hw'⟩ := hT.intermediate_value hy hz gc ⟨h'.le,hg.le⟩
    exact g0 w hw hw'
  · push Not at h
    refine ⟨-1,by norm_num,fun y hy => ?_⟩
    rw [neg_one_mul]
    exact (value y hy).2 ((h y hy).lt_of_ne (g0 y hy))

/-- **The source bound at a point of a chart.** -/
theorem chart_source_bound {M : Set ExteriorAmbient} {ν : ExteriorAmbient → ExteriorAmbient}
    {H wt R : ExteriorAmbient → ℝ} (hν : unitNormalOn M ν) (hH : ∀ X ∈ M, curvatureAt M (ν X) X (H X))
    {Φ : Plane → ExteriorAmbient} {n : Plane → ExteriorAmbient} {D : Set Plane} {x : Plane}
    {r r₁ m K L α κ B : ℝ} (hD : IsClosed D) (hDv : Convex ℝ D) (hD' : (interior D).Nonempty)
    (hx : x ∈ D) (hr : 0 < r) (hr₁ : 0 < r₁) (hm : 0 < m) (hL : 1 ≤ L) (hRL : K*r₁ ≤ L*(m*r))
    (hκ : κ*L < 1) (hκ0 : 0 ≤ κ) (ha : 0 < α) (ha1 : α < 1) (hB : 0 ≤ B)
    (hn : ContinuousOn n (D ∩ closedBall x r))
    (reg : ∀ y ∈ D ∩ closedBall x r, ContDiffAt ℝ 2 Φ y ∧ Function.Injective (fderiv ℝ Φ y) ∧
      0 < detJet (jet (n y) Φ y.1 y.2 1) ∧ 0 < ⟪oriented (jet (n y) Φ y.1 y.2 1),n y⟫)
    (nh : ∀ y ∈ D ∩ closedBall x r, map Φ (𝓝[D] y) = 𝓝[M] (Φ y))
    (low : ∀ y ∈ D ∩ closedBall x r, m*dist x y ≤ ‖Φ x-Φ y‖)
    (hR : 0 < R (Φ x)) (scale : ∀ y ∈ D ∩ closedBall x r, |R (Φ y)| ≤ K*r₁ ∧
      |R (Φ x)-R (Φ y)| ≤ K*r₁*(dist x y/r))
    (src : let F := fun y : Plane => wt (Φ y)*r₁^2*jetTrace (jet (n y) Φ y.1 y.2 1)
      ∀ y ∈ D ∩ closedBall x r, |F y| ≤ B ∧ |F x-F y| ≤ B*(dist x y/r)^α) :
    sourceBoundAt M (R (Φ x)) α κ (L*(3*K^2*B)) (fun X => wt X*R X^2*H X) (Φ x) := by
  let T := D ∩ closedBall x r
  have hxT : x ∈ T := ⟨hx,mem_closedBall_self hr.le⟩
  obtain ⟨σ,hσ,val⟩ := curvature_in_chart hν hH hDv hD'
    ((hDv.inter (convex_closedBall x r)).isPreconnected) inter_subset_left hn reg nh
  let F := fun y : Plane => wt (Φ y)*r₁^2*jetTrace (jet (n y) Φ y.1 y.2 1)
  let g := fun y : Plane => (R (Φ y)/r₁)^2
  have K0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (scale x hxT).1
    exact nonneg_of_mul_nonneg_left this hr₁
  have eq (y : Plane) (hy : y ∈ T) : wt (Φ y)*R (Φ y)^2*H (Φ y) = σ*(F y*g y) := by
    rw [val y hy]
    simp only [F,g]
    field_simp
  have q (y : Plane) (hy : y ∈ T) : |R (Φ y)/r₁| ≤ K := by
    rw [abs_div,abs_of_pos hr₁,div_le_iff₀ hr₁]; exact (scale y hy).1
  have g₁ (y : Plane) (hy : y ∈ T) : |g y| ≤ K^2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (q y hy) 2
  have g₂ (y : Plane) (hy : y ∈ T) : |g x-g y| ≤ 2*K^2*(dist x y/r)^α := by
    have t0 : 0 ≤ dist x y/r := by positivity
    have t1 : dist x y/r ≤ 1 := (div_le_one hr).mpr (mem_closedBall'.mp hy.2)
    have h₁ : |R (Φ x)/r₁-R (Φ y)/r₁| ≤ K*(dist x y/r) := by
      rw [← sub_div,abs_div,abs_of_pos hr₁,div_le_iff₀ hr₁]
      refine (scale y hy).2.trans (le_of_eq (by ring))
    have h₂ : |R (Φ x)/r₁+R (Φ y)/r₁| ≤ 2*K :=
      (abs_add_le _ _).trans (by linarith [q x hxT,q y hy])
    have h₃ : dist x y/r ≤ (dist x y/r)^α := by
      rcases t0.eq_or_lt with h | h
      · rw [← h,Real.zero_rpow ha.ne']
      · calc dist x y/r = (dist x y/r)^(1:ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h t1 ha1.le
    calc |g x-g y| = |R (Φ x)/r₁+R (Φ y)/r₁| *|R (Φ x)/r₁-R (Φ y)/r₁| := by
          rw [← abs_mul]; congr 1; simp only [g]; ring
      _ ≤ 2*K*(K*(dist x y/r)) := mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)
      _ ≤ 2*K*(K*(dist x y/r)^α) := by gcongr
      _ = _ := by ring
  refine patch_bound hD hx hr hm hR hL
    (((le_abs_self _).trans (scale x hxT).1).trans hRL) hκ hκ0 ha ha1
    (by positivity) (fun y hy => (reg y hy).1.continuousAt.continuousWithinAt) low
    (fun y hy => (nh y ⟨hy.1,ball_subset_closedBall hy.2⟩).ge) ?_ ?_
  · change |wt (Φ x)*R (Φ x)^2*H (Φ x)| ≤ _
    rw [eq x hxT,abs_mul,hσ,one_mul,abs_mul]
    calc |F x| *|g x| ≤ B*K^2 := mul_le_mul (src x hxT).1 (g₁ x hxT) (abs_nonneg _) hB
      _ ≤ 3*K^2*B := by have : 0 ≤ K^2*B := by positivity
                        linarith
  · intro y hy
    change |wt (Φ x)*R (Φ x)^2*H (Φ x)-wt (Φ y)*R (Φ y)^2*H (Φ y)| ≤ _
    rw [eq x hxT,eq y hy,← mul_sub,abs_mul,hσ,one_mul]
    have e : F x*g x-F y*g y = (F x-F y)*g x+F y*(g x-g y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have p : 0 ≤ (dist x y/r)^α := by positivity
    have a₁ := mul_le_mul (src y hy).2 (g₁ x hxT) (abs_nonneg _) (by positivity)
    have a₂ := mul_le_mul (src y hy).1 (g₂ y hy) (abs_nonneg _) hB
    refine (add_le_add a₁ a₂).trans (le_of_eq (by ring))

end SteklovLean.Realization.Finite.InitialError

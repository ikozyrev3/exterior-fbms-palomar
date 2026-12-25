module

public import SteklovLean.Realization.Assembly.GraphOverPlane
public import SteklovLean.Realization.Assembly.GraphTower

@[expose] public section

/-!
# The equation of the graph in a conformal chart

The surface `w ↦ Θ(w,u(w))` has zero mean curvature exactly if `(1+u₂²)u₁₁-2u₁u₂u₁₂+(1+u₁²)u₂₂ = 2(1+|Du|²)⟨γ,n⟩`, `n=(-Du,1)`, where `γ` is the
gradient field of the chart. If the surface meets the sphere orthogonally, then `u₁=0` on the boundary.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace NNReal
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Jet" => Plane × ℝ × (Plane →L[ℝ] ℝ)

/-- The right side of the equation. -/
def graphRight (γ : E3 → E3) (j : Jet) : ℝ :=
  2*(1+j.2.2 (1,0)^2+j.2.2 (0,1)^2)*⟪γ (lift3 j.1 j.2.1),lift3 (-j.2.2 (1,0),-j.2.2 (0,1)) 1⟫

theorem lift3_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {f : E → Plane} {t : E → ℝ}
    (hf : ContDiff ℝ n f) (ht : ContDiff ℝ n t) : ContDiff ℝ n (fun x => lift3 (f x) (t x)) :=
  ((hf.fst.smul contDiff_const).add (hf.snd.smul contDiff_const)).add (ht.smul contDiff_const)

theorem graphRight_smooth {γ : E3 → E3} (h : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (graphRight γ) := by
  have p (v : Plane) : ContDiff ℝ ∞ fun j : Jet => j.2.2 v := contDiff_snd.snd.clm_apply contDiff_const
  exact (contDiff_const.mul ((contDiff_const.add ((p _).pow 2)).add ((p _).pow 2))).mul
    ((h.comp (lift3_contDiff contDiff_fst contDiff_snd.fst)).inner ℝ (lift3_contDiff ((p _).neg.prodMk (p _).neg) contDiff_const))


/-- The linear map `v ↦ (v,p v)`. -/
def liftDeriv (p : Plane →L[ℝ] ℝ) : Plane →L[ℝ] E3 :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1)+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1))+
    p.smulRight (EuclideanSpace.single 2 1)

theorem liftDeriv_apply (p : Plane →L[ℝ] ℝ) (v : Plane) : liftDeriv p v = lift3 v (p v) := rfl

theorem lift3_deriv {u : Plane → ℝ} {p : Plane →L[ℝ] ℝ} {H : Set Plane} {w : Plane} (h : HasFDerivWithinAt u p H w) :
    HasFDerivWithinAt (fun w => lift3 w (u w)) (liftDeriv p) H w :=
  ((hasFDerivWithinAt_fst.smul_const _).add (hasFDerivWithinAt_snd.smul_const _)).add (h.smul_const _)

theorem liftDeriv_inj (p : Plane →L[ℝ] ℝ) : Injective (liftDeriv p) := fun v w h => by
  have h₀ := congrArg (fun Y : E3 => Y 0) h
  have h₁ := congrArg (fun Y : E3 => Y 1) h
  simp only [liftDeriv_apply,lift3_0,lift3_1] at h₀ h₁
  exact Prod.ext h₀ h₁

theorem dual_apply (p : Plane →L[ℝ] ℝ) (v : Plane) : p v = p (1,0)*v.1+p (0,1)*v.2 := by
  have e : v = v.1 • ((1:ℝ),(0:ℝ))+v.2 • ((0:ℝ),(1:ℝ)) := by ext <;> simp
  conv_lhs => rw [e,map_add,map_smul,map_smul]
  simp only [smul_eq_mul]; ring

/-- The normal `(-p,1)`. -/
theorem lift_normal (p : Plane →L[ℝ] ℝ) (v : Plane) : ⟪lift3 (-p (1,0),-p (0,1)) 1,lift3 v (p v)⟫ = 0 := by
  rw [lift3_inner,dual_apply p v]; ring

variable {M : Set E3} {Θ : E3 → E3} {μ : E3 → ℝ} {γ : E3 → E3} {ρ : ℝ}

/-- The graph is a topological chart. -/
theorem graph_topChart (c : confChart Θ μ γ ρ) {H : Set Plane} (cH : Convex ℝ H) (fH : (interior H).Nonempty) (h0 : (0:Plane) ∈ H) {u : Plane → ℝ}
    {ε : ℝ} (hε : 0 < ε) (u₀ : u 0 = 0) (hu : ContinuousOn u (ball 0 ε ∩ H)) (nh : map (fun w => Θ (lift3 w (u w))) (𝓝[H] 0) = 𝓝[M] (Θ 0)) :
    ∃ Y : E3 → Plane, (∀ᶠ Z in 𝓝 (Θ 0), DifferentiableAt ℝ Y Z) ∧ topChart M (fun w => Θ (lift3 w (u w))) Y H 0 := by
  obtain ⟨Ω,Ω₀,Ω₁,-,Ω₃⟩ := c.inverse
  have l₀ : lift3 (0:Plane) (u 0) = 0 := by rw [u₀]; ext i; fin_cases i <;> simp
  have k : ∀ᶠ w in 𝓝[H] (0:Plane), ContinuousWithinAt u H w := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:Plane) hε),self_mem_nhdsWithin] with w h₁ h₂
    have := hu w ⟨h₁,h₂⟩
    rw [inter_comm] at this
    exact (continuousWithinAt_inter (isOpen_ball.mem_nhds h₁)).mp this
  have kl {w : Plane} (h : ContinuousWithinAt u H w) : ContinuousWithinAt (fun w => lift3 w (u w)) H w :=
    ((continuousWithinAt_fst.smul continuousWithinAt_const).add (continuousWithinAt_snd.smul continuousWithinAt_const)).add
      (h.smul continuousWithinAt_const)
  have t : Tendsto (fun w => lift3 w (u w)) (𝓝[H] 0) (𝓝 0) := by
    have := (kl (k.self_of_nhdsWithin h0)).tendsto
    rwa [l₀] at this
  have dY : ∀ᶠ Z in 𝓝 (Θ 0), DifferentiableAt ℝ (fun Z => (Ω Z 0,Ω Z 1)) Z := by
    filter_upwards [Ω₃] with Z hZ
    have k (i : Fin 3) : DifferentiableAt ℝ (fun Z => Ω Z i) Z := (contDiffAt_euclidean.mp hZ i).differentiableAt (by simp)
    exact (k 0).prodMk (k 1)
  refine ⟨fun Z => (Ω Z 0,Ω Z 1),dY,cH,fH,h0,?_,?_,?_,?_⟩
  · rw [l₀]; exact nh
  · filter_upwards [k,t.eventually (isOpen_ball.mem_nhds (mem_ball_self c.pos))] with w h₁ h₂
    exact (c.smooth.contDiffAt (isOpen_ball.mem_nhds h₂)).continuousAt.comp_continuousWithinAt
      (f := fun w => lift3 w (u w)) (kl h₁)
  · filter_upwards [t.eventually Ω₁] with w hw
    simp only [hw,lift3_0,lift3_1]
  · rw [l₀]
    exact dY.mono fun Z h => h.continuousAt

theorem chain_within (c : confChart Θ μ γ ρ) {H : Set Plane} {u : Plane → ℝ} {p : Plane →L[ℝ] ℝ} {w : Plane} (h : HasFDerivWithinAt u p H w)
    (hw : lift3 w (u w) ∈ ball (0:E3) ρ) :
    HasFDerivWithinAt (fun w => Θ (lift3 w (u w))) ((fderiv ℝ Θ (lift3 w (u w))).comp (liftDeriv p)) H w :=
  ((c.smooth.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt w (lift3_deriv h)

/-- The graph is a chart at an interior point. -/
theorem graph_surfaceChart (c : confChart Θ μ γ ρ) {H : Set Plane} {u : Plane → ℝ} {w : Plane} {Y : E3 → Plane}
    (tc : topChart M (fun w => Θ (lift3 w (u w))) Y H w) (hu : ContDiffAt ℝ 2 u w) (hw : lift3 w (u w) ∈ ball (0:E3) ρ) :
    surfaceChart M (fun w => Θ (lift3 w (u w))) H w := by
  have l : ContDiffAt ℝ 2 (fun w => lift3 w (u w)) w := by
    have := lift3_smooth (s := univ) (contDiffWithinAt_id (𝕜 := ℝ) (n := 2) (x := w)) hu.contDiffWithinAt
    exact contDiffWithinAt_univ.mp this
  refine ⟨((c.smooth.contDiffAt (isOpen_ball.mem_nhds hw)).of_le (by simp)).comp w l,?_,tc.convex,tc.fat,tc.mem,tc.nhds⟩
  have d := chain_within c (H := univ) (hu.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt hw
  rw [(hasFDerivWithinAt_univ.mp d).fderiv]
  exact (c.inj hw).comp (liftDeriv_inj _)

theorem secondTrace_smul (k : ℝ) (N : E3) (F : Plane → E3) (w : Plane) : secondTrace (k • N) F w = k*secondTrace N F w := by
  simp only [secondTrace,traceForm,inner_smul_left,RCLike.conj_to_real]; ring

/-- **The equation of a minimal graph.** -/
theorem graph_equation (c : confChart Θ μ γ ρ) {H : Set Plane} {u : Plane → ℝ} {w : Plane} {Y : E3 → Plane}
    (tc : topChart M (fun w => Θ (lift3 w (u w))) Y H w) (hu : ContDiffAt ℝ 2 u w) (hw : lift3 w (u w) ∈ ball (0:E3) ρ)
    (min : ∀ N, ‖N‖ = 1 → normalAt M (Θ (lift3 w (u w))) N → curvatureAt M N (Θ (lift3 w (u w))) 0) :
    form (graphCoef (fderiv ℝ u w)) (fderiv ℝ (fderiv ℝ u) w) = graphRight γ (w,u w,fderiv ℝ u w) := by
  let J : Plane → E3 := fun w => lift3 w (u w)
  let F : Plane → E3 := fun w => Θ (J w)
  have ch : surfaceChart M F H w := graph_surfaceChart c tc hu hw
  let p := fderiv ℝ u w
  let n : E3 := lift3 (-p (1,0),-p (0,1)) 1
  let N : E3 := fderiv ℝ Θ (J w) n
  have ev : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ 2 u z ∧ J z ∈ ball (0:E3) ρ := by
    refine (hu.eventually (by simp)).and ?_
    have : ContinuousAt J w := (lift3_deriv (hu.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (H := univ)).continuousWithinAt.continuousAt
      univ_mem
    exact this.eventually (isOpen_ball.mem_nhds hw)
  have dF {z : Plane} (h : ContDiffAt ℝ 2 u z ∧ J z ∈ ball (0:E3) ρ) : fderiv ℝ F z = (fderiv ℝ Θ (J z)).comp (liftDeriv (fderiv ℝ u z)) :=
    (hasFDerivWithinAt_univ.mp (chain_within c (H := univ) (h.1.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt h.2)).fderiv
  have dF' (v : Plane) : fderiv ℝ F w v = fderiv ℝ Θ (J w) (lift3 v (p v)) := by rw [dF ev.self_of_nhds]; rfl
  -- the second derivative
  have d2 (a v : Plane) : fderiv ℝ (fderiv ℝ F) w a v = fderiv ℝ (fderiv ℝ Θ) (J w) (lift3 a (p a)) (lift3 v (p v))+
      fderiv ℝ Θ (J w) (lift3 0 (fderiv ℝ (fderiv ℝ u) w a v)) := by
    have s₁ : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) w) w :=
      ((ch.smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have s₂ : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) w) w :=
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
    have s₃ : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (J w)) (J w) :=
      (((c.smooth.contDiffAt (isOpen_ball.mem_nhds hw)).fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
    have s₄ : HasFDerivAt J (liftDeriv p) w :=
      hasFDerivWithinAt_univ.mp (lift3_deriv (hu.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt)
    have r₁ := s₁.clm_apply (hasFDerivAt_const v w)
    have r₂ : HasFDerivAt (fun z => lift3 v (fderiv ℝ u z v)) (((fderiv ℝ (fderiv ℝ u) w).flip v).smulRight (EuclideanSpace.single 2 1 : E3)) w := by
      have q := s₂.clm_apply (hasFDerivAt_const v w)
      have q' : HasFDerivAt (fun z => fderiv ℝ u z v) ((fderiv ℝ (fderiv ℝ u) w).flip v) w := by simpa using q
      exact (q'.smul_const (EuclideanSpace.single 2 1 : E3)).const_add _
    have r₃ := (s₃.comp w s₄).clm_apply r₂
    have e : (fun z => fderiv ℝ F z v) =ᶠ[𝓝 w] fun z => (fderiv ℝ Θ ∘ J) z (lift3 v (fderiv ℝ u z v)) := by
      filter_upwards [ev] with z hz
      rw [dF hz]; rfl
    have := congrArg (fun T : Plane →L[ℝ] E3 => T a) (r₁.unique (r₃.congr_of_eventuallyEq e))
    have l0 (t : ℝ) : lift3 0 t = t • (EuclideanSpace.single 2 1 : E3) := by simp [lift3]
    rw [l0]
    simpa [liftDeriv_apply,add_comm,p] using this
  have pos := c.factor _ hw
  have nn (v : Plane) : ⟪N,fderiv ℝ F w v⟫ = 0 := by
    rw [dF',c.conf _ hw,lift_normal,mul_zero]
  have nb (a v : Plane) : ⟪N,fderiv ℝ (fderiv ℝ F) w a v⟫ =
      μ (J w)*(fderiv ℝ (fderiv ℝ u) w a v-(a.1*v.1+a.2*v.2+p a*p v)*⟪γ (J w),n⟫) := by
    rw [d2,inner_add_right,c.second _ hw _ _ _ (lift_normal p a) (lift_normal p v),c.conf _ hw,lift3_inner,lift3_inner]
    simp; ring
  have gr (a v : Plane) : ⟪fderiv ℝ F w a,fderiv ℝ F w v⟫ = μ (J w)*(a.1*v.1+a.2*v.2+p a*p v) := by
    rw [dF',dF',c.conf _ hw,lift3_inner]
  have N0 : N ≠ 0 := fun h => by
    have : n = 0 := c.inj hw (by rw [map_zero]; exact h)
    have := congrArg (fun Y : E3 => Y 2) this
    simp [n] at this
  have k0 : ‖N‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr N0)
  have nor : normalAt M (F w) (‖N‖⁻¹ • N) := ch.normal fun v => by rw [inner_smul_left,nn,mul_zero]
  obtain ⟨Φ,D,y,ch',e,tr⟩ := min _ (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr N0)]) nor
  have tr₀ := secondTrace_unique ch ch' e.symm nor
  rw [tr,secondTrace_smul,mul_eq_zero] at tr₀
  have t := tr₀.resolve_left k0
  simp only [secondTrace,nb,gr,traceForm] at t
  have den : μ (J w)*(1*1+0*0+p (1,0)*p (1,0))*(μ (J w)*(0*0+1*1+p (0,1)*p (0,1)))-(μ (J w)*(1*0+0*1+p (1,0)*p (0,1)))^2 =
      μ (J w)^2*(1+p (1,0)^2+p (0,1)^2) := by ring
  rw [den,div_eq_zero_iff] at t
  have t := t.resolve_right (by positivity)
  have m2 : μ (J w)^2 ≠ 0 := by positivity
  have fin : μ (J w)^2*(form (graphCoef p) (fderiv ℝ (fderiv ℝ u) w)-graphRight γ (w,u w,p)) = 0 := by
    rw [← t]
    change μ (J w)^2*(_-2*(1+p (1,0)^2+p (0,1)^2)*⟪γ (J w),n⟫) = _
    simp only [form,graphCoef]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp fin).resolve_left m2)

/-- **The Neumann condition.** `⟨Θ(Y),DΘ(Y)n⟩` is a multiple of `n₁` at the points of the sphere. -/
theorem graph_neumann (c : confChart Θ μ γ ρ) {H : Set Plane} {u : Plane → ℝ} {p : Plane →L[ℝ] ℝ} {w : Plane} {Y : E3 → Plane}
    (tc : topChart M (fun w => Θ (lift3 w (u w))) Y H w) (dY : DifferentiableAt ℝ Y (Θ (lift3 w (u w)))) (hu : HasFDerivWithinAt u p H w)
    (hw : lift3 w (u w) ∈ ball (0:E3) ρ) (free : ∀ N, normalAt M (Θ (lift3 w (u w))) N → ⟪Θ (lift3 w (u w)),N⟫ = 0)
    (rad : ∃ k : ℝ, k ≠ 0 ∧ ∀ n, ⟪Θ (lift3 w (u w)),fderiv ℝ Θ (lift3 w (u w)) n⟫ = k*n 0) : p (1,0) = 0 := by
  let F : Plane → E3 := fun w => Θ (lift3 w (u w))
  let n : E3 := lift3 (-p (1,0),-p (0,1)) 1
  let N : E3 := fderiv ℝ Θ (lift3 w (u w)) n
  have d := chain_within c hu hw
  have nor : normalAt M (F w) N := by
    have o : (fun z => ⟪F z-F w,N⟫) =o[𝓝[H] w] fun z => z-w := by
      have h₁ := (innerSL ℝ N).isBigO_comp (fun z => F z-F w-((fderiv ℝ Θ (lift3 w (u w))).comp (liftDeriv p)) (z-w)) (𝓝[H] w)
      refine (h₁.trans_isLittleO d.isLittleO).congr_left fun z => ?_
      change ⟪N,F z-F w-fderiv ℝ Θ (lift3 w (u w)) (lift3 (z-w) (p (z-w)))⟫ = _
      rw [inner_sub_right,c.conf _ hw,lift_normal,mul_zero,sub_zero,real_inner_comm]
    have rev : (fun z => z-w) =O[𝓝[H] w] fun z => F z-F w := by
      have t : Tendsto F (𝓝[H] w) (𝓝 (F w)) := d.continuousWithinAt
      refine (dY.isBigO_sub.comp_tendsto t).congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [tc.left] with z hz
      change Y (F z)-Y (F w) = z-w
      rw [hz,show Y (F w) = w from tc.left.self_of_nhdsWithin tc.mem]
    unfold normalAt
    have nh := tc.nhds
    change map F _ = 𝓝[M] (F w) at nh
    rw [← nh,Asymptotics.isLittleO_map]
    exact o.trans_isBigO rev
  obtain ⟨k,k0,hk⟩ := rad
  have := free N nor
  rw [hk] at this
  have := (mul_eq_zero.mp this).resolve_left k0
  simpa [n] using this


end SteklovLean.Realization.Assembly

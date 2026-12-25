module

public import SteklovLean.Realization.Finite.ArticleExactAuxiliaryNormalTube
public import SteklovLean.Realization.Finite.AuxGraphPatch
public import SteklovLean.Realization.Finite.BridgeLogTail
public import SteklovLean.Realization.Finite.ScaledHolderLocalToGlobal
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison

@[expose] public section

/-!
# Vertical and auxiliary normal graphs

The comparison of the vertical graph of `v` with the auxiliary normal exponential graph of the
corresponding normal scalar, on the full and on the half ring of every small radius.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.AuxGraph
open ScaledHolder AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Great circles are the auxiliary geodesics tangent to the unit sphere. -/
theorem great_circle {p N : ExteriorAmbient} (hp : ‖p‖ = 1) (hN : ‖N‖ = 1)
    (hpN : inner ℝ p N = 0) (h : ℝ) :
    endpoint ((p,N),h) = Real.cos h • p+Real.sin h • N ∧ ‖endpoint ((p,N),h)‖ = 1 := by
  let g : ℝ → ExteriorAmbient × ExteriorAmbient := fun t =>
    (Real.cos t • p+Real.sin t • N,-Real.sin t • p+Real.cos t • N)
  have hNp : inner ℝ N p = 0 := by rw [real_inner_comm]; exact hpN
  have pp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq,hp]; norm_num
  have NN : inner ℝ N N = 1 := by rw [real_inner_self_eq_norm_sq,hN]; norm_num
  have n₁ (t) : ‖(g t).1‖ = 1 := by
    have : ‖(g t).1‖^2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [g,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        hpN,hNp,pp,NN]
      nlinarith [Real.sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (g t).1]
  have hd (t) : HasDerivAt g (articleSectionTwoAuxiliaryAmbientGeodesicSpray (g t)) t := by
    have h₁ : HasDerivAt (fun t => Real.cos t • p+Real.sin t • N) (-Real.sin t • p+Real.cos t • N) t :=
      ((Real.hasDerivAt_cos t).smul_const p).add ((Real.hasDerivAt_sin t).smul_const N)
    have h₂ : HasDerivAt (fun t => -Real.sin t • p+Real.cos t • N)
        (-Real.cos t • p+(-Real.sin t) • N) t :=
      ((Real.hasDerivAt_sin t).neg.smul_const p).add ((Real.hasDerivAt_cos t).smul_const N)
    convert h₁.prodMk h₂ using 1
    unfold articleSectionTwoAuxiliaryAmbientGeodesicSpray
    rw [n₁,articleSectionTwoAuxiliaryAmbientGeodesicCoefficient_eq_inv_sq_on_open_collar
      (by norm_num) (by norm_num)]
    refine Prod.ext rfl ?_
    have i₁ : inner ℝ (g t).1 (g t).2 = 0 := by
      simp only [g,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        hpN,hNp,pp,NN]
      ring
    have i₂ : inner ℝ (g t).2 (g t).2 = 1 := by
      simp only [g,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        hpN,hNp,pp,NN]
      nlinarith [Real.sin_sq_add_cos_sq t]
    dsimp only
    rw [i₁,i₂]
    simp only [g]
    module
  have := (flow_endpoint (z := ((p,N),h)) (g := g) (by simp [g]) (fun t _ =>
    ⟨fun e => by have := n₁ (h*t); rw [e,norm_zero] at this; norm_num at this,hd _⟩)).1
  exact ⟨this,by rw [this]; exact n₁ h⟩

theorem emb_norm (x : Plane) (z : ℝ) : ‖emb x z‖ ≤ ‖x‖+|z| := by
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [LinearIsometry.norm_map,norm_smul,sphereChartVertical_norm,mul_one,Real.norm_eq_abs]

theorem den_pos (half : Bool) {Y : ExteriorAmbient} (h : ‖Y‖ < 1) : 0 < den half Y := by
  cases half
  · simp [den]
  · simpa [den] using sphereChartDenom_pos_of_norm_lt_one Y h

theorem emb_first (x : Plane) (z : ℝ) : (emb x z).ofLp 0 = x.ofLp 0 := by
  simp [emb,sphereChartHorizontalInclusion,sphereChartVertical]

/-- At a half centre the auxiliary graph keeps the edge on the sphere. -/
theorem edge_fixed {c : Frame} (hc : Centre true c) {x g : Plane} {b : ℝ} (v : ℝ)
    (hY : ‖emb x b‖ < 1) (hx : x.ofLp 0 = 0) (hg : g.ofLp 0 = 0) :
    (coords true c x b g v).1.ofLp 0 = 0 := by
  let Y := emb x b
  let n := -(sphereChartHorizontalInclusion g)+sphereChartVertical
  let w := (den true Y/Real.sqrt (1+‖g‖^2)) • n
  have hd : 0 < sphereChartDenom Y := sphereChartDenom_pos_of_norm_lt_one Y hY
  have hY0 : Y.ofLp 0 = 0 := (emb_first x b).trans hx
  have hw0 : w.ofLp 0 = 0 := by
    simp [w,n,sphereChartHorizontalInclusion,sphereChartVertical,hg]
  have ns (Z : ExteriorAmbient) (hZ : 0 < sphereChartDenom Z) (h0 : Z.ofLp 0 = 0) :
      ‖sphereChart Z‖^2 = 1 := by
    have := sphereChart_norm_sq_sub_one Z hZ.ne'
    rw [h0] at this; simp at this; linarith
  have n₁ : ‖chart true c Y‖ = 1 := by
    simp only [chart,ite_true,hc.norm]
    nlinarith [ns Y hd hY0,norm_nonneg (sphereChart Y)]
  have orth : inner ℝ (sphereChart Y) (fderiv ℝ sphereChart Y w) = 0 := by
    have l : HasDerivAt (fun t : ℝ => Y+t • w) w 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add Y
    have s : HasFDerivAt sphereChart (fderiv ℝ sphereChart Y) Y :=
      ((sphere_smooth hd).differentiableAt (by simp)).hasFDerivAt
    have s' := (s.comp_hasDerivAt_of_eq (0:ℝ) l (by simp)).norm_sq
    have c₀ : (fun t : ℝ => ‖sphereChart (Y+t • w)‖^2) =ᶠ[𝓝 0] fun _ => 1 := by
      have : ∀ᶠ t : ℝ in 𝓝 0, 0 < sphereChartDenom (Y+t • w) :=
        (sphereChartDenom_contDiff.continuous.comp (by fun_prop :
          Continuous fun t : ℝ => Y+t • w)).continuousAt.eventually
          (lt_mem_nhds (by simpa using hd))
      filter_upwards [this] with t ht
      exact ns _ ht (by simp [hY0,hw0])
    have := s'.unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq c₀)
    simp only [Function.comp_apply,zero_smul,add_zero] at this
    linarith
  have ip (a b : ExteriorAmbient) : inner ℝ (c.2.1 a) (c.2.1 b) = inner ℝ a b :=
    (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) c.2.1).mp hc.norm a b
  have hdt : 0 < den true Y := by simpa [den] using hd
  have orth' : inner ℝ (chart true c Y) (normal true c Y g) = 0 := by
    unfold normal
    rw [(chart_hasFDerivAt true c hdt).fderiv]
    simp only [dchart,chart,ite_true,ContinuousLinearMap.comp_apply]
    rw [ip]; exact orth
  have e := (great_circle n₁ (normal_norm hc hdt g) orth' (scalar true Y g v)).2
  change ‖auxPoint true c x b g v‖ = 1 at e
  have e₂ : ‖c.2.2 (auxPoint true c x b g v)‖ = 1 := by rw [← hc.norm,hc.right,e]
  change (sphereChartInverse (c.2.2 (auxPoint true c x b g v))).ofLp 0 = 0
  rw [sphereChartInverse_axis_coord,e₂]
  norm_num

/-- The ring of radius `R`; at a half centre its part in the exterior half plane. -/
def ring (half : Bool) (R : ℝ) : Set Plane :=
  {x | R ≤ ‖x‖ ∧ ‖x‖ ≤ 4*R ∧ (half = true → 0 ≤ x.ofLp 0)}

theorem ring_unique (half : Bool) {R : ℝ} (hR : 0 < R) : UniqueDiffOn ℝ (ring half R) := by
  let g : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr
  have e : g ⁻¹' ring half R = BridgeScale.matchingRing half R := by
    ext z
    have h₁ : ‖g z‖ = ‖z‖ := g.norm_map z
    have h₂ : (g z).ofLp 0 = z.re := by simp [g]
    cases half <;>
      simp [ring,BridgeScale.matchingRing,complexHalfAnnulus,closedAnnulus,h₁,h₂,and_assoc]
  have := BridgeScale.matching_unique half hR
  rw [← e] at this
  exact g.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mp this

/-- Points near the ring are near a point of the ring. -/
theorem ring_near {R s : ℝ} (hR : 0 < R) (hs : 0 < s) {x : Plane} (h₁ : R-s < ‖x‖)
    (h₂ : ‖x‖ < 4*R+s) (h0 : 0 < ‖x‖) : ∃ y ∈ ring false R, dist x y < s := by
  let t := max R (min ‖x‖ (4*R))
  have t₁ : R ≤ t := le_max_left _ _
  have t₂ : t ≤ 4*R := max_le (by linarith) (min_le_right _ _)
  have t₃ : |‖x‖-t| < s := by
    unfold t
    rcases le_total ‖x‖ (4*R) with h | h
    · rw [min_eq_left h]
      rcases le_total R ‖x‖ with h' | h'
      · rw [max_eq_right h',sub_self,abs_zero]; exact hs
      · rw [max_eq_left h',abs_lt]; constructor <;> linarith
    · rw [min_eq_right h,max_eq_right (by linarith : R ≤ 4*R),abs_lt]; constructor <;> linarith
  refine ⟨(t/‖x‖) • x,?_,?_⟩
  · have : ‖(t/‖x‖) • x‖ = t := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]; field_simp
    exact ⟨by rwa [this],by rwa [this],by simp⟩
  · have : x-(t/‖x‖) • x = ((‖x‖-t)/‖x‖) • x := by
      rw [sub_div,div_self h0.ne']; module
    rw [dist_eq_norm,this,norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos h0]
    field_simp; exact t₃

/-- The edge condition of the base at a half centre. -/
def EdgeFlat (r₀ : ℝ) (B : Plane → ℝ) : Prop :=
  ∀ x ∈ ball (0:Plane) r₀, x.ofLp 0 = 0 → (grad B x).ofLp 0 = 0

/-- A smooth map whose displacement has derivative at most `1/2` has a smooth local inverse. -/
theorem smooth_inverse {f : Plane → Plane} {x : Plane} (hf : ContDiffAt ℝ ∞ f x)
    (hL : ‖fderiv ℝ f x-ContinuousLinearMap.id ℝ Plane‖ ≤ 1/2) :
    ∃ q : Plane → Plane, ContDiffAt ℝ ∞ q (f x) ∧ q (f x) = x ∧ ∀ᶠ y in 𝓝 (f x), f (q y) = y := by
  let u : (Plane →L[ℝ] Plane)ˣ := Units.oneSub (ContinuousLinearMap.id ℝ Plane-fderiv ℝ f x)
    (by rw [norm_sub_rev]; linarith)
  let L : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.unitsEquiv ℝ Plane u
  have eL : (L : Plane →L[ℝ] Plane) = fderiv ℝ f x := by
    ext v : 1
    change (1-(ContinuousLinearMap.id ℝ Plane-fderiv ℝ f x)) v = _
    simp
  have d : HasFDerivAt f (L : Plane →L[ℝ] Plane) x := by
    rw [eL]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  exact ⟨hf.localInverse d (by simp),hf.to_localInverse d (by simp),
    hf.localInverse_apply_image d (by simp),
    (hf.hasStrictFDerivAt' d (by simp)).eventually_right_inverse⟩

/-- **Vertical and auxiliary normal graphs.** Over a smooth base with `B(0)=0`, `DB(0)=0` let `v`
have scaled `C^{k+3,α}` norm at most `ε` on the annulus `R/2 < |x| < 8R`, with `ε ≤ δ R`. The
auxiliary normal exponential graph of the normal scalar of `v` is over the ring `R ≤ |y| ≤ 4R`, or
its half at a half centre, the vertical graph of `v+w`, and the scaled `C^{k+1,α}` norm of `w` is at
most `C ε²`; `w` is smooth where `v` is. Each point of the ring comes from exactly one point of the base; at a half centre this
point lies in the half plane, and the edge corresponds to the edge. -/
theorem graph_change_near (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ (c : Frame), Centre half c → ∀ (B : Plane → ℝ) (σ : ℝ), NearJets (k+5) K r₀ σ B →
      (half = true → EdgeFlat r₀ B) → ∀ (v : Plane → ℝ) (R ε : ℝ), 0 < R → R ≤ δ → σ ≤ δ*R → ε ≤ δ*R →
      MemScaledHolder {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} (k+3) α R v →
      scaledHolderNorm {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} (k+3) α R v ≤ ε →
      ∃ w : Plane → ℝ, MemScaledHolder (ring half R) (k+1) α R w ∧
        scaledHolderNorm (ring half R) (k+1) α R w ≤ C*ε^2 ∧
        ∀ y ∈ ring half R, ∃ x : Plane, ‖x-y‖ ≤ C*ε*R ∧ 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8 ∧
          (half = true → 0 ≤ x.ofLp 0 ∧ (x.ofLp 0 = 0 ↔ y.ofLp 0 = 0)) ∧
          (ContDiffAt ℝ ∞ v x → ContDiffAt ℝ ∞ v y → ContDiffAt ℝ ∞ w y) ∧
          ∀ x' : Plane, 5*R/8 < ‖x'‖ → ‖x'‖ < 35*R/8 →
            (ExpEndpoint (chart half c (emb x' (B x'))) (normal half c (emb x' (B x')) (grad B x'))
              (scalar half (emb x' (B x')) (grad B x') (v x'))
              (chart half c (emb y (B y+v y+w y))) ↔ x' = x) := by
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hp⟩ := patch_compare_near k hk half ha ha1 hK hr₀
  let δ := min (min (δ₁/4) (r₀/16)) (1/(100*(K+C₁+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have l₁ : δ ≤ δ₁/4 := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : δ ≤ r₀/16 := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : δ*(100*(K+C₁+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have l₄ : δ ≤ 1/100 := by nlinarith [mul_nonneg hδ.le hK,mul_nonneg hδ.le hC₁]
  refine ⟨δ,1664*C₁,hδ,by positivity,?_⟩
  intro c hc B σ hB hedge v R ε hR hRδ hσδ hεδ hv hvn
  have hε : 0 ≤ ε := ENNReal.toReal_nonneg.trans hvn
  have σ0 := hB.size
  have hσ1 : σ ≤ 1/1000 := by nlinarith
  let A : Set Plane := {x | R/2 < ‖x‖ ∧ ‖x‖ < 8*R}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  let ρ := R/2
  have hρ : 0 < ρ := by unfold ρ; positivity
  let h : Plane → Plane × ℝ := auxCoords half c B v
  -- every patch about a point of the full ring
  have patch (x₀ : Plane) (hx : x₀ ∈ ring false R) := by
    have sub : ball x₀ ρ ⊆ A := by
      intro x hx'
      have h₁ := norm_sub_norm_le x₀ x
      have h₂ := norm_sub_norm_le x x₀
      rw [mem_ball,dist_eq_norm] at hx'
      rw [norm_sub_rev] at h₁
      unfold ρ at hx'
      exact ⟨by linarith [hx.1],by linarith [hx.2.1]⟩
    have m := hv.restrict_open isOpen_ball hA sub
    have n := (scaledHolderNorm_restrict_le isOpen_ball hA sub hv).trans hvn
    have n' := scaledHolderNorm_radius_le m hρ (le_refl (1:ℝ)) (by unfold ρ; linarith : ρ ≤ 1*R)
    rw [one_pow,one_mul] at n'
    exact hp c hc B v σ hB x₀ ρ (2*ε) hρ (by unfold ρ; linarith) (by unfold ρ; nlinarith) (by unfold ρ; nlinarith)
      (by unfold ρ; linarith [hx.2.1]) (m.change_radius hρ) (by linarith)
  let N : Set Plane := {x | 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8}
  have near (x) (hx : x ∈ N) : ∃ y ∈ ring false R, x ∈ ball y (3*ρ/4) := by
    obtain ⟨y,hy,hd⟩ := ring_near (s := 3*ρ/4) hR (by positivity) (x := x)
      (by unfold ρ; linarith [hx.1]) (by unfold ρ; linarith [hx.2])
      (lt_trans (by positivity) hx.1)
    exact ⟨y,hy,hd⟩
  have moved (x) (hx : x ∈ N) : ‖(h x).1-x‖ ≤ C₁*(2*ε)*ρ ∧ ‖(h x).1-x‖ ≤ ρ/40 := by
    obtain ⟨y,hy,hd⟩ := near x hx
    obtain ⟨_,b,_⟩ := patch y hy
    exact ⟨(b x hd).1,(b x hd).2.1⟩
  have inj (x₀) (hx₀ : x₀ ∈ ring false R) (x) (hx : x ∈ N) (x') (hx' : x' ∈ N)
      (e : (h x).1 = (h x').1) (m : (h x).1 ∈ ball x₀ (ρ/4)) : x = x' := by
    have inball (x) (hx : x ∈ N) (m : (h x).1 ∈ ball x₀ (ρ/4)) : x ∈ ball x₀ (3*ρ/4) := by
      have h₁ := (moved x hx).2
      have h₂ := dist_triangle x (h x).1 x₀
      rw [show dist x (h x).1 = ‖(h x).1-x‖ by rw [dist_eq_norm,norm_sub_rev]] at h₂
      rw [mem_ball] at m ⊢; linarith
    have L := (patch x₀ hx₀).2.2.1.dist_le_mul x (inball x hx m) x' (inball x' hx' (e ▸ m))
    change dist ((h x).1-x) ((h x').1-x') ≤ _ at L
    rw [← e,dist_sub_left] at L
    have : (((1/2 : ℝ≥0)) : ℝ) = 1/2 := by norm_num
    rw [this] at L
    exact dist_le_zero.mp (by linarith)
  have ballN (x₀) (hx₀ : x₀ ∈ ring false R) : ball x₀ (3*ρ/4) ⊆ N := by
    intro x hx'
    have h₁ := norm_sub_norm_le x₀ x
    have h₂ := norm_sub_norm_le x x₀
    rw [mem_ball,dist_eq_norm] at hx'
    rw [norm_sub_rev] at h₁
    unfold ρ at hx'
    exact ⟨by linarith [hx₀.1],by linarith [hx₀.2.1]⟩
  classical
  let w : Plane → ℝ := fun y => if e : ∃ x ∈ N, (h x).1 = y then (h e.choose).2-B y-v y else 0
  have val (x₀) (hx₀ : x₀ ∈ ring false R) (y) (hy : y ∈ ball x₀ (ρ/4)) (x) (hx : x ∈ N)
      (e : (h x).1 = y) : w y = (h x).2-B y-v y := by
    have ex : ∃ x ∈ N, (h x).1 = y := ⟨x,hx,e⟩
    simp only [w,dite_eq_left ex]
    rw [inj x₀ hx₀ ex.choose ex.choose_spec.1 x hx (ex.choose_spec.2.trans e.symm)
      (by rw [ex.choose_spec.2]; exact hy)]
  have sub (y) (hy : y ∈ ring half R) : y ∈ ring false R := ⟨hy.1,hy.2.1,by simp⟩
  have loc (x₀) (hx₀ : x₀ ∈ ring half R) : MemScaledHolder (ball x₀ (ρ/4)) (k+1) α ρ w ∧
      scaledHolderNorm (ball x₀ (ρ/4)) (k+1) α ρ w ≤ 4*C₁*ε^2 := by
    obtain ⟨_,_,_,w₀,m,n,q⟩ := patch x₀ (sub x₀ hx₀)
    have e : EqOn w₀ w (ball x₀ (ρ/4)) := by
      intro y hy
      obtain ⟨x,hx,ex⟩ := q y hy
      change h x = _ at ex
      rw [val x₀ (sub x₀ hx₀) y hy x (ballN x₀ (sub x₀ hx₀) hx) (by rw [ex]),ex]
      ring
    refine ⟨m.congr e,?_⟩
    refine (congrArg ENNReal.toReal (eScaledHolderNorm_congr _ (k+1) α ρ e)).symm.trans_le ?_
    exact n.trans (le_of_eq (by ring))
  obtain ⟨mw,nw⟩ := scaledHolder_local_to_global (ring_unique half hR) ha ha1 hρ
    (by positivity : 0 ≤ 4*C₁*ε^2) loc
  have nw' := scaledHolderNorm_radius_le mw hR (by norm_num : (1:ℝ) ≤ 2)
    (by unfold ρ; linarith : R ≤ 2*ρ)
  have ε2 : 0 ≤ C₁*ε^2 := by positivity
  have pw : (2:ℝ)^(k+1+1) ≤ 32 := by
    calc (2:ℝ)^(k+1+1) ≤ 2^5 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 32 := by norm_num
  have k13 : ((k+1:ℕ):ℝ)+9 ≤ 13 := by
    have : ((k+1:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show k+1 ≤ 4 by omega)
    linarith
  have fin : scaledHolderNorm (ring half R) (k+1) α R w ≤ 1664*C₁*ε^2 :=
    calc _ ≤ (2:ℝ)^(k+1+1)*scaledHolderNorm (ring half R) (k+1) α ρ w := nw'
      _ ≤ 32*(13*(4*C₁*ε^2)) := mul_le_mul pw (nw.trans (mul_le_mul_of_nonneg_right k13
          (by positivity))) (scaledHolderNorm_nonneg _ _ _ _ _) (by norm_num)
      _ = _ := by ring
  refine ⟨w,mw.change_radius hR,fin,?_⟩
  intro y hy
  have y0 : y ∈ ball y (ρ/4) := mem_ball_self (by positivity)
  obtain ⟨_,_,lip,w₀,m,n,q⟩ := patch y (sub y hy)
  obtain ⟨x,hx,ex⟩ := q y y0
  change h x = _ at ex
  have hxN := ballN y (sub y hy) hx
  have ew : w y = w₀ y := by
    rw [val y (sub y hy) y y0 x hxN (by rw [ex]),ex]; ring
  rw [← ew] at ex
  have dist₀ : ‖x-y‖ ≤ C₁*(2*ε)*ρ ∧ ‖x-y‖ ≤ ρ/40 := by
    have := moved x hxN
    rw [ex,norm_sub_rev] at this; exact this
  have Kδ : K*δ ≤ 1/100 := by nlinarith [mul_nonneg hδ.le hC₁]
  have Cδ : C₁*δ ≤ 1/100 := by nlinarith [mul_nonneg hδ.le hK]
  have Kb (s : ℝ) (h0 : 0 ≤ s) (hs : s ≤ 5*R) : K*s^2 ≤ 1/100 := by
    have h₁ : s^2 ≤ δ := by nlinarith
    exact (mul_le_mul_of_nonneg_left h₁ hK).trans Kδ
  have ε1 : ε ≤ 1/1000 := by nlinarith
  refine ⟨x,?_,hxN.1,hxN.2,?_,fun svx svy => ?_,fun x' h₁ h₂ => ?_⟩
  · refine dist₀.1.trans ?_
    have : 0 ≤ C₁*ε*R := by positivity
    unfold ρ; nlinarith
  · rintro rfl
    -- the displacement in the edge direction is at most half the distance to the edge
    have claim (hs : |x.ofLp 0| ≤ ρ/40) : |y.ofLp 0-x.ofLp 0| ≤ |x.ofLp 0|/2 := by
      let z : Plane := x-EuclideanSpace.single 0 (x.ofLp 0)
      have z0 : z.ofLp 0 = 0 := by simp [z]
      have xz : dist x z = |x.ofLp 0| := by
        rw [dist_eq_norm,sub_sub_cancel]; simp
      have hz : z ∈ ball y (3*ρ/4) := by
        have := dist_triangle z x y
        rw [dist_comm z x,xz,dist_eq_norm x y] at this
        rw [mem_ball]; linarith [dist₀.2]
      have zN := ballN y (sub y hy) hz
      have zr : ‖z‖ < r₀ := by linarith [zN.2]
      have ez : ‖emb z (B z)‖ < 1 := by
        have b₁ := hB.zeroth (mem_ball_zero_iff.mpr zr)
        have b₂ := Kb ‖z‖ (norm_nonneg z) (by linarith [zN.2])
        have b₃ := mul_le_mul_of_nonneg_left (show 1+‖z‖ ≤ 2 by linarith [zN.2]) σ0
        linarith [emb_norm z (B z),zN.2]
      have hz0 : (h z).1.ofLp 0 = 0 :=
        edge_fixed hc (v z) ez z0 (hedge rfl z (mem_ball_zero_iff.mpr zr) z0)
      have L := lip.dist_le_mul x hx z hz
      change dist ((h x).1-x) ((h z).1-z) ≤ _ at L
      rw [xz,dist_eq_norm] at L
      have co := PiLp.norm_apply_le ((h x).1-x-((h z).1-z)) 0
      have : ((h x).1-x-((h z).1-z)).ofLp 0 = y.ofLp 0-x.ofLp 0 := by
        rw [ex]; simp [hz0,z0]
      rw [this,Real.norm_eq_abs] at co
      refine co.trans (L.trans (le_of_eq ?_))
      norm_num; ring
    have co : |x.ofLp 0-y.ofLp 0| ≤ ρ/40 := by
      have := PiLp.norm_apply_le (x-y) 0
      simpa using this.trans dist₀.2
    have y1 : 0 ≤ y.ofLp 0 := hy.2.2 rfl
    refine ⟨?_,fun e => ?_,fun e => ?_⟩
    · by_contra neg
      rw [not_le] at neg
      have a₁ := abs_le.mp co
      have := claim (by rw [abs_of_neg neg]; linarith [a₁.1])
      rw [abs_of_neg neg] at this
      linarith [(abs_le.mp this).2]
    · have := claim (by rw [e,abs_zero]; positivity)
      rw [e,sub_zero,abs_zero,zero_div] at this
      exact abs_nonpos_iff.mp this
    · rw [e,sub_zero] at co
      have := claim co
      rw [e,zero_sub,abs_neg] at this
      exact abs_nonpos_iff.mp (by linarith)
  · have sh : ContDiffAt ℝ ∞ h x := ((patch y (sub y hy)).1 x
      (ball_subset_ball (by linarith) hx)).2 svx
    have sh₁ : ContDiffAt ℝ ∞ (fun z => (h z).1) x := sh.fst
    have df := (sh₁.differentiableAt (by simp)).hasFDerivAt
    have nL := HasFDerivAt.le_of_lipschitzOn (df.sub (hasFDerivAt_id x)) (isOpen_ball.mem_nhds hx) lip
    obtain ⟨g,sg,gx,eg⟩ := smooth_inverse sh₁ (by
      have e : (((1/2 : ℝ≥0)) : ℝ) = 1/2 := by norm_num
      rw [e] at nL; exact nL)
    have hy₁ : (h x).1 = y := by rw [ex]
    rw [hy₁] at sg gx eg
    have sB : ContDiffAt ℝ ∞ B y := hB.smooth.contDiffAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (by linarith [hy.2.1])))
    have model : ContDiffAt ℝ ∞ (fun z => (h (g z)).2-B z-v z) y := by
      have : ContDiffAt ℝ ∞ (fun z => h (g z)) y :=
        ContDiffAt.comp (g := h) (f := g) y (by rw [gx]; exact sh) sg
      exact (this.snd.sub sB).sub svy
    refine model.congr_of_eventuallyEq ?_
    have gN : ∀ᶠ z in 𝓝 y, g z ∈ ball y (3*ρ/4) :=
      sg.continuousAt.eventually (by rw [gx]; exact isOpen_ball.mem_nhds hx)
    filter_upwards [eg,gN,isOpen_ball.mem_nhds y0] with z e₁ e₂ e₃
    exact val y (sub y hy) z e₃ (g z) (ballN y (sub y hy) e₂) e₁
  · have small : ‖emb y (B y+v y+w y)‖ < 1 := by
      have a₁ : ‖y‖ < r₀ := by linarith [hy.2.1]
      have a₂ := hB.zeroth (mem_ball_zero_iff.mpr a₁)
      have a₇ := mul_le_mul_of_nonneg_left (show 1+‖y‖ ≤ 2 by linarith [hy.2.1]) σ0
      have a₃ := Kb ‖y‖ (norm_nonneg y) (by linarith [hy.2.1])
      have a₄ := scaled_field_iteratedFDeriv_bound hA hv hvn (j := 0) (by omega) y
        ⟨by linarith [hy.1],by linarith [hy.2.1]⟩
      have a₅ := scaled_field_iteratedFDeriv_bound isOpen_ball m n (j := 0) (by omega) y y0
      rw [norm_iteratedFDeriv_zero,pow_zero,div_one,Real.norm_eq_abs] at a₄ a₅
      have a₆ : C₁*(2*ε)^2 ≤ 1/100 := by
        have : (2*ε)^2 ≤ δ := by nlinarith
        exact (mul_le_mul_of_nonneg_left this hC₁).trans Cδ
      rw [ew]
      have t₁ := abs_add_le (B y+v y) (w₀ y)
      have t₂ := abs_add_le (B y) (v y)
      linarith [emb_norm y (B y+v y+w₀ y),hy.2.1]
    have exact (x') (hx' : x' ∈ N) : Exact half c B v x' := by
      obtain ⟨y',hy',hd⟩ := near x' hx'
      exact ((patch y' hy').1 x' (ball_subset_ball (by linarith) hd)).1
    rw [(exact x' ⟨h₁,h₂⟩).1]
    constructor
    · intro e
      have e₂ : h x' = (y,B y+v y+w y) := by
        change sphereChartGraphCoordinates (unchart half c (auxPoint half c x' (B x') (grad B x')
          (v x'))) = _
        rw [e,unchart_chart hc (den_pos half small),coords_emb]
      exact inj y (sub y hy) x' ⟨h₁,h₂⟩ x hxN (by rw [e₂,ex]) (by rw [e₂]; exact y0)
    · rintro rfl
      have := (exact x' hxN).2
      change chart half c (emb (h x').1 (h x').2) = _ at this
      rw [ex] at this
      exact this.symm

end SteklovLean.Realization.Finite.AuxGraph

module

public import SteklovLean.Realization.Finite.AuxGraphRing
public import SteklovLean.Realization.Finite.RecenterMap

@[expose] public section

/-!
# Second-order expansion of recentered graphs

After division of the small data by their size `τ` the recentered graph is one smooth function of
finitely many bounded variables and of `τ`. Its first variation in `τ` is known exactly in the
horizontal directions, and it depends on the vertical displacement only through that displacement.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.Recenter
open AuxGraph ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "E" => ExteriorAmbient
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Normalized data at one point: shift, horizontal coordinate, base height, displacement. -/
abbrev Data := Shift × Plane × ℝ × ℝ

/-- Coordinates of the recentered graph point. -/
def fam (half : Bool) (z : Data × ℝ) : Plane × ℝ :=
  sphereChartGraphCoordinates (recenter half (z.2 • z.1.1)
    (emb z.1.2.1 (z.1.2.2.1+z.2*z.1.2.2.2)))

/-- The parameter region. -/
def region (a b : ℝ) : Set Data := ball 0 a ×ˢ ball 0 b ×ˢ ball 0 b ×ˢ ball 0 a

theorem region_open (a b : ℝ) : IsOpen (region a b) :=
  isOpen_ball.prod (isOpen_ball.prod (isOpen_ball.prod isOpen_ball))

theorem region_convex (a b : ℝ) : Convex ℝ (region a b) :=
  (convex_ball _ _).prod ((convex_ball _ _).prod ((convex_ball _ _).prod (convex_ball _ _)))

theorem region_closure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : closure (region a b) =
    closedBall (0:Shift) a ×ˢ closedBall (0:Plane) b ×ˢ closedBall (0:ℝ) b ×ˢ closedBall (0:ℝ) a := by
  unfold region
  rw [closure_prod_eq,closure_prod_eq,closure_prod_eq,closure_ball _ ha.ne',closure_ball _ hb.ne',
    closure_ball _ hb.ne',closure_ball _ ha.ne']

theorem emb_smooth : ContDiff ℝ ∞ fun z : Plane × ℝ => emb z.1 z.2 := by unfold emb; fun_prop

theorem fam_smooth (half : Bool) : ∃ η : ℝ, 0 < η ∧
    ContDiffOn ℝ ∞ (fam half) (region 4 (1/8) ×ˢ ball 0 η) := by
  obtain ⟨δ,hδ,h⟩ := recenter_smooth half
  refine ⟨min (δ/4) (1/32),by positivity,?_⟩
  rintro ⟨⟨q,x,b,n⟩,t⟩ ⟨⟨hq,hx,hb,hn⟩,ht⟩
  simp only [mem_ball_zero_iff,Real.norm_eq_abs] at hq hx hb hn ht
  have t₁ := ht.trans_le (min_le_left _ _)
  have t₂ := ht.trans_le (min_le_right _ _)
  have h₁ : ‖t • q‖ < δ := by
    rw [norm_smul,Real.norm_eq_abs]
    nlinarith [abs_nonneg t,norm_nonneg q]
  have h₂ : ‖emb x (b+t*n)‖ ≤ 1/2 := by
    have := emb_norm x (b+t*n)
    have t₃ := abs_add_le b (t*n)
    rw [abs_mul] at t₃
    nlinarith [abs_nonneg t,abs_nonneg n]
  have := (h _ h₁ _ h₂).1
  have g : ContDiffAt ℝ ∞ (fun z : Data × ℝ => (z.2 • z.1.1,emb z.1.2.1 (z.1.2.2.1+z.2*z.1.2.2.2)))
      ((q,x,b,n),t) := by
    have e := emb_smooth.comp (by fun_prop : ContDiff ℝ ∞
      fun z : Data × ℝ => (z.1.2.1,z.1.2.2.1+z.2*z.1.2.2.2))
    exact (ContDiff.prodMk (by fun_prop) e).contDiffAt
  exact (sphereChartGraphCoordinates.contDiff.contDiffAt.comp _
    (this.comp ((q,x,b,n),t) g)).contDiffWithinAt

theorem fam_zero (half : Bool) {p : Data} (hp : p ∈ region 4 (1/8)) :
    fam half (p,0) = (p.2.1,p.2.2.1) := by
  obtain ⟨q,x,b,n⟩ := p
  obtain ⟨_,hx,hb,_⟩ := hp
  simp only [mem_ball_zero_iff,Real.norm_eq_abs] at hx hb
  have : ‖emb x b‖ < 1 := (emb_norm x b).trans_lt (by linarith)
  simp only [fam,zero_smul,zero_mul,add_zero]
  rw [recenter_zero half this,coords_emb]

/-- The first variation in the size of the data. -/
def slope (half : Bool) (p : Data) : Plane × ℝ := fderiv ℝ (fam half) (p,0) (0,1)

theorem slope_spec (half : Bool) {q : Shift} (hq : half = true → q.2.ofLp 0 = 0) {x : Plane} {b : ℝ}
    (h : ∀ n, |n| < 4 → (q,x,b,n) ∈ region 4 (1/8)) : ∃ g : Plane × ℝ, g.1 = b • drift half q x ∧
      ∀ n, |n| < 4 → slope half (q,x,b,n) = g+(0,n) := by
  obtain ⟨_,hx,hb,_⟩ := h 0 (by norm_num)
  simp only [mem_ball_zero_iff,Real.norm_eq_abs] at hx hb
  have hY : ‖emb x b‖ < 1/2 := (emb_norm x b).trans_lt (by linarith)
  obtain ⟨G,hG,hG'⟩ := generator half hq (X := emb x b) (by linarith)
  have e₂ : (emb x b).ofLp 2 = b := congrArg Prod.snd (coords_emb x b)
  rw [coords_emb,e₂] at hG'
  refine ⟨sphereChartGraphCoordinates G,hG',fun n hn => ?_⟩
  obtain ⟨δ,hδ,hs⟩ := recenter_smooth half
  let Ψ : Shift × E → E := fun z => recenter half z.1 z.2
  have dΨ : HasFDerivAt Ψ (fderiv ℝ Ψ (0,emb x b)) (0,emb x b) :=
    ((hs 0 (by simpa using hδ) _ hY.le).1.differentiableAt (by simp)).hasFDerivAt
  let L := fderiv ℝ Ψ (0,emb x b)
  have lin {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) :
      HasDerivAt (fun t : ℝ => t • c) c 0 := by simpa using (hasDerivAt_id (0:ℝ)).smul_const c
  have hv : HasDerivAt (fun t : ℝ => emb x (b+t*n)) (n • sphereChartVertical) 0 := by
    have := ((lin (n • sphereChartVertical)).const_add (emb x b))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [emb,add_smul,mul_smul,add_assoc]
  have d₁ : HasDerivAt (fun t : ℝ => Ψ (t • q,emb x b)) (L (q,0)) 0 :=
    dΨ.comp_hasDerivAt_of_eq (0:ℝ) ((lin q).prodMk (hasDerivAt_const (0:ℝ) (emb x b))) (by simp)
  have d₂ : HasDerivAt (fun t : ℝ => Ψ (0,emb x (b+t*n))) (L (0,n • sphereChartVertical)) 0 :=
    dΨ.comp_hasDerivAt_of_eq (0:ℝ) ((hasDerivAt_const (0:ℝ) (0:Shift)).prodMk hv) (by simp)
  have d₃ : HasDerivAt (fun t : ℝ => Ψ (t • q,emb x (b+t*n)))
      (L (q,n • sphereChartVertical)) 0 :=
    dΨ.comp_hasDerivAt_of_eq (0:ℝ) ((lin q).prodMk hv) (by simp)
  have e₁ : L (q,0) = G := d₁.unique hG
  have e₃ : L (0,n • sphereChartVertical) = n • sphereChartVertical := by
    refine d₂.unique (hv.congr_of_eventuallyEq ?_)
    have : ∀ᶠ t : ℝ in 𝓝 0, ‖emb x (b+t*n)‖ < 1 := by
      have c : Continuous fun t : ℝ => ‖emb x (b+t*n)‖ := by unfold emb; fun_prop
      exact c.continuousAt.eventually (gt_mem_nhds (by simpa using hY.trans (by norm_num)))
    filter_upwards [this] with t ht
    exact recenter_zero half ht
  have e : L (q,n • sphereChartVertical) = G+n • sphereChartVertical := by
    have : ((q,n • sphereChartVertical) : Shift × E) = (q,0)+(0,n • sphereChartVertical) := by simp
    rw [this,map_add,e₁,e₃]
  rw [e] at d₃
  have d₄ : HasDerivAt (fun t : ℝ => fam half ((q,x,b,n),t))
      (sphereChartGraphCoordinates (G+n • sphereChartVertical)) 0 :=
    sphereChartGraphCoordinates.hasFDerivAt.comp_hasDerivAt (0:ℝ) d₃
  obtain ⟨η,hη,hf⟩ := fam_smooth half
  have dF : HasFDerivAt (fam half) (fderiv ℝ (fam half) ((q,x,b,n),0)) ((q,x,b,n),0) :=
    ((hf.contDiffAt (((region_open _ _).prod isOpen_ball).mem_nhds
      ⟨h n hn,mem_ball_self hη⟩)).differentiableAt (by simp)).hasFDerivAt
  have d₅ := dF.comp_hasDerivAt (0:ℝ)
    ((hasDerivAt_const (0:ℝ) (q,x,b,n)).prodMk (hasDerivAt_id (0:ℝ)))
  have := d₅.unique d₄
  change slope half (q,x,b,n) = _ at this
  rw [this,map_add,map_smul,sphereChartGraphCoordinates_vertical]
  simp

/-- **Uniform second-order expansion.** -/
theorem family_quadratic (half : Bool) (k : ℕ) {a M : ℝ} (ha : 0 < a) (ha1 : a < 1) (hM : 0 ≤ M) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ {S : Set Plane} {r ε : ℝ} (p : Plane → Data),
      Convex ℝ S → IsOpen S → 0 < r → r ≤ 1 → (∀ s ∈ S, ∀ t ∈ S, dist s t ≤ 2*r) →
      0 < ε → ε ≤ δ → MemScaledHolder S (k+1) a r p → scaledHolderNorm S (k+1) a r p ≤ M →
      MapsTo p S (region 3 (1/16)) →
      (MemScaledHolder S (k+1) a r
          (fun s => fam half (p s,ε)-((p s).2.1,(p s).2.2.1)-ε • slope half (p s)) ∧
        scaledHolderNorm S (k+1) a r
          (fun s => fam half (p s,ε)-((p s).2.1,(p s).2.2.1)-ε • slope half (p s)) ≤ C*ε^2) ∧
      MemScaledHolder S (k+1) a r (fun s => (fam half (p s,ε)).2-(p s).2.2.1) ∧
        scaledHolderNorm S (k+1) a r (fun s => (fam half (p s,ε)).2-(p s).2.2.1) ≤ C*ε := by
  obtain ⟨η,hη,hf⟩ := fam_smooth half
  have hcl : closure (region 3 (1/16)) ⊆ region 4 (1/8) := by
    rw [region_closure (by norm_num) (by norm_num)]
    exact prod_mono (closedBall_subset_ball (by norm_num)) (prod_mono
      (closedBall_subset_ball (by norm_num)) (prod_mono (closedBall_subset_ball (by norm_num))
        (closedBall_subset_ball (by norm_num))))
  have hcp : IsCompact (closure (region 3 (1/16))) := by
    rw [region_closure (by norm_num) (by norm_num)]
    exact (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  let g : Data × ℝ → ℝ := fun z => z.2*((fam half z).2-z.1.2.2.1)
  have hg : ContDiffOn ℝ ∞ g (region 4 (1/8) ×ˢ ball 0 η) :=
    (by fun_prop : ContDiff ℝ ∞ fun z : Data × ℝ => z.2).contDiffOn.mul
      (hf.snd.sub (by fun_prop : ContDiff ℝ ∞ fun z : Data × ℝ => z.1.2.2.1).contDiffOn)
  obtain ⟨C₁,hC₁,h₁⟩ := flow_variableTime_scaled_quadratic (region_open 4 (1/8))
    (region_open 3 (1/16)) (region_convex 3 (1/16)) hcp hcl hη hf k ha ha1
    (by positivity : 0 ≤ M+1)
  obtain ⟨C₂,hC₂,h₂⟩ := flow_variableTime_scaled_quadratic (region_open 4 (1/8))
    (region_open 3 (1/16)) (region_convex 3 (1/16)) hcp hcl hη hg k ha ha1
    (by positivity : 0 ≤ M+1)
  refine ⟨min (η/8) 1,C₁+C₂,by positivity,by positivity,?_⟩
  intro S r ε p hS ho hr hr1 hd hε hεδ hp hpn hm
  have ε₁ := hεδ.trans (min_le_left _ _)
  have ε₂ := hεδ.trans (min_le_right _ _)
  have ce := scaledHolder_const_bound S ho.uniqueDiffOn (k+1) ha ha1 hr ε
  rw [Real.norm_of_nonneg hε.le] at ce
  have pr := scaledHolder_pair ho.uniqueDiffOn hp ce.1
  have maps : MapsTo (fun s => (p s,ε)) S (region 3 (1/16) ×ˢ ball 0 (η/4)) := fun s hs =>
    ⟨hm hs,by rw [mem_ball_zero_iff,Real.norm_of_nonneg hε.le]; linarith⟩
  have in4 (s) (hs : s ∈ S) : p s ∈ region 4 (1/8) := hcl (subset_closure (hm hs))
  obtain ⟨m₁,n₁⟩ := h₁ (fun s => (p s,ε)) (fun _ => ε) hS ho hr hr1 pr.1
    (pr.2.trans (by linarith [ce.2])) maps (fun _ _ => rfl) ce.1 ce.2 hd
  obtain ⟨m₂,n₂⟩ := h₂ (fun s => (p s,ε)) (fun _ => ε) hS ho hr hr1 pr.1
    (pr.2.trans (by linarith [ce.2])) maps (fun _ _ => rfl) ce.1 ce.2 hd
  have unit : ((0:Data),ε) = ε • ((0:Data),(1:ℝ)) := by simp
  have e₁ : EqOn (fun s => fam half (p s,ε)-fam half (p s,0)-
      (fderiv ℝ (fam half) (p s,0)) (0,ε))
      (fun s => fam half (p s,ε)-((p s).2.1,(p s).2.2.1)-ε • slope half (p s)) S := by
    intro s hs
    dsimp only
    rw [fam_zero half (in4 s hs),unit,map_smul]; rfl
  have e₂ : EqOn (fun s => g (p s,ε)-g (p s,0)-(fderiv ℝ g (p s,0)) (0,ε))
      (ε • fun s => (fam half (p s,ε)).2-(p s).2.2.1) S := by
    intro s hs
    have nh : region 4 (1/8) ×ˢ ball (0:ℝ) η ∈ 𝓝 (p s,(0:ℝ)) :=
      ((region_open _ _).prod isOpen_ball).mem_nhds ⟨in4 s hs,mem_ball_self hη⟩
    have dg : HasFDerivAt g (fderiv ℝ g (p s,0)) (p s,0) :=
      ((hg.contDiffAt nh).differentiableAt (by simp)).hasFDerivAt
    have dh : DifferentiableAt ℝ (fun t : ℝ => (fam half (p s,t)).2-(p s).2.2.1) 0 := by
      have a₁ : DifferentiableAt ℝ (fam half) (p s,0) :=
        (hf.contDiffAt nh).differentiableAt (by simp)
      have a₂ : DifferentiableAt ℝ (fun t : ℝ => fam half (p s,t)) 0 :=
        DifferentiableAt.comp (g := fam half) (0:ℝ) a₁ (by fun_prop)
      exact a₂.snd.sub_const _
    have z0 : fderiv ℝ g (p s,0) (0,1) = 0 := by
      have b₁ := dg.comp_hasDerivAt (0:ℝ)
        ((hasDerivAt_const (0:ℝ) (p s)).prodMk (hasDerivAt_id (0:ℝ)))
      have b₂ := (hasDerivAt_id (0:ℝ)).mul dh.hasDerivAt
      have := b₁.unique b₂
      rw [this,fam_zero half (in4 s hs)]
      simp
    dsimp only
    rw [unit,map_smul,z0]
    simp [g]
  have cong {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f h : Plane → F} {c : ℝ}
      (e : EqOn f h S) (n : scaledHolderNorm S (k+1) a r f ≤ c) :
      scaledHolderNorm S (k+1) a r h ≤ c :=
    (congrArg ENNReal.toReal (eScaledHolderNorm_congr S (k+1) a r e)).symm.trans_le n
  have m₃ := (m₂.congr e₂).const_smul ho.uniqueDiffOn ε⁻¹
  have n₃ := scaledHolderNorm_smul S ho.uniqueDiffOn (m₂.congr e₂) ε⁻¹
  rw [smul_smul,inv_mul_cancel₀ hε.ne',one_smul] at m₃ n₃
  refine ⟨⟨m₁.congr e₁,(cong e₁ n₁).trans ?_⟩,m₃,n₃.trans_le ?_⟩
  · nlinarith [sq_nonneg ε]
  · rw [Real.norm_of_nonneg (by positivity)]
    calc ε⁻¹*_ ≤ ε⁻¹*(C₂*ε^2) := mul_le_mul_of_nonneg_left (cong e₂ n₂) (by positivity)
      _ = C₂*ε := by field_simp
      _ ≤ _ := by nlinarith

end SteklovLean.Realization.Finite.Recenter

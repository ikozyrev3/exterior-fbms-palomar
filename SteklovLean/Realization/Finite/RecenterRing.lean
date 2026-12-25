module

public import SteklovLean.Realization.Finite.ArticleHalfRecenteringGraph
public import SteklovLean.Realization.Finite.AuxGraphExtension
public import SteklovLean.Realization.Finite.RecenterCompare

@[expose] public section

/-!
# Recentering

The recentering of the middle graph and of the graphs displaced by `v`, on the full and on the half
ring of every small radius.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.Recenter
open AuxGraph ScaledHolder AnnulusGraph
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
local notation "E" => ExteriorAmbient
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem moved_iff (half : Bool) (q : Shift) (f : Plane → ℝ) (x y : Plane) (c : ℝ) :
    moved half q f x = (y,c) ↔ recenter half q (emb x (f x)) = emb y c := by
  constructor
  · intro h
    rw [← emb_coords (recenter half q (emb x (f x)))]
    change emb (moved half q f x).1 (moved half q f x).2 = _
    rw [h]
  · intro h
    change sphereChartGraphCoordinates (recenter half q (emb x (f x))) = _
    rw [h,coords_emb]

/-- The recentering keeps the edge plane and its two sides. -/
theorem recenter_side : ∃ δ : ℝ, 0 < δ ∧ ∀ q : Shift, ‖q‖ < δ → ∀ X : E, ‖X‖ ≤ 1/2 →
    (0 < (recenter true q X).ofLp 0 ↔ 0 < X.ofLp 0) ∧
      ((recenter true q X).ofLp 0 = 0 ↔ X.ofLp 0 = 0) := by
  obtain ⟨δ,hδ,h⟩ := recenter_smooth true
  refine ⟨δ,hδ,fun q hq X hX => ?_⟩
  exact articleHalfRecenteringMap_preserves_edge_side_on_regular_chart q.1 (q.2.ofLp 1) X
    (sphereChartDenom_pos_of_norm_lt_one X (by linarith)) ((h q hq X hX).2 rfl)

/-- Corresponding points lie on the same side of the edge. -/
theorem side_of {δ : ℝ} (h : ∀ q : Shift, ‖q‖ < δ → ∀ X : E, ‖X‖ ≤ 1/2 →
      (0 < (recenter true q X).ofLp 0 ↔ 0 < X.ofLp 0) ∧
        ((recenter true q X).ofLp 0 = 0 ↔ X.ofLp 0 = 0))
    {q : Shift} (hq : ‖q‖ < δ) {x y : Plane} {b c : ℝ} (hs : ‖x‖+|b| ≤ 1/2)
    (T : recenter true q (emb x b) = emb y c) :
    (0 ≤ y.ofLp 0 ↔ 0 ≤ x.ofLp 0) ∧ (y.ofLp 0 = 0 ↔ x.ofLp 0 = 0) := by
  have := h q hq _ ((emb_norm x b).trans hs)
  rw [T,emb_first,emb_first] at this
  exact ⟨by rw [le_iff_lt_or_eq,le_iff_lt_or_eq,this.1,eq_comm,this.2,eq_comm],this.2⟩

theorem lift_deriv {A : Plane → ℝ} {L : Plane →L[ℝ] ℝ} (h : HasFDerivAt A L 0) :
    HasFDerivAt (fun x => emb x (A x))
      (sphereChartHorizontalInclusion.toContinuousLinearMap+L.smulRight sphereChartVertical) 0 :=
  sphereChartHorizontalInclusion.toContinuousLinearMap.hasFDerivAt.add (h.smul_const _)

/-- The displaced tangent plane becomes horizontal. -/
theorem vertical_deriv (half : Bool) {A : Plane → ℝ} {q : Shift} (h0 : A 0 = q.1)
    (h1 : HasFDerivAt A (innerSL ℝ q.2) 0) (hq : half = true → q.2.ofLp 0 = 0) :
    HasFDerivAt (fun x => (moved half q A x).2) (0 : Plane →L[ℝ] ℝ) 0 := by
  have ip (x : Plane) : innerSL ℝ q.2 x = q.2.ofLp 0*x.ofLp 0+q.2.ofLp 1*x.ofLp 1 := by
    simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]
  cases half
  · let w := Real.sqrt (1+(q.2.ofLp 0)^2+(q.2.ofLp 1)^2)
    have e : (fun x => (moved false q A x).2) = fun x => w⁻¹*((A x-innerSL ℝ q.2 x)-q.1) := by
      funext x
      rw [ip]
      simp only [moved,recenter,fullMap,emb,w,sphereChartGraphCoordinates,
        sphereChartVerticalProjection,sphereChartHorizontalInclusion,sphereChartVertical]
      simp
      ring
    rw [e]
    have := ((h1.sub (innerSL ℝ q.2).hasFDerivAt).sub_const q.1).const_mul w⁻¹
    simpa using this
  · have g := lift_deriv h1
    have m0 : emb (0:Plane) (A 0) = q.1 • EuclideanSpace.single 2 1 := by
      rw [h0]; simp [emb,sphereChartVertical]
    have D := (articleHalfRecenteringMap_contDiffAt_markedPoint q.1 (q.2.ofLp 1)).differentiableAt
      (by simp) |>.hasFDerivAt
    rw [← m0] at D
    have T := sphereChartVerticalProjection.hasFDerivAt.comp (0:Plane) (D.comp (0:Plane) g)
    refine (T.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_fderiv ?_
    · simp [moved,recenter,sphereChartGraphCoordinates]
    · obtain ⟨a,b⟩ := articleHalfRecenteringMap_fderiv_markedPoint_horizontal q.1 (q.2.ofLp 1)
      ext x
      have v : (sphereChartHorizontalInclusion.toContinuousLinearMap+
          (innerSL ℝ q.2).smulRight sphereChartVertical) x =
          x.ofLp 0 • EuclideanSpace.single 0 1+
            x.ofLp 1 • (EuclideanSpace.single 1 1+q.2.ofLp 1 • EuclideanSpace.single 2 1) := by
        rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smulRight_apply,ip,hq rfl]
        ext i; fin_cases i <;>
          simp [sphereChartHorizontalInclusion,sphereChartVertical]
        ring
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,v,m0,map_add,map_smul,
        map_smul,a,b]
      simp [sphereChartVerticalProjection]

theorem base_deriv {k : ℕ} {K r₀ α ε : ℝ} {half : Bool} {B m : Plane → ℝ} (hr : 0 < r₀) (hB : BaseJets (k+5) K r₀ B)
    (hm : SmallOrder k α r₀ ε half m) :
    HasFDerivAt (fun x => B x+m x) (innerSL ℝ (shiftOf m).2) 0 := by
  have n : ball (0:Plane) r₀ ∈ 𝓝 0 := isOpen_ball.mem_nhds (mem_ball_self hr)
  have h₁ := ((hB.smooth.contDiffAt n).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((hm.mem.2.2.2.1.contDiffAt n).differentiableAt (by norm_num)).hasFDerivAt
  have := h₁.add h₂
  rw [hB.slope,zero_add,grad_spec] at this
  exact this

/-- A map which differs from the identity by a contraction is injective. -/
theorem contraction_injOn {S : Set Plane} {h : Plane → Plane}
    (hl : LipschitzOnWith (1/100) (fun x => h x-x) S) : InjOn h S := by
  intro x hx y hy e
  have L := hl.dist_le_mul x hx y hy
  rw [e,dist_sub_left] at L
  push_cast at L
  exact dist_le_zero.mp (by linarith [dist_nonneg (x := x) (y := y)])

/-- **The transformed middle graph.** For small data the recentered graph of `B+m` is, over a fixed
ball, the graph of a function `B'` with `B'(0)=0`, `DB'(0)=0`. -/
theorem middle_graph_order (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) :
    ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ 4*κ ≤ r₀/2 ∧ 4*κ*(100*(K+1)) ≤ 1 ∧ 0 ≤ C ∧
      ∀ (B m : Plane → ℝ) (ε : ℝ), BaseJets (k+5) K r₀ B →
      0 < ε → ε ≤ δ → SmallOrder k α r₀ ε half m → ∃ B' : Plane → ℝ,
        (MemScaledHolder (ball 0 κ) (k+2) α 1 B' ∧ scaledHolderNorm (ball 0 κ) (k+2) α 1 B' ≤ C) ∧
        B' 0 = 0 ∧ fderiv ℝ B' 0 = 0 ∧
        LipschitzOnWith (1/100) (fun x => (moved half (shiftOf m) (fun x => B x+m x) x).1-x)
          (ball 0 (4*κ)) ∧
        (∀ x ∈ ball (0:Plane) (4*κ),
          ‖(moved half (shiftOf m) (fun x => B x+m x) x).1-x‖ ≤ κ/10) ∧
        ∀ y ∈ ball (0:Plane) κ, ∃ x ∈ ball (0:Plane) (4*κ),
          moved half (shiftOf m) (fun x => B x+m x) x = (y,B' y) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := patch_compare_order k hk half ha ha1 hK hr₀
  let ρ := min (min δ 1) (min (r₀/2) (1/(100*(K+1))))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have l₁ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have l₂ : ρ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have l₃ : ρ ≤ r₀/2 := (min_le_right _ _).trans (min_le_left _ _)
  have l₄ : ρ*(100*(K+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have e4 : 4*(ρ/4) = ρ := by ring
  refine ⟨ρ/4,min (δ*ρ) 1,(1/ρ)^(k+3)*(2*C),by positivity,by positivity,by linarith,by rw [e4]; exact l₄,
    by positivity,?_⟩
  intro B m ε hB hε hεδ hm
  have ε1 := hεδ.trans (min_le_right _ _)
  have zm := memScaledHolder_zero (F := ℝ) (ball (0:Plane) ρ) isOpen_ball.uniqueDiffOn (k+3) ha ha1 hρ
  have zn : scaledHolderNorm (ball (0:Plane) ρ) (k+3) α ρ (0 : Plane → ℝ) ≤ ε := by
    unfold scaledHolderNorm
    rw [eScaledHolderNorm_zero _ isOpen_ball.uniqueDiffOn]; simpa using hε.le
  obtain ⟨_,mv,_,lip,b,_,⟨b₁,b₂⟩,_,q⟩ := h B m 0 0 ρ ε hB hρ l₁ hε (hεδ.trans (min_le_left _ _)) hm
    (by simp; positivity) zm zn
  rw [e4]
  let A : Plane → ℝ := fun x => B x+m x
  let Φ : Plane → Plane := fun x => (moved half (shiftOf m) A x).1
  have inj : InjOn Φ (ball 0 ρ) := contraction_injOn (h := Φ) lip
  have A0 : A 0 = (shiftOf m).1 := by simp [A,hB.value,shiftOf]
  have at0 : moved half (shiftOf m) A 0 = (0,0) := by
    rw [moved_iff,A0,recenter_marked]
    simp [emb]
  have o0 : (0:Plane) ∈ ball (0:Plane) ρ := mem_ball_self hρ
  have c0 : (0:Plane) ∈ ball (0:Plane) (ρ/4) := mem_ball_self (by positivity)
  have val (x) (hx : x ∈ ball (0:Plane) ρ) (hy : Φ x ∈ ball (0:Plane) (ρ/4)) :
      b (Φ x) = (moved half (shiftOf m) A x).2 := by
    obtain ⟨⟨x',hx',e⟩,_⟩ := q _ hy
    change moved half (shiftOf m) A x' = _ at e
    have t := congrArg Prod.fst e
    have : x' = x := inj hx' hx t
    subst this
    exact (congrArg Prod.snd e).symm
  have b0 : b 0 = 0 := by
    have p0 : Φ 0 = 0 := congrArg Prod.fst at0
    have := val 0 o0 (by rw [p0]; exact c0)
    rw [p0,at0] at this; exact this
  refine ⟨b,⟨b₁.change_radius one_pos,?_⟩,b0,?_,lip,fun x hx => ?_,fun y hy => (q y hy).1⟩
  · have := scaledHolderNorm_radius_le b₁ one_pos (Λ := 1/ρ) (by rw [le_div_iff₀ hρ]; linarith)
      (by field_simp; exact le_refl _)
    refine this.trans (mul_le_mul_of_nonneg_left (b₂.trans ?_) (by positivity))
    have : ρ^2+ε ≤ 2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left this hC]
  · -- the slope at the centre
    have dA : HasFDerivAt A (innerSL ℝ (shiftOf m).2) 0 := base_deriv hr₀ hB hm
    have dV := vertical_deriv half A0 dA hm.edge
    have p0 : Φ 0 = 0 := congrArg Prod.fst at0
    obtain ⟨δ',hδ',sm⟩ := recenter_smooth half
    have dH : DifferentiableAt ℝ (moved half (shiftOf m) A) 0 := by
      have g := lift_deriv dA
      have n0 : emb (0:Plane) (A 0) = (shiftOf m).1 • EuclideanSpace.single 2 1 := by
        rw [A0]; simp [emb,sphereChartVertical]
      have R : DifferentiableAt ℝ (recenter half (shiftOf m)) (emb 0 (A 0)) := by
        cases half
        · have : ContDiff ℝ ∞ (fullMap (shiftOf m)) :=
            fullMap_smooth.comp (by fun_prop : ContDiff ℝ ∞ fun X : E => (shiftOf m,X))
          exact (this.differentiable (by simp)) _
        · rw [n0]
          exact (articleHalfRecenteringMap_contDiffAt_markedPoint _ _).differentiableAt (by simp)
      have c₁ : DifferentiableAt ℝ (recenter half (shiftOf m) ∘ fun x => emb x (A x)) 0 :=
        DifferentiableAt.comp (0:Plane) R g.differentiableAt
      exact sphereChartGraphCoordinates.differentiableAt.comp (0:Plane) c₁
    have dΦ : HasFDerivAt Φ (fderiv ℝ Φ 0) 0 := dH.fst.hasFDerivAt
    have db : HasFDerivAt b (fderiv ℝ b 0) (Φ 0) := by
      rw [p0]
      exact ((b₁.2.2.2.1.contDiffAt (isOpen_ball.mem_nhds c0)).differentiableAt
        (by norm_num)).hasFDerivAt
    have ev : (b ∘ Φ) =ᶠ[𝓝 0] fun x => (moved half (shiftOf m) A x).2 := by
      have h₁ : ∀ᶠ x in 𝓝 (0:Plane), x ∈ ball (0:Plane) ρ := isOpen_ball.mem_nhds o0
      have h₂ : ∀ᶠ x in 𝓝 (0:Plane), Φ x ∈ ball (0:Plane) (ρ/4) :=
        dΦ.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [p0]; exact c0))
      filter_upwards [h₁,h₂] with x hx hy
      exact val x hx hy
    have z : (fderiv ℝ b 0).comp (fderiv ℝ Φ 0) = 0 :=
      (db.comp (0:Plane) dΦ).unique (dV.congr_of_eventuallyEq ev)
    have nd : ‖fderiv ℝ Φ 0-ContinuousLinearMap.id ℝ Plane‖ ≤ 1/100 := by
      have := (dΦ.sub (hasFDerivAt_id (0:Plane))).le_of_lipschitzOn (isOpen_ball.mem_nhds o0) lip
      push_cast at this; exact this
    have e : fderiv ℝ b 0 =
        -((fderiv ℝ b 0).comp (fderiv ℝ Φ 0-ContinuousLinearMap.id ℝ Plane)) := by
      rw [ContinuousLinearMap.comp_sub,z]; simp
    have := (fderiv ℝ b 0).opNorm_comp_le (fderiv ℝ Φ 0-ContinuousLinearMap.id ℝ Plane)
    rw [← norm_neg ((fderiv ℝ b 0).comp _),← e] at this
    have n := norm_nonneg (fderiv ℝ b 0)
    exact norm_eq_zero.mp (le_antisymm (by nlinarith) n)
  · exact (mv x hx).2.trans (by linarith)


/-- The part of the graph which lies over the ring. -/
def band (half : Bool) (R : ℝ) : Set Plane :=
  {x | 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8 ∧ (half = true → 0 ≤ x.ofLp 0)}

theorem band_unique (half : Bool) (R : ℝ) : UniqueDiffOn ℝ (band half R) := by
  have ho : IsOpen {x : Plane | 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  cases half
  · have : band false R = {x : Plane | 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8} := by ext; simp [band]
    rw [this]; exact ho.uniqueDiffOn
  · have : band true R = right ∩ {x : Plane | 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8} := by
      ext; simp [band,right]; tauto
    rw [this]
    refine UniqueDiffOn.inter (uniqueDiffOn_convex ?_ ?_) ho
    · exact convex_halfSpace_ge (f := fun x : Plane => x.ofLp 0)
        ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0
    · refine ⟨EuclideanSpace.single 0 1,?_⟩
      have : IsOpen {x : Plane | 0 < x.ofLp 0} := isOpen_lt continuous_const first_cont
      exact interior_mono (show {x : Plane | 0 < x.ofLp 0} ⊆ right from fun x hx => by
          have h : 0 < x.ofLp 0 := hx
          exact (show 0 ≤ x.ofLp 0 from h.le))
        (by rw [this.interior_eq]; simp)

/-- The conclusion on one ring, for the shift `q`, the middle graph `A`, the transformed middle graph
`B'` and the scalar `v`: the change of the horizontal coordinates and the transformed graph over the
new horizontal coordinates. -/
def OnRingOrder (k : ℕ) (half : Bool) (α C R ε : ℝ) (q : Shift) (A B' v : Plane → ℝ) : Prop :=
  (MemScaledHolder (band half R) (k+1) α R (fun x => (moved half q (fun x => A x+v x) x).1-x) ∧
    scaledHolderNorm (band half R) (k+1) α R
      (fun x => (moved half q (fun x => A x+v x) x).1-x) ≤ C*(ε*R+ε^2)) ∧
  ∃ w : Plane → ℝ, (MemScaledHolder (ring half R) (k+1) α R w ∧
      scaledHolderNorm (ring half R) (k+1) α R w ≤ C*ε^2) ∧
    ∀ y ∈ ring half R, ∃ x ∈ band half R, (half = true → (x.ofLp 0 = 0 ↔ y.ofLp 0 = 0)) ∧
      ∀ x' ∈ band half R, recenter half q (emb x' (A x'+v x')) =
        emb y (B' y+v y+w y) ↔ x' = x


/-- The constants of the passage from patches to the ring, for all the orders used. -/
theorem order_constant {k : ℕ} (hk : k ≤ 3) {N T B : ℝ} (hB : 0 ≤ B) (h : T ≤ 2^(k+1+1)*N)
    (hN : N ≤ (((k+1 : ℕ) : ℝ)+9)*B) : T ≤ 416*B := by
  interval_cases k <;> norm_num at h hN <;> linarith

/-- Recentering for a scalar given on the full annulus. -/
theorem recenter_annulus_order (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) :
    ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ δ ≤ κ/16 ∧ 0 ≤ C ∧ ∀ (B m : Plane → ℝ) (ε : ℝ), BaseJets (k+5) K r₀ B →
      0 < ε → ε ≤ δ → SmallOrder k α r₀ ε half m → ∃ B' : Plane → ℝ,
        (MemScaledHolder (ball 0 κ) (k+2) α 1 B' ∧ scaledHolderNorm (ball 0 κ) (k+2) α 1 B' ≤ C) ∧
        B' 0 = 0 ∧ fderiv ℝ B' 0 = 0 ∧
        (∀ y ∈ ball (0:Plane) κ, ∃ x ∈ ball (0:Plane) (4*κ),
          (half = true → (0 ≤ y.ofLp 0 ↔ 0 ≤ x.ofLp 0) ∧ (y.ofLp 0 = 0 ↔ x.ofLp 0 = 0)) ∧
          ∀ x' ∈ ball (0:Plane) (4*κ),
            recenter half (shiftOf m) (emb x' (B x'+m x')) = emb y (B' y) ↔ x' = x) ∧
        ∀ (v : Plane → ℝ) (R : ℝ), 0 < R → R ≤ δ → ε ≤ δ*R →
          MemScaledHolder {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} (k+3) α R v →
          scaledHolderNorm {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} (k+3) α R v ≤ ε →
          OnRingOrder k half α C R ε (shiftOf m) (fun x => B x+m x) B' v := by
  obtain ⟨κ,δ₀,C₀,hκ,hδ₀,κr,κs,hC₀,hmid⟩ := middle_graph_order k hk half ha ha1 hK hr₀
  obtain ⟨δ₁,C₁,hδ₁,hC₁,hp⟩ := patch_compare_order k hk half ha ha1 hK hr₀
  obtain ⟨δ₂,hδ₂,side⟩ := recenter_side
  let δ := min (min (min δ₀ (δ₁/4)) (min (δ₂/2) (κ/16))) (1/(1000*(K+C₁+1)))
  have hδ : 0 < δ := by unfold δ; positivity
  have l₀ : δ ≤ δ₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have l₁ : δ ≤ δ₁/4 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have l₂ : δ ≤ δ₂/2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have l₃ : δ ≤ κ/16 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have l₄ : δ*(1000*(K+C₁+1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have l₅ : δ ≤ 1/1000 := by nlinarith [mul_nonneg hδ.le hK,mul_nonneg hδ.le hC₁]
  refine ⟨κ,δ,C₀+3000*C₁,hκ,hδ,l₃,by positivity,?_⟩
  intro B m ε hB hε hεδ hm
  obtain ⟨B',⟨b₁,b₂⟩,b0,b0',lip₀,mv₀,q₀⟩ := hmid B m ε hB hε (hεδ.trans l₀) hm
  let q := shiftOf m
  have inj₀ : InjOn (fun x => (moved half q (fun x => B x+m x) x).1) (ball 0 (4*κ)) :=
    contraction_injOn (h := fun x => (moved half q (fun x => B x+m x) x).1) lip₀
  refine ⟨B',⟨b₁,b₂.trans (by linarith)⟩,b0,b0',fun y hy => ?_,?_⟩
  · obtain ⟨x,hx,e⟩ := q₀ y hy
    refine ⟨x,hx,fun hh => ?_,fun x' hx' => ?_⟩
    · subst hh
      refine side_of side ((hm.shift hr₀).trans_lt (by linarith)) (b := B x+m x) ?_
        ((moved_iff true q (fun x => B x+m x) x y _).mp e)
      have nx : ‖x‖ < 4*κ := by simpa using hx
      have xr : x ∈ ball (0:Plane) r₀ := mem_ball_zero_iff.mpr (by linarith)
      have a₁ := hB.zeroth xr
      have a₂ := scaled_field_iteratedFDeriv_bound isOpen_ball hm.mem hm.norm (j := 0)
        (by omega) x xr
      rw [norm_iteratedFDeriv_zero,pow_zero,div_one,Real.norm_eq_abs] at a₂
      have k₁ : 4*κ ≤ 1/100 := by nlinarith [mul_nonneg hκ.le hK]
      have a₄ : K*‖x‖^2 ≤ 1/100 := by
        have : ‖x‖^2 ≤ 4*κ := by nlinarith [norm_nonneg x]
        have := mul_le_mul_of_nonneg_left this hK
        nlinarith
      linarith [abs_add_le (B x) (m x)]
    rw [← moved_iff half (shiftOf m) (fun x => B x+m x)]
    constructor
    · intro e'
      exact inj₀ hx' hx (by simp only [q]; rw [e',e])
    · rintro rfl; exact e
  intro v R hR hRδ hεR hv hvn
  let A : Set Plane := {x | R/2 < ‖x‖ ∧ ‖x‖ < 8*R}
  have hA : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  let ρ := R/2
  have hρ : 0 < ρ := by unfold ρ; positivity
  have ρR : R = 2*ρ := by unfold ρ; ring
  let h : Plane → Plane × ℝ := moved half q (fun x => B x+m x+v x)
  have sub₀ (x₀ : Plane) (hx : x₀ ∈ ring false R) : ball x₀ ρ ⊆ A := by
    intro x hx'
    have h₁ := norm_sub_norm_le x₀ x
    have h₂ := norm_sub_norm_le x x₀
    rw [mem_ball,dist_eq_norm] at hx'
    rw [norm_sub_rev] at h₁
    exact ⟨by linarith [hx.1],by linarith [hx.2.1]⟩
  have patch (x₀ : Plane) (hx : x₀ ∈ ring false R) := by
    have m₁ := hv.restrict_open isOpen_ball hA (sub₀ x₀ hx)
    have n := (scaledHolderNorm_restrict_le isOpen_ball hA (sub₀ x₀ hx) hv).trans hvn
    have n' := scaledHolderNorm_radius_le m₁ hρ (le_refl (1:ℝ)) (by linarith : ρ ≤ 1*R)
    rw [one_pow,one_mul] at n'
    exact hp B m v x₀ ρ ε hB hρ (by linarith) hε (by nlinarith) hm
      (by linarith [hx.2.1]) (m₁.change_radius hρ) (by linarith)
  let N : Set Plane := {x | 5*R/8 < ‖x‖ ∧ ‖x‖ < 35*R/8}
  have near (x) (hx : x ∈ N) : ∃ y ∈ ring false R, x ∈ ball y (3*ρ/4) := by
    obtain ⟨y,hy,hd⟩ := ring_near (s := 3*ρ/4) hR (by positivity) (x := x)
      (by linarith [hx.1]) (by linarith [hx.2]) (lt_trans (by positivity) hx.1)
    exact ⟨y,hy,hd⟩
  have big {y : Plane} : ball y (3*ρ/4) ⊆ ball y ρ := ball_subset_ball (by linarith)
  have close (x) (hx : x ∈ N) : ‖(h x).1-x‖ ≤ ρ/40 := by
    obtain ⟨y,hy,hd⟩ := near x hx
    exact ((patch y hy).2.1 x (big hd)).1
  have ballN (x₀) (hx₀ : x₀ ∈ ring false R) : ball x₀ (3*ρ/4) ⊆ N := by
    intro x hx'
    have h₁ := norm_sub_norm_le x₀ x
    have h₂ := norm_sub_norm_le x x₀
    rw [mem_ball,dist_eq_norm] at hx'
    rw [norm_sub_rev] at h₁
    exact ⟨by linarith [hx₀.1],by linarith [hx₀.2.1]⟩
  have pull (x₀ x y : Plane) (d : ‖y-x‖ ≤ ρ/40) (hy : y ∈ ball x₀ (ρ/4)) :
      x ∈ ball x₀ (3*ρ/4) := by
    have h₂ := dist_triangle x y x₀
    rw [dist_comm x y,dist_eq_norm y x] at h₂
    rw [mem_ball] at hy ⊢; linarith
  have inj (x₀) (hx₀ : x₀ ∈ ring false R) (x) (hx : x ∈ N) (x') (hx' : x' ∈ N)
      (e : (h x).1 = (h x').1) (m : (h x).1 ∈ ball x₀ (ρ/4)) : x = x' :=
    contraction_injOn (h := fun x => (h x).1) (patch x₀ hx₀).2.2.1
      (big (pull x₀ x _ (close x hx) m)) (big (pull x₀ x' _ (close x' hx') (e ▸ m))) e
  have sub (y) (hy : y ∈ ring half R) : y ∈ ring false R := ⟨hy.1,hy.2.1,by simp⟩
  have bandN {x} (hx : x ∈ band half R) : x ∈ N := ⟨hx.1,hx.2.1⟩
  classical
  let w : Plane → ℝ := fun y => if e : ∃ x ∈ N, (h x).1 = y then (h e.choose).2-B' y-v y else 0
  have val (x₀) (hx₀ : x₀ ∈ ring false R) (y) (hy : y ∈ ball x₀ (ρ/4)) (x) (hx : x ∈ N)
      (e : (h x).1 = y) : w y = (h x).2-B' y-v y := by
    have ex : ∃ x ∈ N, (h x).1 = y := ⟨x,hx,e⟩
    simp only [w,dite_eq_left ex]
    rw [inj x₀ hx₀ ex.choose ex.choose_spec.1 x hx (ex.choose_spec.2.trans e.symm)
      (by rw [ex.choose_spec.2]; exact hy)]
  -- the local middle graph is `B'`
  have same (x₀) (hx₀ : x₀ ∈ ring false R) (y) (hy : y ∈ ball x₀ (ρ/4)) (c : ℝ)
      (hc : ∃ x ∈ ball x₀ ρ, moved half q (fun x => B x+m x) x = (y,c)) : c = B' y := by
    obtain ⟨x,hx,e⟩ := hc
    have xA := sub₀ x₀ hx₀ hx
    have yA := sub₀ x₀ hx₀ (ball_subset_ball (by linarith) hy)
    obtain ⟨x',hx',e'⟩ := q₀ y (mem_ball_zero_iff.mpr (by linarith [yA.2]))
    have : x = x' := inj₀ (mem_ball_zero_iff.mpr (by linarith [xA.2])) hx' (by
      simp only [q] at e ⊢; rw [e,e'])
    subst this
    have := e.symm.trans e'
    exact congrArg Prod.snd this
  have loc (x₀) (hx₀ : x₀ ∈ ring half R) : MemScaledHolder (ball x₀ (ρ/4)) (k+1) α ρ w ∧
      scaledHolderNorm (ball x₀ (ρ/4)) (k+1) α ρ w ≤ C₁*ε^2 := by
    obtain ⟨_,p₂,_,_,b,w₀,_,⟨m₁,n₁⟩,q₁⟩ := patch x₀ (sub x₀ hx₀)
    have e : EqOn w₀ w (ball x₀ (ρ/4)) := by
      intro y hy
      obtain ⟨hb,x,hx,ex⟩ := q₁ y hy
      have eb := same x₀ (sub x₀ hx₀) y hy _ hb
      change h x = _ at ex
      have cx := (p₂ x hx).1
      change ‖(h x).1-x‖ ≤ _ at cx
      rw [ex] at cx
      rw [val x₀ (sub x₀ hx₀) y hy x (ballN x₀ (sub x₀ hx₀) (pull x₀ x y cx hy)) (by rw [ex]),ex,eb]
      ring
    exact ⟨m₁.congr e,norm_congr e n₁⟩
  have ε2 : 0 ≤ C₁*ε^2 := by positivity
  constructor
  · -- the horizontal motion
    have H0 : 0 ≤ C₁*(ε*ρ^2+ε^2) := by positivity
    obtain ⟨mh,nh⟩ := scaledHolder_local_to_global (band_unique half R) (k := k+1)
      (u := fun x => (h x).1-x) ha ha1 hρ (by positivity : 0 ≤ 3*(C₁*(ε*ρ^2+ε^2)))
      (fun x hx => by
        obtain ⟨y,hy,hd⟩ := near x (bandN hx)
        have s : ball x (ρ/4) ⊆ ball y ρ := fun z hz => by
          have := dist_triangle z x y
          rw [mem_ball] at hd hz ⊢; linarith
        obtain ⟨m₁,n₁⟩ := (patch y hy).1
        have o := scaledHolder_open_lower (convex_ball _ _) isOpen_ball m₁ (by omega : k+1 ≤ k+3)
          ball_diam
        exact ⟨o.1.restrict_open isOpen_ball isOpen_ball s,
          (scaledHolderNorm_restrict_le isOpen_ball isOpen_ball s o.1).trans (o.2.trans (by gcongr))⟩)
    have nh' := scaledHolderNorm_radius_le mh hR (by norm_num : (1:ℝ) ≤ 2) (by linarith : R ≤ 2*ρ)
    refine ⟨mh.change_radius hR,(order_constant hk (by positivity) nh' nh).trans ?_⟩
    have t : ε*ρ^2+ε^2 ≤ ε*R+ε^2 := by
      have : ρ^2 ≤ R := by nlinarith
      nlinarith
    have t₁ := mul_le_mul_of_nonneg_left t hC₁
    have t₂ : 0 ≤ ε*R+ε^2 := by positivity
    nlinarith [mul_nonneg hC₀ t₂]
  obtain ⟨mw,nw⟩ := scaledHolder_local_to_global (ring_unique half hR) ha ha1 hρ ε2 loc
  have nw' := scaledHolderNorm_radius_le mw hR (by norm_num : (1:ℝ) ≤ 2) (by linarith : R ≤ 2*ρ)
  refine ⟨w,⟨mw.change_radius hR,?_⟩,?_⟩
  · have : 0 ≤ C₀*ε^2 := by positivity
    linarith [order_constant hk ε2 nw' nw]
  intro y hy
  have y0 : y ∈ ball y (ρ/4) := mem_ball_self (by positivity)
  obtain ⟨_,p₂,_,_,b,w₀,_,_,q₁⟩ := patch y (sub y hy)
  obtain ⟨_,x,hx,ex⟩ := q₁ y y0
  change h x = _ at ex
  have cx := (p₂ x hx).1
  change ‖(h x).1-x‖ ≤ _ at cx
  rw [ex] at cx
  have xN := ballN y (sub y hy) (pull y x y cx y0)
  have ew := val y (sub y hy) y y0 x xN (by rw [ex])
  have exact : h x = (y,B' y+v y+w y) := by
    refine Prod.ext (by rw [ex]) ?_
    change (h x).2 = B' y+v y+w y
    rw [ew]; ring
  have big (hh : half = true) : (0 ≤ y.ofLp 0 ↔ 0 ≤ x.ofLp 0) ∧ (y.ofLp 0 = 0 ↔ x.ofLp 0 = 0) := by
    subst hh
    have T := (moved_iff true q (fun x => B x+m x+v x) x y _).mp exact
    have small : ‖x‖+|B x+m x+v x| ≤ 1/2 := by
      have xr : x ∈ ball (0:Plane) r₀ := mem_ball_zero_iff.mpr (by linarith [xN.2])
      have a₁ := hB.zeroth xr
      have a₂ := scaled_field_iteratedFDeriv_bound isOpen_ball hm.mem hm.norm (j := 0)
        (by omega) x xr
      have a₃ := scaled_field_iteratedFDeriv_bound hA hv hvn (j := 0) (by omega) x
        ⟨by linarith [xN.1],by linarith [xN.2]⟩
      rw [norm_iteratedFDeriv_zero,pow_zero,div_one,Real.norm_eq_abs] at a₂ a₃
      have a₄ : K*‖x‖^2 ≤ 1/100 := by
        have : ‖x‖^2 ≤ δ := by nlinarith [norm_nonneg x,xN.2]
        have := mul_le_mul_of_nonneg_left this hK
        nlinarith [mul_nonneg hδ.le hC₁]
      have a₆ := abs_add_le (B x+m x) (v x)
      have a₇ := abs_add_le (B x) (m x)
      linarith [xN.2]
    exact side_of side ((hm.shift hr₀).trans_lt (by linarith)) small T
  refine ⟨x,⟨xN.1,xN.2,fun hh => ?_⟩,fun hh => (big hh).2.symm,fun x' hx' => ?_⟩
  · exact (big hh).1.mp (hy.2.2 hh)
  · rw [← moved_iff half (shiftOf m) (fun x => B x+m x+v x)]
    change h x' = _ ↔ _
    constructor
    · intro e
      exact inj y (sub y hy) x' (bandN hx') x xN (by rw [e,ex]) (by rw [e]; exact y0)
    · rintro rfl; exact exact


theorem _root_.SteklovLean.Realization.Finite.AuxGraph.BaseJets.restrict {n : ℕ} {K r r₀ : ℝ} {B : Plane → ℝ}
    (h : BaseJets n K r₀ B) (hr : r ≤ r₀) : BaseJets n K r B :=
  ⟨h.smooth.mono (ball_subset_ball hr),fun j hj x hx => h.bound j hj x (ball_subset_ball hr hx),
    h.value,h.slope⟩

/-- The displacement of the centre and its slope, for `m` given on the disc or on the half disc. -/
def shiftIn (half : Bool) (r₀ : ℝ) (m : Plane → ℝ) : Shift :=
  (m 0,gradL (fderivWithin ℝ m (disc half r₀) 0))

/-- Extension of a displacement across the edge in `C^{k+3,α}`. -/
theorem disc_extension_order (k : ℕ) (hk : k ≤ 3) {α r : ℝ} (ha : 0 < α) (ha1 : α < 1) (hr : 0 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : Plane → ℝ) (ε : ℝ), MemScaledHolder (disc true r) (k+3) α 1 m →
      scaledHolderNorm (disc true r) (k+3) α 1 m ≤ ε →
      MemScaledHolder (ball 0 (r/2)) (k+3) α 1 (AuxGraph.extend m) ∧
        scaledHolderNorm (ball 0 (r/2)) (k+3) α 1 (AuxGraph.extend m) ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := extension_on (k+3) (by omega) ha ha1
  let R := min 1 r
  have hR : 0 < R := lt_min one_pos hr
  have R1 : R ≤ 1 := min_le_left _ _
  have Rr : R ≤ r := min_le_right _ _
  have iR : 1 ≤ 1/R := by rw [le_div_iff₀ hR]; linarith
  refine ⟨(1/R)^(k+3+1)*C,one_le_mul_of_one_le_of_one_le (one_le_pow₀ iR) hC,?_⟩
  intro m ε hm hn
  have n₁ := scaledHolderNorm_radius_le hm hR (le_refl (1:ℝ)) (by linarith : R ≤ 1*1)
  rw [one_pow,one_mul] at n₁
  obtain ⟨m₂,n₂⟩ := h (A := ball (0:Plane) (r/2)) m R ε (disc_unique true r) isOpen_ball
    (fun x₀ hx₀ x hx => by
      have h₁ := norm_sub_norm_le x x₀
      have h₂ : ‖x-x₀‖ < R/2/4 := by rw [← dist_eq_norm]; exact hx
      have h₃ : ‖x₀‖ < r/2 := by simpa using hx₀
      refine ⟨fun h => ⟨by linarith,fun _ => h⟩,fun h j => ?_⟩
      obtain ⟨n₁,n₂⟩ := contract_norm j x
      refine ⟨by linarith,fun _ => ?_⟩
      rw [contract_zero]
      nlinarith [(lam_bounds j).1]) (hm.change_radius hR) (n₁.trans hn)
  have n₃ := scaledHolderNorm_radius_le m₂ one_pos iR (by field_simp; exact le_refl _)
  refine ⟨m₂.change_radius one_pos,n₃.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left n₂ (by positivity)

/-- A displacement given up to the edge is the restriction of a displacement on a ball. -/
theorem extend_disc_order (k : ℕ) (hk : k ≤ 3) (half : Bool) {α r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hr₀ : 0 < r₀) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (m : Plane → ℝ) (ε : ℝ), MemScaledHolder (disc half r₀) (k+3) α 1 m →
      scaledHolderNorm (disc half r₀) (k+3) α 1 m ≤ ε →
      (half = true → fderivWithin ℝ m (disc half r₀) 0 (EuclideanSpace.single 0 1) = 0) →
      ∃ m' : Plane → ℝ, SmallOrder k α (r₀/2) (L*ε) half m' ∧ shiftOf m' = shiftIn half r₀ m ∧
        ∀ x : Plane, (half = true → 0 ≤ x.ofLp 0) → m' x = m x := by
  have o0 : (0:Plane) ∈ disc half r₀ := ⟨by simpa using hr₀,fun _ => by simp⟩
  -- the shift of an extension
  have key (m m' : Plane → ℝ) (hd : DifferentiableAt ℝ m' 0)
      (e : ∀ x : Plane, (half = true → 0 ≤ x.ofLp 0) → m' x = m x) :
      shiftOf m' = shiftIn half r₀ m := by
    have h₁ : fderivWithin ℝ m (disc half r₀) 0 = fderiv ℝ m' 0 := by
      rw [← hd.fderivWithin (disc_unique half r₀ 0 o0)]
      exact fderivWithin_congr (fun x hx => (e x hx.2).symm) (e 0 o0.2).symm
    refine Prod.ext (e 0 o0.2) ?_
    change grad m' 0 = gradL _
    rw [h₁]; rfl
  have edge (m m' : Plane → ℝ) (e : shiftOf m' = shiftIn half r₀ m) (h : half = true)
      (z : fderivWithin ℝ m (disc half r₀) 0 (EuclideanSpace.single 0 1) = 0) :
      (grad m' 0).ofLp 0 = 0 := by
    have e₂ : grad m' 0 = gradL (fderivWithin ℝ m (disc half r₀) 0) := congrArg Prod.snd e
    have e₃ : fderivWithin ℝ m (disc half r₀) 0 = innerSL ℝ (grad m' 0) := by
      rw [e₂]; exact ((InnerProductSpace.toDual ℝ Plane).apply_symm_apply _).symm
    rw [e₃] at z
    simpa [EuclideanSpace.inner_single_right] using z
  have b0 : ball (0:Plane) (r₀/2) ∈ 𝓝 0 := ball_mem_nhds _ (by positivity)
  cases half
  · refine ⟨1,le_rfl,fun m ε hm hn _ => ⟨m,?_,?_,fun _ _ => rfl⟩⟩
    · have eq : disc false r₀ = ball (0:Plane) r₀ := by ext; simp [disc]
      rw [eq] at hm hn
      have sub : ball (0:Plane) (r₀/2) ⊆ ball 0 r₀ := ball_subset_ball (by linarith)
      exact ⟨hm.restrict_open isOpen_ball isOpen_ball sub,by
        rw [one_mul]; exact (scaledHolderNorm_restrict_le isOpen_ball isOpen_ball sub hm).trans hn,
        by simp⟩
    · have eq : disc false r₀ = ball (0:Plane) r₀ := by ext; simp [disc]
      refine key m m ?_ fun _ _ => rfl
      rw [eq] at hm
      exact (hm.2.2.2.1.contDiffAt (ball_mem_nhds _ hr₀)).differentiableAt (by norm_num)
  · obtain ⟨L,hL,h⟩ := disc_extension_order k hk ha ha1 hr₀
    refine ⟨L,hL,fun m ε hm hn hz => ?_⟩
    obtain ⟨m₁,n₁⟩ := h m ε hm hn
    have e (x : Plane) (hx : true = true → 0 ≤ x.ofLp 0) : extend m x = m x :=
      extend_right m (hx rfl)
    have k := key m (extend m) ((m₁.2.2.2.1.contDiffAt b0).differentiableAt (by norm_num)) e
    exact ⟨extend m,⟨m₁,n₁,fun _ => edge m _ k rfl (hz rfl)⟩,k,e⟩


/-- A scalar given up to the edge is the restriction of a scalar on the annulus. -/
theorem extend_domain_order (k : ℕ) (hk : k ≤ 3) (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (v : Plane → ℝ) (R ε : ℝ), MemScaledHolder (domain half R) (k+3) α R v →
      scaledHolderNorm (domain half R) (k+3) α R v ≤ ε → ∃ v' : Plane → ℝ,
        MemScaledHolder {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} (k+3) α R v' ∧
        scaledHolderNorm {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} (k+3) α R v' ≤ L*ε ∧
        ∀ x : Plane, (half = true → 0 ≤ x.ofLp 0) → v' x = v x := by
  cases half
  · refine ⟨1,le_rfl,fun v R ε hv hn => ⟨v,?_,?_,fun _ _ => rfl⟩⟩
    all_goals
      have hR := hv.2.2.1
      have hA : IsOpen {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} :=
        (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have hD : IsOpen (domain false R) := by
        have : domain false R = {x : Plane | R/8 < ‖x‖ ∧ ‖x‖ < 16*R} := by ext; simp [domain]
        rw [this]
        exact (isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)
      have sub : {x : Plane | R/2 < ‖x‖ ∧ ‖x‖ < 8*R} ⊆ domain false R := fun x hx =>
        ⟨by linarith [hx.1],by linarith [hx.2],by simp⟩
    · exact hv.restrict_open hA hD sub
    · rw [one_mul]; exact (scaledHolderNorm_restrict_le hA hD sub hv).trans hn
  · obtain ⟨L,hL,h⟩ := extension_order (k+3) (by omega) ha ha1
    refine ⟨L,hL,fun v R ε hv hn => ?_⟩
    obtain ⟨a,b⟩ := h v R ε hv hn
    exact ⟨extend v,a,b,fun x hx => extend_right v (hx rfl)⟩


/-- **Recentering.** Let `B` be a smooth graph with `B(0)=0`, `DB(0)=0` and let `m` have `C^{6,α}`
norm at most `ε` on a disc, or on a half disc up to the edge with `m_x(0)=0` at a half centre. The
recentered graph of `B+m` is near the origin the graph of `B'` with `B'(0)=0`, `DB'(0)=0`. If `v` has
scaled `C^{6,α}` norm at most `ε` on the annulus, or on the half annulus up to the edge, with
`ε ≤ δ R`, then the recentering changes the horizontal coordinates of `B+m+v` by at most `C(εR+ε²)`,
and over the new horizontal coordinates the recentered graph is the graph of `B'+v+w` with `w` of
size at most `C ε²`. Since `v` is arbitrary, the statement applies to `v` and to `-v`. -/
theorem recentering_order (k : ℕ) (hk : k ≤ 3) (half : Bool) {α K r₀ : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 ≤ K)
    (hr₀ : 0 < r₀) :
    ∃ κ δ C : ℝ, 0 < κ ∧ 0 < δ ∧ δ ≤ κ/16 ∧ 0 ≤ C ∧ ∀ (B m : Plane → ℝ) (ε : ℝ), BaseJets (k+5) K r₀ B →
      0 < ε → ε ≤ δ → MemScaledHolder (disc half r₀) (k+3) α 1 m →
      scaledHolderNorm (disc half r₀) (k+3) α 1 m ≤ ε →
      (half = true → fderivWithin ℝ m (disc half r₀) 0 (EuclideanSpace.single 0 1) = 0) →
      ∃ B' : Plane → ℝ,
        (MemScaledHolder (ball 0 κ) (k+2) α 1 B' ∧ scaledHolderNorm (ball 0 κ) (k+2) α 1 B' ≤ C) ∧
        B' 0 = 0 ∧ fderiv ℝ B' 0 = 0 ∧
        (∀ y ∈ disc half κ, ∃ x ∈ disc half (4*κ), (half = true → (y.ofLp 0 = 0 ↔ x.ofLp 0 = 0)) ∧
          ∀ x' ∈ disc half (4*κ),
            recenter half (shiftIn half r₀ m) (emb x' (B x'+m x')) = emb y (B' y) ↔ x' = x) ∧
        ∀ (v : Plane → ℝ) (R : ℝ), 0 < R → R ≤ δ → ε ≤ δ*R →
          MemScaledHolder (domain half R) (k+3) α R v → scaledHolderNorm (domain half R) (k+3) α R v ≤ ε →
          OnRingOrder k half α C R ε (shiftIn half r₀ m) (fun x => B x+m x) B' v := by
  obtain ⟨κ,δ,C,hκ,hδ,hδκ,hC,h⟩ := recenter_annulus_order k hk half ha ha1 hK (show 0 < r₀/2 by positivity)
  obtain ⟨L₁,hL₁,hm'⟩ := extend_disc_order k hk half ha ha1 hr₀
  obtain ⟨L₂,hL₂,hv'⟩ := extend_domain_order k hk half ha ha1
  let L := L₁*L₂
  have L1 : L₁ ≤ L := le_mul_of_one_le_right (by linarith) hL₂
  have L2 : L₂ ≤ L := le_mul_of_one_le_left (by linarith) hL₁
  have hL : 1 ≤ L := hL₁.trans L1
  have L0 : 0 < L := by linarith
  have dL : δ/L ≤ δ := div_le_self hδ.le hL
  have LL : 1 ≤ L^2 := one_le_pow₀ hL
  refine ⟨κ,δ/L,C*L^2,hκ,by positivity,dL.trans hδκ,by positivity,?_⟩
  intro B m ε hB hε hεδ hm hn hz
  obtain ⟨m',⟨s₁,s₂,s₃⟩,sq,em⟩ := hm' m ε hm hn hz
  obtain ⟨B',b₁,b₂,b₃,b₄,q⟩ := h B m' (L*ε) (hB.restrict (by linarith)) (by positivity) (by
    calc L*ε ≤ L*(δ/L) := mul_le_mul_of_nonneg_left hεδ L0.le
      _ = δ := by field_simp) ⟨s₁,s₂.trans (mul_le_mul_of_nonneg_right L1 hε.le),s₃⟩
  rw [sq] at b₄ q
  refine ⟨B',⟨b₁.1,b₁.2.trans (le_mul_of_one_le_right hC LL)⟩,b₂,b₃,fun y hy => ?_,
    fun v R hR hRδ hεR hv hvn => ?_⟩
  · obtain ⟨x,hx,sd,un⟩ := b₄ y (mem_ball_zero_iff.mpr hy.1)
    refine ⟨x,⟨mem_ball_zero_iff.mp hx,fun hh => (sd hh).1.mp (hy.2 hh)⟩,fun hh => (sd hh).2,
      fun x' hx' => ?_⟩
    have := un x' (mem_ball_zero_iff.mpr hx'.1)
    rwa [em x' hx'.2] at this
  obtain ⟨v',v₁,v₂,ev⟩ := hv' v R ε hv hvn
  obtain ⟨⟨h₁,h₂⟩,w,⟨w₁,w₂⟩,r⟩ := q v' R hR (hRδ.trans dL) (by
    calc L*ε ≤ L*(δ/L*R) := mul_le_mul_of_nonneg_left hεR L0.le
      _ = δ*R := by field_simp) v₁ (v₂.trans (mul_le_mul_of_nonneg_right L2 hε.le))
  have e : EqOn (fun x => (moved half (shiftIn half r₀ m) (fun x => B x+m' x+v' x) x).1-x)
      (fun x => (moved half (shiftIn half r₀ m) (fun x => B x+m x+v x) x).1-x) (band half R) := by
    intro x hx
    simp only [moved,em x hx.2.2,ev x hx.2.2]
  refine ⟨⟨h₁.congr e,(norm_congr e h₂).trans ?_⟩,w,⟨w₁,w₂.trans (le_of_eq (by ring))⟩,
    fun y hy => ?_⟩
  · have : L*ε*R+(L*ε)^2 ≤ L^2*(ε*R+ε^2) := by
      have : 0 ≤ ε*R := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith) this]
    calc _ ≤ C*(L^2*(ε*R+ε^2)) := mul_le_mul_of_nonneg_left this hC
      _ = _ := by ring
  · obtain ⟨x,hx,a₁,a₂⟩ := r y hy
    refine ⟨x,hx,a₁,fun x' hx' => ?_⟩
    have := a₂ x' hx'
    simp only [em x' hx'.2.2,ev x' hx'.2.2,ev y hy.2.2] at this
    exact this


end SteklovLean.Realization.Finite.Recenter

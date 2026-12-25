module

public import SteklovLean.Realization.Assembly.SmoothPatch
public import SteklovLean.Realization.Assembly.SurfaceInterior
public import SteklovLean.Realization.Finite.BoundaryAngle

/-! Namespaces which are opened below and have no declaration in this slice. -/
namespace SteklovLean.Realization.Flux.EndDecay
end SteklovLean.Realization.Flux.EndDecay

@[expose] public section

/-! # Existence of smooth patches

Every point of a closed exterior surface with free boundary, whose charts are smooth, has a smooth patch. At a point of the sphere the
first coordinate is `‖Φ z‖² - 1`; its differential does not vanish because the surface meets the sphere orthogonally. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Flux.EndDecay

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The first unit vector of the coordinate plane. -/
def firstUnit : E2 := EuclideanSpace.single 0 1


/-- The domain of a chart contains all nearby points of its closure. -/
theorem chart_closed {M : Set E3} (cl : IsClosed M) {Φ : Plane → E3} {D : Set Plane} {y : Plane} (h : surfaceChart M Φ D y) :
    ∀ᶠ z in 𝓝 y, z ∈ closure D → z ∈ D := by
  obtain ⟨Y,-,hY⟩ := immersion_local_parameters (n := 2) (by norm_num) h.smooth h.inj
  have ev : ∀ᶠ Z in 𝓝 (Φ y), Z ∈ M → Y Z ∈ D := by
    refine eventually_nhdsWithin_iff.mp ?_
    rw [← h.nhds]
    change ∀ᶠ z in 𝓝[D] y, Y (Φ z) ∈ D
    filter_upwards [hY.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z h₁ h₂
    rwa [h₁]
  have mM : ∀ᶠ z in 𝓝 y, z ∈ D → Φ z ∈ M :=
    eventually_nhdsWithin_iff.mp ((show Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) from h.nhds.le).eventually self_mem_nhdsWithin)
  filter_upwards [hY,h.smooth.continuousAt.eventually ev,mM.eventually_nhds,h.smooth.eventually (by simp)] with z h₁ h₂ h₃ h₄ hz
  have ne : NeBot (𝓝[D] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have m : Φ z ∈ M := cl.mem_of_tendsto (h₄.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_iff.mpr h₃)
  have := h₂ m
  rwa [h₁] at this

/-- **The domain of a chart at a point of the sphere** is, near the point, the set `1 ≤ ‖Φ z‖`. -/
theorem chart_halfplane {M : Set E3} {b : ℕ} (hM : surfaceWithRim M b) (cl : IsClosed M) (ext : M ⊆ {X | 1 ≤ ‖X‖})
    {Φ : Plane → E3} {D : Set Plane} {y : Plane} (h : surfaceChart M Φ D y)
    {T : Plane → E2} {U : Set Plane} (hU : IsOpen U) (hy : y ∈ U) (hT : ContDiffOn ℝ ∞ T U) {L : Plane ≃L[ℝ] E2}
    (hL : fderiv ℝ T y = L) (T₀ : ∀ z, T z 0 = ‖Φ z‖^2-1) : ∀ᶠ z in 𝓝 y, z ∈ D ↔ 0 ≤ T z 0 := by
  obtain ⟨S,s₀,s₁,s₂,s₃⟩ := smooth_local_inverse hU hT hy hL
  have tS : Tendsto S (𝓝 (T y)) (𝓝 y) := by
    have := s₃.self_of_nhds.continuousAt.tendsto
    rwa [s₀] at this
  have mM : ∀ᶠ z in 𝓝 y, z ∈ D → 0 ≤ T z 0 := by
    have : ∀ᶠ z in 𝓝 y, z ∈ D → Φ z ∈ M :=
      eventually_nhdsWithin_iff.mp ((show Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) from h.nhds.le).eventually self_mem_nhdsWithin)
    filter_upwards [this] with z hz m
    have : 1 ≤ ‖Φ z‖ := ext (hz m)
    rw [T₀]
    nlinarith
  have off : ∀ᶠ z in 𝓝 y, z ∈ D → 0 < T z 0 → z ∈ interior D := by
    filter_upwards [eventually_nhdsWithin_iff.mp h.near] with z hz m p
    refine chart_interior hM (hz m) fun e => ?_
    rw [T₀,e] at p
    norm_num at p
  obtain ⟨ε,hε,hB⟩ := Metric.eventually_nhds_iff_ball.mp ((s₂.and s₃).and (tS.eventually (mM.and (off.and (chart_closed cl h)))))
  let B := ball (T y) ε
  have cS : ContinuousOn S B := fun x hx => (hB x hx).1.2.continuousAt.continuousWithinAt
  have pos (x : E2) (δ : ℝ) : (x+δ • firstUnit) 0 = x 0+δ := by simp [firstUnit]
  have line (x : E2) : Tendsto (fun δ : ℝ => x+δ • firstUnit) (𝓝 0) (𝓝 x) := by
    have : Continuous fun δ : ℝ => x+δ • firstUnit := by fun_prop
    simpa using this.tendsto 0
  have c₀ : Continuous fun x : E2 => x 0 := by fun_prop
  let V : Set E2 := B ∩ {x | 0 < x 0}
  let u : Set E2 := (B ∩ S ⁻¹' interior D) ∩ {x | 0 < x 0}
  have ou : IsOpen u := (cS.isOpen_inter_preimage isOpen_ball isOpen_interior).inter (isOpen_lt continuous_const c₀)
  have cD (x) (hx : x ∈ B) (A : Set E2) (hA : A ⊆ u) (m : x ∈ closure A) : S x ∈ D := by
    refine (hB x hx).2.2.2 ?_
    have ne : NeBot (𝓝[A] x) := mem_closure_iff_nhdsWithin_neBot.mp m
    exact mem_closure_of_tendsto ((hB x hx).1.2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun a ha => interior_subset (hA ha).1.2)
  have conv : Convex ℝ V := by
    refine (convex_ball _ _).inter ?_
    exact convex_halfSpace_gt (f := fun x : E2 => x 0) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0
  have some : (V ∩ u).Nonempty := by
    have m := h.closure_mem
    have near : {z | T z ∈ B ∧ S (T z) = z} ∈ 𝓝 y :=
      Eventually.and ((hT.contDiffAt (hU.mem_nhds hy)).continuousAt.eventually (ball_mem_nhds _ hε)) s₁
    obtain ⟨w,⟨w₁,w₂⟩,w₃⟩ := mem_closure_iff_nhds.mp m _ near
    have w₀ : 0 < T w 0 := by
      refine (((hB _ w₁).2.1 (by rw [w₂]; exact interior_subset w₃)).lt_or_eq).elim (fun h => by rwa [w₂] at h) fun e => ?_
      exfalso
      rw [w₂] at e
      have a : ∀ᶠ x in 𝓝 (T w), x ∈ B ∧ S x ∈ interior D := by
        refine Eventually.and (isOpen_ball.mem_nhds w₁) ?_
        have := (hB _ w₁).1.2.continuousAt.tendsto
        rw [w₂] at this
        exact this.eventually (isOpen_interior.mem_nhds w₃)
      obtain ⟨δ,hδ,h'⟩ := Metric.eventually_nhds_iff_ball.mp ((line (T w)).eventually a)
      have b := h' (-(δ/2)) (by rw [mem_ball_zero_iff,norm_neg,Real.norm_of_nonneg (by positivity)]; linarith)
      have c := (hB _ b.1).2.1 (interior_subset b.2)
      rw [(hB _ b.1).1.1,pos,← e] at c
      linarith
    exact ⟨T w,⟨w₁,w₀⟩,⟨w₁,by change S (T w) ∈ interior D; rw [w₂]; exact w₃⟩,w₀⟩
  have all : V ⊆ u := by
    refine conv.isPreconnected.subset_of_closure_inter_subset ou some fun x hx => ?_
    have d := cD x hx.2.1 u subset_rfl hx.1
    refine ⟨⟨hx.2.1,(hB x hx.2.1).2.2.1 d ?_⟩,hx.2.2⟩
    rw [(hB x hx.2.1).1.1]
    exact hx.2.2
  filter_upwards [mM,s₁,(hT.contDiffAt (hU.mem_nhds hy)).continuousAt.eventually (ball_mem_nhds _ hε)] with z h₁ h₂ h₃
  refine ⟨h₁,fun p => ?_⟩
  rw [← h₂]
  refine cD (T z) h₃ V all ?_
  refine mem_closure_of_tendsto ((line (T z)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  have inB : ∀ᶠ δ : ℝ in 𝓝 0, T z+δ • firstUnit ∈ B := (line (T z)).eventually (isOpen_ball.mem_nhds h₃)
  filter_upwards [inB.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with δ a b
  refine ⟨a,?_⟩
  change 0 < (T z+δ • firstUnit) 0
  rw [pos]
  exact add_pos_of_nonneg_of_pos p b

/-- A differentiable map to the coordinate plane with independent components has an invertible derivative. -/
theorem plane_equiv (A : Plane →L[ℝ] E2) (h : ∀ v, A v 0 = 0 → A v 1 = 0 → v = 0) : ∃ L : Plane ≃L[ℝ] E2, A = L := by
  have inj : Injective A.toLinearMap := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv => h v ?_ ?_
    · change (A.toLinearMap v) 0 = 0; rw [hv]; rfl
    · change (A.toLinearMap v) 1 = 0; rw [hv]; rfl
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap inj (by simp)).toContinuousLinearEquiv,?_⟩
  exact ContinuousLinearMap.ext fun v => rfl

/-- **Existence of patches.** -/
theorem exists_patch {M : Set E3} {b : ℕ} (hM : surfaceWithRim M b) (cl : IsClosed M) (ext : M ⊆ {X | 1 ≤ ‖X‖})
    (fb : freeBoundary M) {Φ : Plane → E3} {D : Set Plane} {y : Plane} (h : smoothChart M Φ D y) :
    Nonempty (SmoothPatch M (Φ y)) := by
  obtain ⟨hc,U,oU,yU,cΦ⟩ := h
  have dΦ : HasFDerivAt Φ (fderiv ℝ Φ y) y := (hc.smooth.differentiableAt (by simp)).hasFDerivAt
  by_cases sph : ‖Φ y‖ = 1
  · let p := ⟪Φ y,fderiv ℝ Φ y (1,0)⟫
    let q := ⟪Φ y,fderiv ℝ Φ y (0,1)⟫
    have split (v : Plane) : ⟪Φ y,fderiv ℝ Φ y v⟫ = p*v.1+q*v.2 := by
      have : v = v.1 • ((1,0) : Plane)+v.2 • ((0,1) : Plane) := by ext <;> simp
      conv_lhs => rw [this,map_add,map_smul,map_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right]
      ring
    have pq : p^2+q^2 ≠ 0 := by
      intro e
      have p₀ : p = 0 := by nlinarith [sq_nonneg p,sq_nonneg q]
      have q₀ : q = 0 := by nlinarith [sq_nonneg p,sq_nonneg q]
      have n := fb _ (SteklovLean.Realization.Flux.chart_point hc) sph _ (hc.normal fun v => by rw [split,p₀,q₀]; ring)
      rw [real_inner_self_eq_norm_sq,sph] at n
      norm_num at n
    let T : Plane → E2 := fun z => WithLp.toLp 2 ![‖Φ z‖^2-1,-q*z.1+p*z.2]
    have cT : ContDiffOn ℝ ∞ T U := by
      refine contDiffOn_euclidean.mpr fun i => ?_
      fin_cases i
      · exact (cΦ.norm_sq ℝ).sub contDiffOn_const
      · exact (by fun_prop : ContDiff ℝ ∞ fun z : Plane => -q*z.1+p*z.2).contDiffOn
    have dT : HasFDerivAt T (fderiv ℝ T y) y := ((cT.contDiffAt (oU.mem_nhds yU)).differentiableAt (by simp)).hasFDerivAt
    have comp (i : Fin 2) : HasFDerivAt (fun z => T z i) ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).comp (fderiv ℝ T y)) y :=
      (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt.comp y dT
    obtain ⟨L,hL⟩ := plane_equiv (fderiv ℝ T y) fun v h₀ h₁ => by
      have a := congrArg (fun A : Plane →L[ℝ] ℝ => A v) ((comp 0).unique (dΦ.norm_sq.sub_const 1))
      have b := congrArg (fun A : Plane →L[ℝ] ℝ => A v) ((comp 1).unique
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)).const_mul (-q)).add
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)).const_mul p)))
      change (fderiv ℝ T y v) 0 = 2 • ⟪Φ y,fderiv ℝ Φ y v⟫ at a
      change (fderiv ℝ T y v) 1 = -q*v.1+p*v.2 at b
      rw [h₀,split,two_nsmul] at a
      rw [h₁] at b
      have e₁ : (p^2+q^2)*v.1 = 0 := by linear_combination -p/2*a+q*b
      have e₂ : (p^2+q^2)*v.2 = 0 := by linear_combination -q/2*a-p*b
      exact Prod.ext ((mul_eq_zero.mp e₁).resolve_left pq) ((mul_eq_zero.mp e₂).resolve_left pq)
    refine patch_of_coordinates ⟨hc,U,oU,yU,cΦ⟩ oU yU cT hL (chart_halfplane hM cl ext hc oU yU cT hL fun z => rfl) ?_
    refine Eventually.of_forall fun z _ => ?_
    change ‖Φ z‖^2-1 = 0 ↔ _
    constructor
    · intro e
      nlinarith [norm_nonneg (Φ z)]
    · intro e
      rw [e]
      norm_num
  · let T : Plane → E2 := fun z => WithLp.toLp 2 ![z.1-y.1+1,z.2]
    have cT : ContDiffOn ℝ ∞ T U := by
      refine contDiffOn_euclidean.mpr fun i => ?_
      fin_cases i
      · exact (by fun_prop : ContDiff ℝ ∞ fun z : Plane => z.1-y.1+1).contDiffOn
      · exact (by fun_prop : ContDiff ℝ ∞ fun z : Plane => z.2).contDiffOn
    have dT : HasFDerivAt T (fderiv ℝ T y) y := ((cT.contDiffAt (oU.mem_nhds yU)).differentiableAt (by simp)).hasFDerivAt
    have comp (i : Fin 2) : HasFDerivAt (fun z => T z i) ((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).comp (fderiv ℝ T y)) y :=
      (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt.comp y dT
    obtain ⟨L,hL⟩ := plane_equiv (fderiv ℝ T y) fun v h₀ h₁ => by
      have a := congrArg (fun A : Plane →L[ℝ] ℝ => A v) ((comp 0).unique
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := y)).sub_const y.1).add_const 1))
      have b := congrArg (fun A : Plane →L[ℝ] ℝ => A v) ((comp 1).unique ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := y)))
      change (fderiv ℝ T y v) 0 = v.1 at a
      change (fderiv ℝ T y v) 1 = v.2 at b
      exact Prod.ext (a.symm.trans h₀) (b.symm.trans h₁)
    have pos : ∀ᶠ z in 𝓝 y, 0 < T z 0 := by
      have : Continuous fun z : Plane => z.1-y.1+1 := by fun_prop
      refine this.continuousAt.eventually (lt_mem_nhds ?_)
      norm_num
    refine patch_of_coordinates ⟨hc,U,oU,yU,cΦ⟩ oU yU cT hL ?_ ?_
    · filter_upwards [pos,mem_interior_iff_mem_nhds.mp (chart_interior hM hc sph)] with z h₁ h₂
      exact ⟨fun _ => h₁.le,fun _ => h₂⟩
    · filter_upwards [pos,hc.smooth.continuousAt.norm.eventually (isOpen_ne.mem_nhds sph)] with z h₁ h₂ _
      exact ⟨fun e => absurd e h₁.ne',fun e => absurd e h₂⟩


end SteklovLean.Realization.Assembly

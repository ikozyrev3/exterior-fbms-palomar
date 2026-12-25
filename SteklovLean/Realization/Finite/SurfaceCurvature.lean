module

public import SteklovLean.Realization.Finite.ArticleContinuousNormal
public import SteklovLean.Realization.Finite.ArticleSurfaceFunction
public import SteklovLean.Realization.Finite.MeanTraceInvariance

@[expose] public section

/-!
# The mean curvature of a surface in space

The mean curvature of a set `M` at a point `X`, with respect to a normal vector `N`, is the trace of the
second form in any `C²` chart of `M` at `X`. A chart is defined on a convex set with interior points, so
points of the rim are allowed. The value does not depend on the chart.
-/

noncomputable section
open Set Filter Metric Asymptotics
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- `Φ : D → M` is a `C²` chart of `M` at the parameter `y`. -/
structure surfaceChart (M : Set ExteriorAmbient) (Φ : Plane → ExteriorAmbient) (D : Set Plane)
    (y : Plane) : Prop where
  smooth : ContDiffAt ℝ 2 Φ y
  inj : Function.Injective (fderiv ℝ Φ y)
  convex : Convex ℝ D
  fat : (interior D).Nonempty
  mem : y ∈ D
  nhds : map Φ (𝓝[D] y) = 𝓝[M] (Φ y)

/-- The trace of the second form of `Φ` at `y` with respect to the vector `N`. -/
def secondTrace (N : ExteriorAmbient) (Φ : Plane → ExteriorAmbient) (y : Plane) : ℝ :=
  traceForm ⟪fderiv ℝ Φ y (1,0),fderiv ℝ Φ y (1,0)⟫ ⟪fderiv ℝ Φ y (1,0),fderiv ℝ Φ y (0,1)⟫
    ⟪fderiv ℝ Φ y (0,1),fderiv ℝ Φ y (0,1)⟫ ⟪N,fderiv ℝ (fderiv ℝ Φ) y (1,0) (1,0)⟫
    ⟪N,fderiv ℝ (fderiv ℝ Φ) y (0,1) (0,1)⟫ ⟪N,fderiv ℝ (fderiv ℝ Φ) y (1,0) (0,1)⟫

/-- `h` is the mean curvature (the trace of the second form) of `M` at `X` for the normal `N`. -/
def curvatureAt (M : Set ExteriorAmbient) (N X : ExteriorAmbient) (h : ℝ) : Prop :=
  ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X ∧ secondTrace N Φ y = h

theorem surfaceChart.closure_mem {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {D : Set Plane}
    {y : Plane} (h : surfaceChart M Φ D y) : y ∈ closure (interior D) := by
  rw [h.convex.closure_interior_eq_closure_of_nonempty_interior h.fat]
  exact subset_closure h.mem

/-- A normal of the set is orthogonal to the tangent plane of a chart. -/
theorem surfaceChart.orthogonal {M : Set ExteriorAmbient} {Φ : Plane → ExteriorAmbient} {D : Set Plane}
    {y : Plane} (h : surfaceChart M Φ D y) {N : ExteriorAmbient} (hN : normalAt M (Φ y) N) (v : Plane) :
    ⟪N,fderiv ℝ Φ y v⟫ = 0 := by
  have hd := (h.smooth.differentiableAt (by simp)).hasFDerivAt
  have hw := hd.hasFDerivWithinAt (s := D)
  have t : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := h.nhds.le
  have o : (fun z => ⟪Φ z-Φ y,N⟫) =o[𝓝[D] y] fun z => z-y :=
    (hN.comp_tendsto t).trans_isBigO hw.isBigO_sub
  let L : Plane →L[ℝ] ℝ := (innerSL ℝ N).comp (fderiv ℝ Φ y)
  have h₁ : HasFDerivWithinAt (fun z => ⟪N,Φ z⟫) L D y :=
    (innerSL ℝ N).hasFDerivAt.comp_hasFDerivWithinAt y hw
  have h₂ : HasFDerivWithinAt (fun z => ⟪N,Φ z⟫) (0 : Plane →L[ℝ] ℝ) D y := by
    refine HasFDerivWithinAt.of_isLittleO (o.congr_left fun z => ?_)
    rw [real_inner_comm,inner_sub_right]
    simp
  have e := (uniqueDiffWithinAt_convex h.convex h.fat (subset_closure h.mem)).eq h₁ h₂
  exact congrArg (fun T : Plane →L[ℝ] ℝ => T v) e

/-- Two `C²` maps which agree on a fat set have the same derivatives up to order two. -/
theorem two_jet_of_eq {f g : Plane → ExteriorAmbient} {D : Set Plane} {y : Plane}
    (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (hy : y ∈ closure (interior D))
    (e : ∀ᶠ z in 𝓝[D] y, f z = g z) :
    fderiv ℝ f y = fderiv ℝ g y ∧ fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y := by
  have ne : NeBot (𝓝[interior D] y) := mem_closure_iff_nhdsWithin_neBot.mp hy
  have e' : ∀ᶠ z in 𝓝[interior D] y, f =ᶠ[𝓝 z] g := by
    obtain ⟨U,hU,hyU,hUe⟩ := mem_nhdsWithin.mp e
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU)] with z h₁ h₂
    filter_upwards [isOpen_interior.mem_nhds h₁,hU.mem_nhds h₂] with w h₃ h₄
    exact hUe ⟨h₄,interior_subset h₃⟩
  have c₁ {f : Plane → ExteriorAmbient} (hf : ContDiffAt ℝ 2 f y) : ContDiffAt ℝ 1 (fderiv ℝ f) y :=
    hf.fderiv_right (by norm_num)
  have c₂ {f : Plane → ExteriorAmbient} (hf : ContDiffAt ℝ 2 f y) :
      ContinuousAt (fderiv ℝ (fderiv ℝ f)) y :=
    ((c₁ hf).fderiv_right (m := 0) (by norm_num)).continuousAt
  constructor
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((c₁ hf).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((c₁ hg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (e'.mono fun z h => h.fderiv_eq)
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((c₂ hf).tendsto.mono_left nhdsWithin_le_nhds)
      ((c₂ hg).tendsto.mono_left nhdsWithin_le_nhds)
      (e'.mono fun z h => h.fderiv.fderiv_eq)

/-- An injective linear map of the plane has an orthonormal frame. -/
theorem exists_frame {L : Plane →L[ℝ] ExteriorAmbient} (hL : Function.Injective L) :
    ∃ a b : Plane, ⟪L a,L b⟫ = 0 ∧ ⟪L a,L a⟫ = 1 ∧ ⟪L b,L b⟫ = 1 := by
  have pos {v : Plane} (hv : v ≠ 0) : 0 < ⟪L v,L v⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_pos (norm_pos_iff.mpr fun h => hv (hL (h.trans (map_zero L).symm))) 2
  have unit {v : Plane} (hv : v ≠ 0) :
      ⟪L ((Real.sqrt ⟪L v,L v⟫)⁻¹ • v),L ((Real.sqrt ⟪L v,L v⟫)⁻¹ • v)⟫ = 1 := by
    have h := pos hv
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← mul_inv,
      Real.mul_self_sqrt h.le,inv_mul_cancel₀ h.ne']
  let u : Plane := (1,0)
  let w : Plane := ⟪L u,L u⟫ • ((0,1) : Plane)-⟪L u,L (0,1)⟫ • u
  have hu : u ≠ 0 := by simp [u]
  have hw : w ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp only [w,u,Prod.snd_sub,Prod.smul_snd,smul_eq_mul,mul_one,mul_zero,sub_zero,Prod.snd_zero] at this
    exact (pos hu).ne' this
  have o : ⟪L u,L w⟫ = 0 := by
    simp only [w,map_sub,map_smul,inner_sub_right,real_inner_smul_right]
    ring
  refine ⟨_,_,?_,unit hu,unit hw⟩
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right,o,mul_zero,mul_zero]

theorem gram_ne_zero {L : Plane →L[ℝ] ExteriorAmbient} (hL : Function.Injective L) :
    ⟪L (1,0),L (1,0)⟫*⟪L (0,1),L (0,1)⟫-⟪L (1,0),L (0,1)⟫^2 ≠ 0 := by
  let u : Plane := (1,0)
  let w : Plane := ⟪L u,L u⟫ • ((0,1) : Plane)-⟪L u,L (0,1)⟫ • u
  have nz {v : Plane} (hv : v ≠ 0) : ⟪L v,L v⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr fun h => hv (hL (h.trans (map_zero L).symm)))
  have hu : u ≠ 0 := by simp [u]
  have hw : w ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp only [w,u,Prod.snd_sub,Prod.smul_snd,smul_eq_mul,mul_one,mul_zero,sub_zero,Prod.snd_zero] at this
    exact nz hu this
  have e : ⟪L w,L w⟫ = ⟪L u,L u⟫*(⟪L (1,0),L (1,0)⟫*⟪L (0,1),L (0,1)⟫-⟪L (1,0),L (0,1)⟫^2) := by
    simp only [w,u,map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm (L (1,0)) (L (0,1))]
    ring
  exact right_ne_zero_of_mul (e ▸ nz hw)

/-- **The mean curvature does not depend on the chart.** -/
theorem secondTrace_unique {M : Set ExteriorAmbient} {Φ Ψ : Plane → ExteriorAmbient} {D E : Set Plane}
    {y z : Plane} {N : ExteriorAmbient} (h : surfaceChart M Φ D y) (h' : surfaceChart M Ψ E z)
    (e : Φ y = Ψ z) (hN : normalAt M (Φ y) N) : secondTrace N Φ y = secondTrace N Ψ z := by
  obtain ⟨Y,hY,hl⟩ := immersion_local_parameters (n := 2) (by norm_num) h'.smooth h'.inj
  let q : Plane → Plane := Y ∘ Φ
  have q0 : q y = z := by
    change Y (Φ y) = z
    rw [e]
    exact hl.self_of_nhds
  have hq : ContDiffAt ℝ 2 q y := (by rw [e]; exact hY : ContDiffAt ℝ 2 Y (Φ y)).comp y h.smooth
  have hP : ContDiffAt ℝ 2 Ψ (q y) := by rw [q0]; exact h'.smooth
  have eq : ∀ᶠ w in 𝓝[D] y, Φ w = (Ψ ∘ q) w := by
    have h₁ : ∀ᶠ X in 𝓝[M] (Ψ z), Ψ (Y X) = X := by
      rw [← h'.nhds]
      change ∀ᶠ w in 𝓝[E] z, Ψ (Y (Ψ w)) = Ψ w
      filter_upwards [hl.filter_mono nhdsWithin_le_nhds] with w hw
      rw [hw]
    rw [← e,← h.nhds] at h₁
    change ∀ᶠ w in 𝓝[D] y, Ψ (Y (Φ w)) = Φ w at h₁
    exact h₁.mono fun w hw => hw.symm
  obtain ⟨j₁,j₂⟩ := two_jet_of_eq h.smooth (hP.comp y hq) h.closure_mem eq
  obtain ⟨a,b,hab,ha,hb⟩ := exists_frame h.inj
  have t₁ := trace_reparam (P := Φ) (q := id) (z := y) (a := a) (b := b) (N := N) (g := 1)
    h.smooth contDiffAt_id one_ne_zero (gram_ne_zero h.inj) hab ha hb (h.orthogonal hN)
  have o' : ∀ v, ⟪N,fderiv ℝ Ψ (q y) v⟫ = 0 := by
    rw [q0]; exact h'.orthogonal (by rw [← e]; exact hN)
  have t₂ := trace_reparam (P := Ψ) (q := q) (z := y) (a := a) (b := b) (N := N) (g := 1)
    hP hq one_ne_zero (by rw [q0]; exact gram_ne_zero h'.inj) (by rw [← j₁]; exact hab)
    (by rw [← j₁]; exact ha) (by rw [← j₁]; exact hb) o'
  rw [one_mul] at t₁ t₂
  rw [← j₂] at t₂
  rw [q0] at t₂
  exact t₁.symm.trans t₂

theorem curvatureAt_unique {M : Set ExteriorAmbient} {N X : ExteriorAmbient} {h h' : ℝ}
    (hN : normalAt M X N) (H : curvatureAt M N X h) (H' : curvatureAt M N X h') : h = h' := by
  obtain ⟨Φ,D,y,c,rfl,rfl⟩ := H
  obtain ⟨Ψ,E,z,c',e,rfl⟩ := H'
  exact secondTrace_unique c c' e.symm hN

/-- In a chart oriented by the reference vector `n`, the mean curvature is `jetTrace`. -/
theorem secondTrace_eq_jetTrace {Φ : Plane → ExteriorAmbient} {y : Plane} {n N : ExteriorAmbient}
    (hΦ : ContDiffAt ℝ 2 Φ y) (hd : 0 < detJet (jet n Φ y.1 y.2 1)) (hN : ‖N‖ = 1)
    (ho : ∀ v, ⟪N,fderiv ℝ Φ y v⟫ = 0) (hs : 0 < ⟪n,N⟫) :
    secondTrace N Φ y = jetTrace (jet n Φ y.1 y.2 1) := by
  have je := jet_eq (t := y.1) (θ := y.2) hΦ n 1
  rw [je] at hd ⊢
  have or : oriented (linearJet n 1 (fderiv ℝ Φ y) (fderiv ℝ (fderiv ℝ Φ) y)) = N :=
    oriented_unique hN (ho _) (ho _) hs hd
  unfold jetTrace secondTrace
  simp only [or]
  simp [linearJet]

end SteklovLean.Realization.Finite.InitialError

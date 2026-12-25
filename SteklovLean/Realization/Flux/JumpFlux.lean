module

public import SteklovLean.Realization.Flux.BridgeJump
public import SteklovLean.Realization.Flux.CaseTails
public import SteklovLean.Realization.Flux.ChartCurve
public import SteklovLean.Realization.Flux.RingChart

@[expose] public section

/-!
# The flux through the tail of a half bridge as a jump of the primitive on the sheet
-/

noncomputable section
open Set Filter Topology Metric Function MeasureTheory
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient
local notation "E3" => ExteriorAmbient
local notation "T₀" => Real.artanh (4/5 : ℝ)

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ ζ e : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ}
  {j : stackMarks ell N k} {g : Plane → stackCylinder} {φj : ℝ}
variable {β : Phase × ℝ → Phase} {ν : E3 → E3} {R w : E3 → ℝ}

theorem edgeForm_germ {K : E3 → E3} {Γ Γ' : Plane → E3} {W : Set Plane} {x : Plane} (h : Γ =ᶠ[𝓝[W] x] Γ') (hx : x ∈ W) (v : Plane) :
    edgeForm K Γ W v x = edgeForm K Γ' W v x := by
  unfold edgeForm coreForm
  rw [h.fderivWithin_eq (h.self_of_nhdsWithin hx),h.self_of_nhdsWithin hx]

theorem seam_tail {M : Set E3} {C : ℝ} (S : seamData a o p ell ρ ζ e u D k j g) (t : halfTail M R (D j.1.val.val j.2) ρ
    (stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)) C) {y : Plane} (h : y ∈ halfPlane ∩ ring ρ (4*ρ)) :
    chartedAt M (seamMap a o p ρ e u D j g) halfPlane y ∧ (y.1 = 0 → ‖seamMap a o p ρ e u D j g y‖ = 1) := by
  let L := stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  have ev : seamMap a o p ρ e u D j g =ᶠ[𝓝[halfPlane] y] fun y => 0+L (collarGraph (D j.1.val.val j.2) ρ e y) := by
    filter_upwards [nhdsWithin_le_nhds ((ring_open _ _).mem_nhds h.2)] with z hz
    rw [seamMap_collar hz.2.le,zero_add]
  constructor
  · obtain ⟨-,-,Ψ,s,e',-,c⟩ := t.side e S.side y h
    exact ⟨Ψ,s,ev.trans e',c⟩
  · intro y0
    rw [ev.self_of_nhdsWithin h.1]
    exact t.edge e S.side y h y0

/-- **The flux through the tail of a half bridge is a jump.** -/
theorem bridge_jump {C : ℝ} (S : seamData a o p ell ρ ζ e u D k j g) (A : markAtlas a o p ell k ρ (u k)) (hρ1 : 21*ρ ≤ 1/8192)
    (hφ : (φj : Real.Angle) = a j.1.val.val j.2) (reg : heightsRegular (D j.1.val.val j.2) ρ)
    (t : halfTail (stackSurface a o p ell ρ u D) R (D j.1.val.val j.2) ρ
      (stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)) C)
    (ext : ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ,
      sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x)))
    (G : smallGraph (stackSurface a o p ell ρ u D) β ν R w) (hR : ∀ X ∈ stackSurface a o p ell ρ u D, 0 < R X) {q : E3 → ℝ}
    (eq : sourceEq (stackSurface a o p ell ρ u D) β ν R w q) (q0 : ∀ x ∈ stackCut a o p ell ρ k (u k), q (outerSheet (4/5) (u k) x) = 0)
    (q1 : ∀ y ∈ halfPlane ∩ ring ρ (4*ρ),
      q (0+stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (collarGraph (D j.1.val.val j.2) ρ e y)) = 0)
    {K : E3 → E3} (hK : killing K) (tan : ∀ X, ⟪K X,X⟫ = 0) {T : ℝ} (hT : T₀+1 ≤ T) {c : ℝ → ℝ} (hc : ContDiff ℝ 2 c)
    (low : ∀ φ ∈ Icc (-(Real.pi/2)) (Real.pi/2), c φ ∈ Ioo ρ (4*ρ)) :
    let P := edgeForm K (graphOver β ν w ∘ sheetMap (u k)) (upperHalf T₀) (0,1)
    let Q := edgeForm K (graphOver β ν w ∘ sheetMap (u k)) (upperHalf T₀) (1,0)
    curveFlux K (graphOver β ν w ∘ fun y => 0+stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
        (collarGraph (D j.1.val.val j.2) ρ e y)) halfPlane c (Real.pi/2) =
      primitive P Q T (T₀,rightEnd a ρ j g φj)-primitive P Q T (T₀,leftEnd a ρ j g φj) := by
  intro P Q
  have hρ := S.pos
  have H := S.sheets k S.mem
  have cs := circle_setting S A hφ
  have pi3 := Real.pi_gt_three
  let S₁ := seamMap a o p ρ e u D j g
  let L := stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  have r0 : 0 < seamRadius ρ := by unfold seamRadius; positivity
  have uH : UniqueDiffOn ℝ halfPlane := uniqueDiffOn_convex halfPlane_convex halfPlane_fat
  -- the ring
  have ringq (y : Plane) (h : y ∈ halfPlane ∩ ring ρ (9/2*ρ)) : (chartedAt (stackSurface a o p ell ρ u D) S₁ halfPlane y ∧ q (S₁ y) = 0) ∧
      (y.1 = 0 → ‖S₁ y‖ = 1) := by
    rcases lt_or_ge (flatRadius y) (4*ρ) with l | l
    · obtain ⟨h₁,h₂⟩ := seam_tail S t (y := y) ⟨h.1,h.2.1,l⟩
      refine ⟨⟨h₁,?_⟩,h₂⟩
      have := q1 y ⟨h.1,h.2.1,l⟩
      rw [zero_add] at this
      change q (seamMap a o p ρ e u D j g y) = 0
      rw [seamMap_collar l.le]; exact this
    · have hs : y ∈ seamRing ρ := ⟨h.1,l,h.2.2.le⟩
      have sh : S₁ y = outerSheet (4/5) (u k) (g y) := S.sheet hs
      refine ⟨⟨S.charted reg h.1 l h.2.2 fun x hx => ⟨_,(ext x hx).choose_spec.1⟩,by rw [sh]; exact q0 _ (S.sect.cut H hρ hs)⟩,fun y0 => ?_⟩
      rw [sh]
      refine (H.loc.ext _ (S.sect.base y hs)).2.mpr ((H.loc.coord j (S.sect.base y hs) (by linarith [S.sect.close y hs])).2.mp ?_)
      rw [S.sect.coord y hs]; exact y0
  -- from the curve to the circle
  have e₁ : curveFlux K (graphOver β ν w ∘ fun y => 0+L (collarGraph (D j.1.val.val j.2) ρ e y)) halfPlane c (Real.pi/2) =
      curveFlux K (graphOver β ν w ∘ S₁) halfPlane c (Real.pi/2) := by
    refine intervalIntegral.integral_congr fun φ hφ' => ?_
    rw [uIcc_of_le (by linarith)] at hφ'
    have l := low φ hφ'
    have c0 : 0 ≤ c φ := hρ.le.trans l.1.le
    have ev : (fun y => 0+L (collarGraph (D j.1.val.val j.2) ρ e y)) =ᶠ[𝓝[halfPlane] (c φ • cutNormal φ)] S₁ := by
      filter_upwards [nhdsWithin_le_nhds (flatRadius_continuous.continuousAt.eventually_lt_const
        (show flatRadius (c φ • cutNormal φ) < 4*ρ by rw [flatRadius_polar c0]; exact l.2))] with z hz
      change _ = seamMap a o p ρ e u D j g z
      rw [seamMap_collar hz.le,zero_add]
    exact edgeForm_germ (ev.fun_comp (graphOver β ν w)) (mul_nonneg c0 (Real.cos_nonneg_of_mem_Icc hφ')) _
  rw [e₁,G.circle hR eq hK tan (r₁ := ρ) (r₂ := 9/2*ρ) (R' := seamRadius ρ) hρ (by unfold seamRadius; linarith) (fun y hy => (ringq y hy).1)
    (fun y hy => (ringq y hy).2) hc fun φ h => ⟨(low φ h).1,(low φ h).2.trans (by unfold seamRadius; linarith)⟩]
  -- the circle in the sheet
  have cl := sheet_closed H S.shift hρ hρ1 ext G hR eq q0 hK T
  have mem (φ : ℝ) (h : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) : seamRadius ρ • cutNormal φ ∈ halfPlane ∩ ring ρ (9/2*ρ) := by
    refine ⟨mul_nonneg r0.le (Real.cos_nonneg_of_mem_Icc h),?_,?_⟩ <;> rw [flatRadius_polar r0.le] <;> unfold seamRadius <;> linarith
  have nR (φ : ℝ) (h : φ ∈ Icc (-(Real.pi/2)) (Real.pi/2)) : sheetRegion a o p ell ρ k (u k) ∈ 𝓝[upperHalf T₀] (liftedCircle a ρ j g φj φ) :=
    sheetSetting.region_nhds H A hρ S.small (c := 21/5) (by norm_num) (cs.up φ) (cs.low φ h _ le_rfl)
  have inn (φ : ℝ) (h : φ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) : halfPlane ∈ 𝓝 (seamRadius ρ • cutNormal φ) :=
    halfPlane_nhds (mul_pos r0 (Real.cos_pos_of_mem_Ioo h))
  have key := G.curve_flux hK (S₁ := S₁) (S₂ := sheetMap (u k)) uH cl (region_level S.small hT)
    (show -(Real.pi/2) ≤ Real.pi/2 by linarith) (c := fun φ => seamRadius ρ • cutNormal φ) (c' := cutVelocity (seamRadius ρ))
    (γ := liftedCircle a ρ j g φj) (fun φ => HasDerivAt.fun_const_smul (seamRadius ρ) (f := cutNormal) ((Real.hasDerivAt_cos φ).prodMk (Real.hasDerivAt_sin φ)))
    (by unfold cutVelocity; fun_prop) (fun φ h => (mem φ h).1) (fun φ h => mem_interior_iff_mem_nhds.mpr (inn φ h))
    (fun φ h => (ringq _ (mem φ h)).1.1) (fun φ h => sheetSetting.region_charted H S.shift hρ hρ1 ext (mem_of_mem_nhdsWithin (cs.up φ) (nR φ h)))
    (fun φ h => (S.sheet (circle_ring hρ h)).trans (by unfold sheetMap; rw [liftedCircle_point hφ])) cs.cont
    (fun φ h => ⟨cs.up φ,by linarith [(circle_angle cs hρ1 h).2],nR φ h⟩)
    (π := spacePlane (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)) (fun φ h => ?_) (fun φ h => ?_)
  · rw [key]
    have E₁ : liftedCircle a ρ j g φj (Real.pi/2) = (T₀,rightEnd a ρ j g φj) := Prod.ext (circle_edge cs H hρ (.inl rfl)) rfl
    have E₂ : liftedCircle a ρ j g φj (-(Real.pi/2)) = (T₀,leftEnd a ρ j g φj) := Prod.ext (circle_edge cs H hρ (.inr rfl)) rfl
    rw [E₁,E₂]
  · have r := flatRadius_polar r0.le φ
    filter_upwards [inn φ h,flatRadius_continuous.continuousAt.eventually_const_lt (show 3*ρ < flatRadius (seamRadius ρ • cutNormal φ) by
        rw [r]; unfold seamRadius; linarith),
      flatRadius_continuous.continuousAt.eventually_lt_const (show flatRadius (seamRadius ρ • cutNormal φ) < 9/2*ρ by
        rw [r]; unfold seamRadius; linarith)] with y h₁ h₂ h₃ using (S.inverse h₁ h₂.le h₃.le).1
  · have h' := Ioo_subset_Icc_self h
    let x₀ := liftedCircle a ρ j g φj φ
    have an := (circle_angle cs hρ1 h').1
    have b₀ := (cs.low φ h' 4 (by norm_num)).base hρ
    have n₀ := cs.close φ h'
    have ca : ContinuousAt (fun x : Plane => |x.2-φj|) x₀ := by fun_prop
    have aw := (cs.low φ h' (21/5) le_rfl).nearby hρ H.loc (c' := 4) (by norm_num)
    have cd : ∀ᶠ z in 𝓝 (cylinderPoint T₀ x₀), centreDistance (stackCentre a j) z < 16*ρ :=
      (centreDistance_continuous (by norm_num) (by norm_num) _).continuousAt.eventually_lt_const (by change centreDistance _ _ < _; linarith)
    rw [← cylinderPoint_nhds (cs.up φ)] at aw cd
    filter_upwards [aw,cd,self_mem_nhdsWithin,nhdsWithin_le_nhds (ca.eventually_lt_const (show |x₀.2-φj| < Real.pi by linarith))]
      with x h₁ h₂ h₃ h₄
    have near := A.near j _ b₀ _ (h₁.base hρ) (by linarith) h₂.le
    rw [lift_point hφ h₃ h₄,lift_point hφ (cs.up φ) (by linarith),sub_sub_sub_cancel_right,markCoord_space,markCoord_space] at near
    exact near

end SteklovLean.Realization.Flux

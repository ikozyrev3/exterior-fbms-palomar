module

public import SteklovLean.Realization.Assembly.DensityChange
public import SteklovLean.Realization.Assembly.GraphTopology
public import SteklovLean.Realization.Assembly.SurfaceWitness

@[expose] public section

/-! # The unit normal of a graph over a surface

If `Γ` is an exterior embedding of `M` (`exteriorEmbedding`: its derivative differs from the identity by at most one half on the
tangent vectors), then a normal of the image is never orthogonal to the normal of `M` at the same point. This fixes the sign, so the
image has a continuous unit normal field as soon as it has charts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Topology Filter Metric Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.AnnulusGraph
  SteklovLean.Realization.Flux.EndDecay SteklovLean.Realization.Embedding SteklovLean.Realization.Flux

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

variable {M : Set E3}

theorem plane_range_of_orthogonal {L : Plane →L[ℝ] E3} (inj : Injective L) {N w : E3} (hN : ‖N‖ = 1) (hL : ∀ v, ⟪N,L v⟫ = 0)
    (hw : ⟪N,w⟫ = 0) : ∃ v, L v = w := by
  obtain ⟨v,hv⟩ := mem_range_of_orthogonal (L := L.comp (planeCoord.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] Plane))
    (inj.comp planeCoord.symm.injective) hN (fun v => hL _) hw
  exact ⟨_,hv⟩

/-- The normals of the image are orthogonal to the images of the tangent vectors. -/
theorem graph_tangent {Γ : E3 → E3} {Φ : Plane → E3} {D : Set Plane} {y : Plane} (h : surfaceChart M Φ D y) {G' : E3 →L[ℝ] E3}
    (d : HasFDerivWithinAt Γ G' M (Φ y)) {N : E3} (hN : normalAt (Γ '' M) (Γ (Φ y)) N) (v : Plane) : ⟪N,G' (fderiv ℝ Φ y v)⟫ = 0 := by
  have dΦ := (h.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt (s := D)
  have tM : Tendsto Φ (𝓝[D] y) (𝓝[M] (Φ y)) := h.nhds.le
  have mem : ∀ᶠ z in 𝓝[D] y, Φ z ∈ M := tM self_mem_nhdsWithin
  have d' : HasFDerivWithinAt (Γ ∘ Φ) (G'.comp (fderiv ℝ Φ y)) D y := by
    have m : D ∩ Φ ⁻¹' M ∈ 𝓝[D] y := inter_mem self_mem_nhdsWithin mem
    exact (d.comp y (dΦ.mono inter_subset_left) fun z hz => hz.2).mono_of_mem_nhdsWithin m
  have t : Tendsto (Γ ∘ Φ) (𝓝[D] y) (𝓝[Γ '' M] (Γ (Φ y))) :=
    tendsto_nhdsWithin_iff.mpr ⟨d'.continuousWithinAt.tendsto,mem.mono fun z hz => mem_image_of_mem Γ hz⟩
  have small : (fun z => ⟪(Γ ∘ Φ) z-(Γ ∘ Φ) y,N⟫) =o[𝓝[D] y] fun z => z-y := (hN.comp_tendsto t).trans_isBigO d'.isBigO_sub
  have zero : HasFDerivWithinAt (fun z => ⟪(Γ ∘ Φ) z-(Γ ∘ Φ) y,N⟫) (0 : Plane →L[ℝ] ℝ) D y := by
    refine .of_isLittleO ?_
    simpa using small
  have full : HasFDerivWithinAt (fun z => ⟪(Γ ∘ Φ) z-(Γ ∘ Φ) y,N⟫) ((innerSL ℝ N).comp (G'.comp (fderiv ℝ Φ y))) D y := by
    have h := (innerSL ℝ N).hasFDerivAt.comp_hasFDerivWithinAt y (d'.sub_const ((Γ ∘ Φ) y))
    exact h.congr (fun z _ => real_inner_comm _ _) (real_inner_comm _ _)
  exact congrArg (fun T : Plane →L[ℝ] ℝ => T v) ((uniqueDiffOn_convex h.convex h.fat y h.mem).eq full zero)

/-- **The normals of `M` and of the image are not orthogonal.** -/
theorem graph_normal_ne {u : E3 → ℝ} {Γ : E3 → E3} (e : exteriorEmbedding M u Γ) {ν : E3 → E3} (hν : unitNormalOn M ν)
    {X : E3} (hX : X ∈ M) (ch : ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X) {N : E3} (n₁ : ‖N‖ = 1) (n₂ : normalAt (Γ '' M) (Γ X) N) :
    ⟪N,ν X⟫ ≠ 0 := by
  intro z
  obtain ⟨Φ,D,y,h,rfl⟩ := ch
  obtain ⟨G',d,near⟩ := e.2.2.1 _ hX
  obtain ⟨m₁,m₂⟩ := hν.2 _ hX
  obtain ⟨v,hv⟩ := plane_range_of_orthogonal h.inj m₁ (h.orthogonal m₂) (by rw [real_inner_comm]; exact z)
  have a := graph_tangent h d n₂ v
  rw [hv] at a
  have b := near N fun N' hN' => by rw [← hv]; exact h.orthogonal hN' v
  have c : ⟪N,N-G' N⟫ = 1 := by rw [inner_sub_right,a,real_inner_self_eq_norm_sq,n₁]; norm_num
  have c' := real_inner_le_norm N (N-G' N)
  rw [c,n₁,one_mul,norm_sub_rev] at c'
  rw [n₁] at b
  linarith

/-- **The unit normal field of the image**: the one with a positive product with the normal of `M`. -/
theorem graph_unitNormal {u : E3 → ℝ} {Γ : E3 → E3} (e : exteriorEmbedding M u Γ) {ν : E3 → E3} (hν : unitNormalOn M ν)
    (ch : ∀ X ∈ M, ∃ Φ D y, surfaceChart M Φ D y ∧ Φ y = X)
    (ch' : ∀ Y ∈ Γ '' M, ∃ Φ D y, surfaceChart (Γ '' M) Φ D y ∧ Φ y = Y) :
    ∃ ν', unitNormalOn (Γ '' M) ν' ∧ ∀ X ∈ M, 0 < ⟪ν' (Γ X),ν X⟫ := by
  classical
  let I := graphHomeomorph e
  let m : E3 → E3 := fun Y => if h : Y ∈ Γ '' M then ν (I.symm ⟨Y,h⟩) else 0
  have hm (X : E3) (hX : X ∈ M) : m (Γ X) = ν X := by
    have h : Γ X ∈ Γ '' M := mem_image_of_mem Γ hX
    have : I.symm ⟨Γ X,h⟩ = ⟨X,hX⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (graphHomeomorph_val e ⟨X,hX⟩).symm
    simp only [m,h,dite_true,this]
  have cm : ContinuousOn m (Γ '' M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Set.domRestrict (Γ '' M) m = fun Y => Set.domRestrict M ν (I.symm Y) := by
      funext Y
      simp only [Set.domRestrict_apply,m,Y.2,dite_true]
    rw [this]
    exact (continuousOn_iff_continuous_domRestrict.mp hν.1).comp I.symm.continuous
  -- the unit normals of a chart
  have key {Φ : Plane → E3} {D : Set Plane} {z : Plane} (h : surfaceChart (Γ '' M) Φ D z) :
      ‖unitCross (fderiv ℝ Φ z)‖ = 1 ∧ (∀ N, ‖N‖ = 1 → normalAt (Γ '' M) (Φ z) N → N = unitCross (fderiv ℝ Φ z) ∨
        N = -unitCross (fderiv ℝ Φ z)) := by
    refine ⟨unitCross_norm h.inj,fun N n₁ n₂ => ?_⟩
    rcases unit_normal_sign h.inj n₁ (h.orthogonal n₂) with k | k
    · exact .inl k.symm
    · exact .inr (by rw [k,neg_neg])
  have nrm {Φ : Plane → E3} {D : Set Plane} {z : Plane} (h : surfaceChart (Γ '' M) Φ D z) :
      normalAt (Γ '' M) (Φ z) (unitCross (fderiv ℝ Φ z)) :=
    h.normal fun v => by rw [real_inner_comm]; exact unitCross_orthogonal _ v
  have pos {Y N : E3} (hY : Y ∈ Γ '' M) (n₁ : ‖N‖ = 1) (n₂ : normalAt (Γ '' M) Y N) : ⟪N,m Y⟫ ≠ 0 := by
    obtain ⟨X,hX,rfl⟩ := hY
    rw [hm X hX]
    exact graph_normal_ne e hν hX (ch X hX) n₁ n₂
  let σ : E3 → E3 → E3 := fun N V => (⟪N,V⟫/|⟪N,V⟫|) • N
  have σneg (N V : E3) : σ (-N) V = σ N V := by simp only [σ,inner_neg_left,abs_neg,neg_div,neg_smul,smul_neg,neg_neg]
  choose! Φ D y H eY using ch'
  let ν' : E3 → E3 := fun Y => σ (unitCross (fderiv ℝ (Φ Y) (y Y))) (m Y)
  have indep {Φ' : Plane → E3} {D' : Set Plane} {z : Plane} (h : surfaceChart (Γ '' M) Φ' D' z) :
      ν' (Φ' z) = σ (unitCross (fderiv ℝ Φ' z)) (m (Φ' z)) := by
    have hY : Φ' z ∈ Γ '' M := chart_point h
    have n := nrm (H _ hY)
    rw [eY _ hY] at n
    rcases (key h).2 _ (key (H _ hY)).1 n with k | k
    · simp only [ν',k]
    · simp only [ν',k,σneg]
  refine ⟨ν',⟨fun Y hY => ?_,fun Y hY => ?_⟩,fun X hX => ?_⟩
  · -- continuity in the chart at `Y`
    have h := H Y hY
    unfold ContinuousWithinAt
    have en : 𝓝[Γ '' M] Y = map (Φ Y) (𝓝[D Y] (y Y)) := by rw [h.nhds,eY Y hY]
    rw [en,tendsto_map'_iff]
    have ev : ν' ∘ Φ Y =ᶠ[𝓝[D Y] (y Y)] fun z => σ (unitCross (fderiv ℝ (Φ Y) z)) (m (Φ Y z)) :=
      h.nearby.mono fun z hz => indep hz
    refine Tendsto.congr' ev.symm ?_
    have c₁ : ContinuousWithinAt (fun z => unitCross (fderiv ℝ (Φ Y) z)) (D Y) (y Y) :=
      (chart_normal h.smooth h.inj).1.continuousAt.continuousWithinAt
    have c₂ : ContinuousWithinAt (fun z => m (Φ Y z)) (D Y) (y Y) := by
      have t : Tendsto (Φ Y) (𝓝[D Y] (y Y)) (𝓝[Γ '' M] (Φ Y (y Y))) := h.nhds.le
      exact (cm _ (chart_point h)).tendsto.comp t
    have ne := pos (chart_point h) (key h).1 (nrm h)
    have c₃ : ContinuousWithinAt (fun z => ⟪unitCross (fderiv ℝ (Φ Y) z),m (Φ Y z)⟫) (D Y) (y Y) :=
      Filter.Tendsto.inner (𝕜 := ℝ) c₁ c₂
    have c := (c₃.div c₃.abs (abs_ne_zero.mpr ne)).smul c₁
    have val : ν' Y = σ (unitCross (fderiv ℝ (Φ Y) (y Y))) (m (Φ Y (y Y))) := by rw [eY Y hY]
    rw [val]
    exact c.tendsto
  · have h := H Y hY
    have n := nrm h
    rw [eY Y hY] at n
    have ne := pos hY (key h).1 n
    refine ⟨?_,?_⟩
    · change ‖_ • _‖ = 1
      rw [norm_smul,(key h).1,mul_one,norm_div,Real.norm_eq_abs,Real.norm_eq_abs,abs_abs,div_self (abs_ne_zero.mpr ne)]
    · change (fun Z => ⟪Z-Y,_ • _⟫) =o[_] _
      simp only [real_inner_smul_right]
      exact Asymptotics.IsLittleO.const_mul_left n _
  · have hY : Γ X ∈ Γ '' M := mem_image_of_mem Γ hX
    have h := H _ hY
    have n := nrm h
    rw [eY _ hY] at n
    have ne := pos hY (key h).1 n
    rw [← hm X hX]
    change 0 < ⟪(_/_) • _,_⟫
    rw [real_inner_smul_left,div_mul_eq_mul_div,← abs_mul_abs_self]
    exact div_pos (mul_pos (abs_pos.mpr ne) (abs_pos.mpr ne)) (abs_pos.mpr ne)


end SteklovLean.Realization.Assembly

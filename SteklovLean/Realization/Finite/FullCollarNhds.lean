module

public import SteklovLean.Realization.Finite.FullBridgeModel
public import SteklovLean.Realization.Finite.FullScaleLipschitz

@[expose] public section

/-!
# The tails and the collars of a full bridge as one graph

On each side `d = ±1` the patch of a full bridge is the graph of the single height `T.f d` over the annulus from
`a (cosh 1 + 1)` to `4ρ`: up to the radius `ρ` this height is the forced tail (`FullBridge.tailed`). The graph map is
continuous there, and near its points the patch consists of its values (`full_collar_graph`).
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
local notation "proj" => articlePregluingVerticalGraphProjection

/-- Up to the radius `ρ` the two graphs are the forced tails. -/
def FullBridge.tailed (T : FullBridge) (ρ : ℝ) : Prop :=
  ∀ d : ℝ, |d| = 1 → ∀ y : Plane, T.a*(Real.cosh 1+1) ≤ flatRadius y → flatRadius y ≤ ρ →
    flatGraph (T.f d) y = fullPoint T.χ T.a T.k T.b T.c T.B
      (fullCut T.χ T.a T.k T.b T.c d (flatRadius y) (fullAngle y),fullAngle y)

variable {T : FullBridge} {ρ d : ℝ}

theorem proj_graph (h : Plane → ℝ) (y : Plane) : proj (flatGraph h y) = y :=
  articlePregluingVerticalGraphProjection_point _ _

theorem proj_continuous : Continuous proj := by
  unfold articlePregluingVerticalGraphProjection
  fun_prop

theorem flatRadius_fullRay {r : ℝ} (hr : 0 ≤ r) (φ : Real.Angle) : flatRadius (fullRay r φ) = r := by
  unfold flatRadius
  rw [fullRay_square,Real.sqrt_sq hr]

theorem mem_fullAnnulus (hρ : 0 < ρ) {y : Plane} :
    y ∈ fullAnnulus ρ ↔ ρ ≤ flatRadius y ∧ flatRadius y ≤ 4*ρ := by
  have e : flatRadius y^2 = articlePregluingRadiusSq y := Real.sq_sqrt (by
    unfold articlePregluingRadiusSq; positivity)
  have r0 : 0 ≤ flatRadius y := Real.sqrt_nonneg _
  change ρ^2 ≤ articlePregluingRadiusSq y ∧ articlePregluingRadiusSq y ≤ (4*ρ)^2 ↔ _
  rw [← e,pow_le_pow_iff_left₀ hρ.le r0 two_ne_zero,pow_le_pow_iff_left₀ r0 (by positivity) two_ne_zero]

/-- A point of the core on the side `d` is a point of the graph. -/
theorem full_core_on_collar (hv : T.valid ρ) (ht : T.tailed ρ) (hd : |d| = 1) {q : ℝ × Real.Angle}
    (h1 : 0 ≤ d*q.1) (hr : T.a*(Real.cosh 1+1) ≤ fullRadius T.χ T.a T.k T.b T.c q)
    (hr' : fullRadius T.χ T.a T.k T.b T.c q ≤ ρ) :
    flatGraph (T.f d) (fullRay (fullRadius T.χ T.a T.k T.b T.c q) q.2) =
      fullPoint T.χ T.a T.k T.b T.c T.B q := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_⟩ := hv
  set r := fullRadius T.χ T.a T.k T.b T.c q with hrr
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have er := flatRadius_fullRay r0.le q.2
  rw [ht d hd _ (by rw [er]; exact hr) (by rw [er]; exact hr'),er,fullAngle_ray r0]
  have u := (fullCut_spec c1 c2 c3 c4 c5 d1 d2 d3 hr hd q.2).2.2 q.1 h1 rfl
  rw [← u]

/-- **The graph map of a side of a full bridge.** It is continuous on the closed annulus and maps it into the patch, and
near its points the patch consists of its values. -/
theorem full_collar_graph (hv : T.valid ρ) (ht : T.tailed ρ) (hd : |d| = 1) :
    ContinuousOn (flatGraph (T.f d)) (tailAnnulus T.a ρ) ∧
      (∀ x ∈ tailAnnulus T.a ρ, flatGraph (T.f d) x ∈ T.patch ρ) ∧
      (∀ y : Plane, T.a*(Real.cosh 1+1) < flatRadius y → flatRadius y < 4*ρ →
        map (flatGraph (T.f d)) (𝓝 y) = 𝓝[T.patch ρ] (flatGraph (T.f d) y)) ∧
      ∀ y ∈ tailAnnulus T.a ρ, T.a*(Real.cosh 1+1) < flatRadius y →
        map (flatGraph (T.f d)) (𝓝[tailAnnulus T.a ρ] y) = 𝓝[T.patch ρ] (flatGraph (T.f d) y) := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,emb,cf,_,ord⟩ := id hv
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) d4
  let Φ := flatGraph (T.f d)
  let rf := fullRadius T.χ T.a T.k T.b T.c
  let G : fullDomain T.χ T.a T.k T.b T.c ρ → ExteriorAmbient := fullCoreMap T.χ T.a T.k T.b T.c ρ T.B
  have fc : Continuous rf := fullRadius_continuous c1 T.a T.k T.b T.c
  have rpos (q : ℝ × Real.Angle) : 0 < rf q := (cosh_radius_comparison c1 c2 c3 c4 c5 d1 d2 d3 q.1 q.2).1
  have pG (q : fullDomain T.χ T.a T.k T.b T.c ρ) : proj (G q) = fullRay (rf q.val) q.val.2 := full_projection _ _ _ _ _ _ _
  have cg (e : ℝ) (he : |e| = 1) : ContinuousOn (flatGraph (T.f e)) (fullAnnulus ρ) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (g := WithLp.toLp 2)
      (f := fun y : Plane => ![y.1,y.2,T.f e y]) ?_ |>.congr fun y _ => ?_
    · refine continuousOn_pi.mpr fun i => ?_
      fin_cases i
      · exact continuous_fst.continuousOn
      · exact continuous_snd.continuousOn
      · exact cf e he
    · exact graphPoint_ext rfl rfl rfl
  have cA : IsCompact (fullAnnulus ρ) := by
    rw [← annularPlane_range hρ false]
    let _ : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let _ : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
    refine isCompact_range ?_
    have hc := Real.Angle.continuous_cos
    have hs := Real.Angle.continuous_sin
    unfold annularPlane fullRay annularRadius
    simp only [Bool.false_eq_true,ite_false]
    fun_prop
  have rg : T.patch ρ = range G ∪ Φ '' fullAnnulus ρ ∪ flatGraph (T.f (-d)) '' fullAnnulus ρ := by
    change range G ∪ flatGraph (T.f 1) '' fullAnnulus ρ ∪ flatGraph (T.f (-1)) '' fullAnnulus ρ = _
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with h | h
    · simp only [Φ,h]
    · simp only [Φ,h,neg_neg]
      rw [union_assoc,union_assoc,union_comm (flatGraph (T.f 1) '' _)]
  have cD : CompactSpace (fullDomain T.χ T.a T.k T.b T.c ρ) := by
    have : IsClosed (fullDomain T.χ T.a T.k T.b T.c ρ) := isClosed_le fc continuous_const
    refine isCompact_iff_compactSpace.mp ?_
    exact fullDomain_compact c1 c2 c3 c4 c5 d1 d2 d3 (by
      have := mul_le_mul_of_nonneg_left (Real.one_le_cosh 1) d1.le
      linarith) rfl
  let U : Set (fullDomain T.χ T.a T.k T.b T.c ρ) := {q | 0 ≤ d*q.val.1 ∧ T.a*(Real.cosh 1+1) ≤ rf q.val}
  let V : Set (fullDomain T.χ T.a T.k T.b T.c ρ) := {q | d*q.val.1 ≤ 1}
  have cU : IsClosed U := (isClosed_le continuous_const (continuous_const.mul (continuous_fst.comp continuous_subtype_val))).inter
    (isClosed_le continuous_const (fc.comp continuous_subtype_val))
  have cV : IsClosed V := isClosed_le (continuous_const.mul (continuous_fst.comp continuous_subtype_val)) continuous_const
  let K := Φ '' fullAnnulus ρ ∪ G '' U
  have hK : IsCompact K := (cA.image_of_continuousOn (cg d hd)).union (cU.isCompact.image emb.continuous)
  have onC (x : Plane) (hx : x ∈ tailAnnulus T.a ρ) (h : flatRadius x ≤ ρ) :
      ∃ q : fullDomain T.χ T.a T.k T.b T.c ρ, 1 < d*q.val.1 ∧ rf q.val = flatRadius x ∧ Φ x = G q := by
    obtain ⟨s₁,s₂,_⟩ := fullCut_spec c1 c2 c3 c4 c5 d1 d2 d3 hx.1 hd (fullAngle x)
    exact ⟨⟨_,(show rf _ = flatRadius x from s₂).le.trans h⟩,s₁,s₂,ht d hd x hx.1 h⟩
  have inK (x : Plane) (hx : x ∈ tailAnnulus T.a ρ) : Φ x ∈ K := by
    rcases le_total ρ (flatRadius x) with h | h
    · exact .inl (mem_image_of_mem _ ((mem_fullAnnulus hρ).mpr ⟨h,hx.2⟩))
    · obtain ⟨q,h₁,h₂,h₃⟩ := onC x hx h
      exact .inr ⟨q,⟨by linarith,by rw [h₂]; exact hx.1⟩,h₃.symm⟩
  have back (Z : ExteriorAmbient) (hZ : Z ∈ K) : flatRadius (proj Z) ≤ 4*ρ ∧ Φ (proj Z) = Z := by
    rcases hZ with ⟨x,hx,rfl⟩ | ⟨q,hq,rfl⟩
    · rw [proj_graph]
      exact ⟨((mem_fullAnnulus hρ).mp hx).2,rfl⟩
    · rw [pG,flatRadius_fullRay (rpos _).le]
      have : rf q.val ≤ ρ := q.property
      exact ⟨by linarith,full_core_on_collar hv ht hd hq.1 hq.2 q.property⟩
  have cont : ContinuousOn Φ (tailAnnulus T.a ρ) := by
    intro y hy
    refine hK.tendsto_nhds_of_unique_mapClusterPt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using inK x hx
    · intro Z hZ hcl
      have h₁ := hcl.tendsto_comp proj_continuous.continuousAt.tendsto
      have h₂ : Tendsto (proj ∘ Φ) (𝓝[tailAnnulus T.a ρ] y) (𝓝 y) := by
        have e : proj ∘ Φ = id := funext fun z => proj_graph _ z
        rw [e]
        exact tendsto_id.mono_left nhdsWithin_le_nhds
      have : proj Z = y := eq_of_nhds_neBot (h₁.clusterPt.mono h₂)
      rw [← (back Z hZ).2,this]
  have maps (x : Plane) (hx : x ∈ tailAnnulus T.a ρ) : Φ x ∈ T.patch ρ := by
    rw [rg]
    rcases inK x hx with h | ⟨q,_,h⟩
    · exact .inl (.inr h)
    · exact .inl (.inl ⟨q,h⟩)
  suffices gen : ∀ y ∈ tailAnnulus T.a ρ, T.a*(Real.cosh 1+1) < flatRadius y →
      map Φ (𝓝[tailAnnulus T.a ρ] y) = 𝓝[T.patch ρ] (Φ y) by
    refine ⟨cont,maps,fun y h₁ h₂ => ?_,gen⟩
    have near : 𝓝[tailAnnulus T.a ρ] y = 𝓝 y := by
      refine nhdsWithin_eq_nhds.mpr ?_
      filter_upwards [flatRadius_continuous.continuousAt.eventually_const_lt h₁,
        flatRadius_continuous.continuousAt.eventually_lt_const h₂] with x h h'
      exact ⟨h.le,h'.le⟩
    rw [← near]
    exact gen y ⟨h₁.le,h₂.le⟩ h₁
  intro y hy h₁
  refine le_antisymm (tendsto_nhdsWithin_iff.mpr ⟨cont y hy,?_⟩) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx using maps x hx
  have hd' : |(-d)| = 1 := by rwa [abs_neg]
  have a₁ : Φ y ∉ flatGraph (T.f (-d)) '' fullAnnulus ρ := by
    rintro ⟨z,hz,e⟩
    have e₁ := congrArg proj e
    rw [proj_graph,proj_graph] at e₁
    subst e₁
    have e₂ := congrArg (fun X : ExteriorAmbient => X 2) e
    change articlePregluingVerticalGraphPoint _ _ 2 = articlePregluingVerticalGraphPoint _ _ 2 at e₂
    rw [articlePregluingVerticalGraphPoint_coord2,articlePregluingVerticalGraphPoint_coord2] at e₂
    have o := ord z hz
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hd with h | h
    · rw [h] at e₂; exact o.ne e₂
    · rw [h,neg_neg] at e₂; exact o.ne' e₂
  have a₂ : Φ y ∉ G '' V := by
    rintro ⟨q,hq,e⟩
    have e₁ := congrArg proj e
    rw [pG,proj_graph] at e₁
    have ry : flatRadius y = rf q.val := by rw [← e₁]; exact flatRadius_fullRay (rpos _).le _
    obtain ⟨q',b₁,_,b₃⟩ := onC y hy (by rw [ry]; exact q.property)
    have : q = q' := emb.injective (e.trans b₃)
    subst this
    have hq' : d*q.val.1 ≤ 1 := hq
    linarith
  have o₁ : ∀ᶠ Z in 𝓝 (Φ y), Z ∉ flatGraph (T.f (-d)) '' fullAnnulus ρ :=
    (cA.image_of_continuousOn (cg (-d) hd')).isClosed.isOpen_compl.mem_nhds a₁
  have o₂ : ∀ᶠ Z in 𝓝 (Φ y), Z ∉ G '' V := (cV.isCompact.image emb.continuous).isClosed.isOpen_compl.mem_nhds a₂
  have o₃ : ∀ᶠ Z in 𝓝 (Φ y), T.a*(Real.cosh 1+1) < flatRadius (proj Z) := by
    refine (flatRadius_continuous.comp proj_continuous).continuousAt.eventually_const_lt ?_
    change _ < flatRadius (proj (Φ y))
    rwa [proj_graph]
  have key : ∀ᶠ Z in 𝓝[T.patch ρ] (Φ y), Φ (proj Z) = Z ∧ proj Z ∈ tailAnnulus T.a ρ := by
    filter_upwards [o₁.filter_mono nhdsWithin_le_nhds,o₂.filter_mono nhdsWithin_le_nhds,
      o₃.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with Z h₁ h₂ h₃ h₄
    have hZ : Z ∈ K := by
      rw [rg] at h₄
      rcases h₄ with (⟨q,rfl⟩ | h) | h
      · have hq : 1 < d*q.val.1 := by
          by_contra! h
          exact h₂ ⟨q,h,rfl⟩
        rw [pG,flatRadius_fullRay (rpos _).le] at h₃
        exact .inr ⟨q,⟨by linarith,h₃.le⟩,rfl⟩
      · exact .inl h
      · exact (h₁ h).elim
    exact ⟨(back Z hZ).2,h₃.le,(back Z hZ).1⟩
  have t : Tendsto proj (𝓝[T.patch ρ] (Φ y)) (𝓝[tailAnnulus T.a ρ] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,key.mono fun Z h => h.2⟩
    have h := proj_continuous.continuousAt.tendsto (x := Φ y)
    rw [show proj (Φ y) = y from proj_graph _ _] at h
    exact h.mono_left nhdsWithin_le_nhds
  calc 𝓝[T.patch ρ] (Φ y) = map (Φ ∘ proj) (𝓝[T.patch ρ] (Φ y)) := by
        have e : Φ ∘ proj =ᶠ[𝓝[T.patch ρ] (Φ y)] id := key.mono fun Z h => h.1
        rw [map_congr e,map_id]
    _ = map Φ (map proj (𝓝[T.patch ρ] (Φ y))) := map_map.symm
    _ ≤ _ := map_mono t

end SteklovLean.Realization.Finite.StackOuter

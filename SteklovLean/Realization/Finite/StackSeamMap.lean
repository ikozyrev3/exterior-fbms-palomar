module

public import SteklovLean.Realization.Finite.StackCollarPoints
public import SteklovLean.Realization.Finite.StackSeamSheet

@[expose] public section

/-!
# One chart across the seam

`seamMap` is the graph of the collar for `|y| ≤ 4ρ` and the sheet over the horizontal plane for `|y| ≥ 4ρ`. Both
agree on the rim. It is a chart of the surface in the half ring `3ρ ≤ |y| < 9ρ/2`, up to the boundary, and its
inverse is the horizontal coordinate.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ

/-- The horizontal coordinates are Lipschitz near the centre. -/
theorem spacePlane_lipschitz : ∃ K : ℝ, 0 ≤ K ∧ ∀ (θ : Real.Angle) (b p : ℝ) (X Y : ExteriorAmbient),
    ‖X-stackPoint θ b p‖ ≤ 1/4 → ‖Y-stackPoint θ b p‖ ≤ 1/4 →
      dist (spacePlane θ b p X) (spacePlane θ b p Y) ≤ K*‖X-Y‖ := by
  obtain ⟨K,_,hK,_,d₁,_,d₂⟩ := sphereChartInverse_uniform_derivatives
  refine ⟨K,hK,fun θ b p X Y hX hY => ?_⟩
  let T := (stackFrame θ b p).symm
  have eZ : T (stackPoint θ b p) = sphereChartXAxis := (stackFrame θ b p).symm_apply_apply _
  have mem (W : ExteriorAmbient) (h : ‖W-stackPoint θ b p‖ ≤ 1/4) :
      T W ∈ closedBall sphereChartXAxis (1/4 : ℝ) := by
    rw [mem_closedBall,dist_eq_norm,← eZ,← map_sub,T.norm_map]; exact h
  have h := (convex_closedBall sphereChartXAxis (1/4 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    d₂ d₁ (mem Y hY) (mem X hX)
  rw [← map_sub,T.norm_map] at h
  have c (i : Fin 3) : |(sphereChartInverse (T X)).ofLp i-(sphereChartInverse (T Y)).ofLp i| ≤ K*‖X-Y‖ := by
    have := PiLp.norm_apply_le (sphereChartInverse (T X)-sphereChartInverse (T Y)) i
    rw [Real.norm_eq_abs] at this
    exact this.trans h
  exact max_le (by rw [Real.dist_eq]; exact c 0) (by rw [Real.dist_eq]; exact c 1)

/-- Two closed pieces that contain the point cover a neighbourhood. -/
theorem two_piece_nhds {ι : Type} [Finite ι] {A : ι → Set ExteriorAmbient} (hA : ∀ i, IsClosed (A i))
    {M : Set ExteriorAmbient} (hM : M ⊆ ⋃ i, A i) {k l : ι} {X : ExteriorAmbient}
    (h : ∀ i, i ≠ k → i ≠ l → X ∉ A i) : A k ∪ A l ∈ 𝓝[M] X := by
  have : ∀ᶠ Y in 𝓝 X, ∀ i, i ≠ k → i ≠ l → Y ∉ A i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ≠ k ∧ i ≠ l
    · exact Filter.mem_of_superset ((hA i).isOpen_compl.mem_nhds (h i hi.1 hi.2)) fun _ hY _ _ => hY
    · exact Eventually.of_forall fun _ h₁ h₂ => absurd ⟨h₁,h₂⟩ hi
  filter_upwards [this.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with Y h₁ h₂
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hM h₂)
  by_contra hk
  exact h₁ i (fun e => hk (.inl (e ▸ hi))) (fun e => hk (.inr (e ▸ hi))) hi

variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle}
  {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ} {ρ ζ e : ℝ} {u : ℕ → stackCylinder → ℝ}
  {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {k : ℕ} {j : stackMarks ell N k} {g : Plane → stackCylinder}

/-- The collar inside the radius `4ρ`, the sheet outside. -/
def seamMap (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ρ e : ℝ)
    (u : ℕ → stackCylinder → ℝ) (D : (i : ℕ) → Fin (N i) → StackHalfBridge) (j : stackMarks ell N k)
    (g : Plane → stackCylinder) (y : Plane) : ExteriorAmbient :=
  open Classical in
  if flatRadius y ≤ 4*ρ then stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
    (collarGraph (D j.1.val.val j.2) ρ e y) else outerSheet (4/5) (u k) (g y)

/-- The data at one mark of the sheet `k` on the side `e` of its bridge. -/
structure seamData (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ) (ell : ℕ) (ρ ζ e : ℝ)
    (u : ℕ → stackCylinder → ℝ) (D : (i : ℕ) → Fin (N i) → StackHalfBridge) (k : ℕ) (j : stackMarks ell N k)
    (g : Plane → stackCylinder) : Prop where
  pos : 0 < ρ
  small : ρ ≤ 1/400
  shift : ζ ≤ 1/4
  side : e = 1 ∨ e = -1
  sheets : ∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell ρ ζ u D k
  mem : k ∈ Finset.Icc 1 ell
  sect : seamSection a o p ell ρ u k j g
  valid : (D j.1.val.val j.2).valid ρ
  graph : ∃ g₁, stackSheetGraph (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) ρ (u k)
    (stackBase a ell ρ k) g₁ ((D j.1.val.val j.2).outer e)
  patches : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
    Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
      ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2))

theorem seamData.unit (T : seamData a o p ell ρ ζ e u D k j g) : |e| = 1 := by
  rcases T.side with rfl | rfl <;> norm_num

theorem seamData.tail (T : seamData a o p ell ρ ζ e u D k j g) {y : Plane} (hy : y ∈ halfPlane)
    (h₁ : 3*ρ ≤ flatRadius y) (h₂ : flatRadius y ≤ 4*ρ) :
    y ∈ tailPlane (D j.1.val.val j.2).a ρ ∧
      (D j.1.val.val j.2).a*(Real.cosh 1+1) < flatRadius y := by
  have := T.valid.2.1.2.2.2
  have := T.pos
  exact ⟨⟨hy,by linarith,h₂⟩,by linarith⟩

/-- The collar and the sheet agree on the rim. -/
theorem seamData.rim (T : seamData a o p ell ρ ζ e u D k j g) {y : Plane} (hy : y ∈ halfPlane)
    (h : flatRadius y = 4*ρ) :
    stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
      (collarGraph (D j.1.val.val j.2) ρ e y) = outerSheet (4/5) (u k) (g y) := by
  have hρ := T.pos
  have H := T.sheets k T.mem
  obtain ⟨g₁,G⟩ := T.graph
  have ha : y ∈ halfAnnulus ρ := by
    have e' : physicalRadiusFlatDisplacement y = flatRadius y := rfl
    exact ⟨hy,by rw [e']; linarith,by rw [e']; linarith⟩
  have hs : y ∈ seamRing ρ := ⟨hy,h.ge,by linarith⟩
  obtain ⟨b₁,b₂⟩ := G.base y ha
  have eg : g₁ y = g y := by
    refine H.loc.inj j b₁ (T.sect.base y hs) ?_ (by linarith [T.sect.close y hs]) ?_
    · change centreDistance (boundaryCylinderPoint (4/5) (a j.1.val.val j.2)) (g₁ y) ≤ _
      linarith
    · rw [T.sect.coord y hs]
      exact G.horizontal y ha
  have ec : (D j.1.val.val j.2).collar ρ e y = (D j.1.val.val j.2).outer e y := by
    have h0 : 0 ≤ articlePregluingRadiusSq y := by unfold articlePregluingRadiusSq; positivity
    have es : flatRadius y^2 = articlePregluingRadiusSq y := Real.sq_sqrt h0
    unfold StackHalfBridge.collar interpolant
    rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ y (by
      rw [← es,h]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)]
    exact articlePregluingGraphBlend_eq_outer (by positivity) (by linarith) _ _ y (by rw [← es,h])
  rw [← eg,← G.graph y ha]
  unfold collarGraph chartGraph
  refine congrArg _ (congrArg sphereChart (graphPoint_ext ?_ ?_ ?_).symm)
  · simp [articlePregluingVerticalGraphPoint]
  · simp [articlePregluingVerticalGraphPoint]
  · simp [articlePregluingVerticalGraphPoint,ec]

theorem seamMap_collar {y : Plane} (h : flatRadius y ≤ 4*ρ) : seamMap a o p ρ e u D j g y =
    stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
      (collarGraph (D j.1.val.val j.2) ρ e y) := if_pos h

theorem seamData.sheet (T : seamData a o p ell ρ ζ e u D k j g) {y : Plane} (hy : y ∈ seamRing ρ) :
    seamMap a o p ρ e u D j g y = outerSheet (4/5) (u k) (g y) := by
  rcases hy.2.1.eq_or_lt with h | h
  · rw [seamMap_collar h.ge]
    exact T.rim hy.1 h.symm
  · exact if_neg (not_le.mpr h)

theorem seamData.patch (T : seamData a o p ell ρ ζ e u D k j g) {y : Plane}
    (hy : y ∈ tailPlane (D j.1.val.val j.2).a ρ) :
    stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
      (collarGraph (D j.1.val.val j.2) ρ e y) ∈
        (D j.1.val.val j.2).patch ρ (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) :=
  mem_image_of_mem _ ((collar_graph T.valid (by linarith [T.small]) T.unit).2.1 y hy)

/-- The horizontal coordinate inverts the map; its values are close to the centre and on the surface. -/
theorem seamData.inverse (T : seamData a o p ell ρ ζ e u D k j g) {y : Plane} (hy : y ∈ halfPlane)
    (h₁ : 3*ρ ≤ flatRadius y) (h₂ : flatRadius y ≤ 9/2*ρ) :
    spacePlane (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2) (seamMap a o p ρ e u D j g y) = y ∧
      ‖seamMap a o p ρ e u D j g y-stackPoint (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)‖ ≤ 1/5 ∧
      seamMap a o p ρ e u D j g y ∈ stackSurface a o p ell ρ u D := by
  have hρ := T.pos
  have hρ1 := T.small
  have H := T.sheets k T.mem
  let L := stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  rcases le_total (flatRadius y) (4*ρ) with h | h
  · obtain ⟨ty,_⟩ := T.tail hy h₁ h
    rw [seamMap_collar h]
    obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,hb,_⟩ := T.valid
    refine ⟨?_,?_,.inr (mem_iUnion.mpr ⟨⟨_,mark_mem j⟩,mem_iUnion.mpr ⟨j.2,T.patch ty⟩⟩)⟩
    · change chartPlane (L.symm (L (collarGraph (D j.1.val.val j.2) ρ e y))) = y
      rw [L.symm_apply_apply,(plane_collar (by linarith) h).1]
    · change ‖L (collarGraph (D j.1.val.val j.2) ρ e y)-L sphereChartXAxis‖ ≤ _
      rw [← map_sub,L.norm_map]
      exact (half_patch_local c1 c2 c3 c4 c5 d1 d2 d3 hρ (by linarith) hb
        (collar_patch T.valid T.side ty)).trans (by linarith)
  · have hs : y ∈ seamRing ρ := ⟨hy,h,h₂⟩
    rw [T.sheet hs]
    refine ⟨?_,(T.sect.space H T.shift hρ hρ1 hs).trans (by linarith),
      .inl (mem_iUnion.mpr ⟨⟨k,T.mem⟩,mem_image_of_mem _ (T.sect.cut H hρ hs)⟩)⟩
    rw [← markCoord_space,T.sect.coord y hs]

/-- The map covers the sheet near its points. -/
theorem seamData.sheet_nhds (T : seamData a o p ell ρ ζ e u D k j g) {y : Plane} (hy : y ∈ seamRing ρ)
    (h : flatRadius y < 9/2*ρ) :
    𝓝[outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k)] (outerSheet (4/5) (u k) (g y)) ≤
      map (seamMap a o p ρ e u D j g) (𝓝[halfPlane] y) := by
  have hρ := T.pos
  have hρ1 := T.small
  have H := T.sheets k T.mem
  obtain ⟨K,hK,lip⟩ := spacePlane_lipschitz
  let P := spacePlane (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  let Z₀ := stackPoint (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  let X := outerSheet (4/5) (u k) (g y)
  have sp : ‖X-Z₀‖ ≤ 31/2*ρ := T.sect.space H T.shift hρ hρ1 hy
  have eX : P X = y := by
    change spacePlane _ _ _ (outerSheet (4/5) (u k) (g y)) = y
    rw [← markCoord_space,T.sect.coord y hy]
  have near : ∀ᶠ Z in 𝓝 X, ‖Z-Z₀‖ < 157/10*ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt).eventually_lt_const
      (show ‖X-Z₀‖ < 157/10*ρ by linarith)
  have tend : Tendsto P (𝓝 X) (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have t : Tendsto (fun Z => K*‖Z-X‖) (𝓝 X) (𝓝 0) := by
      have : Tendsto (fun Z => ‖Z-X‖) (𝓝 X) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
      simpa using this.const_mul K
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ t
    filter_upwards [near] with Z hZ
    rw [← eX]
    exact lip _ _ _ Z X (by change ‖Z-Z₀‖ ≤ _; linarith) (sp.trans (by linarith))
  intro s hs
  have hs' : ∀ᶠ z in 𝓝 y, z ∈ halfPlane → seamMap a o p ρ e u D j g z ∈ s := eventually_nhdsWithin_iff.mp hs
  have rad : ∀ᶠ z in 𝓝 y, flatRadius z < 9/2*ρ := flatRadius_continuous.continuousAt.eventually_lt_const h
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,(tend.eventually rad).filter_mono nhdsWithin_le_nhds,
    (tend.eventually hs').filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with Z h₁ h₂ h₃ hZ
  obtain ⟨x,hx,rfl⟩ := hZ
  change flatRadius (spacePlane _ _ _ (outerSheet (4/5) (u k) x)) < _ at h₂
  change spacePlane _ _ _ (outerSheet (4/5) (u k) x) ∈ halfPlane →
    seamMap a o p ρ e u D j g (spacePlane _ _ _ (outerSheet (4/5) (u k) x)) ∈ s at h₃
  rw [← markCoord_space] at h₂ h₃
  obtain ⟨m,em⟩ := T.sect.unique H T.shift hρ hρ1 hx h₁.le h₂.le
  have := h₃ m.1
  rwa [T.sheet m,← em] at this

/-- The map covers the surface near its points. -/
theorem seamData.nhds (T : seamData a o p ell ρ ζ e u D k j g) {y : Plane} (hy : y ∈ halfPlane)
    (h₁ : 3*ρ ≤ flatRadius y) (h₂ : flatRadius y < 9/2*ρ) :
    𝓝[stackSurface a o p ell ρ u D] (seamMap a o p ρ e u D j g y) ≤
      map (seamMap a o p ρ e u D j g) (𝓝[halfPlane] y) := by
  classical
  have hρ := T.pos
  have hρ1 := T.small
  have H := T.sheets k T.mem
  let L := stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  let P := (D j.1.val.val j.2).patch ρ (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
  obtain ⟨_,_,_,nr⟩ := collar_graph T.valid (d := e) (by linarith) T.unit
  -- the patch
  have patch (h : flatRadius y ≤ 4*ρ) : 𝓝[P] (seamMap a o p ρ e u D j g y) ≤
      map (seamMap a o p ρ e u D j g) (𝓝[halfPlane] y) := by
    obtain ⟨ty,lt⟩ := T.tail hy h₁ h
    have e₁ : 𝓝[P] (L (collarGraph (D j.1.val.val j.2) ρ e y)) =
        map (fun y => L (collarGraph (D j.1.val.val j.2) ρ e y)) (𝓝[tailPlane (D j.1.val.val j.2).a ρ] y) := by
      rw [show (fun y => L (collarGraph (D j.1.val.val j.2) ρ e y)) = L ∘ collarGraph (D j.1.val.val j.2) ρ e from rfl,
        ← map_map,nr y ty lt]
      exact (L.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _).symm
    rw [seamMap_collar h,e₁]
    have e₂ : map (fun y => L (collarGraph (D j.1.val.val j.2) ρ e y)) (𝓝[tailPlane (D j.1.val.val j.2).a ρ] y) =
        map (seamMap a o p ρ e u D j g) (𝓝[tailPlane (D j.1.val.val j.2).a ρ] y) := by
      refine Filter.map_congr ?_
      filter_upwards [self_mem_nhdsWithin] with z hz using (seamMap_collar hz.2.2).symm
    rw [e₂]
    exact map_mono (nhdsWithin_mono _ fun z hz => hz.1)
  rcases lt_trichotomy (flatRadius y) (4*ρ) with h | h | h
  · obtain ⟨ty,_⟩ := T.tail hy h₁ h.le
    have ey : seamMap a o p ρ e u D j g y = L (collarGraph (D j.1.val.val j.2) ρ e y) := seamMap_collar h.le
    have nb := stack_patch_nhds hρ (by linarith) T.sheets T.patches (mark_mem j) j.2 (T.patch ty) (by
      have := (T.inverse hy h₁ h₂.le).1
      rw [ey] at this
      unfold stackRadius
      change flatRadius (spacePlane _ _ _ (L (collarGraph (D j.1.val.val j.2) ρ e y))) ≠ _
      rw [this]; exact h.ne)
    refine le_trans ?_ (patch h.le)
    rw [ey]
    exact nhdsWithin_le_iff.mpr nb
  · -- the rim
    have hs : y ∈ seamRing ρ := ⟨hy,h.ge,h₂.le⟩
    obtain ⟨ty,_⟩ := T.tail hy h₁ h.le
    have inS : seamMap a o p ρ e u D j g y ∈ outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) := by
      rw [T.sheet hs]; exact mem_image_of_mem _ (T.sect.cut H hρ hs)
    have inP : seamMap a o p ρ e u D j g y ∈ P := by
      rw [seamMap_collar h.le]; exact T.patch ty
    let A : Finset.Icc 1 ell ⊕ (Σ i : Finset.Ioo 0 ell, Fin (N i)) → Set ExteriorAmbient :=
      Sum.elim (fun l => outerSheet (4/5) (u l) '' stackCut a o p ell ρ l (u l))
        fun e => (D e.1 e.2).patch ρ (a e.1 e.2) (o e.1 e.2) (p e.1 e.2)
    let m₀ : Σ i : Finset.Ioo 0 ell, Fin (N i) := ⟨⟨_,mark_mem j⟩,j.2⟩
    have nb : A (.inl ⟨k,T.mem⟩) ∪ A (.inr m₀) ∈ 𝓝[stackSurface a o p ell ρ u D]
        (seamMap a o p ρ e u D j g y) := by
      refine two_piece_nhds (A := A) ?_ ?_ ?_
      · rintro (l | e)
        · exact H.closed l l.2
        · exact H.patch_closed e.1 e.1.2 e.2
      · rintro X (hX | hX)
        · obtain ⟨l,hl⟩ := mem_iUnion.mp hX
          exact mem_iUnion.mpr ⟨.inl l,hl⟩
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hX
          obtain ⟨j,hj⟩ := mem_iUnion.mp hi
          exact mem_iUnion.mpr ⟨.inr ⟨i,j⟩,hj⟩
      · rintro (l | f) n₁ n₂ hX
        · refine disjoint_left.mp (H.disjoint l l.2 fun e => n₁ ?_) inS hX
          exact congrArg Sum.inl (Subtype.ext e.symm)
        · exact disjoint_left.mp (T.patches fun h : f = m₀ => n₂ (congrArg Sum.inr h)) hX inP
    refine (nhdsWithin_le_iff.mpr nb).trans ?_
    rw [nhdsWithin_union]
    refine sup_le ?_ (patch h.le)
    have := T.sheet_nhds hs h₂
    rwa [← T.sheet hs] at this
  · have hs : y ∈ seamRing ρ := ⟨hy,h.le,h₂.le⟩
    have nb := (T.sect.nhds H T.shift hρ hρ1 hs h).2
    have := T.sheet_nhds hs h₂
    rw [T.sheet hs]
    exact (nhdsWithin_le_iff.mpr nb).trans this

theorem seamData.continuousOn (T : seamData a o p ell ρ ζ e u D k j g) :
    ContinuousOn (seamMap a o p ρ e u D j g) (halfRing (3*ρ) (9/2*ρ)) := by
  have hρ := T.pos
  have H := T.sheets k T.mem
  have cl (r₁ r₂ : ℝ) : IsClosed (halfRing r₁ r₂) := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const flatRadius_continuous).inter (isClosed_le flatRadius_continuous continuous_const))
  have eq : halfRing (3*ρ) (9/2*ρ) = halfRing (3*ρ) (4*ρ) ∪ seamRing ρ := by
    ext y
    constructor
    · rintro ⟨h₀,h₁,h₂⟩
      rcases le_total (flatRadius y) (4*ρ) with h | h
      · exact .inl ⟨h₀,h₁,h⟩
      · exact .inr ⟨h₀,h,h₂⟩
    · rintro (⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩)
      · exact ⟨h₀,h₁,by linarith⟩
      · exact ⟨h₀,by linarith,h₂⟩
  have c₁ : ContinuousOn (seamMap a o p ρ e u D j g) (halfRing (3*ρ) (4*ρ)) := by
    have c := (collar_graph T.valid (d := e) (by linarith [T.small]) T.unit).1
    refine ((stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)).continuous.comp_continuousOn
      (c.mono fun y hy => (T.tail hy.1 hy.2.1 hy.2.2).1)).congr fun y hy => seamMap_collar hy.2.2
  have c₂ : ContinuousOn (seamMap a o p ρ e u D j g) (seamRing ρ) :=
    (H.loc.cont.comp (T.sect.continuousOn H hρ) T.sect.base).congr fun y hy => T.sheet hy
  rw [eq]
  exact c₁.union_of_isClosed c₂ (cl _ _) (cl _ _)

end SteklovLean.Realization.Finite.StackOuter

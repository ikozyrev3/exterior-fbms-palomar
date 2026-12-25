module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.ArticleIntrinsicRank
public import SteklovLean.Realization.Finite.ArticlePolygonManifold
public import SteklovLean.Realization.Finite.ArticleSheetCaps
public import SteklovLean.Realization.Finite.ArticleStackingFilledSheets
public import SteklovLean.Realization.Finite.ArticleStackingRimCount
public import SteklovLean.Realization.Finite.ArticleStackingScale
public import SteklovLean.Realization.Finite.ArticleStackingSource

@[expose] public section

/-! The boundary of the actual stacking has `b` components for every number of
sheets at least three. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale
open ForceBallField CompactComplementEnds


/-- The physical rims and half-bridge edges satisfy the hypotheses of the
cycle count. -/
theorem stack_physical_rim_data (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (_ : 1 ≤ M) (w : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (y : StackingNormalizedHeightInput N M), ‖y.2.2‖ < C →
      stackingPhaseMetricSeparated N M w y.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| y →
      stackingLiftedDistinctGapPlacement
        (fun j => stackingShiftedPhase N M w y.2.1 ⟨0,by omega⟩ j)
        (fun j => stackingShiftedPhase N M w y.2.1 ⟨1,by omega⟩ j) →
      let ell := M+2
      let α := stackingPhysicalRadialGrowth ell (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w y) |Real.log τ|
      let a := stackingPhysicalAngle N M w y
      let u := stackingSheetField ell (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ y) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      let rim := fun k => stackBoundaryCurve (u k) '' retainedAngles (stackCut a o p ell ρ k (u k))
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ ∧ ∀ side,
          (D i j).corner ρ (a i j) (o i j) (p i j) side (-1) ∈ rim i ∧
          (D i j).corner ρ (a i j) (o i j) (p i j) side 1 ∈ rim (i+1) ∧
          ∀ k ∈ Finset.Icc 1 ell, k ≠ i → k ≠ i+1 →
            Disjoint (range ((D i j).edge ρ (a i j) (o i j) (p i j) side)) (rim k)) →
        (Pairwise fun x y : stackBridges (stackingHeightSourceCount N) ell =>
          Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
            ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2))) →
        ∃ σ δ : Bool → (i : ℕ) → Fin (stackingHeightSourceCount N i) → ℝ,
          stackRimData ell (stackingHeightSourceCount N) a
            (fun k => retainedAngles (stackCut a o p ell ρ k (u k))) σ δ (20*ρ) (min d 1)
            (fun k => stackBoundaryCurve (u k))
            (fun i j side => range ((D i j).edge ρ (a i j) (o i j) (p i j) side)) ∧
          stackingLiftedDistinctGapPlacement (N := N 0) (M := N 1 + 1) (a 1) (a 2) := by
  obtain ⟨κ,hκ,loc⟩ := rectangleSide_local
  let d' := min d 1
  have hd' : 0 < d' := by unfold d'; positivity
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stack_physical_windows N M hd,
    stack_physical_boundary_curves (C := C) N M hq hq1 hd,stack_adjacent_contact N M hd,
    stackFactor_small N M hκ,stack_middle_slope N M hd hκ,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-C)),
    h.eventually_lt_const (by positivity : 0 < d/3),
    hr.eventually_lt_const (by positivity : 0 < d'/100)]
    with τ win curves contact small slope ht ht1 hC hτd hρ
  change 0 < τ at ht
  intro hM w y hy sep data place ell α a u o p ρ rim D V disj
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < d'/100 at hρ
  have d1 : d' ≤ 1 := min_le_right _ _
  have hs : ‖y.2.2‖ < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hC,neg_le_abs (Real.log τ)]
  have WW := win w q y hq hq1 hs sep data
  have con := contact w q y hq hq1 hs sep data
  obtain ⟨cont,inj,_⟩ := curves w y hy sep data o p
  let n := stackingHeightSourceCount N
  let R := fun k => retainedAngles (stackCut a o p ell ρ k (u k))
  let g := fun k => stackBoundaryCurve (u k)
  let E := fun (i : ℕ) (j : Fin (n i)) side => range ((D i j).edge ρ (a i j) (o i j) (p i j) side)
  choose s t off iff using WW
  have low {i : ℕ} (h : 0 < i ∧ i < ell) : i ∈ Finset.Icc 1 ell :=
    Finset.mem_Icc.mpr ⟨h.1,h.2.le⟩
  have up {i : ℕ} (h : 0 < i ∧ i < ell) : i+1 ∈ Finset.Icc 1 ell :=
    Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  let mlow := fun {i : ℕ} (h : 0 < i ∧ i < ell) (j : Fin (n i)) =>
    (⟨⟨⟨i,h.2⟩,h.1,Or.inr rfl⟩,j⟩ : stackMarks ell n i)
  let mup := fun {i : ℕ} (h : 0 < i ∧ i < ell) (j : Fin (n i)) =>
    (⟨⟨⟨i,h.2⟩,h.1,Or.inl rfl⟩,j⟩ : stackMarks ell n (i+1))
  let σ : Bool → (i : ℕ) → Fin (n i) → ℝ := fun c i j =>
    if h : 0 < i ∧ i < ell then
      if c then s (i+1) (up h) (mup h j) else s i (low h) (mlow h j) else 0
  let δ : Bool → (i : ℕ) → Fin (n i) → ℝ := fun c i j =>
    if h : 0 < i ∧ i < ell then
      if c then t (i+1) (up h) (mup h j) else t i (low h) (mlow h j) else 0
  have σ0 {i} (h : 0 < i ∧ i < ell) (j) : σ false i j = s i (low h) (mlow h j) := by
    simp [σ,h]
  have σ1 {i} (h : 0 < i ∧ i < ell) (j) : σ true i j = s (i+1) (up h) (mup h j) := by
    simp [σ,h]
  have δ0 {i} (h : 0 < i ∧ i < ell) (j) : δ false i j = t i (low h) (mlow h j) := by
    simp [δ,h]
  have δ1 {i} (h : 0 < i ∧ i < ell) (j) : δ true i j = t (i+1) (up h) (mup h j) := by
    simp [δ,h]
  have ang (i : ℕ) (hi : i < M+1) (j : Fin (N i+1)) :
      a (i+1) j = stackingShiftedPhase N M w y.2.1 ⟨i,hi⟩ j :=
    stackingPhysicalAngle_active N M w y ⟨i,hi⟩ j
  have base : stackRimWindows ell n a R σ δ (20*ρ) d' := by
    refine ⟨⟨by linarith,d1⟩,?_,?_,?_,?_⟩
    · intro c i h0 h1 j
      cases c
      · rw [σ0 ⟨h0,h1⟩,δ0 ⟨h0,h1⟩]
        obtain ⟨⟨x1,x2⟩,⟨x3,x4⟩,_⟩ := off i (low ⟨h0,h1⟩) (mlow ⟨h0,h1⟩ j)
        exact ⟨⟨x1,x2.trans (by linarith)⟩,⟨lt_trans (by positivity : 0 < 2*ρ) x3,x4⟩⟩
      · rw [σ1 ⟨h0,h1⟩,δ1 ⟨h0,h1⟩]
        obtain ⟨⟨x1,x2⟩,⟨x3,x4⟩,_⟩ := off (i+1) (up ⟨h0,h1⟩) (mup ⟨h0,h1⟩ j)
        exact ⟨⟨x1,x2.trans (by linarith)⟩,⟨lt_trans (by positivity : 0 < 2*ρ) x3,x4⟩⟩
    · intro k hk φ
      refine (iff k hk φ).trans ⟨?_,?_⟩
      · intro H i h0 h1 j
        refine ⟨?_,?_⟩
        · rintro rfl
          rw [σ0 ⟨h0,h1⟩,δ0 ⟨h0,h1⟩]
          exact H (mlow ⟨h0,h1⟩ j)
        · rintro rfl
          rw [σ1 ⟨h0,h1⟩,δ1 ⟨h0,h1⟩]
          exact H (mup ⟨h0,h1⟩ j)
      · rintro H ⟨⟨⟨i,h1⟩,h0,hik⟩,j⟩
        dsimp only at h0 hik j
        have hk' := Finset.mem_Icc.mp hk
        rcases hik with e|e
        · obtain rfl : k = i+1 := by omega
          have := (H i h0 h1 j).2 rfl
          rw [σ1 ⟨h0,h1⟩,δ1 ⟨h0,h1⟩] at this
          exact this
        · subst e
          have := (H i h0 h1 j).1 rfl
          rw [σ0 ⟨h0,h1⟩,δ0 ⟨h0,h1⟩] at this
          exact this
    · intro i h0 h1 j j' hne
      obtain ⟨i,rfl⟩ : ∃ l, i = l+1 := ⟨i-1,by omega⟩
      rw [ang i (by omega),ang i (by omega)]
      exact (min_le_left d 1).trans_lt (sep.1 ⟨i,by omega⟩ j j' hne)
    · intro i h0 h1 j j'
      obtain ⟨i,rfl⟩ : ∃ l, i = l+1 := ⟨i-1,by omega⟩
      rw [ang (i+1) (by omega),ang i (by omega)]
      exact (min_le_left d 1).trans_lt (sep.2 ⟨i,by omega⟩ j j')
  have L (i : ℕ) (h : 0 < i ∧ i < ell) (j) (side) :
      localEdgeSet (a i j) (o i j) (p i j) ρ side (E i j side) := by
    have hb := (stack_middle_bound hq hq1 ht ht1 hs sep (by linarith : 3*τ ≤ d) data i h j).1.trans
      small
    have hp := (slope w q y hq hq1 hs sep data i h j).2
    obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,e,_⟩ := (V i (Finset.mem_Ioo.mpr h) j).1
    exact loc c1 c2 c3 c4 c5 d1 d2 d3 d4 (by linarith) hb hp _ _ _ e (a i j) side
  have small60 (c side : Bool) {i} (h : 0 < i ∧ i < ell) (j) :
      |((a i j + ((if side then δ c i j else σ c i j : ℝ) : Real.Angle)) - a i j).toReal| ≤
        60*ρ := by
    have hb := base.abs_offset c side h.1 h.2 j
    rw [add_sub_cancel_left,angle_small_toReal (hb.trans (by linarith))]
    linarith
  -- a retained rim point on an adjacent edge is the window exit
  have key0 {i} (h : 0 < i ∧ i < ell) (j) (side) (φ) (hφ : φ ∈ R i) (hX : g i φ ∈ E i j side) :
      φ = a i j + ((if side then δ false i j else σ false i j : ℝ) : Real.Angle) := by
    obtain ⟨n1,n2,n3⟩ := L i h j side _ hX
    refine con i (low h) (mlow h j) side φ hφ _ (base.exit_mem side h.1 h.2 j).1 n1 n2 n3
      (small60 false side h j) ?_
    obtain ⟨_,_,x3,x4⟩ := off i (low h) (mlow h j)
    rw [σ0 h,δ0 h]
    cases side
    · exact x3.trans (by simp [sideSign])
    · exact x4.trans (by simp [sideSign])
  have key1 {i} (h : 0 < i ∧ i < ell) (j) (side) (φ) (hφ : φ ∈ R (i+1))
      (hX : g (i+1) φ ∈ E i j side) :
      φ = a i j + ((if side then δ true i j else σ true i j : ℝ) : Real.Angle) := by
    obtain ⟨n1,n2,n3⟩ := L i h j side _ hX
    refine con (i+1) (up h) (mup h j) side φ hφ _ (base.exit_mem side h.1 h.2 j).2 n1 n2 n3
      (small60 true side h j) ?_
    obtain ⟨_,_,x3,x4⟩ := off (i+1) (up h) (mup h j)
    rw [σ1 h,δ1 h]
    cases side
    · exact x3.trans (by simp [sideSign])
    · exact x4.trans (by simp [sideSign])
  have sub (i j side) : E i j side ⊆ (D i j).patch ρ (a i j) (o i j) (p i j) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨(x,sideAngle side),rfl⟩,rfl⟩
  have H : stackRimData ell n a R σ δ (20*ρ) d' g E := by
    refine ⟨base,?_,?_,?_,?_,?_⟩
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      obtain ⟨k,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
      exact cont ⟨k,by omega⟩
    · intro k hk l hl φ hφ ψ hψ e
      have hk' := Finset.mem_Icc.mp hk
      have hl' := Finset.mem_Icc.mp hl
      obtain ⟨k,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
      obtain ⟨l,rfl⟩ : ∃ m, l = m+1 := ⟨l-1,by omega⟩
      obtain ⟨h1,h2⟩ := inj ⟨k,by omega⟩ ⟨l,by omega⟩ φ hφ ψ hψ e
      exact ⟨by have := congrArg Fin.val h1; simp at this; omega,h2⟩
    · intro i h0 h1 j side
      have v := V i (Finset.mem_Ioo.mpr ⟨h0,h1⟩) j
      obtain ⟨e0,e1⟩ := (D i j).edge_ends (a i j) (o i j) (p i j) side pos
      refine ⟨((D i j).edge_embedding _ _ _ side v.1).isEmbedding.toHomeomorph,?_,?_⟩
      · obtain ⟨φ,hφ,eq⟩ := (v.2 side).1
        change (D i j).edge ρ (a i j) (o i j) (p i j) side ⟨0,by simp⟩ = _
        rw [e0,← eq,← key0 ⟨h0,h1⟩ j side φ hφ ⟨_,e0.trans eq.symm⟩]
      · obtain ⟨φ,hφ,eq⟩ := (v.2 side).2.1
        change (D i j).edge ρ (a i j) (o i j) (p i j) side ⟨1,by simp⟩ = _
        rw [e1,← eq,← key1 ⟨h0,h1⟩ j side φ hφ ⟨_,e1.trans eq.symm⟩]
    · intro i h0 h1 i' h0' h1' j j' side side' hne
      by_cases e : (⟨⟨i,Finset.mem_Ioo.mpr ⟨h0,h1⟩⟩,j⟩ : stackBridges n ell) =
          ⟨⟨i',Finset.mem_Ioo.mpr ⟨h0',h1'⟩⟩,j'⟩
      · obtain ⟨e1,e2⟩ := Sigma.mk.inj e
        obtain rfl : i = i' := congrArg Subtype.val e1
        obtain rfl := eq_of_heq e2
        exact (L i ⟨h0,h1⟩ j side).disjoint_sides (L i ⟨h0,h1⟩ j side')
          fun hh => hne (by rw [hh])
      · exact (disj e).mono (sub i j side) (sub i' j' side')
    · intro i h0 h1 j side k hk φ hφ hX
      by_cases e : k = i
      · subst e
        exact Or.inl ⟨rfl,key0 ⟨h0,h1⟩ j side φ hφ hX⟩
      · by_cases e' : k = i+1
        · subst e'
          exact Or.inr ⟨rfl,key1 ⟨h0,h1⟩ j side φ hφ hX⟩
        · exact (disjoint_left.mp ((V i (Finset.mem_Ioo.mpr ⟨h0,h1⟩) j).2 side |>.2.2 k hk e e')
            hX ⟨φ,hφ,rfl⟩).elim
  refine ⟨σ,δ,H,?_⟩
  rw [show a 1 = _ from funext (ang 0 (by omega)),show a 2 = _ from funext (ang 1 (by omega))]
  exact place

/-- The contact set of the physical stacking consists of `b` circles. -/
theorem stack_physical_rim_count (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ} {γ b : ℕ} [NeZero b]
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d)
    (h₁ : N 0 + 1 = γ + b) (h₂ : N 1 + 1 = γ + 1) (one : ∀ i, 2 ≤ i → N i = 0) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (_ : 1 ≤ M) (w : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (y : StackingNormalizedHeightInput N M), ‖y.2.2‖ < C →
      stackingPhaseMetricSeparated N M w y.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| y →
      stackingLiftedDistinctGapPlacement
        (fun j => stackingShiftedPhase N M w y.2.1 ⟨0,by omega⟩ j)
        (fun j => stackingShiftedPhase N M w y.2.1 ⟨1,by omega⟩ j) →
      let ell := M+2
      let α := stackingPhysicalRadialGrowth ell (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w y) |Real.log τ|
      let a := stackingPhysicalAngle N M w y
      let u := stackingSheetField ell (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ y) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      let rim := fun k => stackBoundaryCurve (u k) '' retainedAngles (stackCut a o p ell ρ k (u k))
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ ∧ ∀ side,
          (D i j).corner ρ (a i j) (o i j) (p i j) side (-1) ∈ rim i ∧
          (D i j).corner ρ (a i j) (o i j) (p i j) side 1 ∈ rim (i+1) ∧
          ∀ k ∈ Finset.Icc 1 ell, k ≠ i → k ≠ i+1 →
            Disjoint (range ((D i j).edge ρ (a i j) (o i j) (p i j) side)) (rim k)) →
        (Pairwise fun x y : stackBridges (stackingHeightSourceCount N) ell =>
          Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
            ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2))) →
        Nat.card (ConnectedComponents (↥(stackRim a o p ell ρ u D))) = b ∧
          Nonempty ((Fin b × Circle) ≃ₜ ↥(stackRim a o p ell ρ u D)) := by
  filter_upwards [stack_physical_rim_data N M (C := C) hq hq1 hd] with τ H
  intro hM w y hy sep data place ell α a u o p ρ rim D V disj
  obtain ⟨σ,δ,R,pl⟩ := H hM w y hy sep data place D V disj
  exact R.count (γ := γ) (by omega) h₁ h₂ (fun i hi _ => one i hi) pl

/-- The properties of the constructed stacking `S` with `m+2` sheets, apart from its curvature: it is closed, path
connected, exterior, with one end for each sheet; it meets the unit sphere in the retained rims and the bridge edges;
it has a unit normal that alternates on the sheets and a scale function; it is the attachment of the bridge strips to
the disjoint cut sheets, a topological surface with boundary; for `m ≥ 1` it has `B+1` boundary circles and the
rank `2*gamma` after capping. -/
def stackPregluing {N : ℕ → ℕ} (gamma B m : ℕ) (a : (i : ℕ) → Fin (N i) → Real.Angle) (o p : (i : ℕ) → Fin (N i) → ℝ)
    (ρ δ C₀ : ℝ) (u : ℕ → stackCylinder → ℝ) (D : (i : ℕ) → Fin (N i) → StackHalfBridge) : Prop :=
    let S := stackSurface a o p (m+2) ρ u D
    IsClosed S ∧ IsPathConnected S ∧ Nat.card (SourceEnd ↥S) = m+2 ∧
    S ⊆ {X | 1 ≤ ‖X‖} ∧ S ∩ {X | ‖X‖ = 1} = stackRim a o p (m+2) ρ u D ∧
    (∃ ν, unitNormalOn S ν ∧ ∀ k ∈ Finset.Icc 1 (m+2), ∀ q ∈ stackCut a o p (m+2) ρ k (u k),
      ∀ (z : ℝ × ℝ) (Φ : ℝ × ℝ → ExteriorAmbient), z.1 = q.1 →
      (z.2 : AddCircle (2*Real.pi)) = q.2 → sheetExt (u k) z Φ →
      ν (outerSheet (4/5) (u k) q) = (-1:ℝ)^k • unitCross (fderiv ℝ Φ z)) ∧
    (∃ (sc : (i : ℕ) → Fin (N i) → ExteriorAmbient → ℝ)
      (R : ExteriorAmbient → ℝ),
      (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
        (D i j).placedScale ρ (a i j) (o i j) (p i j) (sc i j)) ∧
      stackingScale a o p (m+2) ρ δ u D sc R ∧
      stackingScaleEnds a o p (m+2) ρ δ C₀ u R) ∧
    let F := stackStrips a o p (m+2) ρ D
    let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p (m+2) ρ k (u k)
    S = stackSheets a o p (m+2) ρ u ∪ ⋃ x, range (F x) ∧
    (∀ k ∈ Finset.Icc 1 (m+2), IsPathConnected (sheet k)) ∧
    (∀ k ∈ Finset.Icc 1 (m+2), ∀ l ∈ Finset.Icc 1 (m+2), k ≠ l →
      Disjoint (sheet k) (sheet l)) ∧
    (∀ x : stackBridges N (m+2),
      range (startEdge (F x)) ⊆ sheet x.1 ∧ range (endEdge (F x)) ⊆ sheet (x.1+1)) ∧
    realizesAttachment (stackSheets a o p (m+2) ρ u) (⋃ x, range (F x))
      (fun z : Σ _ : stackBridges N (m+2), ↥coreAngles =>
        startEdge (F z.1) z.2)
      (fun z : Σ _ : stackBridges N (m+2), ↥coreAngles =>
        endEdge (F z.1) z.2) (bridgeFamilyMap F) ∧
    hasRimAtlas (fun x : ↥S => ‖x.val‖ = 1) ∧
    filledSheetFamily S (fun k : Fin (m+2) => sheet (k.val+1)) (fun x => range (F x)) ∧
    (1 ≤ m → Nat.card (ConnectedComponents (↥(S ∩ {X | ‖X‖ = 1}))) = B+1 ∧
      Nonempty ((Fin (B+1) × Circle) ≃ₜ ↥(S ∩ {X | ‖X‖ = 1})) ∧
      surfaceWithRim S (B+1) ∧ sheetCaps S (Fin (m+2)) (B+1) ∧
      markedCapRank {x : ↥S | ‖x.val‖ = 1} (2*gamma))


end SteklovLean.Realization.Finite.BridgeScale

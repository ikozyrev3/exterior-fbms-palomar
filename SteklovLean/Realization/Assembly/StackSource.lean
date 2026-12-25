module

public import Batteries.Tactic.OpenPrivate
public import SteklovLean.Realization.Embedding.OuterStack
public import SteklovLean.Realization.Finite.ArticleStackedCapRank
public import SteklovLean.Realization.Finite.ArticleStackingBoundaryCount
public import SteklovLean.Realization.Finite.ArticleStackingConnected
public import SteklovLean.Realization.Finite.ArticleStackingPhysicalOriented
public import SteklovLean.Realization.Finite.ArticleStackingRimAtlas
public import SteklovLean.Realization.Finite.StackMiddleNeumann

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The source of the common family of stackings

`stacking_surface_source`, `stacking_source_size` and `stacking_surface_small` of the full development construct
the stackings separately; each of them keeps a different part of what is known about the middle graphs. The source theorem of
this file, `stacking_source_small`, keeps all of it: the base points of the middle graphs are smaller than an arbitrary positive
number that may depend on every constant fixed before (`W`, `q`, `C`, `d`), the lifted angles are separated, the Neumann
condition holds on the edge, and the outer collars have the size `halfOuterSize`. The construction is that of `stacking_surface_source`. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.ForceBallField SteklovLean.CompactComplementEnds
open SteklovLean.Realization.Embedding
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
private abbrev Plane := ℝ × ℝ

/-- `stackMiddleGraph` with separated angles and base points smaller than `κ`. -/
def smallStackGraph {N : ℕ → ℕ} (κ d : ℝ) (W : Plane → Plane) (ell : ℕ) (r : ℝ)
    (a : (i : ℕ) → Fin (N i) → Real.Angle) (s : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ)
    (b p : ℝ) (i : ℕ) (j : Fin (N i)) (B : ℝ → ℝ → ℝ) : Prop :=
  ∃ (ψ : middlePoles N i → ℝ) (X : Plane → Plane),
    (middleLifts a i ell (show AddCircle (2*Real.pi) from a i j) ψ ∧
      ∀ l, ψ l ∈ Icc (min d 3) (2*Real.pi - min d 3)) ∧
    (∀ y ∈ Metric.ball (0:Plane) r, ‖X y‖ < κ ∧
      middleSurface W (((b,p),((α i + α (i+1))/2,(middleWeight s i ell,ψ))),X y) =
        (y,Function.uncurry B y)) ∧
    Function.uncurry B 0 = 0 ∧ fderiv ℝ (Function.uncurry B) 0 = 0 ∧
    ∀ t : ℝ, |t| < r → fderiv ℝ (Function.uncurry B) (0,t) (1,0) = 0

theorem smallStackGraph.toStack {N : ℕ → ℕ} {κ d : ℝ} {W : Plane → Plane} {ell : ℕ} {r : ℝ}
    {a : (i : ℕ) → Fin (N i) → Real.Angle} {s : (i : ℕ) → Fin (N i) → ℝ} {α : ℕ → ℝ}
    {b p : ℝ} {i : ℕ} {j : Fin (N i)} {B : ℝ → ℝ → ℝ} (h : smallStackGraph κ d W ell r a s α b p i j B) :
    stackMiddleGraph W ell r a s α b p i j B := by
  obtain ⟨ψ,X,li,gr,h⟩ := h
  exact ⟨ψ,X,li.1,fun y hy => (gr y hy).2,h⟩

theorem smallStackGraph.mono {N : ℕ → ℕ} {κ κ' d : ℝ} {W : Plane → Plane} {ell : ℕ} {r : ℝ}
    {a : (i : ℕ) → Fin (N i) → Real.Angle} {s : (i : ℕ) → Fin (N i) → ℝ} {α : ℕ → ℝ}
    {b p : ℝ} {i : ℕ} {j : Fin (N i)} {B : ℝ → ℝ → ℝ} (h : smallStackGraph κ d W ell r a s α b p i j B)
    (hκ : κ ≤ κ') : smallStackGraph κ' d W ell r a s α b p i j B := by
  obtain ⟨ψ,X,li,gr,h⟩ := h
  exact ⟨ψ,X,li,fun y hy => ⟨(gr y hy).1.trans_le hκ,(gr y hy).2⟩,h⟩

/-- `stack_surface_sphere` of the full development with the size of the outer collars and middle graphs with base points smaller than `κ₀ W`. -/
theorem stack_surface_sphere_all (N : ℕ → ℕ) (M : ℕ) {q C d r : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (hC : 0 < C) (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (κ₀ : (Plane → Plane) → ℝ) (hκ₀ : ∀ W, 0 < κ₀ W) :
    ∃ (W : Plane → Plane) (δ₀ r₀ A A₁ C₁ : ℝ), marksInverse W δ₀ ∧ 0 < r₀ ∧ 0 < A ∧ 0 < A₁ ∧ 0 < C₁ ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle)
      (y : StackingNormalizedHeightInput N M) (f : StackingFinitePhases N M) (χ : ℝ → ℝ),
      ‖f‖ ≤ r → y.1 = 1/|Real.log τ| → ‖y.2.2‖ < C →
      stackingPhaseMetricSeparated N M w y.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| y →
      stackingPhysicalExactEquations N M w q τ |Real.log τ| y f →
      ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) → tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) →
      0 < forceMass χ →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w y) |Real.log τ|
      let a := stackingPhysicalAngle N M w y
      let s := stackingPhysicalWaist N M w q τ y
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      let rim := fun k => stackBoundaryCurve (u k) '' retainedAngles (stackCut a o p (M+2) ρ k (u k))
      ∃ (B : (i : ℕ) → Fin (stackingHeightSourceCount N i) → ℝ → ℝ → ℝ)
        (O : (i : ℕ) → Fin (stackingHeightSourceCount N i) → ℝ → Plane → ℝ),
        let D := fun i j => halfBridgeOf χ (s i j) (stackGapSlope (M+2) a s α i j) (B i j)
          (stackGap W (M+2) a s α i j) (O i j)
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ ∧ ∀ side,
          (D i j).corner ρ (a i j) (o i j) (p i j) side (-1) ∈ rim i ∧
          (D i j).corner ρ (a i j) (o i j) (p i j) side 1 ∈ rim (i+1) ∧
          ∀ k ∈ Finset.Icc 1 (M+2), k ≠ i → k ≠ i+1 →
            Disjoint (range ((D i j).edge ρ (a i j) (o i j) (p i j) side)) (rim k)) ∧
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          ((D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧ (D i j).hasNormal ρ ∧
            ∃ sc, (D i j).hasScale ρ sc) ∧
          ∃ g₁ g₂ : Plane → stackCylinder,
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
              ((D i j).outer (-1)) ∧
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
              ((D i j).outer 1)) ∧
        stackSurface a o p (M+2) ρ u D ⊆ {X | 1 ≤ ‖X‖} ∧
        stackSurface a o p (M+2) ρ u D ∩ {X | ‖X‖ = 1} = stackRim a o p (M+2) ρ u D ∧
        ∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          smallStackGraph (κ₀ W) d W (M+2) r₀ a s α (o i j) (p i j) i j (B i j) ∧
          halfInnerData A r₀ τ (s i j) (stackGapSlope (M+2) a s α i j) β (B i j)
            (stackGap W (M+2) a s α i j) ∧
          (InitialError.halfOuterData A₁ τ β (B i j) (stackGap W (M+2) a s α i j) (O i j) ∧
            halfOuterSize C₁ τ (B i j) (stackGap W (M+2) a s α i j) (O i j)) := by
  obtain ⟨W,δ₀,hW,bridges⟩ := stack_half_bridges N M (b := r) hq hq1 hC hd hβ hβ1
  obtain ⟨κ,hκ,outer⟩ := InitialError.stacking_half_outer hW N M hq hq1 hC hd hβ hβ1
  obtain ⟨κ₁,hκ₁,size⟩ := stacking_half_outer_size hW N M hq hq1 hC hd hβ hβ1
  obtain ⟨κ',hκ',neu⟩ := stack_middle_neumann hW N M hd
  obtain ⟨r₀,A,hr₀,hA,bridges⟩ := bridges (min (min (min κ κ₁) κ') (κ₀ W)) (lt_min (lt_min (lt_min hκ hκ₁) hκ') (hκ₀ W))
  obtain ⟨A₁,hA₁,outer⟩ := outer A r₀ hA hr₀
  obtain ⟨C₁,hC₁,size⟩ := size A r₀ hA hr₀
  refine ⟨W,δ₀,r₀,A,A₁,C₁,hW,hr₀,hA,hA₁,hC₁,?_⟩
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [bridges,outer,size,neu,stack_edges_miss N M hq hq1.le hC hd hA,
    stack_physical_exterior N M,
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C)] with τ G Q Z neu miss ext hρ hlog
  intro w y f χ hf hy1 hy sep data ex hc he hs hn hm α a s u o p ρ rim
  have hys : ‖y.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have J (i : ℕ) (j : Fin (stackingHeightSourceCount N i)) :
      ∃ (B : ℝ → ℝ → ℝ) (O : ℝ → Plane → ℝ), i ∈ Finset.Ioo 0 (M+2) →
        let D := halfBridgeOf χ (s i j) (stackGapSlope (M+2) a s α i j) B
          (stackGap W (M+2) a s α i j) O
        ((D.patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧ D.hasNormal ρ ∧
            ∃ sc, D.hasScale ρ sc) ∧
          ∃ g₁ g₂ : Plane → stackCylinder,
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
              (D.outer (-1)) ∧
            stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
              (D.outer 1)) ∧
        (D.valid ρ ∧ ∀ side, D.corner ρ (a i j) (o i j) (p i j) side (-1) ∈ rim i ∧
          D.corner ρ (a i j) (o i j) (p i j) side 1 ∈ rim (i+1) ∧
          ∀ k ∈ Finset.Icc 1 (M+2), k ≠ i → k ≠ i+1 →
            Disjoint (range (D.edge ρ (a i j) (o i j) (p i j) side)) (rim k)) ∧
        smallStackGraph (κ₀ W) d W (M+2) r₀ a s α (o i j) (p i j) i j B ∧
        halfInnerData A r₀ τ (s i j) (stackGapSlope (M+2) a s α i j) β B
          (stackGap W (M+2) a s α i j) ∧
        (InitialError.halfOuterData A₁ τ β B (stackGap W (M+2) a s α i j) O ∧
          halfOuterSize C₁ τ B (stackGap W (M+2) a s α i j) O) := by
    by_cases hi : i ∈ Finset.Ioo 0 (M+2)
    · obtain ⟨ψ,X,B,O,li,gr,B0,dB,V,E,K,P,⟨_,nor⟩,g₁,g₂,S₁,S₂⟩ :=
        G w y f χ hf hy1 hy sep data ex hc he hs hn hm i (Finset.mem_Ioo.mp hi) j
      exact ⟨B,O,fun _ => ⟨⟨⟨P,nor⟩,g₁,g₂,S₁,S₂⟩,⟨V,fun side => ⟨(K side).1,(K side).2,fun k hk h1 h2 =>
        miss w y hy sep data i (Finset.mem_Ioo.mp hi) j _ V E side k hk h1 h2⟩⟩,
        ⟨ψ,X,li,fun y hy => ⟨(gr y hy).1.2.trans_le (min_le_right _ _),(gr y hy).2⟩,B0.1,dB,by
          obtain ⟨⟨k,t,mg⟩,_⟩ := B0.2
          exact neu w q y hq hq1.le hys sep data i (Finset.mem_Ioo.mp hi) j ψ X _ r₀ li.2
            (fun y hy => ⟨(gr y hy).1.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)),(gr y hy).2⟩)
            (fun y hy => ((mg β hβ hβ1).smooth.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp))⟩,B0.2,
        Q w y hy1 hy sep data ex.1 i (Finset.mem_Ioo.mp hi) j ψ X B li.1 li.2
          (fun y hy => ⟨(gr y hy).1.2.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),(gr y hy).2⟩) B0.2 O g₁ g₂ S₁ S₂,
        Z w y hy1 hy sep data ex.1 i (Finset.mem_Ioo.mp hi) j ψ X B li.1 li.2
          (fun y hy => ⟨(gr y hy).1.2.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),(gr y hy).2⟩) B0.2 O g₁ g₂ S₁ S₂⟩⟩
    · exact ⟨0,0,fun h => absurd h hi⟩
  choose B O H using J
  refine ⟨B,O,fun i hi j => (H i j hi).2.1,fun i hi j => (H i j hi).1,?_⟩
  rw [← and_assoc]
  refine ⟨?_,fun i hi j => (H i j hi).2.2⟩
  exact stackSurface_slice (by change 4*Real.sqrt τ < 1; linarith)
    (fun k hk x hx => ext w q y hq hq1.le hys data k hk x hx) (fun i hi j => (H i j hi).2.1.1)

/-- **The source of the common family of stackings**: `stacking_surface_source` of the full development with the size of the outer collars and
middle graphs whose base points are smaller than `κ₀ W q C d`, for an arbitrary positive function `κ₀`. -/
theorem stacking_source_small (gamma B m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (κ₀ : (Plane → Plane) → ℝ → ℝ → ℝ → ℝ) (hκ₀ : ∀ W q C d, 0 < κ₀ W q C d) :
    let n := stackingPhaseCountExcess gamma B
    ∃ v : (i : ℕ) → Fin (n i+1) → Real.Angle, v 0 = stackingFirstPolygon (n 0+1) ∧
      ∀ eps : ℝ, 0 < eps → ∃ (q r δ C₀ δ₀ r₀ A A₁ C₁ C d : ℝ) (psi : ℝ × StackingFinitePhases n m →
          StackingFinitePhases n m × StackingHeightVariables n m) (W : Plane → Plane) (χ : ℝ → ℝ),
        0 < q ∧ q < min eps 1 ∧ 0 < r ∧ (0 < δ ∧ δ ≤ 1/8) ∧ 0 < C₀ ∧ marksInverse W δ₀ ∧ 0 < r₀ ∧
        (0 < A ∧ 0 < C₁ ∧ 0 < C ∧ 0 < d) ∧
        (ContDiff ℝ ∞ χ ∧ (∀ x, χ (-x) = χ x) ∧ tsupport χ ⊆ Ioo (-1) 1 ∧ (∀ x, 0 ≤ χ x) ∧
          0 < forceMass χ) ∧ ContDiffAt ℝ ∞ psi 0 ∧
        ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f : StackingFinitePhases n m, ‖f‖ ≤ r →
          let y : StackingNormalizedHeightInput n m := (1/|Real.log τ|,psi (1/|Real.log τ|,f))
          let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
            (stackingPhysicalHeightOffset n m v y) |Real.log τ|
          let a := stackingPhysicalAngle n m v y
          let s := stackingPhysicalWaist n m v q τ y
          let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
          let o := stackMiddle a u
          let p := stackMiddleSlope a u
          let ρ := Real.sqrt τ
          stackingPhysicalExactEquations n m v q τ |Real.log τ| y f ∧
          (‖y.2.2‖ < C ∧ stackingPhaseMetricSeparated n m v y.2.1 d ∧
            stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| y) ∧
          ∃ (E : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ)
            (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Plane → ℝ),
            let D := fun i j => halfBridgeOf χ (s i j) (stackGapSlope (m+2) a s α i j) (E i j)
              (stackGap W (m+2) a s α i j) (O i j)
            (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ ∧
              (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧ (D i j).hasNormal ρ) ∧
            (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
              (smallStackGraph (κ₀ W q C d) d W (m+2) r₀ a s α (o i j) (p i j) i j (E i j) ∧
                halfInnerData A r₀ τ (s i j) (stackGapSlope (m+2) a s α i j) β (E i j)
                  (stackGap W (m+2) a s α i j) ∧
                (InitialError.halfOuterData A₁ τ β (E i j) (stackGap W (m+2) a s α i j) (O i j) ∧
                  halfOuterSize C₁ τ (E i j) (stackGap W (m+2) a s α i j) (O i j))) ∧
              ∃ g₁ g₂ : Plane → stackCylinder,
                stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (m+2) ρ i) g₁
                  (O i j (-1)) ∧
                stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (m+2) ρ (i+1))
                  g₂ (O i j 1)) ∧
            stackPregluing gamma B m a o p ρ δ C₀ u D := by
  intro n
  obtain ⟨v,hv,K,hK,fam⟩ := stacking_exists_source_normalized_physical_ends gamma B m
  refine ⟨v,hv,fun eps heps => ?_⟩
  obtain ⟨q,d,r,C,L,τ₀,hq,hqe,hd,hr,hC,hL,ht0,ht01,psi,_,smooth,_,_,H⟩ := fam eps heps
  obtain ⟨χ,hc,he,hs,hn,hm⟩ := exists_force_cutoff
  have hq1 : q < 1 := hqe.trans_le (min_le_right _ _)
  obtain ⟨W,δ₀,r₀,A,A₁,C₁,hW,hr₀,hA,_,hC₁,G⟩ := stack_surface_sphere_all n m (r := r/2) hq hq1 hC hd hβ hβ1 (fun W => κ₀ W q C d) (fun W => hκ₀ W q C d)
  obtain ⟨δ,C₀,hδ,hδ1,hC₀,scales⟩ := stack_physical_scale n m hq hq1.le hC hd hA
  refine ⟨q,r/2,δ,C₀,δ₀,r₀,A,A₁,C₁,C,d,psi,W,χ,hq,hqe,by positivity,⟨hδ,hδ1⟩,hC₀,hW,hr₀,⟨hA,hC₁,hC,hd⟩,⟨hc,he,hs,hn,hm⟩,smooth,?_⟩
  filter_upwards [G,self_mem_nhdsWithin,(eventually_lt_nhds ht0).filter_mono nhdsWithin_le_nhds,
    stack_physical_connected n m (C := C) hq hq1.le hd,stack_sheets_connected n m (C := C) hq hq1.le hd,
    stack_patch_sheets n m hq hq1.le hC hd hA,stack_patches_disjoint n m hq hq1.le hC hd hA,
    stack_physical_local n m (C := C) hq hq1.le hd,
    stack_physical_rim_count n m (C := C) (γ := gamma) (b := B+1) hq hq1.le hd (by
      change gamma+B+1 = _; omega) rfl (fun i hi => by
      change stackingPhaseCountExcess gamma B i = 0
      unfold stackingPhaseCountExcess
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]),
    (show Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) by
      simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const
        (by norm_num : (0:ℝ) < 1/4),
    stackCut_geometry (E := Σ i : Finset.Ioo 0 (m+2), Fin (stackingHeightSourceCount n i))
      n m (C := C) hq hq1.le hd,
    stack_physical_rim_data n m (C := C) hq hq1.le hd,stack_physical_exterior n m,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C),
    stack_physical_oriented n m hq hq1.le hC hd hA,scales]
    with τ G ht hτ conn sconn contact disj loc count hρ1 geo rdata sext hlog ori scl
      f hf y α a s u o p ρ
  obtain ⟨⟨_,_,_,ex,sep,_,hY,_,gaps,_,_⟩,data⟩ := H τ f ht hτ hf
  obtain ⟨E,O,V,T,ext,slice,mids⟩ := G v y f χ hf rfl hY sep data ex hc he hs hn hm
  refine ⟨ex,⟨hY,sep,data⟩,E,O,fun i hi j => ⟨(V i hi j).1,(T i hi j).1.1,(T i hi j).1.2.1⟩,fun i hi j => ⟨mids i hi j,(T i hi j).2⟩,?_⟩
  let D := fun i j => halfBridgeOf χ (s i j) (stackGapSlope (m+2) a s α i j) (E i j)
    (stackGap W (m+2) a s α i j) (O i j)
  let P := fun x : Σ i : Finset.Ioo 0 (m+2), Fin (stackingHeightSourceCount n i) =>
    (D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)
  have hP (x) : IsCompact (P x) :=
    (isCompact_range (V x.1 x.1.property x.2).1.2.2.2.continuous).image
      (stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)).continuous
  obtain ⟨cuts,emb,ends⟩ := geo v y hY sep data o p
  have eq := stackSurface_eq_cutSheetUnion a o p (m+2) ρ u D
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have closedS : IsClosed (stackSheets a o p (m+2) ρ u) := by
    have hr := emb.isClosed_range
    convert hr using 1
    ext X
    constructor
    · intro hX
      obtain ⟨⟨k,hk⟩,x,hx,rfl⟩ := mem_iUnion.mp hX
      have := Finset.mem_Icc.mp hk
      obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
      exact ⟨⟨⟨l,by omega⟩,⟨x,hx⟩⟩,rfl⟩
    · rintro ⟨⟨k,⟨x,hx⟩⟩,rfl⟩
      exact mem_iUnion.mpr ⟨⟨k.val+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,x,hx,rfl⟩
  obtain ⟨sdisj,cont⟩ := contact v y hY sep data
  have cont' : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j,
      let P := (D i j).patch ρ (a i j) (o i j) (p i j)
      let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p (m+2) ρ k (u k)
      P ∩ sheet i = range ((D i j).arc ρ (a i j) (o i j) (p i j) (-1)) ∧
      P ∩ sheet (i+1) = range ((D i j).arc ρ (a i j) (o i j) (p i j) 1) ∧
      ∀ k ∈ Finset.Icc 1 (m+2), k ≠ i → k ≠ i+1 → Disjoint P (sheet k) := by
    intro i hi j
    obtain ⟨⟨hh,_⟩,g₁,g₂,S₁,S₂⟩ := T i hi j
    exact cont i (Finset.mem_Ioo.mp hi) j (D i j) g₁ g₂ hh S₁ S₂
  obtain ⟨union,att⟩ := stackSurface_attach (u := u) (D := D) pos closedS
    (fun i hi j => (V i hi j).1) (disj v y hY sep data D fun i hi j => (T i hi j).1.1) cont'
  have closed : IsClosed (stackSurface a o p (m+2) ρ u D) := by
    rw [union]
    refine closedS.union (isClosed_iUnion_of_finite fun x => ?_)
    change IsClosed (range ((D x.1 x.2).map ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)))
    rw [StackHalfBridge.map_range]
    exact (hP x).isClosed
  have path := conn v y hY sep data D (fun i hi j => ⟨(V i hi j).1,fun side =>
    ⟨((V i hi j).2 side).1,((V i hi j).2 side).2.1⟩⟩)
  have punct : sheetPunctures (stackSurface a o p (m+2) ρ u D) (Fin (m+2)) := by
    rw [eq]
    exact (ends P hP).1
  have atlas : hasRimAtlas (fun x : ↥(stackSurface a o p (m+2) ρ u D) => ‖x.val‖ = 1) := by
    have L := loc v y hY sep data
    exact stackSurface_rimAtlas pos (by change 4*Real.sqrt τ < 1; linarith)
      (fun k hk => (L k hk).1) (fun k hk => (L k hk).2) sdisj (fun i hi j => (V i hi j).1)
      (disj v y hY sep data D fun i hi j => (T i hi j).1.1) cont' (fun i hi j => (T i hi j).2)
  have filled : filledSheetFamily (stackSurface a o p (m+2) ρ u D)
      (fun k : Fin (m+2) => outerSheet (4/5) (u (k.val+1)) ''
        stackCut a o p (m+2) ρ (k.val+1) (u (k.val+1)))
      (fun x => range (stackStrips a o p (m+2) ρ D x)) := by
    have e : (fun x => range (stackStrips a o p (m+2) ρ D x)) = P :=
      funext fun x => StackHalfBridge.map_range _ _ _ _ _
    rw [e]
    exact cutFamily_filled (fun k : Fin (m+2) => outerSheet (4/5) (u (k.val+1)))
      (fun k => stackCut a o p (m+2) ρ (k.val+1) (u (k.val+1))) P (fun k => (cuts k).1)
      (fun k => (cuts k).2) emb hP (fun k => (sconn v y hY sep data (k.val+1)
        (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).2.2) eq
  have orient := ori v y hY sep data D (fun i hi j => (V i hi j).1) (fun i hi j => ⟨(T i hi j).1.1,(T i hi j).1.2.1⟩)
    fun i hi j => (T i hi j).2
  have scale := scl v y hY sep data D (fun i hi j => (V i hi j).1) (fun i hi j =>
    ⟨(T i hi j).1.1,(T i hi j).1.2.2⟩) fun i hi j => (T i hi j).2
  unfold stackPregluing
  refine ⟨closed,conn v y hY sep data D (fun i hi j => ⟨(V i hi j).1,fun side =>
    ⟨((V i hi j).2 side).1,((V i hi j).2 side).2.1⟩⟩),?_,ext,slice,orient,scale,union,
    fun k hk => (sconn v y hY sep data k hk).2.1,sdisj,?_,att,atlas,filled,?_⟩
  · change Nat.card (SourceEnd ↥(stackSurface a o p (m+2) ρ u D)) = m+2
    rw [eq]
    exact (ends P hP).2
  rotate_left
  · intro hm1
    have c : Nat.card (ConnectedComponents
          (↥(stackSurface a o p (m+2) ρ u D ∩ {X | ‖X‖ = 1}))) = B+1 ∧
        Nonempty ((Fin (B+1) × Circle) ≃ₜ
          ↥(stackSurface a o p (m+2) ρ u D ∩ {X | ‖X‖ = 1})) := by
      rw [slice]
      exact count hm1 v y hY sep data (gaps ⟨0,hm1⟩) D V
        (disj v y hY sep data D fun i hi j => (T i hi j).1.1)
    have caps := punct.caps path.isConnected atlas c.2
    refine ⟨c.1,c.2,surfaceWithRim_of_atlas atlas c.2 c.1,caps,?_⟩
    obtain ⟨σ,δ,Rd,pl⟩ := rdata hm1 v y hY sep data (gaps ⟨0,hm1⟩) D V
      (disj v y hY sep data D fun i hi j => (T i hi j).1.1)
    have hys : ‖y.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
    have io {i : ℕ} (h0 : 0 < i) (hi : i < m+2) : i ∈ Finset.Ioo 0 (m+2) :=
      Finset.mem_Ioo.mpr ⟨h0,hi⟩
    have St : StackedSurface m (stackSurface a o p (m+2) ρ u D)
        (fun k => outerSheet (4/5) (u k) '' stackCut a o p (m+2) ρ k (u k))
        (fun i j => (D i j).map ρ (a i j) (o i j) (p i j))
        (fun k => retainedAngles (stackCut a o p (m+2) ρ k (u k)))
        (fun k => stackBoundaryCurve (u k))
        (fun i j side => range ((D i j).edge ρ (a i j) (o i j) (p i j) side)) := {
      sheet_sub := fun k hk => by
        rw [union]
        exact (subset_iUnion (fun k : Finset.Icc 1 (m+2) =>
          outerSheet (4/5) (u k) '' stackCut a o p (m+2) ρ k (u k)) ⟨k,hk⟩).trans
            subset_union_left
      strip_sub := fun i h0 hi j => by
        rw [union]
        exact (subset_iUnion (fun x => range (stackStrips a o p (m+2) ρ D x))
          ⟨⟨i,io h0 hi⟩,j⟩).trans subset_union_right
      cont := fun i h0 hi j => by
        have h := (D i j).map_embedding (a i j) (o i j) (p i j) (V i (io h0 hi) j).1
        exact ⟨h.continuous,h.injective⟩
      disj := fun i h0 hi i' h0' hi' j j' hne => by
        rw [StackHalfBridge.map_range,StackHalfBridge.map_range]
        refine disj v y hY sep data D (fun i hi j => (T i hi j).1.1)
          (i := ⟨⟨i,io h0 hi⟩,j⟩) (j := ⟨⟨i',io h0' hi'⟩,j'⟩) fun h => hne ?_
        obtain ⟨h1,h2⟩ := Sigma.mk.inj h
        cases h1
        cases h2
        rfl
      ends := fun i h0 hi j k hk t => by
        have h := (D i j).map_embedding (a i j) (o i j) (p i j) (V i (io h0 hi) j).1
        obtain ⟨e0,e1⟩ := (D i j).map_ends pos (a i j) (o i j) (p i j)
        obtain ⟨c1,c2,c3⟩ := cont' i (io h0 hi) j
        have mem : (D i j).map ρ (a i j) (o i j) (p i j) t ∈
            (D i j).patch ρ (a i j) (o i j) (p i j) := by
          rw [← StackHalfBridge.map_range]
          exact mem_range_self t
        rw [← e0] at c1
        rw [← e1] at c2
        constructor
        · intro hs
          by_cases h1 : k = i
          · subst h1
            obtain ⟨φ,hφ⟩ := c1.subset ⟨mem,hs⟩
            exact Or.inl ⟨rfl,(congrArg Prod.fst (h.injective hφ)).symm⟩
          by_cases h2 : k = i+1
          · subst h2
            obtain ⟨φ,hφ⟩ := c2.subset ⟨mem,hs⟩
            exact Or.inr ⟨rfl,(congrArg Prod.fst (h.injective hφ)).symm⟩
          exact (disjoint_left.mp (c3 k hk h1 h2) mem hs).elim
        · obtain ⟨t,φ⟩ := t
          rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
          · exact (c1.symm.subset ⟨φ,rfl⟩).2
          · exact (c2.symm.subset ⟨φ,rfl⟩).2
      slice := fun i h0 hi j => by
        rw [StackHalfBridge.map_range]
        exact ((D i j).patch_slice (a i j) (o i j) (p i j) (V i (io h0 hi) j).1
          (by change 4*Real.sqrt τ < 1; linarith)).2
      rim := fun k hk => by
        have hs := sext v q y hq hq1.le hys data k hk
        ext X
        constructor
        · rintro ⟨⟨x,hx,rfl⟩,h1⟩
          have e : x = boundaryCylinderPoint (4/5) x.2 :=
            Prod.ext (Subtype.ext ((hs x hx.1).2.mp h1)) rfl
          refine ⟨x.2,?_,?_⟩
          · change boundaryCylinderPoint (4/5) x.2 ∈ stackCut a o p (m+2) ρ k (u k)
            rw [← e]
            exact hx
          · change outerSheet (4/5) (u k) (boundaryCylinderPoint (4/5) x.2) = _
            rw [← e]
        · rintro ⟨θ,hθ,rfl⟩
          exact ⟨⟨_,hθ,rfl⟩,(hs _ hθ.1).2.mpr rfl⟩
      boundary := slice
      filled := filled }
    refine St.rank hm1 Rd pl (γ := gamma) (b := B+1) ?_ rfl (fun i hi _ => ?_) caps
    · change gamma+B+1 = _; omega
    · change stackingPhaseCountExcess gamma B i = 0
      unfold stackingPhaseCountExcess
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  rintro ⟨⟨i,hi⟩,j⟩
  obtain ⟨e0,e1⟩ := (D i j).map_ends pos (a i j) (o i j) (p i j)
  obtain ⟨c1,c2,_⟩ := cont' i hi j
  change range (startEdge ((D i j).map ρ (a i j) (o i j) (p i j))) ⊆ _ ∧
    range (endEdge ((D i j).map ρ (a i j) (o i j) (p i j))) ⊆ _
  rw [e0,e1,← c1,← c2]
  exact ⟨inter_subset_right,inter_subset_right⟩


end SteklovLean.Realization.Assembly

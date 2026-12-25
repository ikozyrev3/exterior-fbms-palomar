module

public import Mathlib.MeasureTheory.Measure.Complex
public import SteklovLean.Realization.Assembly.GenusZeroFamily
public import SteklovLean.Realization.Assembly.GraphTail
public import SteklovLean.Realization.Assembly.StackFamily

@[expose] public section

/-! # The members of the families outside a compact set

A member consists of its sheets outside a compact set. Therefore the surface over it consists of the graphs of its regular ends outside a
compact set. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Topology Filter Metric Function
open scoped ContDiff
namespace SteklovLean.Realization.Assembly
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.InitialError
  SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.FreeBoundary SteklovLean.Realization.Finite.ForceBallField
  SteklovLean.Realization.Embedding SteklovLean.Realization.Flux SteklovLean.Realization.Flux.EndDecay
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)

local notation "E3" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
local notation "Phase" => ExteriorAmbient × ExteriorAmbient

/-- For every `T`, the surface `M` is the union of a compact subset and of the parts `t ≥ T` of the sheets; these parts lie in `M` for
large `T`. -/
def sheetCover (M : Set E3) (c : ℝ) {ι : Type} (u : ι → HalfCylinder (Real.artanh c) → ℝ) : Prop :=
  (∀ i, ∃ T, ∀ x : Plane, T ≤ x.1 → outerSheet c (u i) (cylinderPoint (Real.artanh c) x) ∈ M) ∧
  ∀ T : ι → ℝ, ∃ C, IsCompact C ∧ C ⊆ M ∧
    M ⊆ C ∪ ⋃ i, {X | ∃ x : Plane, T i ≤ x.1 ∧ outerSheet c (u i) (cylinderPoint (Real.artanh c) x) = X}

theorem sheetCover_of {c : ℝ} {M : Set E3} {ι κ : Type} [Finite ι] [Finite κ] {u : ι → HalfCylinder (Real.artanh c) → ℝ}
    {D : ι → Set (HalfCylinder (Real.artanh c))} {P : κ → Set E3} (eM : M = (⋃ i, outerSheet c (u i) '' D i) ∪ ⋃ k, P k)
    (cl : ∀ i, IsClosed (D i)) (ct : ∀ i, ContinuousOn (outerSheet c (u i)) (D i)) (cp : ∀ k, IsCompact (P k))
    (es : ∀ i, endSheet M c (u i)) : sheetCover M c u := by
  refine ⟨fun i => ?_,fun T => ⟨(⋃ i, outerSheet c (u i) '' (D i ∩ {q | (q.1 : ℝ) ≤ T i})) ∪ ⋃ k, P k,?_,?_,fun X hX => ?_⟩⟩
  · obtain ⟨f,T₁,-,-,-,-,h⟩ := es i
    refine ⟨T₁,fun x hx => ?_⟩
    obtain ⟨cut,-,n,sub,-⟩ := h x hx
    exact sub (mem_image_of_mem _ (mem_of_mem_nhds n))
  · exact (isCompact_iUnion fun i =>
      ((isCompact_time_truncation _ (T i)).inter_left (cl i)).image_of_continuousOn ((ct i).mono inter_subset_left)).union (isCompact_iUnion cp)
  · rw [eM]
    exact union_subset_union_left _ (iUnion_mono fun i => image_mono inter_subset_left)
  · rw [eM] at hX
    rcases hX with hX | hX
    · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hX
      rcases le_total (q.1 : ℝ) (T i) with h | h
      · exact .inl (.inl (mem_iUnion.mpr ⟨i,q,⟨hq,h⟩,rfl⟩))
      · obtain ⟨θ,hθ⟩ := QuotientAddGroup.mk_surjective q.2
        refine .inr (mem_iUnion.mpr ⟨i,((q.1 : ℝ),θ),h,?_⟩)
        rw [cylinderPoint_eq (show Real.artanh c ≤ ((q.1 : ℝ),θ).1 from q.1.2)]
        exact congrArg _ (Prod.ext rfl hθ)
    · exact .inl (.inr hX)

theorem sheetCover.reindex {M : Set E3} {c : ℝ} {ι ι' : Type} {u : ι → HalfCylinder (Real.artanh c) → ℝ} (h : sheetCover M c u) {e : ι' → ι}
    (he : Surjective e) : sheetCover M c fun i => u (e i) := by
  refine ⟨fun i => h.1 (e i),fun T => ?_⟩
  obtain ⟨C,hC,sub,cov⟩ := h.2 fun i => T (surjInv he i)
  refine ⟨C,hC,sub,cov.trans (union_subset_union_right _ (iUnion_subset fun i => ?_))⟩
  rintro X ⟨x,hx,k⟩
  exact mem_iUnion.mpr ⟨surjInv he i,x,hx,by
    change outerSheet c (u (e (surjInv he i))) _ = X
    rw [surjInv_eq he]
    exact k⟩

/-- **The surface over a member is the union of the graphs of its ends outside a compact set.** -/
theorem tails_of_sheets {ℓ : ℕ} {M : Set E3} {c α δ : ℝ} {u : Fin ℓ → HalfCylinder (Real.artanh c) → ℝ} {μ : Fin ℓ → ℝ}
    {β : Phase × ℝ → Phase} {ν : E3 → E3} {w : E3 → ℝ} (cov : sheetCover M c u) (ct : ContinuousOn (graphOver β ν w) M)
    (gr : ∀ i, graphicalEnd α δ (μ i) c (u i) β ν w) (re : ∀ i, regularEnd α δ (μ i) c (u i) β ν w) :
    ∃ F ζ A R₀, graphTails (graphOver β ν w '' M) F μ ζ A R₀ := by
  choose F ζ T₂ _ est ge using re
  choose A R hR est using est
  have large (i : Fin ℓ) : ∃ C T : ℝ, ∀ y : Plane, T ≤ y.1 → Real.exp (y.1-C) ≤ ‖hor (endMap c (u i) β ν w y)‖ := by
    obtain ⟨_,_,_,-,⟨ψ,C,T,h⟩,-⟩ := gr i
    exact ⟨C,T,fun y hy => (h y hy).2.2.2.2⟩
  choose C T₃ large using large
  obtain ⟨sub,cov⟩ := cov
  choose T₁ sub using sub
  choose R' hR' ge using fun i => ge i (max (T₂ i) (T₁ i)) (le_max_left _ _)
  obtain ⟨R₀,hR₀⟩ := (finite_range fun i => max (R i) (R' i)).bddAbove
  obtain ⟨A₀,hA₀⟩ := (finite_range A).bddAbove
  have r₁ (i : Fin ℓ) : R i ≤ R₀ := (le_max_left _ _).trans (hR₀ (mem_range_self i))
  have r₂ (i : Fin ℓ) : R' i ≤ R₀ := (le_max_right _ _).trans (hR₀ (mem_range_self i))
  have up (i : Fin ℓ) (Z : ℂ) : A i/‖Z‖ ≤ max A₀ 0/‖Z‖ :=
    div_le_div_of_nonneg_right ((hA₀ (mem_range_self i)).trans (le_max_left _ _)) (norm_nonneg Z)
  refine ⟨F,ζ,max A₀ 0,R₀,le_max_right _ _,fun i Z hZ => ?_,fun i X hX => ?_,?_⟩
  · obtain ⟨a,b,c⟩ := est i Z ((r₁ i).trans hZ)
    exact ⟨a.trans (up i Z),b,c.trans (up i Z)⟩
  · obtain ⟨x,hx,e⟩ := (ge i).1 (hor X) ((r₂ i).trans_lt hX.1)
    have e' : hor (endMap c (u i) β ν w x) = hor X := e
    have h := ((ge i).2 x hx (by change _ < ‖hor (endMap c (u i) β ν w x)‖; rw [e']; exact (r₂ i).trans_lt hX.1)).1
    change endMap c (u i) β ν w x 2 = F i (hor (endMap c (u i) β ν w x)) at h
    exact ⟨_,sub i x ((le_max_right _ _).trans hx),ext_hor e' (by rw [hX.2,← e']; exact h)⟩
  · obtain ⟨K,hK,KM,cov⟩ := cov fun i => max (max (T₂ i) (T₁ i)) (max (T₃ i) (C i+Real.log (max R₀ 1)+1))
    refine ⟨_,hK.image_of_continuousOn (ct.mono KM),?_⟩
    rintro _ ⟨X,hX,rfl⟩
    rcases cov hX with k | k
    · exact .inl (mem_image_of_mem _ k)
    · obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp k
      obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx
      obtain ⟨h₂,h₃⟩ := max_le_iff.mp h₂
      have big : R₀ < ‖hor (endMap c (u i) β ν w x)‖ := by
        refine lt_of_lt_of_le ?_ (large i x h₂)
        refine (le_max_left R₀ 1).trans_lt ?_
        have p : 0 < max R₀ 1 := one_pos.trans_le (le_max_right _ _)
        calc max R₀ 1 = Real.exp (Real.log (max R₀ 1)) := (Real.exp_log p).symm
          _ < _ := Real.exp_lt_exp.mpr (by linarith)
      exact .inr (mem_iUnion.mpr ⟨i,big,((ge i).2 x h₁ ((r₂ i).trans_lt big)).1⟩)

/-- The same for sheets with the numbers `1,…,m+2`. -/
theorem tails_of_numbered {m : ℕ} {M : Set E3} {c α δ : ℝ} {u : ℕ → HalfCylinder (Real.artanh c) → ℝ} {μ : ℕ → ℝ}
    {β : Phase × ℝ → Phase} {ν : E3 → E3} {w : E3 → ℝ} (cov : sheetCover M c fun k : Finset.Icc 1 (m+2) => u k)
    (ct : ContinuousOn (graphOver β ν w) M) (gr : ∀ k ∈ Finset.Icc 1 (m+2), graphicalEnd α δ (μ k) c (u k) β ν w)
    (re : ∀ k ∈ Finset.Icc 1 (m+2), regularEnd α δ (μ k) c (u k) β ν w) :
    ∃ F ζ A R₀, graphTails (graphOver β ν w '' M) F (fun i : Fin (m+2) => μ (i+1)) ζ A R₀ := by
  let idx : Fin (m+2) → Finset.Icc 1 (m+2) := fun i => ⟨i+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have hidx : Surjective idx := fun k => by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp k.2
    exact ⟨⟨k.1-1,by omega⟩,Subtype.ext (Nat.sub_add_cancel h₁)⟩
  exact tails_of_sheets (u := fun i : Fin (m+2) => u (i+1)) (cov.reindex hidx) ct (fun i => gr _ (idx i).2) fun i => re _ (idx i).2

/-! ### The three families -/

/-- **Doublings with `γ ≥ 1`.** -/
theorem doubling_cover (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} {α : ℝ} {P : DoublingParameters} :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 → ∀ X : DoublingData γ b P.r d, DoublingMember χ α P F X →
      sheetCover (X.surface χ α) (realizationCriticalParameter d) (doublingSheets (referenceWaist γ b d) d X.A) := by
  obtain ⟨L₁,hL₁,set⟩ := matched_sheet_setting γ b
  obtain ⟨_,_,win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  filter_upwards [set,win,waist_eventually_small gp (by norm_num : (0:ℝ) < 1/200000),doubling_endSheet (U := ZMod γ) (V := ZMod b) hL₁]
    with d set win sq sheet F hF X m
  obtain ⟨-,⟨hz,ho,hB,hQ,hD,hg,hq,hatt,s₁,s₂,sc,apart⟩,-⟩ := m
  obtain ⟨hv,-⟩ := win F hF X.z hz
  obtain ⟨hmass,hp,Nc,set⟩ := set F hF X.z hz
  have H := set X.h X.a X.hu X.hu1 hg hq hatt
  have es := sheet X.A hmass hp (sq _ hv) H Nc
  refine sheetCover_of (D := fun i => verticalSheets X.A (referenceWaist γ b d) d i) (P := fun e => range (mixedBridge _ _ e)) rfl
    (fun i => verticalDomain_closed X.hu X.hu1 X.A _ _ (H.cont i)) (fun i => (H.cont i).mono inter_subset_left) (fun e => ?_) es
  exact isCompact_range (hatt.1.continuous.comp (f := fun p : Icc (0:ℝ) 1 × bridgeAngles e =>
    (p.1,(⟨e,p.2⟩ : Σ i : ZMod γ ⊕ ZMod b, bridgeAngles i))) (continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)))

/-- **Doublings of genus zero.** -/
theorem genusZero_cover (b : ℕ) [NeZero b] {χ : ℝ → ℝ} {α : ℝ} {P : GenusZeroParameters} :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ X : GenusZeroData b P.r d, GenusZeroMember χ α P X →
      sheetCover (X.surface χ α) (realizationCriticalParameter d) (doublingSheets (genusZeroWaist b d) d (genusZeroNativeData b d)) := by
  obtain ⟨L₁,hL₁,set⟩ := genusZero_sheet_setting b
  have gp := genusZeroGamma_pos b
  filter_upwards [set,waist_eventually_small gp (by norm_num : (0:ℝ) < 1/200000),doubling_endSheet (U := Fin 0) (V := ZMod b) hL₁,
    self_mem_nhdsWithin,(eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d set sq sheet hd hd1 X m
  change 0 < d at hd
  have hu := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  obtain ⟨⟨hf,hk,hD,emb,hq,hatt,s₂,sc,apart⟩,-⟩ := m
  obtain ⟨hmass,Nc,set⟩ := set
  have H := set X.a emb hq hatt
  have es := sheet _ hmass (fun k => Fin.elim0 k) (sq _ le_rfl) H Nc
  refine sheetCover_of (D := fun i => verticalSheets (genusZeroNativeData b d) (genusZeroWaist b d) d i) (P := X.Q χ α) rfl
    (fun i => verticalDomain_closed hu.1 hu.2 _ _ _ (H.cont i)) (fun i => (H.cont i).mono inter_subset_left) (fun e => ?_) es
  rcases e with k | j
  · exact Fin.elim0 k
  · exact isCompact_range (emb.continuous.comp (f := fun p : Icc (0:ℝ) 1 × ↥coreAngles => (p.1,(⟨j,p.2⟩ : Σ _ : ZMod b, ↥coreAngles)))
      (continuous_fst.prodMk (continuous_sigmaMk.comp continuous_snd)))

/-- **Stackings.** -/
theorem stacking_cover (gamma B m : ℕ) {v : (i : ℕ) → Fin (stackingPhaseCountExcess gamma B i+1) → Real.Angle}
    {α : ℝ} {P : StackingParameters (stackingPhaseCountExcess gamma B) m} (hP : P.Admissible) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ f y E O sc R, StackingMember gamma B m v α P τ f y E O sc R →
      let n := stackingPhaseCountExcess gamma B
      let g := stackingPhysicalRadialGrowth (m+2) (fun r => P.q^(r-1)) (stackingPhysicalHeightOffset n m v y) |Real.log τ|
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v y) (stackingPhysicalWaist n m v P.q τ y) g
      sheetCover (caseSurface gamma B m v P.χ P.W P.q τ y E O) (4/5) fun k : Finset.Icc 1 (m+2) => u k := by
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨⟨hq,hq1⟩,-,-,-,hr₀,hA,-,hC,hd,-,-⟩ := id hP
  filter_upwards [stack_sheet_setting (stackingPhaseCountExcess gamma B) m hq hq1.le hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    hrt.eventually_le_const (show (0:ℝ) < 1/400 by norm_num),self_mem_nhdsWithin] with τ set hρ ht f y E O sc R mem n g u
  have t0 : 0 < τ := ht
  obtain ⟨-,-,⟨⟨hY,sep,data⟩,V,T,-⟩,-⟩ := mem
  let D := stackBridge n m v P.q τ y P.W P.χ E O
  have sets := set v y hY sep data D (fun i hi j => (V i hi j).1) (fun i hi j => (V i hi j).2.1) (fun i hi j => (T i hi j).2)
  let a := stackingPhysicalAngle n m v y
  let o := stackMiddle a u
  let p := stackMiddleSlope a u
  refine sheetCover_of (ι := Finset.Icc 1 (m+2)) (κ := Σ i : Finset.Ioo 0 (m+2), Fin (stackingHeightSourceCount n i))
    (D := fun k => stackCut a o p (m+2) (Real.sqrt τ) k (u k))
    (P := fun x => (D x.1 x.2).patch (Real.sqrt τ) (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)) ?_
    (fun k => stackCut_closed a o p _ _ (sets k k.2).loc.cont) (fun k => (sets k k.2).loc.cont.mono inter_subset_left) (fun x => ?_)
    fun k => stack_endSheet (sets k k.2) le_rfl (Real.sqrt_pos.mpr t0) hρ
  · change _ ∪ _ = _ ∪ _
    rw [iUnion_sigma]
  · exact (isCompact_range (V x.1 x.1.2 x.2).1.2.2.2.continuous).image (stackFrame (a x.1 x.2) (o x.1 x.2) (p x.1 x.2)).continuous


end SteklovLean.Realization.Assembly

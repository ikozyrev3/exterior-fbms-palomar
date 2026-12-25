module

public import SteklovLean.Realization.Embedding.SeamDetour
public import SteklovLean.Realization.Embedding.StackSeparation
public import SteklovLean.Realization.Embedding.StackSheets
public import SteklovLean.Realization.Embedding.SurfaceTube

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition on the whole surface of the stacking, with a constant `K/τ`. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph

private abbrev Plane := ℝ × ℝ
private abbrev E := ExteriorAmbient

section Seam
variable {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
  {ρ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge}

/-- The points of the seam circle lie on the attached sheet. -/
theorem seam_on_sheet (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    (sets : ∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell ρ (1/4) u D k)
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    (V : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (G : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∃ g₁ g₂ : Plane → stackCylinder,
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a ell ρ i) g₁ ((D i j).outer (-1)) ∧
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a ell ρ (i+1)) g₂ ((D i j).outer 1))
    {i : ℕ} (hi : i ∈ Finset.Ioo 0 ell) (j : Fin (N i)) {e : ℝ} (he : e = 1 ∨ e = -1) {z : Plane} (hz : z ∈ halfPlane)
    (h : flatRadius z = 4*ρ) : ∃ k ∈ Finset.Icc 1 ell, (k = i ∨ k = i+1) ∧ ∃ q ∈ stackCut a o p ell ρ k (u k),
      stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e z) = outerSheet (4/5) (u k) q ∧
      stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e z) ∈ (D i j).patch ρ (a i j) (o i j) (p i j) := by
  have hi' := Finset.mem_Ioo.mp hi
  obtain ⟨k,hk,hik⟩ : ∃ k, ((e = 1 ∧ k = i+1) ∨ (e = -1 ∧ k = i)) ∧ (i = k-1 ∨ i = k) := by
    rcases he with rfl | rfl
    · exact ⟨i+1,.inl ⟨rfl,rfl⟩,.inl (by simp)⟩
    · exact ⟨i,.inr ⟨rfl,rfl⟩,.inr rfl⟩
  have mk : k ∈ Finset.Icc 1 ell := by
    rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  let l : stackMarks ell N k := ⟨⟨⟨i,hi'.2⟩,hi'.1,hik⟩,j⟩
  obtain ⟨g,hg⟩ := seam_section (sets k mk) hρ l
  have T : seamData a o p ell ρ (1/4) e u D k l g := by
    refine ⟨hρ,by linarith,le_rfl,he,sets,mk,
      ⟨fun y hy => (hg y hy).1,fun y hy => (hg y hy).2.1,fun y hy => (hg y hy).2.2⟩,V _ hi j,?_,pd⟩
    obtain ⟨g₁,g₂,G₁,G₂⟩ := G i hi j
    rcases hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨g₂,G₂⟩
    · exact ⟨g₁,G₁⟩
  have hs : z ∈ seamRing ρ := ⟨hz,h.ge,by linarith⟩
  refine ⟨k,mk,by rcases hk with ⟨_,h⟩ | ⟨_,h⟩; exacts [.inr h,.inl h],g z,T.sect.cut (sets k mk) hρ hs,T.rim hz h,?_⟩
  exact T.patch (T.tail hz (by linarith) h.le).1

/-- Retained points have distance at least `2ρ` from the centres. -/
theorem cut_far {k : ℕ} {ζ : ℝ} (H : sheetSetting a o p ell ρ ζ u D k) (hρ : 0 < ρ) {x : stackCylinder}
    (hx : x ∈ stackCut a o p ell ρ k (u k)) : x ∈ stackBase a ell (3/2*ρ) k := by
  intro j
  by_contra! h
  refine (H.loc.band x hx.1 j (by linarith)).2.1 (by linarith) ?_
  rcases (mem_iInter.mp hx.2) j with h' | h'
  · change 16*ρ ≤ centreDistance (stackCentre a j) x at h'
    linarith
  · exact h'

/-- A retained point near an attached bridge lies outside the seam cylinder. -/
theorem cut_outside {k : ℕ} (H : sheetSetting a o p ell ρ (1/4) u D k) (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    {x : stackCylinder} (hx : x ∈ stackCut a o p ell ρ k (u k)) {i : ℕ} (hi : i ∈ Finset.Ioo 0 ell)
    (hik : k = i ∨ k = i+1) (j : Fin (N i))
    (near : ‖outerSheet (4/5) (u k) x-stackPoint (a i j) (o i j) (p i j)‖ ≤ 31/2*ρ) :
    4*ρ ≤ stackRadius (a i j) (o i j) (p i j) (outerSheet (4/5) (u k) x) := by
  have hi' := Finset.mem_Ioo.mp hi
  let l : stackMarks ell N k := ⟨⟨⟨i,hi'.2⟩,hi'.1,by change i = k-1 ∨ i = k; omega⟩,j⟩
  have h₄ := near_position H _ _ _ hx.1 (near.trans (by linarith))
  have h₂ := (abs_le.mp (H.distance le_rfl hρ hx.1 h₄ hi j)).1
  have hc : centreDistance (stackCentre a l) x < 16*ρ := by
    change centreDistance (boundaryCylinderPoint (4/5) (a i j)) x < _
    linarith
  have t : stackCutTest a o p ρ l (outerSheet (4/5) (u k) x) := by
    rcases (mem_iInter.mp hx.2) l with h | h
    · exact absurd h (not_le.mpr hc)
    · exact h
  have := (H.loc.test l hx.1 hc.le).mp t
  have e := stackRadius_mark (a := a) (o := o) (p := p) (u k) l x
  change stackRadius (a i j) (o i j) (p i j) _ = _ at e
  rw [e]
  exact Real.le_sqrt_of_sq_le this
end Seam

/-- **The tube condition on the stacking surface.** For small `τ`, uniformly in the parameters, two points of the
surface at distance at most `τ/K` satisfy the tube condition with the constant `K/τ`, for every continuous unit
normal. -/
theorem stacking_tube (n : ℕ → ℕ) (m : ℕ) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {q C d A r β C₁ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) (hC₁ : 0 < C₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput n m), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated n m w z.2.1 d →
      stackingPhysicalNormalizedEndData n m w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m w z) |Real.log τ|
      let a := stackingPhysicalAngle n m w z
      let s := stackingPhysicalWaist n m w q τ z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a s α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ (c : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ)
        (B : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ)
        (v : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ)
        (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Plane → ℝ),
      stackBridgeData A r β τ (m+2) a s α u χ c B v O →
      (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, halfOuterSize C₁ τ (B i j) (v i j) (O i j)) →
      let S := stackSurface a o p (m+2) ρ u
        (fun i j => halfBridgeOf χ (s i j) (c i j) (B i j) (v i j) (O i j))
      ∀ ν : E → E, unitNormalOn S ν → surfaceTube (K/τ) S ν := by
  obtain ⟨c₁,hc₁,sep⟩ := stacking_separation n m (L := 400) hq hq1 hC hd (by norm_num) hA hr hβ hβ1
  obtain ⟨c₂,K₂,hc₂,hK₂,sheet⟩ := stacking_sheet_normal n m one_pos
  obtain ⟨c₃,hc₃,apart⟩ := stacking_sheets_apart n m (C := C) hq hq1 hd
  obtain ⟨c₄,K₄,hc₄,hK₄,patch⟩ := half_patch_pair hc he hs hn hm (A := A) hr hC₁ hβ hβ1
  obtain ⟨c₅,Λ,hc₅,hΛ,detour⟩ := seam_detour hc he hs hn hm (A := A) hr hC₁ hβ hβ1
  obtain ⟨H₀,hH₀,hlip⟩ := stackCutHeight_lipschitz
  let M := Λ+1
  have hM : 1 ≤ M := by unfold M; linarith
  let e₀ := min (min (min (c₁/(2*(H₀+1))) (c₂/(2*M))) (min (c₃/(2*M)) (c₄/M))) (min c₅ (min (1/2) (d/16)))
  have he₀ : 0 < e₀ := by unfold e₀; positivity
  have b₁ : (H₀+1)*e₀ ≤ c₁/2 := by
    have h : e₀ ≤ c₁/(2*(H₀+1)) := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have b₂ : M*e₀ ≤ c₂/2 := by
    have h : e₀ ≤ c₂/(2*M) := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have b₃ : M*e₀ ≤ c₃/2 := by
    have h : e₀ ≤ c₃/(2*M) := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have b₄ : M*e₀ ≤ c₄ := by
    have h : e₀ ≤ c₄/M := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have b₅ : e₀ ≤ c₅ := (min_le_right _ _).trans (min_le_left _ _)
  have b₆ : e₀ ≤ 1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b₇ : e₀ ≤ d/16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let K₀ := K₂+K₄
  have hK₀ : 0 < K₀ := by positivity
  let K := 1/e₀+2*(K₀*(3*M^2+2*M))+K₀
  have hK : 0 < K := by positivity
  refine ⟨K,hK,?_⟩
  have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h0.sqrt
  filter_upwards [sep,sheet,apart,patch,detour,
    stack_sheet_setting n m hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),
    stack_patches_disjoint n m hq hq1 hC hd hA,stack_middle_slope n m hd one_pos,
    stackFactor_small n m one_pos,sqrt_log_small one_pos,
    self_mem_nhdsWithin,h0.eventually_lt_const one_pos,h0.eventually_lt_const (show 0 < d/3 by positivity),
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 1 C)),
    hrt.eventually_lt_const (show (0:ℝ) < 1/(21*8192) by norm_num)]
    with τ sep sheet apart patch detour set disj slope small lg ht ht1 htd hl hρ1
  change 0 < τ at ht
  intro w z hz sd data α a s u o p ρ c B v O dat size S ν hν
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have hρ1 : 21*ρ ≤ 1/8192 := by change ρ < _ at hρ1; linarith
  have τρ : τ ≤ ρ := by rw [← ρ2]; exact mul_le_of_le_one_left hρ.le (by linarith)
  have s1 : max 1 C ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  obtain ⟨s1,sC⟩ := max_le_iff.mp s1
  have hzs : ‖z.2.2‖ < |Real.log τ| := lt_of_lt_of_le hz sC
  have τs : τ ≤ τ*|Real.log τ| := le_mul_of_one_le_right ht.le s1
  have lgτ : |Real.log τ|^2 ≤ 1/τ := by
    rw [le_div_iff₀ ht]
    have : ρ*|Real.log τ|^2 ≤ 1 := lg
    calc |Real.log τ|^2*τ = |Real.log τ|^2*(ρ*ρ) := congrArg _ ρ2.symm
      _ = (ρ*|Real.log τ|^2)*ρ := by ring
      _ ≤ 1*1 := mul_le_mul this (by linarith) hρ.le one_pos.le
      _ = 1 := one_mul _
  let D := fun i j => halfBridgeOf χ (s i j) (c i j) (B i j) (v i j) (O i j)
  let P := fun i j => (D i j).patch ρ (a i j) (o i j) (p i j)
  have V : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).valid ρ := fun i hi j => (dat i hi j).2.1
  have T : ∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, (D i j).patchHeights ρ (stackingHalfGapHeight α i+A*τ) :=
    fun i hi j => (dat i hi j).2.2.1
  have G := fun i hi j => (dat i hi j).2.2.2
  have sets := set w z hz sd data D V T G
  have pd := disj w z hz sd data D T
  obtain ⟨near₀,adj,_,_,_,_⟩ := sep w z hz sd data χ c B v O dat
  have par (i : ℕ) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) : |o i j| ≤ 400*ρ ∧ |p i j| ≤ 400*ρ := by
    have h₁ := (stack_middle_bound hq hq1 ht ht1 hzs sd (by linarith) data i (Finset.mem_Ioo.mp hi) j).1.trans small
    have h₂ := (slope w q z hq hq1 hzs sd data i (Finset.mem_Ioo.mp hi) j).2
    change |o i j| ≤ 1*ρ at h₁
    change |p i j| ≤ 1*ρ at h₂
    constructor <;> linarith
  have pn (i : ℕ) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) : ∀ X ∈ P i j, ‖X-stackPoint (a i j) (o i j) (p i j)‖ ≤ 15*ρ :=
    patch_near (V i hi j) hρ (by linarith) (valid_range (V i hi j)) _ _ _
  have cen (i : ℕ) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) :
      ‖stackPoint (a i j) (o i j) (p i j)-boundaryCentre (a i j)‖ ≤ ρ/32 :=
    (sets 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).centre i hi j
  have subP (i : ℕ) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) : P i j ⊆ S := fun X hX =>
    .inr (mem_iUnion.mpr ⟨⟨i,hi⟩,mem_iUnion.mpr ⟨j,hX⟩⟩)
  have subC (k : ℕ) (hk : k ∈ Finset.Icc 1 (m+2)) : outerSheet (4/5) (u k) '' stackCut a o p (m+2) ρ k (u k) ⊆ S :=
    fun X hX => .inl (mem_iUnion.mpr ⟨⟨k,hk⟩,hX⟩)
  -- one sheet
  have same (k : ℕ) (hk : k ∈ Finset.Icc 1 (m+2)) : ∀ x ∈ stackCut a o p (m+2) ρ k (u k),
      ∀ y ∈ stackCut a o p (m+2) ρ k (u k), ‖outerSheet (4/5) (u k) x-outerSheet (4/5) (u k) y‖ ≤ c₂/2*ρ →
      tubePair (K₀/τ) (outerSheet (4/5) (u k) x) (outerSheet (4/5) (u k) y)
        (ν (outerSheet (4/5) (u k) x)) (ν (outerSheet (4/5) (u k) y)) := by
    have H := sets k hk
    refine pair_limit hν (G := {q | stackCut a o p (m+2) ρ k (u k) ∈ 𝓝 q}) (H.loc.cont.mono inter_subset_left)
      (subC k hk) (fun q hq => mem_of_mem_nhds hq) (fun x hx => cut_dense H le_rfl hρ hρ1 hx)
      (e' := c₂*ρ) (by have : 0 < c₂*ρ := by positivity
                       linarith) ?_
    intro x hx y hy near
    have ev {x : stackCylinder} (hx : stackCut a o p (m+2) ρ k (u k) ∈ 𝓝 x) :
        ∀ᶠ y in 𝓝 x, outerSheet (4/5) (u k) y ∈ S :=
      mem_of_superset hx fun y hy => subC k hk (mem_image_of_mem _ hy)
    have base {x : stackCylinder} (hx : stackCut a o p (m+2) ρ k (u k) ∈ 𝓝 x) : x ∈ stackBase a (m+2) (1*ρ) k := by
      rw [one_mul]; exact (mem_of_mem_nhds hx).1
    refine (sheet w q z hq hq1 hzs data k hk hν x (base hx) y (base hy) (ev hx) (ev hy) near).mono ?_
    calc K₂*|Real.log τ|^2 ≤ K₀*(1/τ) := mul_le_mul (by unfold K₀; linarith) lgτ (by positivity) hK₀.le
      _ = K₀/τ := by ring
  -- different sheets
  have diff (k l : ℕ) (hk : k ∈ Finset.Icc 1 (m+2)) (hl : l ∈ Finset.Icc 1 (m+2)) (hkl : k ≠ l) :
      ∀ x ∈ stackCut a o p (m+2) ρ k (u k), ∀ y ∈ stackCut a o p (m+2) ρ l (u l),
      ‖outerSheet (4/5) (u k) x-outerSheet (4/5) (u l) y‖ ≤ c₃/2*τ → False := by
    have key {k l : ℕ} (hk : k ∈ Finset.Icc 1 (m+2)) (hl : l ∈ Finset.Icc 1 (m+2)) (hkl : k < l) {x y : stackCylinder}
        (hx : x ∈ stackCut a o p (m+2) ρ k (u k)) (hy : y ∈ stackCut a o p (m+2) ρ l (u l))
        (near : ‖outerSheet (4/5) (u k) x-outerSheet (4/5) (u l) y‖ ≤ c₃/2*τ) : False := by
      have h := apart w z hz sd data k l (by have := Finset.mem_Icc.mp hk; omega) (Finset.mem_Icc.mp hl).2 hkl
        x (cut_far (sets k hk) hρ hx) y (cut_far (sets l hl) hρ hy)
      have h' := mul_le_mul_of_nonneg_left τs hc₃.le
      have : 0 < c₃*τ := by positivity
      have h := h.trans near
      linarith
    intro x hx y hy near
    rcases lt_or_gt_of_ne hkl with h | h
    · exact key hk hl h hx hy near
    · exact key hl hk h hy hx (by rwa [norm_sub_rev])
  -- one bridge
  have own (i : ℕ) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) : ∀ X ∈ P i j, ∀ Y ∈ P i j, ‖X-Y‖ ≤ c₄*τ →
      tubePair (K₀/τ) X Y (ν X) (ν Y) := by
    intro X hX Y hY near
    have rg := valid_range (V i hi j)
    have h := pair_place (κ := K₄/τ) (c := c₄*τ) (M := range ((D i j).rectangle ρ))
      (stackFrame (a i j) (o i j) (p i j)) (fun {Q μ} hμ sub X hX Y hY near => by
        rw [rg] at hX hY sub
        exact patch _ _ _ _ _ (halfTubeData.of_inner hβ hβ1 (dat i hi j).1) (size i hi j) (V i hi j).2.2.1 hμ sub X hX Y hY near)
      hν (subP i hi j) X hX Y hY near
    exact h.mono (div_le_div_of_nonneg_right (by unfold K₀; linarith) ht.le)
  -- a bridge and a sheet
  have mixed (i : ℕ) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) (k : ℕ) (hk : k ∈ Finset.Icc 1 (m+2)) :
      ∀ X ∈ P i j, ∀ y ∈ stackCut a o p (m+2) ρ k (u k), ‖X-outerSheet (4/5) (u k) y‖ ≤ e₀*τ →
      tubePair (K₀/τ*(3*M^2+2*M)) X (outerSheet (4/5) (u k) y) (ν X) (ν (outerSheet (4/5) (u k) y)) := by
    intro X hX y hy near
    set Y := outerSheet (4/5) (u k) y
    have hi' := Finset.mem_Ioo.mp hi
    have hk' := Finset.mem_Icc.mp hk
    have nX := pn i hi j X hX
    have e₁ : e₀*τ ≤ 1/2*ρ := mul_le_mul b₆ τρ ht.le (by norm_num)
    have nY : ‖Y-stackPoint (a i j) (o i j) (p i j)‖ ≤ 31/2*ρ := by
      have h := norm_sub_le_norm_sub_add_norm_sub Y X (stackPoint (a i j) (o i j) (p i j))
      rw [norm_sub_rev Y X] at h
      linarith
    by_cases hik : k = i ∨ k = i+1
    · have out := cut_outside (sets k hk) hρ hρ1 hy hi hik j nY
      obtain ⟨e,he,z',hz',rz,dz⟩ := detour _ _ _ _ _ (halfTubeData.of_inner hβ hβ1 (dat i hi j).1) (size i hi j) (V i hi j) (a i j) (o i j) (p i j)
        X hX Y (near.trans (mul_le_mul b₅ τρ ht.le hc₅.le)) out
      obtain ⟨l,hl,_,q',hq',eq,mem⟩ := seam_on_sheet hρ hρ1 sets pd V G hi j he hz' rz
      set Z := stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e z')
      have d0 := norm_nonneg (X-Y)
      have d₁ : ‖X-Z‖ ≤ M*‖X-Y‖ := dz.trans (mul_le_mul_of_nonneg_right (by unfold M; linarith) d0)
      have d₂ : ‖Z-Y‖ ≤ M*‖X-Y‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub Z X Y
        rw [norm_sub_rev Z X] at h
        have dz : ‖X-Z‖ ≤ Λ*‖X-Y‖ := dz
        unfold M; linarith
      have big := mul_le_mul_of_nonneg_left near (by linarith : 0 ≤ M)
      have eM : M*(e₀*τ) = M*e₀*τ := by ring
      rw [eM] at big
      have first := own i hi j X hX Z mem (d₁.trans (big.trans (mul_le_mul_of_nonneg_right b₄ ht.le)))
      have hlk : l = k := by
        by_contra hne
        exact diff l k hl hk hne q' hq' y hy (by
          rw [← eq]; exact d₂.trans (big.trans (mul_le_mul_of_nonneg_right b₃ ht.le)))
      subst hlk
      have second := same l hk q' hq' y hy (by
        rw [← eq]; exact d₂.trans (big.trans (mul_le_mul b₂ τρ ht.le (by positivity))))
      rw [← eq] at second
      exact first.trans (by positivity) second d₁ d₂
    · exfalso
      obtain ⟨_,N₂,N₃,_⟩ := near₀ (a i j) (o i j) (p i j) (par i hi j).1 (par i hi j).2
      have cX : ‖X-boundaryCentre (a i j)‖ ≤ 400*ρ := by
        have h := norm_sub_le_norm_sub_add_norm_sub X (stackPoint (a i j) (o i j) (p i j)) (boundaryCentre (a i j))
        linarith [cen i hi j]
      have cy : y ∈ stackBase a (m+2) ρ k ∧ ‖collarLift (a i j) y‖ ≤ 400*ρ := by
        refine ⟨hy.1,(collarLift_le_distance (neckScale_window (by norm_num) le_rfl) (a i j) y).trans ?_⟩
        have h₄ := near_position (sets k hk) _ _ _ hy.1 (nY.trans (by linarith))
        have h₂ := (abs_le.mp ((sets k hk).distance le_rfl hρ hy.1 h₄ hi j)).1
        change _ ≤ ‖Y-_‖-_ at h₂
        linarith
      have lip := hlip (a i j) (o i j) (p i j) X Y (by linarith) (by linarith)
      have h₁ := mul_le_mul_of_nonneg_left near hH₀
      have h₂ : (H₀+1)*e₀*τ ≤ c₁/2*τ := mul_le_mul_of_nonneg_right b₁ ht.le
      have h₃ := mul_le_mul_of_nonneg_left τs hc₁.le
      have h₄ : 0 < c₁*τ := by positivity
      have h₅ : 0 < e₀*τ := by positivity
      have lip := abs_le.mp (lip.trans h₁)
      rcases lt_or_ge k i with h | h
      · have g := N₃ i k (by omega) (by omega) hi'.2 j X hX y cX cy
        change _ ≤ stackCutHeight (a i j) (o i j) (p i j) X-stackCutHeight (a i j) (o i j) (p i j) Y at g
        linarith [lip.2]
      · have g := N₂ i k hi'.1 (by omega) hk'.2 j X hX y cX cy
        change _ ≤ stackCutHeight (a i j) (o i j) (p i j) Y-stackCutHeight (a i j) (o i j) (p i j) X at g
        linarith [lip.1]
  -- two bridges
  have two (i : ℕ) (hi : i ∈ Finset.Ioo 0 (m+2)) (j) (i' : ℕ) (hi' : i' ∈ Finset.Ioo 0 (m+2)) (j') (hii : i ≤ i') :
      ∀ X ∈ P i j, ∀ Y ∈ P i' j', ‖X-Y‖ ≤ e₀*τ → tubePair (K₀/τ) X Y (ν X) (ν Y) := by
    intro X hX Y hY near
    have hm := Finset.mem_Ioo.mp hi
    have hm' := Finset.mem_Ioo.mp hi'
    by_cases hne : (⟨i,j⟩ : Σ i, Fin (stackingHeightSourceCount n i)) = ⟨i',j'⟩
    · cases hne
      exact own i hi j X hX Y hY (near.trans (mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_left he₀.le hM).trans b₄) ht.le))
    exfalso
    rcases le_or_gt i' (i+1) with h | h
    · have g := adj i i' hm.1 hii h hm'.2 j j' hne X hX Y hY
      have : e₀*τ ≤ d/16*1 := mul_le_mul b₇ ht1.le ht.le (by positivity)
      linarith
    · obtain ⟨N₁,_,_,_⟩ := near₀ (a i j) (o i j) (p i j) (par i hi j).1 (par i hi j).2
      have nX := pn i hi j X hX
      have e₁ : e₀*τ ≤ 1/2*ρ := mul_le_mul b₆ τρ ht.le (by norm_num)
      have nY : ‖Y-stackPoint (a i j) (o i j) (p i j)‖ ≤ 31/2*ρ := by
        have h := norm_sub_le_norm_sub_add_norm_sub Y X (stackPoint (a i j) (o i j) (p i j))
        rw [norm_sub_rev Y X] at h
        linarith
      have cZ {Z : E} (h : ‖Z-stackPoint (a i j) (o i j) (p i j)‖ ≤ 31/2*ρ) :
          ‖Z-boundaryCentre (a i j)‖ ≤ 400*ρ := by
        have h := norm_sub_le_norm_sub_add_norm_sub Z (stackPoint (a i j) (o i j) (p i j)) (boundaryCentre (a i j))
        linarith [cen i hi j]
      have g := N₁ i i' hm.1 (by omega) hm'.2 j j' X hX Y hY (cZ (by linarith)) (cZ nY)
      have lip := hlip (a i j) (o i j) (p i j) X Y (by linarith) (by linarith)
      have h₁ := mul_le_mul_of_nonneg_left near hH₀
      have h₂ : (H₀+1)*e₀*τ ≤ c₁/2*τ := mul_le_mul_of_nonneg_right b₁ ht.le
      have h₃ := mul_le_mul_of_nonneg_left τs hc₁.le
      have h₄ : 0 < c₁*τ := by positivity
      have h₅ : 0 < e₀*τ := by positivity
      linarith [(abs_le.mp (lip.trans h₁)).1]
  -- conclusion
  have q₀ : 0 ≤ 3*M^2+2*M := by positivity
  have k₁ : K₀/τ ≤ K/τ := div_le_div_of_nonneg_right (by unfold K; linarith [one_div_pos.mpr he₀,mul_nonneg hK₀.le q₀]) ht.le
  have k₂ : 2*(K₀/τ*(3*M^2+2*M)) ≤ K/τ := by
    calc _ = 2*(K₀*(3*M^2+2*M))/τ := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by unfold K; linarith [one_div_pos.mpr he₀]) ht.le
  have k₃ : K₀/τ*(3*M^2+2*M) ≤ K/τ := by
    have : 0 ≤ K₀/τ*(3*M^2+2*M) := by positivity
    linarith
  have k₄ : 2*(K₀/τ) ≤ K/τ := by
    refine le_trans ?_ k₂
    have : 1 ≤ 3*M^2+2*M := by linarith [sq_nonneg M]
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ K₀/τ by positivity)
    linarith
  intro X hX Y hY near
  have near : ‖X-Y‖ ≤ e₀*τ := by
    refine near.trans ?_
    rw [one_div_div,div_le_iff₀ hK]
    have h : e₀*(1/e₀) = 1 := by field_simp
    have h' : 0 ≤ e₀*(2*(K₀*(3*M^2+2*M))+K₀) := by positivity
    have : 1 ≤ e₀*K := by unfold K; linarith
    calc τ = τ*1 := (mul_one _).symm
      _ ≤ τ*(e₀*K) := mul_le_mul_of_nonneg_left this ht.le
      _ = _ := by ring
  have near' : ‖Y-X‖ ≤ e₀*τ := by rwa [norm_sub_rev]
  rcases hX with hX | hX <;> rcases hY with hY | hY
  · obtain ⟨⟨k,hk⟩,x,hx,rfl⟩ := mem_iUnion.mp hX
    obtain ⟨⟨l,hl⟩,y,hy,rfl⟩ := mem_iUnion.mp hY
    have e : e₀ ≤ M*e₀ := le_mul_of_one_le_left he₀.le hM
    by_cases h : k = l
    · subst h
      exact (same k hk x hx y hy (near.trans (mul_le_mul (e.trans b₂) τρ ht.le (by positivity)))).mono k₁
    · exact (diff k l hk hl h x hx y hy (near.trans (mul_le_mul_of_nonneg_right (e.trans b₃) ht.le))).elim
  · obtain ⟨⟨k,hk⟩,x,hx,rfl⟩ := mem_iUnion.mp hX
    obtain ⟨⟨i,hi⟩,hY⟩ := mem_iUnion.mp hY
    obtain ⟨j,hY⟩ := mem_iUnion.mp hY
    exact (mixed i hi j k hk Y hY x hx near').symm.mono k₂
  · obtain ⟨⟨k,hk⟩,y,hy,rfl⟩ := mem_iUnion.mp hY
    obtain ⟨⟨i,hi⟩,hX⟩ := mem_iUnion.mp hX
    obtain ⟨j,hX⟩ := mem_iUnion.mp hX
    exact (mixed i hi j k hk X hX y hy near).mono k₃
  · obtain ⟨⟨i,hi⟩,hX⟩ := mem_iUnion.mp hX
    obtain ⟨j,hX⟩ := mem_iUnion.mp hX
    obtain ⟨⟨i',hi'⟩,hY⟩ := mem_iUnion.mp hY
    obtain ⟨j',hY⟩ := mem_iUnion.mp hY
    rcases le_total i i' with h | h
    · exact (two i hi j i' hi' j' h X hX Y hY near).mono k₁
    · exact (two i' hi' j' i hi j h Y hY X hX near').symm.mono k₄

end SteklovLean.Realization.Embedding

module

public import SteklovLean.Realization.Finite.StackNorm
public import SteklovLean.Realization.Finite.StackRimChart

@[expose] public section

/-!
# The mean curvature of the stacking exists

Every point of the stacking surface has a `C²` chart, so there is a function `H` which is the mean curvature with
respect to a given unit normal at every point. The estimates for such functions `H` are therefore not vacuous.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "Plane" => ℝ × ℝ
local notation "T₀" => Real.artanh (4/5 : ℝ)

/-- The horizontal radius of a point of the core. -/
theorem core_radius {D : StackHalfBridge} {x : Plane} (hx : x ∈ halfStrip)
    (h0 : 0 ≤ forcedFactor D.χ D.a D.k D.c x.1 x.2) (h1 : forcedFactor D.χ D.a D.k D.c x.1 x.2 < 1) :
    flatRadius (chartPlane (coreChart D x)) = forcedFactor D.χ D.a D.k D.c x.1 x.2 := by
  obtain ⟨e₁,e₂⟩ := forced_horizontal true D.χ D.a D.k 0 D.c D.B x.1 x.2
  set r := forcedFactor D.χ D.a D.k D.c x.1 x.2
  have e₁' : (forcedHalf D.χ D.a D.k D.c D.B x.1 x.2).ofLp 0 = r*Real.cos x.2 := e₁
  have e₂' : (forcedHalf D.χ D.a D.k D.c D.B x.1 x.2).ofLp 1 = r*Real.sin x.2 := e₂
  have lt : (forcedHalf D.χ D.a D.k D.c D.B x.1 x.2).ofLp 0 < 1 := by
    rw [e₁']
    exact (mul_le_of_le_one_right h0 (Real.cos_le_one _)).trans_lt h1
  have e : chartPlane (coreChart D x) = ray x.2 r := by
    refine (chartPlane_chart lt).1.trans (Prod.ext ?_ ?_)
    · exact e₁'
    · exact e₂'
  rw [e,flatRadius_ray h0]

theorem heightsRegular_of {D : StackHalfBridge} {ρ α K r₀ k t η : ℝ} (hρ : 0 < ρ) (h : 5/2*ρ ≤ r₀)
    (mg : BridgeTail.MiddleGraph true α K r₀ k t η (uncurry D.B)) (nor : D.hasNormal ρ) : heightsRegular D ρ :=
  ⟨⟨5/2*ρ,α,le_rfl,(mg.mem.restrict_open isOpen_ball isOpen_ball (ball_subset_ball h)).change_radius
    (by positivity)⟩,nor.1⟩

/-- The data of a seam: a section over the ring outside the radius `4ρ`. -/
theorem stack_seam_data {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
    {ρ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge}
    (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    (sets : ∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell ρ (1/4) u D k)
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    (V : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (G : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∃ g₁ g₂ : Plane → stackCylinder,
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a ell ρ i) g₁ ((D i j).outer (-1)) ∧
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a ell ρ (i+1)) g₂ ((D i j).outer 1))
    (k : ℕ) (hk : k ∈ Finset.Icc 1 ell) (j : stackMarks ell N k) (e : ℝ)
    (he : (e = 1 ∧ k = j.1.val.val+1) ∨ (e = -1 ∧ k = j.1.val.val)) :
    ∃ g, seamData a o p ell ρ (1/4) e u D k j g := by
  obtain ⟨g,hg⟩ := seam_section (sets k hk) hρ j
  refine ⟨g,hρ,by linarith,le_rfl,he.imp (·.1) (·.1),sets,hk,
    ⟨fun y hy => (hg y hy).1,fun y hy => (hg y hy).2.1,fun y hy => (hg y hy).2.2⟩,V _ (mark_mem j) j.2,?_,pd⟩
  obtain ⟨g₁,g₂,G₁,G₂⟩ := G _ (mark_mem j) j.2
  rcases he with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact ⟨g₂,by rw [← h] at G₂; exact G₂⟩
  · have G' : ∀ l, l = j.1.val.val → stackSheetGraph (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
        ρ (u l) (stackBase a ell ρ l) g₁ ((D j.1.val.val j.2).outer (-1)) := by rintro _ rfl; exact G₁
    exact ⟨g₁,G' k h⟩

/-- **The points of the surface**: a point of a sheet at which the surface is the sheet, or a point of a half bridge. -/
theorem stack_cases {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
    {ρ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge}
    (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    (sets : ∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell ρ (1/4) u D k)
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    (V : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (G : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∃ g₁ g₂ : Plane → stackCylinder,
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a ell ρ i) g₁ ((D i j).outer (-1)) ∧
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a ell ρ (i+1)) g₂ ((D i j).outer 1))
    {X : ExteriorAmbient} (hX : X ∈ stackSurface a o p ell ρ u D) :
    (∃ k ∈ Finset.Icc 1 ell, ∃ x ∈ stackCut a o p ell ρ k (u k), X = outerSheet (4/5) (u k) x ∧
      stackCut a o p ell ρ k (u k) ∈ 𝓝 x ∧ outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) ∈
        𝓝[stackSurface a o p ell ρ u D] (outerSheet (4/5) (u k) x)) ∨
    ∃ i ∈ Finset.Ioo 0 ell, ∃ j, X ∈ (D i j).patch ρ (a i j) (o i j) (p i j) := by
  rcases hX with hX | hX
  · -- a sheet
    obtain ⟨⟨k,hk⟩,x,hx,rfl⟩ := mem_iUnion.mp hX
    have st := sets k hk
    have fin (n : stackCut a o p ell ρ k (u k) ∈ 𝓝 x ∧ outerSheet (4/5) (u k) '' stackCut a o p ell ρ k (u k) ∈
        𝓝[stackSurface a o p ell ρ u D] (outerSheet (4/5) (u k) x)) :
        (∃ l ∈ Finset.Icc 1 ell, ∃ y ∈ stackCut a o p ell ρ l (u l), outerSheet (4/5) (u k) x = outerSheet (4/5) (u l) y ∧
          stackCut a o p ell ρ l (u l) ∈ 𝓝 y ∧ outerSheet (4/5) (u l) '' stackCut a o p ell ρ l (u l) ∈
            𝓝[stackSurface a o p ell ρ u D] (outerSheet (4/5) (u l) y)) ∨
        ∃ i ∈ Finset.Ioo 0 ell, ∃ j, outerSheet (4/5) (u k) x ∈ (D i j).patch ρ (a i j) (o i j) (p i j) :=
      Or.inl ⟨k,hk,x,hx,rfl,n.1,n.2⟩
    rcases le_total (T₀+1) (x.1 : ℝ) with ht | ht
    · exact fin (st.end_nhds le_rfl hρ (by linarith) ht)
    by_cases cl : cleared a o p ell ρ k (u k) (3/2) (81/20) x
    · exact fin (st.nhds le_rfl hρ (by linarith) cl ((compact_position ht).trans (by norm_num)))
    unfold cleared at cl
    push Not at cl
    obtain ⟨j,hj⟩ := cl
    have far : 3/2*ρ ≤ centreDistance (stackCentre a j) x := by
      by_contra! h
      refine (st.loc.band x hx.1 j (by linarith)).2.1 (by linarith) ?_
      rcases (mem_iInter.mp hx.2) j with h' | h'
      · change 16*ρ ≤ centreDistance (stackCentre a j) x at h'
        linarith
      · exact h'
    obtain ⟨n₁,n₂⟩ := hj far
    have hk1 := (Finset.mem_Icc.mp hk).1
    obtain ⟨e,he⟩ : ∃ e : ℝ, (e = 1 ∧ k = j.1.val.val+1) ∨ (e = -1 ∧ k = j.1.val.val) := by
      rcases j.1.property.2 with h | h
      · exact ⟨1,.inl ⟨rfl,by omega⟩⟩
      · exact ⟨-1,.inr ⟨rfl,h.symm⟩⟩
    obtain ⟨g,T⟩ := stack_seam_data hρ hρ1 sets pd V G k hk j e he
    obtain ⟨y,hy,y₁,y₂,ey⟩ := T.sheet_point hρ1 hx n₁ (by linarith)
    rcases y₁.eq_or_lt with h | h
    · refine .inr ⟨_,mark_mem j,j.2,?_⟩
      have hv := V _ (mark_mem j) j.2
      have m := T.patch (y := y) ⟨hy,by rw [← h]; linarith [hv.2.1.2.2.2],h.symm.le⟩
      rwa [← ey,seamMap_collar h.symm.le]
    · have hs : y ∈ seamRing ρ := ⟨hy,y₁,by linarith⟩
      have n := T.sect.nhds (D := D) st le_rfl hρ (by linarith) hs h
      have : g y = x := by
        have e' : outerSheet (4/5) (u k) (g y) = outerSheet (4/5) (u k) x := (T.sheet hs).symm.trans ey
        exact congrArg Subtype.val (st.embedding.injective
          (a₁ := ⟨g y,T.sect.cut st hρ hs⟩) (a₂ := ⟨x,hx⟩) e')
      rw [this] at n
      exact fin n
  · obtain ⟨⟨i,hi⟩,hX⟩ := mem_iUnion.mp hX
    obtain ⟨j,hX⟩ := mem_iUnion.mp hX
    exact .inr ⟨i,hi,j,hX⟩

/-- **The charts at the seams**: near the radius `4ρ` one map is the collar inside and the sheet outside. -/
theorem stack_seam_chart {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
    {ρ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge}
    (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192)
    (sets : ∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell ρ (1/4) u D k)
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    (V : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (G : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∃ g₁ g₂ : Plane → stackCylinder,
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a ell ρ i) g₁ ((D i j).outer (-1)) ∧
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a ell ρ (i+1)) g₂ ((D i j).outer 1))
    (reg : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, heightsRegular (D i j) ρ)
    (ext : ∀ k ∈ Finset.Icc 1 ell, ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ,
      sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x)))
    {i : ℕ} (hi : i ∈ Finset.Ioo 0 ell) (j : Fin (N i)) {e : ℝ} (he : e = 1 ∨ e = -1) {y : Plane} (hy : y ∈ halfPlane)
    (h : flatRadius y = 4*ρ) : ∃ Ψ, surfaceChart (stackSurface a o p ell ρ u D) Ψ halfPlane y ∧
      Ψ y = stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e y) ∧
      ∀ᶠ z in 𝓝[halfPlane] y, flatRadius z ≤ 4*ρ → stackFrame (a i j) (o i j) (p i j) (collarGraph (D i j) ρ e z) = Ψ z := by
  have seam (k : ℕ) (hk : k ∈ Finset.Icc 1 ell) (j : stackMarks ell N k)
      (he : (e = 1 ∧ k = j.1.val.val+1) ∨ (e = -1 ∧ k = j.1.val.val)) :
      ∃ Ψ, surfaceChart (stackSurface a o p ell ρ u D) Ψ halfPlane y ∧
        Ψ y = stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
          (collarGraph (D j.1.val.val j.2) ρ e y) ∧
        ∀ᶠ z in 𝓝[halfPlane] y, flatRadius z ≤ 4*ρ → stackFrame (a j.1.val.val j.2) (o j.1.val.val j.2) (p j.1.val.val j.2)
          (collarGraph (D j.1.val.val j.2) ρ e z) = Ψ z := by
    obtain ⟨g,T⟩ := stack_seam_data hρ hρ1 sets pd V G k hk j e he
    obtain ⟨Ψ,c,e₀,ev⟩ := T.chart (reg _ (mark_mem j) j.2) hy h fun x hx => (ext k hk x hx).imp fun _ h => h.1
    refine ⟨Ψ,c,e₀.trans (seamMap_collar h.le),?_⟩
    filter_upwards [ev] with z hz h'
    exact (seamMap_collar h').symm.trans hz
  have hi' := Finset.mem_Ioo.mp hi
  obtain ⟨k,hk⟩ : ∃ k, (e = 1 ∧ k = i+1) ∨ (e = -1 ∧ k = i) := by
    rcases he with rfl | rfl
    · exact ⟨i+1,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨i,.inr ⟨rfl,rfl⟩⟩
  have mk : k ∈ Finset.Icc 1 ell := by
    rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hik : i = k-1 ∨ i = k := by
    rcases hk with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact .inl (by simp)
    · exact .inr rfl
  let l : stackMarks ell N k := ⟨⟨⟨i,hi'.2⟩,hi'.1,hik⟩,j⟩
  exact seam k mk l hk

/-- **Every point of the surface has a `C²` chart.** -/
theorem stack_chart {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {o p : (i : ℕ) → Fin (N i) → ℝ} {ell : ℕ}
    {ρ : ℝ} {u : ℕ → stackCylinder → ℝ} {D : (i : ℕ) → Fin (N i) → StackHalfBridge} {α τ S ε E : ℝ}
    (hρ : 0 < ρ) (hρ1 : 21*ρ ≤ 1/8192) (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16)
    (sets : ∀ k ∈ Finset.Icc 1 ell, sheetSetting a o p ell ρ (1/4) u D k)
    (pd : Pairwise fun x y : Σ i : Finset.Ioo 0 ell, Fin (N i) =>
      Disjoint ((D x.1 x.2).patch ρ (a x.1 x.2) (o x.1 x.2) (p x.1 x.2))
        ((D y.1 y.2).patch ρ (a y.1 y.2) (o y.1 y.2) (p y.1 y.2)))
    (V : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, (D i j).valid ρ)
    (G : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, ∃ g₁ g₂ : Plane → stackCylinder,
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a ell ρ i) g₁ ((D i j).outer (-1)) ∧
      stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a ell ρ (i+1)) g₂ ((D i j).outer 1))
    (reg : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, heightsRegular (D i j) ρ)
    (err : ∀ i ∈ Finset.Ioo 0 ell, ∀ j, 4*((D i j).a*Real.cosh (S+1)) ≤ ρ ∧ 2*((D i j).a/ε) ≤ ρ ∧
      bridgeError true (D i j).χ (D i j).a (D i j).k 0 (D i j).c α τ S ε E (uncurry (D i j).B))
    (ext : ∀ k ∈ Finset.Icc 1 ell, ∀ x ∈ stackCut a o p ell ρ k (u k), ∃ Φ,
      sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x)))
    {X : ExteriorAmbient} (hX : X ∈ stackSurface a o p ell ρ u D) :
    ∃ Φ S y, surfaceChart (stackSurface a o p ell ρ u D) Φ S y ∧ Φ y = X := by
  rcases stack_cases hρ hρ1 sets pd V G hX with ⟨k,hk,x,hx,rfl,n₁,n₂⟩ | ⟨i,hi,j,hX⟩
  · obtain ⟨Φ,hΦ,inj⟩ := ext k hk x hx
    exact ⟨Φ,_,_,sheet_chart (sets k hk) hΦ inj n₁ n₂⟩
  · -- a half bridge
    obtain ⟨Y,hY,rfl⟩ := hX
    have hv := V i hi j
    obtain ⟨small,lo,er⟩ := err i hi j
    have ap : 0 < (D i j).a := hv.2.1.1
    rcases patch_cases hv hρ hε hε1 hS er hY with ⟨x,hx,hxS,rfl⟩ | ⟨e,he,y,hy,y₁,y₂,rfl⟩
    · have hv' := hv
      obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv'
      have pi4 : Real.pi/2 ≤ 4 := by linarith [Real.pi_le_four]
      obtain ⟨cat,e₁,_⟩ := er.1 x hxS ((show |x.2| ≤ Real.pi/2 from hx).trans pi4)
      have s : ContDiffAt ℝ 2 (coreChart (D i j)) x := (cat x (mem_ball_self one_pos)).1
      have inj : Injective (fderiv ℝ (coreChart (D i j)) x) :=
        injective_of_detJet s (e₁ x (mem_ball_self one_pos)).1
      have dev := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 x.1 (show |x.2| ≤ Real.pi/2 from hx))
      have ch : (D i j).a*Real.cosh x.1 ≤ (D i j).a*Real.cosh (S+1) :=
        mul_le_mul_of_nonneg_left (by rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith)]; linarith) d1.le
      have ch1 : (D i j).a*1 ≤ (D i j).a*Real.cosh x.1 := mul_le_mul_of_nonneg_left (Real.one_le_cosh _) d1.le
      have lt : forcedFactor (D i j).χ (D i j).a (D i j).k (D i j).c x.1 x.2 < ρ := by linarith [dev.2]
      have r0 : 0 ≤ forcedFactor (D i j).χ (D i j).a (D i j).k (D i j).c x.1 x.2 := by linarith [dev.1]
      have ne : flatRadius (chartPlane (coreChart (D i j) x)) ≠ 4*ρ := by
        rw [core_radius hx r0 (by linarith)]
        exact (show _ < 4*ρ by linarith).ne
      have ch := patch_chart hρ (by linarith) sets pd hi j s inj halfStrip_convex halfStrip_fat hx
        (core_nhds hv hx lt s.continuousAt) hY ne
      exact ⟨_,halfStrip,x,ch,rfl⟩
    · have he' : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
      have y₃ : (D i j).a*(Real.cosh 1+1) < flatRadius y := by
        have := waist_radius ap hε hε1
        have : 0 < (D i j).a/ε := by positivity
        rcases y₁ with h | h <;> linarith
      rcases y₂.eq_or_lt with h | h
      · -- the seam
        obtain ⟨Ψ,c,eΨ,_⟩ := stack_seam_chart hρ hρ1 sets pd V G reg ext hi j he hy h
        exact ⟨Ψ,halfPlane,y,c,eΨ⟩
      · obtain ⟨Φ,s,inj,eΦ,nh,_⟩ := collar_chart hv (by linarith) he' (reg i hi j) hy y₃ h
        have m : Φ y ∈ range ((D i j).rectangle ρ) := by rw [eΦ]; exact hY
        have ne : flatRadius (chartPlane (Φ y)) ≠ 4*ρ := by
          rw [eΦ,(plane_collar (by linarith) h.le).1]
          exact h.ne
        have ch := patch_chart hρ (by linarith) sets pd hi j s inj halfPlane_convex halfPlane_fat hy nh m ne
        exact ⟨_,halfPlane,y,ch,congrArg (stackFrame (a i j) (o i j) (p i j)) eΦ⟩

theorem curvature_exists {W : Set ExteriorAmbient} (h : ∀ X ∈ W, ∃ Φ S y, surfaceChart W Φ S y ∧ Φ y = X)
    (ν : ExteriorAmbient → ExteriorAmbient) :
    ∃ H : ExteriorAmbient → ℝ, ∀ X ∈ W, curvatureAt W (ν X) X (H X) := by
  classical
  choose Φ S y c e using h
  refine ⟨fun X => if hX : X ∈ W then secondTrace (ν X) (Φ X hX) (y X hX) else 0,fun X hX => ?_⟩
  exact ⟨Φ X hX,S X hX,y X hX,c X hX,e X hX,by simp [hX]⟩

/-- The sheets of the physical stacking extend over the rim as immersions. -/
theorem stacking_base_extends (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let ρ := Real.sqrt τ
      ∀ k ∈ Finset.Icc 1 (M+2), ∀ x ∈ stackBase a (M+2) ρ k, ∃ Φ,
        sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x)) := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stack_sheets_immersed N M,self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 13 C))] with τ imm ht ht1 hlog
  change 0 < τ at ht
  intro w z hz sep data α a u ρ k hk x hx
  have hlog' : max 13 C ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  obtain ⟨l1,l2⟩ := max_le_iff.mp hlog'
  have memr : x ∈ stackRetained (M+2) (stackingHeightSourceCount N) a τ k := by
    have hh := stackBase_retained a ht ht1 (by linarith) hx
    have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
      (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    exact ⟨fun hi j => le.trans (hh.1 hi j),fun hi j => le.trans (hh.2 hi j)⟩
  obtain ⟨G',_,h1,h2,h3⟩ := imm w q z hq hq1 (by linarith) data k hk
    (cylinderLift x x).1 (cylinderLift x x).2 x.1.property (by rw [cylinderLift_coe]; exact memr)
  exact ⟨_,⟨h1,h3⟩,h2⟩

/-- The same on the cut sheets. -/
theorem stacking_sheet_extends (N : ℕ → ℕ) (M : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let ρ := Real.sqrt τ
      ∀ o p : (i : ℕ) → Fin (stackingHeightSourceCount N i) → ℝ,
      ∀ k ∈ Finset.Icc 1 (M+2), ∀ x ∈ stackCut a o p (M+2) ρ k (u k), ∃ Φ,
        sheetExt (u k) (cylinderLift x x) Φ ∧ Injective (fderiv ℝ Φ (cylinderLift x x)) := by
  filter_upwards [stacking_base_extends N M (C := C) (d := d) hq hq1] with τ H w z hz sep data α a u ρ o p k hk x hx
  exact H w z hz sep data k hk x hx.1

/-- The waists are small compared to the matching radius. -/
theorem stacking_waist_small {A S ε : ℝ} (hA : 0 < A) (hε : 0 < ε) : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ a : ℝ, a ≤ A*τ →
    4*(a*Real.cosh (S+1)) ≤ Real.sqrt τ ∧ 2*(a/ε) ≤ Real.sqrt τ := by
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have c0 : 0 < Real.cosh (S+1) := Real.cosh_pos _
  filter_upwards [self_mem_nhdsWithin,hrt.eventually_lt_const (show 0 < 1/(4*(A*Real.cosh (S+1))) by positivity),
    hrt.eventually_lt_const (show 0 < ε/(2*A) by positivity)] with τ ht hρ2 hρ3 a hat
  change 0 < τ at ht
  set ρ := Real.sqrt τ
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  have sq : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  constructor
  · have h₁ := (lt_div_iff₀ (by positivity : 0 < 4*(A*Real.cosh (S+1)))).mp hρ2
    have h₂ := mul_le_mul_of_nonneg_right hat c0.le
    have h₄ := mul_le_mul_of_nonneg_right h₁.le ρ0.le
    have h₅ : ρ*(4*(A*Real.cosh (S+1)))*ρ = 4*(A*τ*Real.cosh (S+1)) := by rw [← sq]; ring
    linarith
  · have h₁ := (lt_div_iff₀ (by positivity : 0 < 2*A)).mp hρ3
    have h₄ := mul_le_mul_of_nonneg_right h₁.le ρ0.le
    have h₅ : ρ*(2*A)*ρ = 2*(A*τ) := by rw [← sq]; ring
    rw [← mul_div_assoc,div_le_iff₀ hε]
    linarith

/-- **The mean curvature of the constructed stacking exists** for every choice of the normal. -/
theorem stacking_curvature_exists (N : ℕ → ℕ) (M : ℕ) {q C d A α S ε : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hS : 0 ≤ S) (hε : 0 < ε) (hε1 : ε ≤ 1/16) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let β := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) β
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          (D i j).patchHeights ρ (stackingHalfGapHeight β i + A*τ)) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            ((D i j).outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            ((D i j).outer 1)) →
        ∀ E : ℝ, (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, heightsRegular (D i j) ρ ∧ (D i j).a ≤ A*τ ∧
          bridgeError true (D i j).χ (D i j).a (D i j).k 0 (D i j).c α τ S ε E (uncurry (D i j).B)) →
        ∀ ν : ExteriorAmbient → ExteriorAmbient, ∃ H : ExteriorAmbient → ℝ,
          ∀ X ∈ stackSurface a o p (M+2) ρ u D, curvatureAt (stackSurface a o p (M+2) ρ u D) (ν X) X (H X) := by
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    stack_sheet_setting N M hq hq1 hC hd hA (show (0:ℝ) < 1/4 by norm_num),stack_patches_disjoint N M hq hq1 hC hd hA,
    stacking_sheet_extends N M (C := C) (d := d) hq hq1,hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/(21*8192)),
    stacking_waist_small (S := S) hA hε]
    with τ ht set disj ext hρ1 waist
  change 0 < τ at ht
  intro w z hz sep data β a u o p ρ D V T G E err ν
  have ρ0 : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < _ at hρ1
  refine curvature_exists (fun X hX => ?_) ν
  refine stack_chart (α := α) (τ := τ) (S := S) (ε := ε) (E := E) ρ0 (by linarith) hS hε hε1
    (set w z hz sep data D V T G) (disj w z hz sep data D T) V G (fun i hi j => (err i hi j).1) (fun i hi j => ?_)
    (ext w z hz sep data o p) hX
  obtain ⟨_,hat,er⟩ := err i hi j
  exact ⟨(waist _ hat).1,(waist _ hat).2,er⟩

end SteklovLean.Realization.Finite.StackOuter

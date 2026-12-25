module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Embedding.BridgeBands
public import SteklovLean.Realization.Embedding.Ordering

/-! This module is a part of a module of the full development: only the declarations needed for the main theorem are kept.
A name mentioned in a comment below and not declared in this repository belongs to the full development. -/
@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Separation of the pieces of the stacking that are not joined by a bridge. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale

private abbrev Plane := ℝ × ℝ

/-- What is used of the half bridges of the stacking. All clauses are conclusions of
`stacking_surface_source`. -/
def stackBridgeData {N : ℕ → ℕ} (A r β τ : ℝ) (ell : ℕ) (a : (i : ℕ) → Fin (N i) → Real.Angle)
    (s : (i : ℕ) → Fin (N i) → ℝ) (α : ℕ → ℝ) (u : ℕ → stackCylinder → ℝ) (χ : ℝ → ℝ)
    (c : (i : ℕ) → Fin (N i) → ℝ) (B : (i : ℕ) → Fin (N i) → ℝ → ℝ → ℝ)
    (v : (i : ℕ) → Fin (N i) → ℂ → ℝ) (O : (i : ℕ) → Fin (N i) → ℝ → Plane → ℝ) : Prop :=
  ∀ i ∈ Finset.Ioo 0 ell, ∀ j,
    let D := halfBridgeOf χ (s i j) (c i j) (B i j) (v i j) (O i j)
    halfInnerData A r τ (s i j) (c i j) β (B i j) (v i j) ∧ D.valid (Real.sqrt τ) ∧
      D.patchHeights (Real.sqrt τ) (stackingHalfGapHeight α i + A*τ) ∧
      ∃ g₁ g₂ : Plane → stackCylinder,
        stackSheetGraph (a i j) (stackMiddle a u i j) (stackMiddleSlope a u i j) (Real.sqrt τ)
          (u i) (stackBase a ell (Real.sqrt τ) i) g₁ (O i j (-1)) ∧
        stackSheetGraph (a i j) (stackMiddle a u i j) (stackMiddleSlope a u i j) (Real.sqrt τ)
          (u (i+1)) (stackBase a ell (Real.sqrt τ) (i+1)) g₂ (O i j 1)

/-- The four height gaps between the bands, for levels with all gaps at least `g`. -/
theorem level_gaps {α : ℕ → ℝ} {m : ℕ} {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ i, 0 < i ∧ i < m+2 → g ≤ stackingHalfGapHeight α i) :
    (∀ i j, 0 < i → i+2 ≤ j → j < m+2 →
      g ≤ (α j + stackingHalfGapHeight α j/2) - (α i + 3/2*stackingHalfGapHeight α i)) ∧
    (∀ i k, 0 < i → i+2 ≤ k → k ≤ m+2 →
      g ≤ (α k - bandHalf α (m+2) (k-1)) - (α i + 3/2*stackingHalfGapHeight α i)) ∧
    (∀ i k, 0 < k → k+1 ≤ i → i < m+2 →
      g ≤ (α i + stackingHalfGapHeight α i/2) - (α k + bandHalf α (m+2) k)) ∧
    ∀ k l, 0 < k → k < l → l ≤ m+2 →
      g ≤ (α l - bandHalf α (m+2) (l-1)) - (α k + bandHalf α (m+2) k) := by
  have hn0 (r : Fin (m+1)) : 0 ≤ stackingHalfGapHeight α (r.val+1) :=
    hg.trans (h _ ⟨by omega,by omega⟩)
  have mono {x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ m+2) : α x ≤ α y :=
    stack_levels_mono (n := fun _ => 0) hn0 hx hxy hy
  have step (i : ℕ) : α (i+1) = α i + 2*stackingHalfGapHeight α i := by
    unfold stackingHalfGapHeight
    ring
  have eb (i : ℕ) (hi : 0 < i ∧ i < m+2) : bandHalf α (m+2) i = stackingHalfGapHeight α i/2 := by
    unfold bandHalf
    exact ite_eq_left hi
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hi hij hj
    obtain ⟨t,rfl⟩ : ∃ t, j = t+1 := ⟨j-1,by omega⟩
    have h1 := h i ⟨hi,by omega⟩
    have h2 := h t ⟨by omega,by omega⟩
    have h3 := h (t+1) ⟨by omega,hj⟩
    have h4 := mono (by omega : 1 ≤ i+1) (by omega : i+1 ≤ t) (by omega)
    rw [step] at h4
    rw [step t]
    linarith
  · intro i k hi hik hk
    obtain ⟨t,rfl⟩ : ∃ t, k = t+1 := ⟨k-1,by omega⟩
    have h1 := h i ⟨hi,by omega⟩
    have h2 := h t ⟨by omega,by omega⟩
    have h4 := mono (by omega : 1 ≤ i+1) (by omega : i+1 ≤ t) (by omega)
    rw [step] at h4
    rw [Nat.add_sub_cancel,eb t ⟨by omega,by omega⟩,step t]
    linarith
  · intro i k hk hki hi
    have h1 := h i ⟨by omega,hi⟩
    have h2 := h k ⟨hk,by omega⟩
    have h4 := mono (by omega : 1 ≤ k+1) hki (by omega)
    rw [step] at h4
    rw [eb k ⟨hk,by omega⟩]
    linarith
  · intro k l hk hkl hl
    obtain ⟨t,rfl⟩ : ∃ t, l = t+1 := ⟨l-1,by omega⟩
    have h2 := h t ⟨by omega,by omega⟩
    have h1 := h k ⟨hk,by omega⟩
    rw [Nat.add_sub_cancel,eb t ⟨by omega,by omega⟩,eb k ⟨hk,by omega⟩,step t]
    rcases (Nat.lt_succ_iff.mp hkl).eq_or_lt with e|e
    · subst e
      linarith
    · have h4 := mono (by omega : 1 ≤ k+1) (by omega : k+1 ≤ t) (by omega)
      rw [step] at h4
      linarith

/-- **Separation, stacking.** `c₀` and the threshold for `τ` are common to the whole force ball
and to all bridges with the given data. In any vertical chart with offset and slope at most
`L√τ`, near an arbitrary boundary point `θ`, the pieces that are not joined by a bridge are
ordered with gaps at least `c₀ τ|log τ|`; bridges at equal or adjacent interfaces have fixed
distance; and no two pieces that are not joined intersect. -/
theorem stacking_separation (n : ℕ → ℕ) (m : ℕ) {q C d L A r β : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hL : 0 < L) (hA : 0 < A) (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (n i+1) → Real.Angle)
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
      let gap := c₀*(τ*|Real.log τ|)
      ∀ (χ : ℝ → ℝ) (c : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ)
        (B : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → ℝ → ℝ)
        (v : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℂ → ℝ)
        (O : (i : ℕ) → Fin (stackingHeightSourceCount n i) → ℝ → Plane → ℝ),
      stackBridgeData A r β τ (m+2) a s α u χ c B v O →
      let P := fun i j => (halfBridgeOf χ (s i j) (c i j) (B i j) (v i j) (O i j)).patch ρ
        (a i j) (o i j) (p i j)
      let sheet := fun k => outerSheet (4/5) (u k) '' stackCut a o p (m+2) ρ k (u k)
      (∀ (θ : Real.Angle) (b' p' : ℝ), |b'| ≤ L*ρ → |p'| ≤ L*ρ →
        let H := stackCutHeight θ b' p'
        let near := fun X => ‖X - boundaryCentre θ‖ ≤ L*ρ
        let base := fun k x => x ∈ stackBase a (m+2) ρ k ∧ ‖collarLift θ x‖ ≤ L*ρ
        (∀ i j, 0 < i → i+2 ≤ j → j < m+2 → ∀ i' j', ∀ X ∈ P i i', ∀ Y ∈ P j j',
          near X → near Y → gap ≤ H Y - H X) ∧
        (∀ i k, 0 < i → i+2 ≤ k → k ≤ m+2 → ∀ i', ∀ X ∈ P i i', ∀ y, near X → base k y →
          gap ≤ H (outerSheet (4/5) (u k) y) - H X) ∧
        (∀ i k, 0 < k → k+1 ≤ i → i < m+2 → ∀ i', ∀ X ∈ P i i', ∀ y, near X → base k y →
          gap ≤ H X - H (outerSheet (4/5) (u k) y)) ∧
        ∀ k l, 0 < k → k < l → l ≤ m+2 → ∀ x y, base k x → base l y →
          gap ≤ H (outerSheet (4/5) (u l) y) - H (outerSheet (4/5) (u k) x)) ∧
      (∀ i j, 0 < i → i ≤ j → j ≤ i+1 → j < m+2 → ∀ i' j',
        (⟨i,i'⟩ : Σ i, Fin (stackingHeightSourceCount n i)) ≠ ⟨j,j'⟩ →
        ∀ X ∈ P i i', ∀ Y ∈ P j j', d/8 ≤ ‖X - Y‖) ∧
      (∀ k l, 0 < k → l ≤ m+2 → k < l →
        ∀ x ∈ stackBase a (m+2) ρ k, x ∈ stackBase a (m+2) ρ l →
        gap ≤ baseOmega (4/5) x * u l x - baseOmega (4/5) x * u k x) ∧
      (∀ k ∈ Finset.Icc 1 (m+2), ∀ l ∈ Finset.Icc 1 (m+2), k ≠ l →
        Disjoint (sheet k) (sheet l)) ∧
      (∀ i ∈ Finset.Ioo 0 (m+2), ∀ j, ∀ k ∈ Finset.Icc 1 (m+2), k ≠ i → k ≠ i+1 →
        Disjoint (P i j) (sheet k)) ∧
      Pairwise fun x y : Σ i : Finset.Ioo 0 (m+2), Fin (stackingHeightSourceCount n i) =>
        Disjoint (P x.1 x.2) (P y.1 y.2) := by
  obtain ⟨K₁,hK₁,sheets⟩ := stacking_sheet_bands n m hq hq1 hC hd hL
  obtain ⟨K₂,hK₂,bridges⟩ := stacking_bridge_bands n m hq hq1 hC hd hL hA hr hβ hβ1
  obtain ⟨c₁,hc₁,order⟩ := stacking_ordering n m (C := C) hq hq1 hd
  let K := K₁+K₂
  have hK : 0 < K := by unfold K; positivity
  have hqm : 0 < q^m := by positivity
  let c₀ := min c₁ (q^m/4)
  refine ⟨c₀,by unfold c₀; positivity,?_⟩
  have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h0.sqrt
  filter_upwards [sheets,bridges,order,stack_patches_disjoint n m hq hq1 hC hd hA,
    stack_patch_sheets n m hq hq1 hC hd hA,self_mem_nhdsWithin,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(2*C+8*K/q^m)),
    hrt.eventually_lt_const (by positivity : 0 < d/400)]
    with τ sheets bridges order disj contact ht hlog hρd
  change 0 < τ at ht
  intro w z hz sep data α a s u o p ρ gap χ c B v O dat P sheet
  have hs : 2*C + 8*K/q^m ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hs0 : 0 < |Real.log τ| := lt_of_lt_of_le (by positivity) hs
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have ts : 0 < τ*|Real.log τ| := by positivity
  let g := q^m/2*(τ*|Real.log τ|)
  have hg (i : ℕ) (hi : 0 < i ∧ i < m+2) : g ≤ stackingHalfGapHeight α i := by
    obtain ⟨t,rfl⟩ : ∃ t, i = t+1 := ⟨i-1,by omega⟩
    have h1 := (stack_half_height hq ht hz data ⟨t,by omega⟩).1
    change τ*q^t*(|Real.log τ|-C) ≤ _ at h1
    refine le_trans ?_ h1
    have h2 : q^m ≤ q^t := pow_le_pow_of_le_one hq.le hq1 (by omega)
    have h3 : 0 ≤ 8*K/q^m := by positivity
    calc g = τ*q^m*(|Real.log τ|/2) := by unfold g; ring
      _ ≤ τ*q^t*(|Real.log τ|-C) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 ht.le) (by linarith) (by positivity)
          (by positivity)
  have hgap : gap + 2*(K*τ) ≤ g := by
    have h1 : gap ≤ q^m/4*(τ*|Real.log τ|) := mul_le_mul_of_nonneg_right (min_le_right _ _) ts.le
    have h2 : 8*K ≤ q^m*|Real.log τ| := by
      have h3 : 8*K/q^m ≤ |Real.log τ| := by linarith
      linarith [(div_le_iff₀ hqm).mp h3]
    have h4 := mul_le_mul_of_nonneg_left h2 ht.le
    unfold g
    linarith
  have g0 : 0 ≤ g := by unfold g; positivity
  have K1 : K₁*τ ≤ K*τ := mul_le_mul_of_nonneg_right (by unfold K; linarith) ht.le
  have K2 : K₂*τ ≤ K*τ := mul_le_mul_of_nonneg_right (by unfold K; linarith) ht.le
  obtain ⟨G₁,G₂,G₃,G₄⟩ := level_gaps g0 hg
  have br (i : ℕ) (hi : 0 < i ∧ i < m+2) (j) (X : ExteriorAmbient) (hX : X ∈ P i j) :
      ‖X - boundaryCentre (a i j)‖ ≤ 15*ρ ∧
        ∀ (θ : Real.Angle) (b' p' : ℝ), ‖X - boundaryCentre θ‖ ≤ L*ρ → |b'| ≤ L*ρ → |p'| ≤ L*ρ →
          α i + stackingHalfGapHeight α i/2 - K₂*τ ≤ stackCutHeight θ b' p' X + b' ∧
            stackCutHeight θ b' p' X + b' ≤ α i + 3/2*stackingHalfGapHeight α i + K₂*τ := by
    obtain ⟨d1,d2,_,g₁,g₂,S₁,S₂⟩ := dat i (Finset.mem_Ioo.mpr hi) j
    exact bridges w z hz sep data i hi j χ (c i j) (B i j) (v i j) (O i j) g₁ g₂ d1 d2 S₁ S₂ X hX
  have sh := sheets w z hz sep data
  refine ⟨?_,?_,?_,(contact w z hz sep data).1,?_,?_⟩
  · intro θ b' p' hb hp H near base
    refine ⟨?_,?_,?_,?_⟩
    · intro i j hi hij hj i' j' X hX Y hY nX nY
      have h1 := ((br i ⟨hi,by omega⟩ i' X hX).2 θ b' p' nX hb hp).2
      have h2 := ((br j ⟨by omega,hj⟩ j' Y hY).2 θ b' p' nY hb hp).1
      change H X + b' ≤ α i + 3/2*stackingHalfGapHeight α i + K₂*τ at h1
      change α j + stackingHalfGapHeight α j/2 - K₂*τ ≤ H Y + b' at h2
      linarith [G₁ i j hi hij hj]
    · intro i k hi hik hk i' X hX y nX hy
      have h1 := ((br i ⟨hi,by omega⟩ i' X hX).2 θ b' p' nX hb hp).2
      have h2 := (sh k (Finset.mem_Icc.mpr ⟨by omega,hk⟩) y hy.1 θ b' p' hy.2 hb hp).1
      change H X + b' ≤ α i + 3/2*stackingHalfGapHeight α i + K₂*τ at h1
      change α k - bandHalf α (m+2) (k-1) - K₁*τ ≤ H _ + b' at h2
      linarith [G₂ i k hi hik hk]
    · intro i k hk hki hi i' X hX y nX hy
      have h1 := ((br i ⟨by omega,hi⟩ i' X hX).2 θ b' p' nX hb hp).1
      have h2 := (sh k (Finset.mem_Icc.mpr ⟨hk,by omega⟩) y hy.1 θ b' p' hy.2 hb hp).2
      change α i + stackingHalfGapHeight α i/2 - K₂*τ ≤ H X + b' at h1
      change H _ + b' ≤ α k + bandHalf α (m+2) k + K₁*τ at h2
      linarith [G₃ i k hk hki hi]
    · intro k l hk hkl hl x y hx hy
      have h1 := (sh k (Finset.mem_Icc.mpr ⟨hk,by omega⟩) x hx.1 θ b' p' hx.2 hb hp).2
      have h2 := (sh l (Finset.mem_Icc.mpr ⟨by omega,hl⟩) y hy.1 θ b' p' hy.2 hb hp).1
      change H _ + b' ≤ α k + bandHalf α (m+2) k + K₁*τ at h1
      change α l - bandHalf α (m+2) (l-1) - K₁*τ ≤ H _ + b' at h2
      linarith [G₄ k l hk hkl hl]
  · intro i j hi hij hj hj' i' j' hne X hX Y hY
    have h1 := (br i ⟨hi,by omega⟩ i' X hX).1
    have h2 := (br j ⟨by omega,hj'⟩ j' Y hY).1
    let J : stackMarks (m+2) (stackingHeightSourceCount n) j := ⟨⟨⟨i,by omega⟩,hi,by change i = j-1 ∨ i = j; omega⟩,i'⟩
    let J' : stackMarks (m+2) (stackingHeightSourceCount n) j :=
      ⟨⟨⟨j,by omega⟩,by change 0 < j; omega,Or.inr rfl⟩,j'⟩
    have hJ : J ≠ J' := fun e => hne (congrArg
      (fun J : stackMarks (m+2) (stackingHeightSourceCount n) j =>
        (⟨J.1.val.val,J.2⟩ : Σ i, Fin (stackingHeightSourceCount n i))) e)
    have h3 := stack_marks_separated sep J J' hJ
    change 4/15*d ≤ dist (boundaryCentre (a i i')) (boundaryCentre (a j j')) at h3
    have h4 := dist_triangle4 (boundaryCentre (a i i')) X Y (boundaryCentre (a j j'))
    rw [dist_comm (boundaryCentre (a i i')) X,dist_eq_norm X,dist_eq_norm X,dist_eq_norm Y] at h4
    change ρ < d/400 at hρd
    linarith
  · intro k l hk hl hkl x hx hx'
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ts.le).trans
      ((order w z hz sep data).1 k l hk hl hkl x hx hx').2
  · intro i hi j k hk h1 h2
    obtain ⟨_,_,d3,g₁,g₂,S₁,S₂⟩ := dat i hi j
    exact ((contact w z hz sep data).2 i (Finset.mem_Ioo.mp hi) j _ g₁ g₂ d3 S₁ S₂).2.2 k hk h1 h2
  · exact disj w z hz sep data
      (fun i j => halfBridgeOf χ (s i j) (c i j) (B i j) (v i j) (O i j))
      fun i hi j => (dat i hi j).2.2.1

end SteklovLean.Realization.Embedding

module

public import SteklovLean.Realization.Finite.ArticleCutPunctures
public import SteklovLean.Realization.Finite.ArticleStackingPoleBounds
public import SteklovLean.Realization.Finite.ArticleStackingSmall

@[expose] public section

/-! Strict order on the physical retained sheets, uniformly on the force ball. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder isCompact_time_truncation)
open FinitePunctureCompactness FinitePunctureHausdorff
open FinitePunctureValueGluing FinitePunctureTopology FinitePunctureOpenCharts


theorem stack_physical_order {n : ℕ → ℕ} {m : ℕ}
    {v : (i : ℕ) → Fin (n i+1) → Real.Angle} {q τ s C d : ℝ}
    {p : StackingNormalizedHeightInput n m}
    (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < τ) (hd : 0 < d)
    (hp : ‖p.2.2‖ < C) (hs : 10*C < s)
    (sep : stackingPhaseMetricSeparated n m v p.2.1 d)
    (data : stackingPhysicalNormalizedEndData n m v q τ s p)
    (big : 4 * stackSize n m * stackPoleBound (min (d/6) 1) < q^m * (s/10)) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) s
    let a := stackingPhysicalAngle n m v p
    let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
      (stackingPhysicalWaist n m v q τ p) α
    let S := stackRetained (m+2) (stackingHeightSourceCount n) a (Real.exp (-(2*s/3)))
    ∀ k l, 0 < k → l ≤ m+2 → k < l → ∀ x ∈ S k, x ∈ S l → u k x < u l x := by
  intro α a u S k l hk hl hkl x xk xl
  have hC := (norm_nonneg _).trans_lt hp
  have hs0 : 0 < s := by linarith
  let δ := min (d/6) 1
  let M := stackPoleBound δ
  have hM : 0 ≤ M := stackPoleBound_nonneg δ
  have hN := stackSize_pos n m
  apply stack_order (δ := δ) (W := fun i => τ * q^(i-1) * (6/5))
    (B := 2 * τ * stackSize n m * M) (by unfold δ; positivity) (min_le_right _ _)
    (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) (by positivity) _ hk hl hkl x xk xl
  rintro (_|i) hi
  · omega
  let r : Fin (m+1) := ⟨i,by omega⟩
  have hu : q^i ≤ 1 := pow_le_one₀ hq.le hq1
  have hv : q^m ≤ q^i := pow_le_pow_of_le_one hq.le hq1 (by omega)
  have hiq : 0 < q^i := by positivity
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · intro j
    rw [data.2.1 r j]
    refine ⟨by positivity,mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
    let z := (p.2.2 r).2.val j / s
    have hz : z ≤ 1/10 := (div_le_iff₀ hs0).mpr (by
      linarith [le_abs_self ((p.2.2 r).2.val j),stackingHeightVariables_waist_bound n m p.2.2 r j])
    have hz' := Real.add_one_le_exp (-z)
    rw [Real.exp_neg] at hz'
    change Real.exp z ≤ _
    have hle : (5:ℝ)/6 ≤ (Real.exp z)⁻¹ := by linarith
    rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hle
    norm_num at hle
    exact hle
  · intro j j' ne
    unfold a
    rw [stackingPhysicalAngle_active n m v p r j,stackingPhysicalAngle_active n m v p r j']
    exact le_trans (by unfold δ; linarith [min_le_left (d/6) (1:ℝ)]) (sep.1 r j j' ne).le
  · have hn : ((n i : ℝ)+1) ≤ stackSize n m :=
      Finset.single_le_sum (f := fun j : Fin (m+1) => (n j.val : ℝ)+1)
        (fun _ _ => by positivity) (Finset.mem_univ r)
    change ((↑(n i+1)) : ℝ) * (τ * q^i * (6/5) * M) ≤ _
    push_cast
    apply le_trans (mul_le_mul_of_nonneg_right hn (by positivity))
    linarith [show 0 ≤ stackSize n m * τ * M by positivity,mul_le_mul_of_nonneg_left hu (show 0 ≤ stackSize n m * τ * M by positivity)]
  · unfold α
    rw [data.2.2.1 r,Real.log_exp,abs_neg,abs_of_pos (by positivity : 0 < 2*s/3)]
    have hr := (abs_lt.mp ((stackingHeightVariables_radial_bound n m p.2.2 r).trans_lt hp)).1
    change 2 * (2 * τ * stackSize n m * M) + τ * q^i * (6/5) * (2*s/3) <
      τ * q^i * (s+(p.2.2 r).1)
    change 4 * stackSize n m * M < _ at big
    have hbig := big.trans_le (mul_le_mul_of_nonneg_right hv (by positivity))
    linarith only [mul_lt_mul_of_pos_left hbig ht,
      mul_lt_mul_of_pos_left (show -(s/10) < (p.2.2 r).1 by linarith) (mul_pos ht hiq)]

theorem stack_physical_closed (n : ℕ → ℕ) (m : ℕ) {q C d : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (p : StackingNormalizedHeightInput n m), ‖p.2.2‖ < C →
      stackingPhaseMetricSeparated n m v p.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p →
      let s := |Real.log τ|
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) s
      let a := stackingPhysicalAngle n m v p
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ p) α
      let S := stackRetained (m+2) (stackingHeightSourceCount n) a (Real.exp (-(2*s/3)))
      ∀ D : Fin (m+2) → Set stackCylinder, (∀ i, IsClosed (D i)) →
        (∀ i, D i ⊆ S (i.val+1)) →
        IsClosedEmbedding (fun z : Σ i, ↥(D i) => outerSheet (4/5) (u (z.1.val+1)) z.2.val) := by
  let A := 4 * stackSize n m * stackPoleBound (min (d/6) 1)
  let R := max (10*C) (10*A/q^m)
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [stack_physical_embeddings n m,self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    h.eventually_lt_const (Real.exp_pos (-R))] with τ emb ht ht1 small
  change 0 < τ at ht
  intro v p hp sep data s α a u S D cl sub
  have hs : R < s := by
    have hlog := (Real.log_lt_iff_lt_exp ht).mpr small
    unfold s
    linarith [neg_le_abs (Real.log τ)]
  obtain ⟨hc,ha⟩ := max_lt_iff.mp hs
  have big : A < q^m * (s/10) := by
    linarith [(div_lt_iff₀ (by positivity : 0 < q^m)).mp ha]
  have ord := stack_physical_order hq hq1 ht hd hp hc sep data big
  obtain ⟨closed,eq⟩ := emb v q p hq hq1 (by linarith [norm_nonneg p.2.2]) data
  have le : τ ≤ Real.exp (-(2*s/3)) := by
    calc
      τ = Real.exp (-s) := (stacking_exp_neg_abs_log τ ht ht1).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [show 0 ≤ s from abs_nonneg _])
  let f := fun i : Fin (m+2) => outerSheet (4/5) (u (i.val+1))
  have mem (i : Fin (m+2)) : i.val+1 ∈ Finset.Icc 1 (m+2) := Finset.mem_Icc.mpr (by omega)
  have keep (i) : D i ⊆ stackRetained (m+2) (stackingHeightSourceCount n) a τ (i.val+1) := by
    intro x hx
    exact ⟨fun hi j => le.trans ((sub i hx).1 hi j),fun hi j => le.trans ((sub i hx).2 hi j)⟩
  have proper (i) : IsProperMap ((D i).domRestrict (f i)) :=
    (closed _ (mem i) _ (keep i) (cl i)).2.1
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_sigma_iff.mpr fun i => (proper i).continuous) ?_ ?_
  · rintro ⟨i,⟨x,hx⟩⟩ ⟨j,⟨y,hy⟩⟩ e
    obtain ⟨rfl,he⟩ := (eq _ (mem i) _ (mem j) _ (keep i hx) _ (keep j hy)).mp e
    rcases lt_trichotomy i.val j.val with lt|same|gt
    · exact ((ord _ _ (by omega) (Finset.mem_Icc.mp (mem j)).2 (Nat.succ_lt_succ lt)
        x (sub i hx) (sub j hy)).ne he).elim
    · cases Fin.ext same
      rfl
    · exact ((ord _ _ (by omega) (Finset.mem_Icc.mp (mem i)).2 (Nat.succ_lt_succ gt)
        x (sub j hy) (sub i hx)).ne he.symm).elim
  intro U hU
  have im : (fun z : Σ i, ↥(D i) => f z.1 z.2.val) '' U = ⋃ i,
      (D i).domRestrict (f i) '' (@Sigma.mk (Fin (m+2)) (fun k => ↥(D k)) i ⁻¹' U) := by
    ext X
    constructor
    · rintro ⟨⟨i,x⟩,hx,rfl⟩
      exact mem_iUnion.mpr ⟨i,x,hx,rfl⟩
    intro hmem
    obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hmem
    exact ⟨⟨i,x⟩,hx,rfl⟩
  rw [im]
  exact isClosed_iUnion_of_finite fun i =>
    (proper i).isClosedMap _ (hU.preimage continuous_sigmaMk)

set_option maxHeartbeats 180000 in
open CompactComplementEnds in
theorem stack_physical_punctures {E : Type} [Finite E] (n : ℕ → ℕ) (m : ℕ) {q C d : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (p : StackingNormalizedHeightInput n m), ‖p.2.2‖ < C → C < |Real.log τ| →
      stackingPhaseMetricSeparated n m v p.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p →
      let s := |Real.log τ|
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) s
      let a := stackingPhysicalAngle n m v p
      let u := fun i : Fin (m+2) => stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ p) α (i.val+1)
      let S := stackRetained (m+2) (stackingHeightSourceCount n) a (Real.exp (-(2*s/3)))
      ∀ (D : Fin (m+2) → Set stackCylinder) (P : E → Set ExteriorAmbient),
        (∀ i, IsClosed (D i)) → (∀ i, D i ⊆ S (i.val+1)) →
        (∀ i, IsCompact (closure ((D i)ᶜ))) → (∀ e, IsCompact (P e)) →
        sheetPunctures (cutSheetUnion (c := 4/5) u D P) (Fin (m+2)) ∧
        Nat.card (SourceEnd ↥(cutSheetUnion (c := 4/5) u D P)) = m+2 := by
  filter_upwards [stack_physical_closed (C := C) n m hq hq1 hd] with τ emb
  intro v p hp hs sep data s α a u S D P cl sub hb hP
  have e : IsClosedEmbedding (fun z : Σ i, ↥(D i) => outerSheet (4/5) (u z.1) z.2.val) :=
    emb v p hp sep data D cl sub
  refine ⟨cutSheetUnion_punctures (c := 4/5) u D P cl hb e hP,
    stacking_cut_ends (E := E) n m v p q τ s hq (hp.trans hs) D P cl hb ?_ hP⟩
  intro i
  rw [continuousOn_iff_continuous_domRestrict]
  have he := e.continuous.comp (continuous_sigmaMk (σ := fun j => ↥(D j)) (i := i))
  exact he

end SteklovLean.Realization.Finite.BridgeScale

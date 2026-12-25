module

public import SteklovLean.Realization.Finite.ArticleStackingOriented
public import SteklovLean.Realization.Finite.ArticleStackingPatchSeparation

@[expose] public section

/-! Orientability of the physical stacking. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- The physical stacking has a continuous unit normal which is `(-1)^k` times the
parametrization normal on the sheet `k`. -/
theorem stack_physical_oriented (N : ℕ → ℕ) (M : ℕ) {q C d A : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (z : StackingNormalizedHeightInput N M),
      ‖z.2.2‖ < C → stackingPhaseMetricSeparated N M w z.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w z) |Real.log τ|
      let a := stackingPhysicalAngle N M w z
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ z) α
      let o := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ D : (i : ℕ) → Fin (stackingHeightSourceCount N i) → StackHalfBridge,
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, (D i j).valid ρ) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j,
          (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ) ∧ (D i j).hasNormal ρ) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            ((D i j).outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            ((D i j).outer 1)) →
        ∃ ν, unitNormalOn (stackSurface a o p (M+2) ρ u D) ν ∧
          ∀ k ∈ Finset.Icc 1 (M+2), ∀ x ∈ stackCut a o p (M+2) ρ k (u k), ∀ (y : ℝ × ℝ)
            (Φ : ℝ × ℝ → ExteriorAmbient), y.1 = x.1 → (y.2 : AddCircle (2*Real.pi)) = x.2 →
            sheetExt (u k) y Φ →
            ν (outerSheet (4/5) (u k) x) = (-1:ℝ)^k • unitCross (fderiv ℝ Φ y) := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stack_patch_sheets N M hq hq1 hC hd hA,stack_patches_disjoint N M hq hq1 hC hd hA,
    stackCut_geometry (E := Empty) (C := C) N M hq hq1 hd,stack_sheets_immersed N M,
    self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 13 C)),
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/4),
    hr.eventually_lt_const (by positivity : 0 < d/200)]
    with τ contact disj geom imm ht ht1 hlog hρ1 hρd
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ D V T G
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < 1/4 at hρ1
  change ρ < d/200 at hρd
  have hlog' : max 13 C ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  obtain ⟨l1,l2⟩ := max_le_iff.mp hlog'
  obtain ⟨sdisj,cont⟩ := contact w z hz sep data
  have emb := (geom w z hz sep data o p).2.1
  have sheetE (k : ℕ) (hk : k ∈ Finset.Icc 1 (M+2)) :
      IsClosedEmbedding ((stackCut a o p (M+2) ρ k (u k)).domRestrict (outerSheet (4/5) (u k))) := by
    have := Finset.mem_Icc.mp hk
    obtain ⟨l,rfl⟩ : ∃ l, k = l+1 := ⟨k-1,by omega⟩
    have hs : IsClosedEmbedding (Sigma.mk
        (β := fun i : Fin (M+2) => ↥(stackCut a o p (M+2) ρ (i.val+1) (u (i.val+1))))
        (⟨l,by omega⟩ : Fin (M+2))) := IsClosedEmbedding.sigmaMk
    have h1 := emb.comp hs
    exact h1
  refine stackSurface_oriented pos (by linarith) ?_ ?_ ?_ ?_ sdisj ?_
    (disj w z hz sep data D fun i hi j => (T i hi j).1) ?_ (fun i hi j => (T i hi j).2) G
  · intro k J l hl
    have h1 := stack_marks_separated sep l J hl
    change 4/15*d ≤ centreDistance (stackCentre a l) (stackCentre a J) at h1
    linarith
  · intro k hk
    have h1 := (sheetE k hk).isClosed_range
    rwa [range_domRestrict] at h1
  · intro k hk
    exact (sheetE k hk).isEmbedding
  · intro k hk x hx
    have memr : x ∈ stackRetained (M+2) (stackingHeightSourceCount N) a τ k := by
      have hh := stackBase_retained a ht ht1 (by linarith) hx.1
      have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
        (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
      exact ⟨fun hi j => le.trans (hh.1 hi j),fun hi j => le.trans (hh.2 hi j)⟩
    obtain ⟨G',_,h1,h2,h3⟩ := imm w q z hq hq1 (by linarith) data k hk
      (cylinderLift x x).1 (cylinderLift x x).2 x.1.property (by
        rw [cylinderLift_coe]; exact memr)
    exact ⟨_,⟨h1,h3⟩,h2⟩
  · intro i hi j
    exact ((isCompact_range (V i hi j).2.2.2.continuous).image
      (stackFrame (a i j) (o i j) (p i j)).continuous).isClosed
  · intro i hi j
    obtain ⟨g₁,g₂,G₁,G₂⟩ := G i hi j
    exact cont i (Finset.mem_Ioo.mp hi) j (D i j) g₁ g₂ (T i hi j).1 G₁ G₂

end SteklovLean.Realization.Finite.BridgeScale

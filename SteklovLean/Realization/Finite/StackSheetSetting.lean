module

public import SteklovLean.Realization.Finite.StackSheetPoint

@[expose] public section

/-!
# The outer sheets of the constructed stacking

The physical stacking satisfies `sheetSetting`, so the estimate of `stack_sheet_point` holds on it for all small
`τ`, uniformly in the parameters.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem stack_sheet_setting (N : ℕ → ℕ) (M : ℕ) {q C d A ζ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (hζ : 0 < ζ) :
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
          (D i j).patchHeights ρ (stackingHalfGapHeight α i + A*τ)) →
        (∀ i ∈ Finset.Ioo 0 (M+2), ∀ j, ∃ g₁ g₂ : ℝ × ℝ → stackCylinder,
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u i) (stackBase a (M+2) ρ i) g₁
            ((D i j).outer (-1)) ∧
          stackSheetGraph (a i j) (o i j) (p i j) ρ (u (i+1)) (stackBase a (M+2) ρ (i+1)) g₂
            ((D i j).outer 1)) →
        ∀ k ∈ Finset.Icc 1 (M+2), sheetSetting a o p (M+2) ρ ζ u D k := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  obtain ⟨ε,κ,hε,hκ,shift⟩ := outer_sheet_shift
  filter_upwards [stack_patch_sheets N M hq hq1 hC hd hA,
    stackCut_geometry (E := Empty) (C := C) N M hq hq1 hd,stack_nearCentres N M hd,
    stackFactor_small N M (show 0 < κ*ζ by positivity),
    stack_physical_local N M (C := C) hq hq1 hd,stackFactor_small N M (show (0:ℝ) < 1/16 by norm_num),
    self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(max 13 C)),hr.eventually_lt_const (show 0 < ε/(4*ζ) by positivity)]
    with τ contact geom near small loc small₂ ht ht1 hlog hρε
  change 0 < τ at ht
  intro w z hz sep data α a u o p ρ D V T G k hk
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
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
  have cen := near w q z hq hq1 (by linarith) sep data
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht (show ‖z.2.2‖ < |Real.log τ| by linarith)
    (stacking_exp_neg_abs_log τ ht ht1) data
  have hN := stackSize_pos N M
  have rel (x : stackCylinder) (hx : x ∈ stackBase a (M+2) ρ k) :
      |u k x| ≤ stackFactor N M τ*‖annulusCylinderPosition (4/5) x‖ := by
    have mem : x ∈ stackRetained (M+2) (stackingHeightSourceCount N) a τ k := by
      have hh := stackBase_retained a ht ht1 (by linarith) hx
      have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
        (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
      exact ⟨fun hi j => le.trans (hh.1 hi j),fun hi j => le.trans (hh.2 hi j)⟩
    have res : |u k x| ≤ stackFactor N M τ*‖annulusCylinderPosition (4/5) x‖  :=
      (stack_relative ht ht1.le (by positivity) bm k (ba k hk) x mem).2
    exact res
  refine ⟨hk,?_,(sheetE k hk).isEmbedding,fun l hl hkl => sdisj k hk l hl hkl,?_,?_,?_,?_,?_,
    (loc w z hz sep data k hk).1,?_,?_⟩
  · intro l hl
    have h1 := (sheetE l hl).isClosed_range
    rwa [range_domRestrict] at h1
  · intro i hi j
    exact ((isCompact_range (V i hi j).2.2.2.continuous).image
      (stackFrame (a i j) (o i j) (p i j)).continuous).isClosed
  · intro i hi j
    obtain ⟨g₁,g₂,G₁,G₂⟩ := G i hi j
    exact cont i (Finset.mem_Ioo.mp hi) j (D i j) g₁ g₂ (T i hi j) G₁ G₂
  · intro i hi j e he y hy
    obtain ⟨g₁,g₂,G₁,G₂⟩ := G i hi j
    rcases he with rfl|rfl
    · exact G₂.height_le y hy
    · exact G₁.height_le y hy
  · intro x hx low
    have rel := rel x hx
    have small' : 4*ζ*ρ ≤ ε := by
      have := (lt_div_iff₀ (by positivity : 0 < 4*ζ)).mp hρε
      change ρ*(4*ζ) < ε at this
      linarith
    refine (shift (ρ := 4*ζ*ρ) (by norm_num) (by norm_num) (by positivity) small' (u k) x
      (rel.trans ?_)).trans_eq (by ring)
    have h1 : 0 ≤ κ*ζ*ρ := by positivity
    calc _ ≤ κ*ζ*ρ*‖annulusCylinderPosition (4/5) x‖ :=
          mul_le_mul_of_nonneg_right small (norm_nonneg _)
      _ ≤ κ*ζ*ρ*4 := mul_le_mul_of_nonneg_left low h1
      _ = _ := by ring
  · intro i hi j
    exact (cen i (Finset.mem_Ioo.mp hi) j).1
  · intro i hi hik j x hx hX
    exact ((cen i (Finset.mem_Ioo.mp hi) j).2 k hk hik x hx hX).2.1
  · intro x hx h4
    have h₁ : |u k x| ≤ 1/16*‖annulusCylinderPosition (4/5) x‖ := by
      refine (rel x hx).trans (mul_le_mul_of_nonneg_right (small₂.trans ?_) (norm_nonneg _))
      have : ρ ≤ 1 := Real.sqrt_le_one.mpr ht1.le
      change 1/16*ρ ≤ 1/16
      linarith
    have h₂ := outer_flat (u k) x (by linarith)
    have h₃ := norm_le_norm_sub_add (annulusCylinderPosition (4/5) x) (outerSheet (4/5) (u k) x)
    rw [norm_sub_rev,h₂] at h₃
    linarith

/-- **The sheets of the constructed stacking in the compact part.** At every point at distance at least
`2√τ` from the centres and, near a centre, at horizontal chart radius at least `41/10 √τ` (the seam with the
bridge is at the radius `4√τ`) `Ω R² H` is at most `C τ²|log τ|⁶` in the scaled Hölder norm. -/
theorem stacking_sheet_points (N : ℕ → ℕ) (M : ℕ) {q C d A α δ : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hA : 0 < A) (ha : 0 < α) (ha1 : α < 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) :
    ∃ κ C₁ : ℝ, 0 < κ ∧ 0 < C₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0,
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
        ∀ (s : (i : ℕ) → Fin (stackingHeightSourceCount N i) → ExteriorAmbient → ℝ)
          (R : ExteriorAmbient → ℝ), stackingScale a o p (M+2) ρ δ u D s R →
        let S := stackSurface a o p (M+2) ρ u D
        ∀ (ν : ExteriorAmbient → ExteriorAmbient) (H : ExteriorAmbient → ℝ), unitNormalOn S ν →
          (∀ X ∈ S, curvatureAt S (ν X) X (H X)) →
        ∀ k ∈ Finset.Icc 1 (M+2), ∀ x : stackCylinder,
          cleared a o p (M+2) ρ k (u k) 2 (41/10) x →
          ‖annulusCylinderPosition (4/5) x‖ ≤ 3 →
          sourceBoundAt S (R (outerSheet (4/5) (u k) x)) α κ (C₁*(τ^2*|Real.log τ|^6))
            (fun X => articleSectionTwoAuxiliaryAmbientOmega X*R X^2*H X) (outerSheet (4/5) (u k) x) := by
  obtain ⟨κ₀,ζ,p₀,p₁,hζ,point⟩ := stack_sheet_point hδ hδ1
  obtain ⟨ρ₀,C₂,hρ₀,hC₂,sheets⟩ := stacking_sheets N M (δ := 0) one_pos ha ha1 p₀ p₁
  obtain ⟨κ,C₃,ε,hκ,hC₃,hε,point⟩ := point ha ha1 hρ₀
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨κ,C₃*C₂,hκ,by positivity,?_⟩
  filter_upwards [sheets,stack_sheet_setting N M hq hq1 hC hd hA hζ,self_mem_nhdsWithin,
    hr.eventually_lt_const hε,Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C)]
    with τ sheets set ht hρ hlog
  change 0 < τ at ht
  intro w z hz sep data β a u o p ρ D V T G s R hR S ν H hν hH k hk x hx h3
  have hz' : ‖z.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  obtain ⟨val,est,_⟩ := sheets w q z hq hq1 hz' data k hk
  have e : ρ^2 = τ := Real.sq_sqrt ht.le
  have B0 : 0 ≤ C₂*(τ^2*|Real.log τ|^6) := by positivity
  have h := point (Real.sqrt_pos.mpr ht) hρ.le (set w z hz sep data D V T G k hk) hR B0
    (by rw [e]; exact est) val hν hH x hx h3
  rw [mul_assoc]
  exact h

end SteklovLean.Realization.Finite.StackOuter

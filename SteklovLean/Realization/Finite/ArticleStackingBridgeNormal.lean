module

public import SteklovLean.Realization.Finite.ArticleHalfBridgeNormal
public import SteklovLean.Realization.Finite.ArticleSheetGraphRegular
public import SteklovLean.Realization.Finite.ArticleStackingGapRegular
public import SteklovLean.Realization.Finite.ArticleStackingHalfBridgeValid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The half bridges of the stacking carry continuous unit normals which are upward
on the upper collar and downward on the lower one. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
private abbrev Plane := ℝ × ℝ

/-- Collar height of a half bridge on the side `d`. -/
def StackHalfBridge.collar (D : StackHalfBridge) (ρ d : ℝ) : ℝ × ℝ → ℝ :=
  interpolant D.χ D.a D.k D.c ρ D.B D.gap D.outer d

/-- Regular heights and one continuous unit normal of the chart rectangle, equal to
`d` times the upward normal on the collar of the side `d`. -/
def StackHalfBridge.hasNormal (D : StackHalfBridge) (ρ : ℝ) : Prop :=
  (∀ d : ℝ, |d| = 1 →
    collarRegular ρ (articlePregluingPlateauGraph d (Function.uncurry D.B) D.gap) ∧
      edgeRegular ρ (D.outer d)) ∧
  ∃ μ, unitNormalOn (range (D.rectangle ρ)) μ ∧ ∀ d : ℝ, |d| = 1 → ∀ x ∈ halfCollar ρ,
    μ (chartGraph (D.collar ρ d) x) = d • upNormal ρ (D.collar ρ d) x

theorem halfExtends.collar {ρ : ℝ} {f : ℝ × ℝ → ℝ} (h : ∀ x ∈ halfCollar ρ, halfExtends f x) :
    collarRegular ρ f := by
  intro x hx
  obtain ⟨G,hG,e⟩ := h x hx
  refine ⟨G,hG,?_⟩
  filter_upwards [e.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with y e hy
  exact e hy.1

theorem eventually_halfBridge_normal {K : ℝ} (hK : 0 < K) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
    let R := articleInitialErrorMatchingRadius t
    let ρ := Real.sqrt t
    ∀ (χ : ℝ → ℝ), ContDiff ℝ ∞ χ → (∀ x, χ (-x) = χ x) →
    tsupport χ ⊆ Ioo (-1) 1 → (∀ x, 0 ≤ χ x) → 0 < forceMass χ →
    ∀ (a c α : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ) (outer : ℝ → Plane → ℝ),
    0 < a → t ≤ K*a → a ≤ K*t → |c| ≤ K*a →
    MemScaledHolder (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) →
    scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ K*R^2 →
    fderiv ℝ (Function.uncurry B) 0 = 0 → Continuous (Function.uncurry B) →
    (∀ x ∈ halfCollar ρ, articleInitialErrorMatchingRadius t ≤ physicalRadiusFlatDisplacement x →
      physicalRadiusFlatDisplacement x ≤ 4*ρ → |Function.uncurry B x| ≤ ρ) →
    halfGapEstimate K t a c α v →
    (∀ sign, ContinuousOn (outer sign) (halfAnnulus ρ) ∧ ∀ y ∈ halfAnnulus ρ, |outer sign y| ≤ ρ) →
    (∀ y ∈ halfAnnulus ρ, outer (-1) y < outer 1 y) →
    (∀ x ∈ halfCollar ρ, ContDiffAt ℝ 6 (Function.uncurry B) x) →
    collarRegular ρ (gapPlane v) →
    (∀ d : ℝ, |d| = 1 → edgeRegular ρ (outer d)) →
      (halfBridgeOf χ a c B v outer).hasNormal ρ := by
  have hlim : Tendsto articleInitialErrorMatchingRadius (𝓝[>] 0) (𝓝 0) := by
    unfold articleInitialErrorMatchingRadius articleInitialErrorRho
    simpa using ((Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt
      (s := Ioi 0) |>.tendsto).const_mul (5/2 : ℝ)
  filter_upwards [eventually_halfBridge_valid hK,eventually_core_data K hK,
    eventually_ordered_disjoint K hK,eventually_gap_lower hK,self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds (show 0 < 1/64/K by positivity))] with t V H D L ht hsmallR
  change 0 < t at ht
  intro R ρ χ hc he hs hn hm a c α B v outer ha hw haw hca hB hM hz hC hBρ hv ho hlt sB sv so
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hR : 0 < R := mul_pos (by norm_num : (0:ℝ) < 5/2) pos
  obtain ⟨hcore,hk,hb,hr,hsmall⟩ := H χ hc he hs hn hm a c α B ha haw hca hB hM hz
  have hd := D χ hc he hs hn hm a c α B (gapPlane v) outer ha hw haw hca hB hM hz
    (fun x hx => L a c α v ha haw hca hv ⟨x.1,x.2⟩ (halfCollar_complex ht hx))
    (fun x hx hu => hlt x (halfCollar_outer pos hx hu))
  have rng := (V χ hc he hs hn hm a c α B v outer ha hw haw hca hB hM hz hC hBρ hv ho hlt).2
  have hKR : R*K < 1/64 := (lt_div_iff₀ hK).mp hsmallR
  have hM' : scaledHolderNorm (Metric.ball (0 : Plane) R) 6 α R (Function.uncurry B) ≤ R/64 := by
    linarith [mul_lt_mul_of_pos_left hKR hR]
  have pl (d : ℝ) (_ : |d| = 1) :
      collarRegular ρ (articlePregluingPlateauGraph d (Function.uncurry B) (gapPlane v)) := by
    intro x hx
    obtain ⟨G,hG,eG⟩ := sv x hx
    refine ⟨fun y => Function.uncurry B y + d * G y,
      (sB x hx).add (contDiffAt_const.mul hG),?_⟩
    filter_upwards [eG] with y e
    unfold articlePregluingPlateauGraph
    rw [e]
  refine ⟨fun d hd' => ⟨pl d hd',so d hd'⟩,?_⟩
  obtain ⟨μ,hμ,val⟩ := half_bridge_normal hc he hs hn hm ha hk hb B hB hM' hz rfl hr hsmall hcore
    pl so hd
  exact ⟨μ,by rw [rng]; exact hμ,val⟩

/-- Every sheet graph over a bridge mark of the physical stacking has a regular height. -/
theorem stack_sheet_edgeRegular (n : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (p : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖p.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) |Real.log τ|
      let a := stackingPhysicalAngle n m v p
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ p) α
      let ρ := Real.sqrt τ
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ (θ : Real.Angle) (b s : ℝ) (g : ℝ × ℝ → stackCylinder)
        (h : ℝ × ℝ → ℝ), stackSheetGraph θ b s ρ (u k) (stackBase a (m+2) ρ k) g h →
        edgeRegular ρ h := by
  have h0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h0.sqrt
  filter_upwards [stack_sheets_immersed n m,self_mem_nhdsWithin,h0.eventually_lt_const zero_lt_one,
    h0.eventually_lt_const (Real.exp_pos (-12)),
    hrt.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with τ imm ht ht1 h12 hρ
  change 0 < τ at ht
  intro v q p hq hq1 hs data α a u ρ k hk θ b s g h G y hy
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < 1/4 at hρ
  have hlog : 12 < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr h12,neg_le_abs (Real.log τ)]
  have mem : g y ∈ stackRetained (m+2) (stackingHeightSourceCount n) a τ k := by
    have hh := stackBase_retained a ht ht1 hlog (G.base y hy).1
    have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
      (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    exact ⟨fun hi j => le.trans (hh.1 hi j),fun hi j => le.trans (hh.2 hi j)⟩
  obtain ⟨_,_,hΦ,_,ext⟩ := imm v q p hq hq1 hs data k hk (cylinderLift (g y) (g y)).1
    (cylinderLift (g y) (g y)).2 (g y).1.property (by
      rw [cylinderLift_coe]
      exact mem)
  obtain ⟨H,_,hH,_,e,_⟩ := (G.framed (by linarith)).regular pos (by linarith) hy
    (hΦ.of_le (by simp)) ext
  exact ⟨H,hH,e⟩

end SteklovLean.Realization.Finite.BridgeScale

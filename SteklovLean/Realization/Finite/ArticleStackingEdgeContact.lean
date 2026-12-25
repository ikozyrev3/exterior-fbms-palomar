module

public import SteklovLean.Realization.Finite.ArticleStackingWindows

@[expose] public section

/-! Contacts of half-bridge edge arcs with the actual retained sheets.

Near an adjacent mark, a retained boundary point of a sheet whose edge
coordinate is at most `4√τ` in absolute value is one of the two window exits.
This turns the end and contact hypotheses of the boundary count into local
conditions on the edge arcs in their own cut frames. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SteklovLean.Realization.Finite.BridgeScale
open DistinctRibbon

/-- The boundary point of the base annulus at the angle `θ`. -/
def boundaryCentre (θ : Real.Angle) : ExteriorAmbient :=
  annulusCylinderPosition (4/5) (boundaryCylinderPoint (4/5) θ)

/-- The sign of a side: `true` is the right side. -/
def sideSign (side : Bool) : ℝ := if side then 1 else -1

/-- A retained point of an adjacent sheet, near the mark, inside the closed cut
circle and on the side of a given window exit, is that exit. -/
theorem stack_adjacent_contact (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (w : (i : ℕ) → Fin (N i+1) → Real.Angle) (q : ℝ)
      (y : StackingNormalizedHeightInput N M), 0 < q → q ≤ 1 →
      ‖y.2.2‖ < |Real.log τ| → stackingPhaseMetricSeparated N M w y.2.1 d →
      stackingPhysicalNormalizedEndData N M w q τ |Real.log τ| y →
      let α := stackingPhysicalRadialGrowth (M+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset N M w y) |Real.log τ|
      let a := stackingPhysicalAngle N M w y
      let u := stackingSheetField (M+2) (stackingHeightSourceCount N) a
        (stackingPhysicalWaist N M w q τ y) α
      let b := stackMiddle a u
      let p := stackMiddleSlope a u
      let ρ := Real.sqrt τ
      ∀ k ∈ Finset.Icc 1 (M+2), ∀ j : stackMarks (M+2) (stackingHeightSourceCount N) k,
      let R := retainedAngles (stackCut a b p (M+2) ρ k (u k))
      let θ := a j.1.val.val j.2
      let Y := fun X => stackEdgeCoord θ (b j.1.val.val j.2) (p j.1.val.val j.2) X
      ∀ side : Bool, ∀ φ ∈ R, ∀ ψ ∈ R,
        ‖stackBoundaryCurve (u k) φ - boundaryCentre θ‖ ≤ 15*ρ →
        |Y (stackBoundaryCurve (u k) φ)| ≤ 4*ρ →
        0 < sideSign side * Y (stackBoundaryCurve (u k) φ) →
        |(ψ-θ).toReal| ≤ 60*ρ →
        Y (stackBoundaryCurve (u k) ψ) = sideSign side * (4*ρ) → φ = ψ := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  obtain ⟨δ,κ₀,hδ,hκ₀,shift⟩ := outer_sheet_shift
  filter_upwards [stack_shell_regular N M,stackBoundaryCurve_sphere N M,
    stack_edgeCoord_strictMonoOn N M one_pos (by norm_num : (0:ℝ) < 60),
    stack_middle_slope N M hd one_pos,stackFactor_small N M one_pos,
    stackFactor_small N M hκ₀,hr.eventually_lt_const hδ,self_mem_nhdsWithin,
    h.eventually_lt_const zero_lt_one,h.eventually_lt_const (Real.exp_pos (-12)),
    h.eventually_lt_const (by positivity : 0 < d/3)]
    with τ reg sph mono slope small small' hρδ ht ht1 hlog sepτ
  change 0 < τ at ht
  intro w q y hq hq1 hs sep data α a u b p ρ k hk j R θ Y side φ hφ ψ hψ nφ cφ sφ nψ eψ
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hj : 0 < j.1.val.val ∧ j.1.val.val < M+2 := ⟨j.1.property.1,j.1.val.isLt⟩
  have hb : |b j.1.val.val j.2| ≤ 1*Real.sqrt τ :=
    (stack_middle_bound hq hq1 ht ht1 hs sep (by linarith : 3*τ ≤ d) data _ hj j.2).1.trans small
  have hp : |p j.1.val.val j.2| ≤ 1*Real.sqrt τ := (slope w q y hq hq1 hs sep data _ hj j.2).2
  have et := stacking_exp_neg_abs_log τ ht ht1
  have hl : 12 < |Real.log τ| := by
    linarith [(Real.log_lt_iff_lt_exp ht).mpr hlog,neg_le_abs (Real.log τ)]
  have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
    et.symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨bm,ba⟩ := stack_physical_bounds hq hq1 ht hs et data
  have hN := stackSize_pos N M
  -- an ambient neighbour of the centre has a small angular offset
  have near (χ : Real.Angle) (hχ : χ ∈ R)
      (n : ‖stackBoundaryCurve (u k) χ - boundaryCentre θ‖ ≤ 15*ρ) :
      |(χ-θ).toReal| ≤ 60*Real.sqrt τ ∧
        centreDistance (boundaryCylinderPoint (4/5) θ) (boundaryCylinderPoint (4/5) χ) < 16*ρ := by
    have sub := stackBase_retained a ht ht1 hl hχ.1
    have keep : boundaryCylinderPoint (4/5) χ ∈
        stackRetained (M+2) (stackingHeightSourceCount N) a τ k :=
      ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
    have bd := (stack_relative ht ht1.le (by positivity) bm k (ba k hk) _ keep).2
    rw [stack_centre_unit,mul_one] at bd
    have sh := shift (by norm_num : (0:ℝ)<4/5) (by norm_num) pos hρδ.le (u k) _
      (bd.trans small')
    change ‖stackBoundaryCurve (u k) χ - boundaryCentre χ‖ ≤ ρ/4 at sh
    have hc : ‖boundaryCentre χ - boundaryCentre θ‖ = 4/5*angleChord (χ-θ) := by
      rw [← boundary_centreDistance,norm_sub_rev,← dist_eq_norm]
      rfl
    have tri := norm_sub_le_norm_sub_add_norm_sub (boundaryCentre χ)
      (stackBoundaryCurve (u k) χ) (boundaryCentre θ)
    rw [norm_sub_rev (boundaryCentre χ) (stackBoundaryCurve (u k) χ)] at tri
    have lo := angleChord_lower_bound_toReal (χ-θ)
    rw [boundary_centreDistance]
    change _ ≤ 60*ρ ∧ _
    constructor <;> linarith
  have back (χ : Real.Angle) : edgeShift θ (χ-θ).toReal = χ := by
    unfold edgeShift
    rw [Real.Angle.coe_toReal]
    abel
  obtain ⟨aφ,dφ⟩ := near φ hφ nφ
  -- retention inside the shell is the cut test, so the coordinate is extremal
  have low : 4*ρ ≤ |Y (stackBoundaryCurve (u k) φ)| := by
    have hne := (reg w q y hq hq1 hs data k hk _ hφ.1 θ dφ.le).2 _ (p j.1.val.val j.2)
      (hb.trans (by rw [one_mul]; exact Real.sqrt_le_one.mpr ht1.le))
    exact (stackCutTest_sphere pos (sph w q y hq hq1 hs data k hk φ hφ.1) hne).mp
      ((mem_iInter.mp hφ.2 j).resolve_left (not_le.mpr dφ))
  have e : Y (stackBoundaryCurve (u k) φ) = Y (stackBoundaryCurve (u k) ψ) := by
    rw [eψ]
    have h4 := le_antisymm cφ low
    unfold sideSign at sφ ⊢
    cases side
    · simp only [Bool.false_eq_true,ite_false] at sφ ⊢
      rw [abs_of_neg (by linarith)] at h4
      linarith
    · simp only [ite_true] at sφ ⊢
      rw [abs_of_pos (by linarith)] at h4
      linarith
  have inj := (mono w q y hq hq1 hs data k hk θ _ _ hb hp).injOn
  have E := inj (x₁ := (φ-θ).toReal) (x₂ := (ψ-θ).toReal)
    ⟨aφ,by rw [back]; exact hφ.1⟩ ⟨nψ,by rw [back]; exact hψ.1⟩
    (by simp only [back]; exact e)
  rw [← back φ,← back ψ,E]

/-- A set of boundary points of a half bridge on one side of its mark, read in
the cut frame `(θ,b,p)`: close to the mark, inside the cut circle, and with the
sign of the side. -/
def localEdgeSet (θ : Real.Angle) (b p ρ : ℝ) (side : Bool) (S : Set ExteriorAmbient) : Prop :=
  ∀ X ∈ S, ‖X - boundaryCentre θ‖ ≤ 15*ρ ∧ |stackEdgeCoord θ b p X| ≤ 4*ρ ∧
    0 < sideSign side * stackEdgeCoord θ b p X

theorem localEdgeSet.disjoint_sides {θ : Real.Angle} {b p ρ : ℝ} {S T : Set ExteriorAmbient}
    {s t : Bool} (hS : localEdgeSet θ b p ρ s S) (hT : localEdgeSet θ b p ρ t T) (hst : s ≠ t) :
    Disjoint S T := by
  rw [disjoint_left]
  intro X h₁ h₂
  have k₁ := (hS X h₁).2.2
  have k₂ := (hT X h₂).2.2
  cases s <;> cases t <;> simp [sideSign] at hst k₁ k₂ <;> linarith


end SteklovLean.Realization.Finite.BridgeScale

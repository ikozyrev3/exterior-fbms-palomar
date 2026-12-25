module

public import SteklovLean.Realization.Finite.ArticleStackingBand
public import SteklovLean.Realization.Finite.ArticleStackingEdgeMonotone
public import SteklovLean.Realization.Finite.ArticleStackingSlope

@[expose] public section

/-! Exact removed windows on the boundary circles of the stacking sheets.

Around every adjacent mark the actual cut removes from the boundary circle of a
sheet exactly one open angular interval. Its two ends are the unique points
with tangential coordinate `-4√τ` and `4√τ` in the cut frame. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace SteklovLean.Realization.Finite.BridgeScale

/-- One removed interval from a strictly monotone coordinate on both sides. -/
theorem exit_window {ρ : ℝ} (hρ : 0 < ρ) {y : ℝ → ℝ} {R : Set ℝ}
    (mono : StrictMonoOn y (Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ)))
    (cont : ContinuousOn y (Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ)))
    (inner : ∀ s, |s| ≤ 2*ρ → s ∉ R)
    (band : ∀ s ∈ Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ), s ∈ R ↔ 4*ρ ≤ |y s|)
    (outer : ∀ s, 20*ρ ≤ |s| → |s| ≤ Real.pi → s ∈ R) (hπ : 20*ρ ≤ Real.pi) :
    ∃ s ∈ Ico (-(20*ρ)) (-(2*ρ)), ∃ t ∈ Ioc (2*ρ) (20*ρ), y s = -(4*ρ) ∧ y t = 4*ρ ∧
      ∀ x, |x| ≤ Real.pi → (x ∈ R ↔ x ∉ Ioo s t) := by
  have mL : -(2*ρ) ∈ Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ) := Or.inl ⟨by linarith,le_rfl⟩
  have mR : 2*ρ ∈ Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ) := Or.inr ⟨le_rfl,by linarith⟩
  have mL' : -(20*ρ) ∈ Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ) := Or.inl ⟨le_rfl,by linarith⟩
  have mR' : 20*ρ ∈ Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ) := Or.inr ⟨by linarith,le_rfl⟩
  have aL := abs_lt.mp (not_le.mp fun h => inner _ (by rw [abs_neg,abs_of_pos (by linarith)])
    ((band _ mL).mpr h))
  have aR := abs_lt.mp (not_le.mp fun h => inner _ (by rw [abs_of_pos (by linarith)])
    ((band _ mR).mpr h))
  have bL := (band _ mL').mp (outer _ (by rw [abs_neg,abs_of_pos (by linarith)])
    (by rwa [abs_neg,abs_of_pos (by linarith)]))
  have bR := (band _ mR').mp (outer _ (by rw [abs_of_pos (by linarith)])
    (by rwa [abs_of_pos (by linarith)]))
  have oL := mono mL' mL (by linarith)
  have oR := mono mR mR' (by linarith)
  have eL : y (-(20*ρ)) ≤ -(4*ρ) := by
    rcases le_abs'.mp bL with h|h <;> linarith
  have eR : 4*ρ ≤ y (20*ρ) := by
    rcases le_abs'.mp bR with h|h <;> linarith
  obtain ⟨s,hs,ys⟩ := intermediate_value_Icc (by linarith : -(20*ρ) ≤ -(2*ρ))
    (cont.mono subset_union_left) ⟨eL,aL.1.le⟩
  obtain ⟨t,ht,yt⟩ := intermediate_value_Icc (by linarith : 2*ρ ≤ 20*ρ)
    (cont.mono subset_union_right) ⟨aR.2.le,eR⟩
  have hs' : s < -(2*ρ) := lt_of_le_of_ne hs.2 fun e => by rw [e] at ys; linarith
  have ht' : 2*ρ < t := lt_of_le_of_ne ht.1 fun e => by rw [← e] at yt; linarith
  refine ⟨s,⟨hs.1,hs'⟩,t,⟨ht',ht.2⟩,ys,yt,?_⟩
  intro x hx
  rcases le_or_gt |x| (2*ρ) with h|h
  · obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact iff_of_false (inner x h) (not_not.mpr ⟨by linarith,by linarith⟩)
  rcases le_or_gt (20*ρ) |x| with h'|h'
  · refine iff_of_true (outer x h' hx) ?_
    rintro ⟨h₁,h₂⟩
    rcases le_abs'.mp h' with k|k
    · linarith [hs.1]
    · linarith [ht.2]
  obtain ⟨u₁,u₂⟩ := abs_lt.mp h'
  rcases lt_abs.mp h with k|k
  · have mx : x ∈ Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ) := Or.inr ⟨k.le,u₂.le⟩
    have pos : -(4*ρ) < y x := aR.1.trans (mono mR mx k)
    rw [band x mx]
    constructor
    · rintro H ⟨_,h₂⟩
      have := mono mx (Or.inr ht) h₂
      rcases le_abs'.mp H with H|H <;> linarith
    · intro H
      have hle : t ≤ x := not_lt.mp fun h₂ => H ⟨by linarith,h₂⟩
      have := mono.monotoneOn (Or.inr ht) mx hle
      exact le_abs'.mpr (Or.inr (by linarith))
  · have mx : x ∈ Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ) := Or.inl ⟨u₁.le,by linarith⟩
    have neg : y x < 4*ρ := (mono mx mL (by linarith)).trans aL.2
    rw [band x mx]
    constructor
    · rintro H ⟨h₁,_⟩
      have := mono (Or.inl hs) mx h₁
      rcases le_abs'.mp H with H|H <;> linarith
    · intro H
      have hle : x ≤ s := not_lt.mp fun h₁ => H ⟨h₁,by linarith⟩
      have := mono.monotoneOn mx (Or.inl hs) hle
      exact le_abs'.mpr (Or.inl (by linarith))

theorem boundary_centreDistance (θ φ : Real.Angle) :
    centreDistance (boundaryCylinderPoint (4/5) θ) (boundaryCylinderPoint (4/5) φ) =
      4/5*angleChord (φ-θ) := by
  have ha : 0 ≤ angleChord (φ-θ) := norm_nonneg _
  have h0 : 0 ≤ centreDistance (boundaryCylinderPoint (4/5) θ)
    (boundaryCylinderPoint (4/5) φ) := dist_nonneg
  apply (sq_eq_sq₀ h0 (by positivity)).mp
  unfold centreDistance
  rw [ambient_chord_identity]
  change (annulusRadius (4/5) (Real.artanh (4/5))-annulusRadius (4/5) (Real.artanh (4/5)))^2 +
    annulusRadius (4/5) (Real.artanh (4/5))*annulusRadius (4/5) (Real.artanh (4/5))*
      angleChord (φ-θ)^2 +
      (neckScale (4/5) * (Real.artanh (4/5)-Real.artanh (4/5)))^2 = _
  rw [annulusRadius_boundary (by norm_num) (by norm_num)]
  ring

/-- Chord length along the boundary circle, in the ranges used by the cuts. -/
theorem boundary_shift_distance {ρ s : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/100)
    (hs : |s| ≤ Real.pi) (θ : Real.Angle) :
    let D := centreDistance (boundaryCylinderPoint (4/5) θ)
      (boundaryCylinderPoint (4/5) (edgeShift θ s))
    (|s| ≤ 2*ρ → D ≤ 2*ρ) ∧ (2*ρ ≤ |s| → ρ ≤ D) ∧ (|s| ≤ 20*ρ → D ≤ 16*ρ) ∧
      (20*ρ ≤ |s| → 159/10*ρ ≤ D) := by
  intro D
  have hD : D = 4/5*angleChord (s : Real.Angle) := by
    unfold D
    rw [boundary_centreDistance]
    congr 2
    unfold edgeShift
    abel
  have hu := angleChord_coe_le_abs s
  have h0 : 0 ≤ D := dist_nonneg
  have hsq : D^2 = 16/25*(2-2*Real.cos s) := by
    rw [hD,mul_pow,chord_sq_cos,Real.Angle.cos_coe]
    norm_num
  refine ⟨fun h => by linarith,fun h => ?_,fun h => by linarith,fun h => ?_⟩
  · apply (sq_le_sq₀ hρ.le h0).mp
    have hc := Real.cos_le_one_sub_mul_cos_sq hs
    have hs2 : (2*ρ)^2 ≤ s^2 := by rw [← sq_abs s]; gcongr
    have hπ : Real.pi^2 ≤ 256/25 := by nlinarith [Real.pi_lt_d2,Real.pi_pos]
    have hq : 25/128 ≤ 2/Real.pi^2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have := mul_le_mul_of_nonneg_right hq (sq_nonneg s)
    rw [hsq]
    linarith
  · apply (sq_le_sq₀ (by positivity) h0).mp
    have hc : Real.cos s ≤ Real.cos (20*ρ) := by
      rw [← Real.cos_abs s]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hs h
    have hb := (abs_le.mp (Real.cos_bound (x := 20*ρ) (by rw [abs_of_pos (by positivity)]; linarith))).2
    rw [abs_of_pos (by positivity : 0 < 20*ρ)] at hb
    have hr2 : ρ^2 ≤ 1/10000 := by nlinarith
    have h4 : ρ^4 ≤ ρ^2/10000 := by nlinarith [sq_nonneg ρ]
    rw [hsq]
    nlinarith

theorem stack_marks_separated {n : ℕ → ℕ} {m k : ℕ} {v : (i : ℕ) → Fin (n i+1) → Real.Angle}
    {z : StackingNormalizedHeightInput n m} {d : ℝ}
    (sep : stackingPhaseMetricSeparated n m v z.2.1 d)
    (j l : stackMarks (m+2) (stackingHeightSourceCount n) k) (hne : j ≠ l) :
    4/15*d ≤ centreDistance (stackCentre (stackingPhysicalAngle n m v z) j)
      (stackCentre (stackingPhysicalAngle n m v z) l) := by
  let a := stackingPhysicalAngle n m v z
  have key : d ≤ dist (a l.1.val.val l.2) (a j.1.val.val j.2) := by
    obtain ⟨⟨⟨i,hi⟩,hi0,hik⟩,x⟩ := j
    obtain ⟨⟨⟨i',hi'⟩,hi0',hik'⟩,y⟩ := l
    dsimp only at hi0 hik hi0' hik' x y ⊢
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
    obtain ⟨r',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0'.ne'
    unfold a
    rw [stackingPhysicalAngle_active n m v z ⟨r,by omega⟩ x,
      stackingPhysicalAngle_active n m v z ⟨r',by omega⟩ y]
    rcases lt_trichotomy r r' with h|h|h
    · obtain rfl : r' = r+1 := by omega
      exact (sep.2 ⟨r,by omega⟩ y x).le
    · subst h
      exact (sep.1 ⟨r,by omega⟩ y x (fun e => hne (by rw [e]))).le
    · obtain rfl : r = r'+1 := by omega
      rw [dist_comm]
      exact (sep.2 ⟨r',by omega⟩ x y).le
  unfold stackCentre
  rw [boundary_centreDistance]
  linarith [stack_dist_chord (a l.1.val.val l.2) (a j.1.val.val j.2)]

theorem stackCutFrame_norm (θ : Real.Angle) (b p : ℝ) (Z : ExteriorAmbient) :
    ‖stackCutFrame θ b p Z‖ = ‖Z‖ :=
  ((articleHalfRecenteringQTransposeLinearIsometry b p).norm_map _).trans
    (rimFrame_norm (c := 4/5) θ Z)

/-- On the unit sphere the cut test only concerns the tangential coordinate. -/
theorem stackCutTest_sphere {θ : Real.Angle} {b p ρ : ℝ} (hρ : 0 < ρ) {Z : ExteriorAmbient}
    (hZ : ‖Z‖ = 1) (hne : stackCutFrame θ b p Z + sphereChartXAxis ≠ 0) :
    halfCutTest ρ (stackCutFrame θ b p Z) ↔ 4*ρ ≤ |stackEdgeCoord θ b p Z| := by
  rw [halfCutTest_iff hne,sphereChartInverse_axis_coord,stackCutFrame_norm,hZ]
  change _ ≤ _ + stackEdgeCoord θ b p Z ^ 2 ↔ _
  rw [show (2 / ‖stackCutFrame θ b p Z + sphereChartXAxis‖^2 * ((1:ℝ)^2-1))^2 = 0 by ring,
    zero_add,sq_le_sq,abs_of_pos (by positivity : 0 < 4*ρ)]

/-- The angles retained by the actual cut of a physical stacking sheet are the
complement of one open window around each adjacent mark. The window ends have
edge coordinates `-4√τ` and `4√τ` in the cut frame of the mark. -/
theorem stack_physical_windows (N : ℕ → ℕ) (M : ℕ) {d : ℝ} (hd : 0 < d) :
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
      ∀ k ∈ Finset.Icc 1 (M+2),
      ∃ s t : stackMarks (M+2) (stackingHeightSourceCount N) k → ℝ,
        (∀ j, s j ∈ Ico (-(20*ρ)) (-(2*ρ)) ∧ t j ∈ Ioc (2*ρ) (20*ρ) ∧
          stackEdgeCoord (a j.1.val.val j.2) (b j.1.val.val j.2) (p j.1.val.val j.2)
            (stackBoundaryCurve (u k) (edgeShift (a j.1.val.val j.2) (s j))) = -(4*ρ) ∧
          stackEdgeCoord (a j.1.val.val j.2) (b j.1.val.val j.2) (p j.1.val.val j.2)
            (stackBoundaryCurve (u k) (edgeShift (a j.1.val.val j.2) (t j))) = 4*ρ) ∧
        ∀ φ : Real.Angle, φ ∈ retainedAngles (stackCut a b p (M+2) ρ k (u k)) ↔
          ∀ j, (φ - a j.1.val.val j.2).toReal ∉ Ioo (s j) (t j) := by
  obtain ⟨δ,κ,hδ,hκ,band⟩ := stack_cut_band
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [stack_shell_regular N M,stackFactor_small N M hκ,stack_middle_slope N M hd hκ,
    stack_edgeCoord_strictMonoOn N M hκ (by norm_num : (0:ℝ) < 20),stackBoundaryCurve_sphere N M,
    stack_physical_embeddings N M,self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    h.eventually_lt_const (Real.exp_pos (-12)),
    h.eventually_lt_const (by positivity : 0 < d/3),hr.eventually_lt_const hδ,
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/100),
    hr.eventually_lt_const (by positivity : 0 < d/120)]
    with τ reg small slope mono sph emb ht ht1 hlog sepτ hρδ hρ1 hρd
  change 0 < τ at ht
  intro w q y hq hq1 hs sep data α a u b p ρ k hk
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  change ρ < δ at hρδ
  change ρ < 1/100 at hρ1
  change ρ < d/120 at hρd
  have hb := stack_middle_bound hq hq1 ht ht1 hs sep (by linarith : 3*τ ≤ d) data
  let J := stackMarks (M+2) (stackingHeightSourceCount N) k
  let B := stackBase a (M+2) ρ k
  have hbj (j : J) : |b j.1.val.val j.2| ≤ κ*ρ :=
    (hb _ ⟨j.1.property.1,j.1.val.isLt⟩ j.2).1.trans small
  have hpj (j : J) : |p j.1.val.val j.2| ≤ κ*ρ :=
    (slope w q y hq hq1 hs sep data _ ⟨j.1.property.1,j.1.val.isLt⟩ j.2).2
  have test (x) (hx : x ∈ B) (j : J) (hn : centreDistance (stackCentre a j) x ≤ 16*ρ) :=
    band pos hρδ.le (hbj j) (hpj j) (a j.1.val.val j.2) x _
      (reg w q y hq hq1 hs data k hk x hx _ hn).1 hn
  -- shells of different marks are disjoint
  have other (j l : J) (hne : j ≠ l) (x : stackCylinder)
      (hn : centreDistance (stackCentre a j) x ≤ 16*ρ) :
      16*ρ ≤ centreDistance (stackCentre a l) x := by
    have h₁ := stack_marks_separated sep j l hne
    have h₂ := dist_triangle (annulusCylinderPosition (4/5) (stackCentre a j))
      (annulusCylinderPosition (4/5) x) (annulusCylinderPosition (4/5) (stackCentre a l))
    rw [dist_comm (annulusCylinderPosition (4/5) x)] at h₂
    change centreDistance _ _ ≤ centreDistance _ _ + centreDistance _ _ at h₂
    linarith
  have base (j : J) (x : stackCylinder) (hl : ρ ≤ centreDistance (stackCentre a j) x)
      (hn : centreDistance (stackCentre a j) x ≤ 16*ρ) : x ∈ B := by
    intro l
    by_cases e : j = l
    · rw [← e]; exact hl
    · linarith [other j l e x hn]
  have curve : ContinuousOn (stackBoundaryCurve (u k)) (retainedAngles B) := by
    have hl : 12 < |Real.log τ| := by
      linarith [(Real.log_lt_iff_lt_exp ht).mpr hlog,neg_le_abs (Real.log τ)]
    have le : τ ≤ Real.exp (-(2*|Real.log τ|/3)) :=
      (stacking_exp_neg_abs_log τ ht ht1).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
    have keep : B ⊆ stackRetained (M+2) (stackingHeightSourceCount N) a τ k := by
      intro x hx
      have sub := stackBase_retained a ht ht1 hl hx
      exact ⟨fun hi j => le.trans (sub.1 hi j),fun hi j => le.trans (sub.2 hi j)⟩
    have he := ((emb w q y hq hq1 hs data).1 k hk B keep (stackBase_closed a ρ)).1.continuous
    have hc : ContinuousOn (outerSheet (4/5) (u k)) B := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact he
    have hp : MapsTo (fun θ : Real.Angle => boundaryCylinderPoint (4/5) θ) (retainedAngles B) B :=
      fun _ hx => hx
    exact ContinuousOn.comp hc (boundaryCylinderPoint_continuous (4/5)).continuousOn hp
  -- the local retained set of one mark
  let R := fun j : J => {s : ℝ |
    ρ ≤ centreDistance (stackCentre a j)
      (boundaryCylinderPoint (4/5) (edgeShift (a j.1.val.val j.2) s)) ∧
    (16*ρ ≤ centreDistance (stackCentre a j)
      (boundaryCylinderPoint (4/5) (edgeShift (a j.1.val.val j.2) s)) ∨
      stackCutTest a b p ρ j (stackBoundaryCurve (u k) (edgeShift (a j.1.val.val j.2) s)))}
  have win (j : J) : ∃ s ∈ Ico (-(20*ρ)) (-(2*ρ)), ∃ t ∈ Ioc (2*ρ) (20*ρ),
      stackEdgeCoord (a j.1.val.val j.2) (b j.1.val.val j.2) (p j.1.val.val j.2)
        (stackBoundaryCurve (u k) (edgeShift (a j.1.val.val j.2) s)) = -(4*ρ) ∧
      stackEdgeCoord (a j.1.val.val j.2) (b j.1.val.val j.2) (p j.1.val.val j.2)
        (stackBoundaryCurve (u k) (edgeShift (a j.1.val.val j.2) t)) = 4*ρ ∧
      ∀ x, |x| ≤ Real.pi → (x ∈ R j ↔ x ∉ Ioo s t) := by
    let θ := a j.1.val.val j.2
    have hπ : 20*ρ ≤ Real.pi := by linarith [Real.pi_gt_three]
    have dist' (s : ℝ) (hs : |s| ≤ Real.pi) := boundary_shift_distance pos hρ1.le hs θ
    have two (s : ℝ) (hs : s ∈ Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ)) :
        2*ρ ≤ |s| ∧ |s| ≤ 20*ρ := by
      rcases hs with h|h
      · exact ⟨le_abs'.mpr (Or.inl h.2),abs_le.mpr ⟨h.1,by linarith [h.2]⟩⟩
      · exact ⟨le_abs'.mpr (Or.inr h.1),abs_le.mpr ⟨by linarith [h.1],h.2⟩⟩
    have shell (s : ℝ) (hs : s ∈ Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ)) :
        edgeShift θ s ∈ retainedAngles B ∧ ρ ≤ centreDistance (stackCentre a j)
          (boundaryCylinderPoint (4/5) (edgeShift θ s)) ∧ centreDistance (stackCentre a j)
          (boundaryCylinderPoint (4/5) (edgeShift θ s)) ≤ 16*ρ := by
      obtain ⟨h₁,h₂⟩ := two s hs
      obtain ⟨_,lo,hi,_⟩ := dist' s (h₂.trans hπ)
      exact ⟨base j _ (lo h₁) (hi h₂),lo h₁,hi h₂⟩
    apply exit_window pos (R := R j)
    · exact (mono w q y hq hq1 hs data k hk θ _ _ (hbj j) (hpj j)).mono
        fun s hs => ⟨(two s hs).2,(shell s hs).1⟩
    · intro s hs
      have hc : ContinuousWithinAt (fun s : ℝ => stackBoundaryCurve (u k) (edgeShift θ s))
          (Icc (-(20*ρ)) (-(2*ρ)) ∪ Icc (2*ρ) (20*ρ)) s :=
        ContinuousOn.comp (g := stackBoundaryCurve (u k)) (f := edgeShift θ) curve
          (continuous_const.add Real.Angle.continuous_coe).continuousOn
          (fun x hx => (shell x hx).1) s hs
      obtain ⟨hB,_,hu⟩ := shell s hs
      have hne := (test _ hB j hu).1
      have hf : Continuous (stackCutFrame θ (b j.1.val.val j.2) (p j.1.val.val j.2)) :=
        (articleHalfRecenteringQTransposeLinearIsometry _ _).continuous.comp
          (articleAnnulusInverseFrameLinear (4/5) θ.toReal 0).continuous
      have hi := (sphereChartInverse_contDiffAt_of_not_southPole _ hne).continuousAt
      have hcoord : ContinuousAt (stackEdgeCoord θ (b j.1.val.val j.2) (p j.1.val.val j.2))
          (stackBoundaryCurve (u k) (edgeShift θ s)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.comp
          (ContinuousAt.comp (f := stackCutFrame θ (b j.1.val.val j.2) (p j.1.val.val j.2))
            hi hf.continuousAt)
      exact ContinuousAt.comp_continuousWithinAt
        (f := fun s : ℝ => stackBoundaryCurve (u k) (edgeShift θ s)) hcoord hc
    · rintro s hs' ⟨hl,hh⟩
      have hD := (dist' s (hs'.trans (by linarith))).1 hs'
      change centreDistance (stackCentre a j) _ ≤ _ at hD
      exact (test _ (base j _ hl (by linarith)) j (by linarith)).2.1 hD
        (hh.resolve_left (by linarith))
    · intro s hs'
      obtain ⟨hB,hl,hu⟩ := shell s hs'
      have hZ := sph w q y hq hq1 hs data k hk _ hB
      obtain ⟨hne,_,hfar⟩ := test _ hB j hu
      have ht' := stackCutTest_sphere pos hZ hne
      constructor
      · rintro ⟨_,hh⟩
        exact ht'.mp (hh.elim (fun h => hfar (by
          change _ ≤ centreDistance (stackCentre a j) _
          exact le_trans (by linarith) h)) id)
      · exact fun h => ⟨hl,Or.inr (ht'.mpr h)⟩
    · intro s h₁ h₂
      have hD := (dist' s h₂).2.2.2 h₁
      change _ ≤ centreDistance (stackCentre a j) _ at hD
      refine ⟨by linarith,?_⟩
      rcases le_total (16*ρ) (centreDistance (stackCentre a j)
        (boundaryCylinderPoint (4/5) (edgeShift θ s))) with h|h
      · exact Or.inl h
      · exact Or.inr ((test _ (base j _ (by linarith) h) j h).2.2 hD)
    · exact hπ
  choose s hs' t ht' ys yt H using win
  refine ⟨s,t,fun j => ⟨hs' j,ht' j,ys j,yt j⟩,?_⟩
  intro φ
  have back (j : J) : edgeShift (a j.1.val.val j.2) (φ - a j.1.val.val j.2).toReal = φ := by
    unfold edgeShift
    rw [Real.Angle.coe_toReal]
    abel
  have loc (j : J) := H j _ (Real.Angle.abs_toReal_le_pi (φ - a j.1.val.val j.2))
  constructor
  · rintro ⟨h₁,h₂⟩ j
    apply (loc j).mp
    refine ⟨?_,?_⟩
    · rw [back]; exact h₁ j
    · rw [back]; exact mem_iInter.mp h₂ j
  · intro h
    have hR (j : J) := (loc j).mpr (h j)
    refine ⟨fun j => ?_,mem_iInter.mpr fun j => ?_⟩
    · have := (hR j).1; rw [back] at this; exact this
    · have := (hR j).2; rw [back] at this; exact this

end SteklovLean.Realization.Finite.BridgeScale

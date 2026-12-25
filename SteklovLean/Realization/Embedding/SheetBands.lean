module

public import SteklovLean.Realization.Embedding.BandFields
public import SteklovLean.Realization.Finite.ArticleStackingAttachment
public import SteklovLean.Realization.Finite.ArticleStackingHalfBridges

@[expose] public section

/-! The height bands of the sheets of the stacking (second half of `lem:bands`), near an
arbitrary boundary point and in every vertical chart close to that point. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale

/-- Half of the gap height `h_i`, with `h_0 = h_ell = 0`. -/
def bandHalf (α : ℕ → ℝ) (ell i : ℕ) : ℝ :=
  if 0 < i ∧ i < ell then stackingHalfGapHeight α i/2 else 0

/-- The background varies by less than `τ` at distance `L√τ` from the boundary. -/
theorem background_variation (n : ℕ → ℕ) (m : ℕ) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x : stackCylinder,
        (x.1 : ℝ) - Real.artanh (4/5) ≤ L*Real.sqrt τ →
        |α k * upsilon (4/5) x.1 - α k| ≤ τ ∧ |α k| ≤ Real.sqrt τ := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  have hl : Tendsto (fun t => |Real.log t * Real.sqrt t|) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).abs
  let K : ℝ := 32*L*((m+2 : ℕ) : ℝ)
  let K' : ℝ := 8*((m+2 : ℕ) : ℝ)
  have hK : 0 < K := by unfold K; positivity
  have hK' : 0 < K' := by unfold K'; positivity
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    hr.eventually_lt_const (by positivity : (0:ℝ) < 1/(2*L)),
    hl.eventually_lt_const (by positivity : 0 < 1/K),
    hl.eventually_lt_const (by positivity : 0 < 1/K')] with τ ht ht1 hρ hs hs2
  change 0 < τ at ht
  intro v q z hq hq1 hz data α k hk x hx
  have pos := Real.sqrt_pos.mpr ht
  have h0 : 0 ≤ (x.1 : ℝ) - Real.artanh (4/5) := sub_nonneg.mpr (mem_Ici.mp x.1.property)
  have hρ' := (lt_div_iff₀ (by positivity)).mp hρ
  have d1 := upsilon_stack_difference (boundaryCylinderPoint (4/5) x.2) x (by linarith)
  rw [stack_boundary_unit] at d1
  have d2 : collarMetric (boundaryCylinderPoint (4/5) x.2) x = (x.1 : ℝ) - Real.artanh (4/5) := by
    simp [collarMetric,boundaryCylinderPoint,abs_of_nonneg h0]
  rw [d2] at d1
  have ba := (stack_physical_bounds hq hq1 ht hz (stacking_exp_neg_abs_log τ ht ht1) data).2 k hk
  change |α k| ≤ _ at ba
  rw [abs_mul,abs_of_pos pos] at hs hs2
  have hs' := (lt_div_iff₀ hK).mp hs
  have hs2' := (lt_div_iff₀ hK').mp hs2
  constructor
  · calc |α k * upsilon (4/5) x.1 - α k| = |α k| * |upsilon (4/5) x.1 - 1| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ (4 * ((m+2 : ℕ) : ℝ) * (τ * (2*|Real.log τ|))) * (4*(L*Real.sqrt τ)) :=
          mul_le_mul ba (d1.trans (by linarith)) (abs_nonneg _) (by positivity)
      _ = τ * (|Real.log τ| * Real.sqrt τ * K) := by unfold K; ring
      _ ≤ τ * 1 := mul_le_mul_of_nonneg_left hs'.le ht.le
      _ = τ := mul_one τ
  · calc |α k| ≤ 4 * ((m+2 : ℕ) : ℝ) * (τ * (2*|Real.log τ|)) := ba
      _ = Real.sqrt τ * (|Real.log τ| * Real.sqrt τ * K') := by
          have := Real.mul_self_sqrt ht.le
          unfold K'
          linear_combination (-(8*((m+2 : ℕ) : ℝ)*|Real.log τ|))*this
      _ ≤ Real.sqrt τ * 1 := mul_le_mul_of_nonneg_left hs2'.le pos.le
      _ = Real.sqrt τ := mul_one _

/-- **Bands of the sheet functions.** At distance at most `L√τ` from the boundary, sheet `k`
takes values in `[α_k - h_{k-1}/2, α_k + h_k/2]` up to `O(τ)`. Next to a centre of interface `i`
the sheets `i` and `i+1` have distance at least `h_i/2` from the level `α_i`, `α_{i+1}`. -/
theorem sheet_value_bands (n : ℕ → ℕ) (m : ℕ) {q C d L : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hL : 0 < L) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (p : StackingNormalizedHeightInput n m), ‖p.2.2‖ < C →
      stackingPhaseMetricSeparated n m v p.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) |Real.log τ|
      let a := stackingPhysicalAngle n m v p
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ p) α
      let D := 2*bandError n m C d + 1
      (∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackBase a (m+2) (Real.sqrt τ) k,
        (x.1 : ℝ) - Real.artanh (4/5) ≤ L*Real.sqrt τ →
        α k - bandHalf α (m+2) (k-1) - D*τ ≤ u k x ∧ u k x ≤ α k + bandHalf α (m+2) k + D*τ) ∧
      ∀ i, 0 < i ∧ i < m+2 → ∀ j, ∀ x : stackCylinder, ‖collarLift (a i j) x‖ ≤ 384*Real.sqrt τ →
        (x ∈ stackBase a (m+2) (Real.sqrt τ) i →
          α i + stackingHalfGapHeight α i/2 - D*τ ≤ u i x) ∧
        (x ∈ stackBase a (m+2) (Real.sqrt τ) (i+1) →
          u (i+1) x ≤ α (i+1) - stackingHalfGapHeight α i/2 + D*τ) := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  filter_upwards [background_variation n m hL,background_variation n m (L := 384) (by norm_num),
    self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(10*C+5)),
    hr.eventually_lt_const (by positivity : 0 < d/768)] with τ back back' ht ht1 hlog hρd
  change 0 < τ at ht
  intro v p hp sep data α a u D
  have hs : 10*C+5 ≤ |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have hs' : 10*C+4 < |Real.log τ| := by linarith
  have hps : ‖p.2.2‖ < |Real.log τ| := by linarith
  have pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have hρ1 : Real.sqrt τ < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using ht1
  let I := stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
    (stackingPhysicalWaist n m v q τ p)
  let E := bandError n m C d
  have RM := mul_le_mul_of_nonneg_right (rimError_le_markError (n := n) (m := m) (d := d)) ht.le
  have ME := mul_le_mul_of_nonneg_right (bandError_ge (n := n) (m := m) (C := C) (d := d)) ht.le
  have M0 : 0 ≤ rimError n m d*τ := mul_nonneg (rimError_nonneg n m d) ht.le
  have Cτ : 0 ≤ C*τ := by positivity
  have eu (k : ℕ) (x : stackCylinder) : u k x = α k * upsilon (4/5) x.1 + I (k-1) x - I k x := rfl
  have zeroI (i : ℕ) (x : stackCylinder) (hi : ¬ (0 < i ∧ i < m+2)) : I i x = 0 := by
    unfold I stackingInterfaceField
    exact ite_eq_right hi
  -- the two bounds valid on all retained sheets
  have both (i : ℕ) (x : stackCylinder)
      (haw : stackAway (m+2) (stackingHeightSourceCount n) a (Real.sqrt τ/4) i x) :
      -(bandHalf α (m+2) i) - E*τ ≤ I i x ∧ I i x ≤ E*τ := by
    by_cases hi : 0 < i ∧ i < m+2
    · obtain ⟨r,rfl⟩ : ∃ r, i = r+1 := ⟨i-1,by omega⟩
      have h1 := interface_lower hq hq1 ht ht1 hd hp hs' sep data ⟨r,by omega⟩ x haw
      have h2 := (stack_interface_two_sided hq hq1 ht hd hp (by linarith) sep data ⟨r,by omega⟩
        (by positivity : 0 < Real.sqrt τ/4) (by linarith) x haw).2
      change _ ≤ I (r+1) x at h1
      change I (r+1) x ≤ _ at h2
      unfold bandHalf
      rw [ite_eq_left hi]
      exact ⟨h1,by unfold E; linarith⟩
    · rw [zeroI i x hi]
      unfold bandHalf
      rw [ite_eq_right hi]
      constructor <;> unfold E <;> linarith
  refine ⟨fun k hk x hx hxL => ?_,fun i hi j x hx => ?_⟩
  · have b := abs_le.mp (back v q p hq hq1 hps data k hk x hxL).1
    obtain ⟨l1,l2⟩ := both (k-1) x (stackBase_away pos hρ1.le hx (Or.inl rfl))
    obtain ⟨r1,r2⟩ := both k x (stackBase_away pos hρ1.le hx (Or.inr rfl))
    change -τ ≤ α k * upsilon (4/5) x.1 - α k ∧ _ ≤ τ at b
    have eD : D*τ = E*τ + E*τ + τ := by unfold D E; ring
    rw [eu,eD]
    constructor <;> linarith [b.1,b.2]
  · have hx1 : (x.1 : ℝ) - Real.artanh (4/5) ≤ 384*Real.sqrt τ :=
      (le_abs_self _).trans ((norm_fst_le (collarLift (a i j) x)).trans hx)
    have hdist : dist (a i j) (show Real.Angle from x.2) ≤ d/2 := by
      linarith [angle_dist_le_collarLift (a i j) x]
    let δ := min (d/6) 1
    have hδ : 0 < δ := by unfold δ; positivity
    -- the neighbouring interfaces are bounded here
    have side (r : ℕ) (hr : r = i-1 ∨ r = i+1) : -(E*τ) ≤ I r x := by
      by_cases hr' : 0 < r ∧ r < m+2
      · obtain ⟨t,rfl⟩ : ∃ t, r = t+1 := ⟨r-1,by omega⟩
        have h1 := (stack_interface_two_sided hq hq1 ht hd hp (by linarith) sep data ⟨t,by omega⟩
          hδ (min_le_right _ _) x
          (stackAway_of_rim (stack_near_mark_away hd sep i hi j x.2 hdist hr))).1
        change _ ≤ I (t+1) x at h1
        have h2 : τ*q^t*(6/5)*|Real.log δ| ≤ τ*(6/5)*|Real.log δ| := by
          have := mul_le_of_le_one_right ht.le (pow_le_one₀ hq.le hq1 : q^t ≤ 1)
          gcongr
        have h3 : markError n m d*τ = 2*(rimError n m d*τ) + τ*(6/5)*|Real.log δ| := by
          unfold markError δ
          ring
        change -(rimError n m d*τ) - τ*q^t*(6/5)*|Real.log δ| ≤ _ at h1
        unfold E
        linarith
      · rw [zeroI r x hr']
        unfold E
        linarith
    obtain ⟨r,rfl⟩ : ∃ r, i = r+1 := ⟨i-1,by omega⟩
    have near (haw : stackAway (m+2) (stackingHeightSourceCount n) a (Real.sqrt τ/4) (r+1) x) :
        I (r+1) x ≤ -(stackingHalfGapHeight α (r+1)/2) + E*τ :=
      interface_near_upper (d := d) hq hq1 ht ht1 hp hs' data ⟨r,by omega⟩ j x haw hx
    have eD : D*τ = E*τ + E*τ + τ := by unfold D E; ring
    constructor
    · intro hb
      have b := abs_le.mp (back' v q p hq hq1 hps data (r+1)
        (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) x hx1).1
      have h1 := near (stackBase_away pos hρ1.le hb (Or.inr rfl))
      have h2 := side (r+1-1) (Or.inl rfl)
      change -τ ≤ α (r+1) * upsilon (4/5) x.1 - α (r+1) ∧ _ at b
      rw [eu,eD]
      linarith [b.1]
    · intro hb
      have b := abs_le.mp (back' v q p hq hq1 hps data (r+1+1)
        (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) x hx1).1
      have h1 := near (stackBase_away pos hρ1.le hb (Or.inl rfl))
      have h2 := side (r+1+1) (Or.inr rfl)
      change _ ∧ α (r+1+1) * upsilon (4/5) x.1 - α (r+1+1) ≤ τ at b
      rw [eu,eD]
      change α (r+1+1) * _ + I (r+1) x - _ ≤ _
      linarith [b.2]

/-- **Band of a sheet in a common vertical chart.** Near an arbitrary boundary point `θ`, for
every chart with small offset and slope, the height of sheet `k` above the base point lies in
`[α_k - h_{k-1}/2, α_k + h_k/2]` up to `O(τ)`. -/
theorem stacking_sheet_bands (n : ℕ → ℕ) (m : ℕ) {q C d L : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (z : StackingNormalizedHeightInput n m), ‖z.2.2‖ < C →
      stackingPhaseMetricSeparated n m v z.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      let a := stackingPhysicalAngle n m v z
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ z) α
      let ρ := Real.sqrt τ
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackBase a (m+2) ρ k, ∀ (θ : Real.Angle) (b p : ℝ),
        ‖collarLift θ x‖ ≤ L*ρ → |b| ≤ L*ρ → |p| ≤ L*ρ →
        let H := stackCutHeight θ b p (outerSheet (4/5) (u k) x) + b
        α k - bandHalf α (m+2) (k-1) - K*τ ≤ H ∧ H ≤ α k + bandHalf α (m+2) k + K*τ := by
  obtain ⟨ε,C₃,hε,hC₃,second⟩ := stackCutHeight_second
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  let D := 2*bandError n m C d + 1
  have hD : 0 < D := by
    have h1 := bandError_ge (n := n) (m := m) (C := C) (d := d)
    have h2 := (rimError_nonneg n m d).trans rimError_le_markError
    unfold D
    linarith
  let L' := L+3+D
  refine ⟨D+C₃*L'^2,by positivity,?_⟩
  filter_upwards [sheet_value_bands n m hq hq1 hC hd hL,background_variation n m hL,
    stack_gaps_large n m (T := 1) (e := 1) hq hq1 hC one_pos one_pos,
    self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-C),
    hr.eventually_lt_const (by positivity : 0 < ε/L')] with τ bands back gaps ht ht1 hlog hρε
  change 0 < τ at ht
  intro v z hz sep data α a u ρ k hk x hx θ b p hxL hb hp H
  have pos : 0 < ρ := Real.sqrt_pos.mpr ht
  have hsq : ρ^2 = τ := Real.sq_sqrt ht.le
  have hτρ : τ ≤ ρ := by
    have : ρ < 1 := by
      unfold ρ
      rw [Real.sqrt_lt' one_pos]
      simpa using ht1
    nlinarith
  have hx1 : (x.1 : ℝ) - Real.artanh (4/5) ≤ L*ρ :=
    (le_abs_self _).trans ((norm_fst_le (collarLift θ x)).trans hxL)
  obtain ⟨b1,b2⟩ := (bands v z hz sep data).1 k hk x hx hx1
  change α k - bandHalf α (m+2) (k-1) - D*τ ≤ u k x at b1
  change u k x ≤ α k + bandHalf α (m+2) k + D*τ at b2
  have hzs : ‖z.2.2‖ < |Real.log τ| := by linarith [neg_le_abs (Real.log τ)]
  have ha := abs_le.mp (back v q z hq hq1 hzs data k hk x hx1).2
  change -ρ ≤ α k ∧ α k ≤ ρ at ha
  have hh (i : ℕ) : bandHalf α (m+2) i ≤ ρ := by
    unfold bandHalf
    split
    · rename_i hi
      obtain ⟨r,rfl⟩ : ∃ r, i = r+1 := ⟨i-1,by omega⟩
      have := (gaps v z hz data ⟨r,by omega⟩).2
      change stackingHalfGapHeight α (r+1) + 1*τ ≤ 1*ρ at this
      linarith
    · exact pos.le
  have hDτ : D*τ ≤ D*ρ := mul_le_mul_of_nonneg_left hτρ hD.le
  have hLL : L*ρ ≤ L'*ρ := mul_le_mul_of_nonneg_right (by unfold L'; linarith) pos.le
  have eL : L'*ρ = L*ρ + 3*ρ + D*ρ := by unfold L'; ring
  have Lp : 0 < L*ρ := by positivity
  have hu : |u k x| ≤ L'*ρ := by
    rw [abs_le]
    constructor <;> linarith [hh k,hh (k-1)]
  have sec := abs_le.mp (second θ b p (L'*ρ) x (u k)
    (by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hρε)
    (hb.trans hLL) (hp.trans hLL) (hxL.trans hLL) hu)
  rw [show C₃*(L'*ρ)^2 = C₃*L'^2*τ by rw [mul_pow,hsq]; ring] at sec
  have e : (D+C₃*L'^2)*τ = D*τ + C₃*L'^2*τ := by ring
  rw [e]
  unfold H
  constructor <;> linarith [sec.1,sec.2]

end SteklovLean.Realization.Embedding

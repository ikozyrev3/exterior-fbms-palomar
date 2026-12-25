module

public import SteklovLean.Realization.Finite.ArticleStackingCollarBound
public import SteklovLean.Realization.Finite.ArticleStackingMiddle

@[expose] public section

/-! Heights of the stacking sheets along their rims, with errors linear in the
waist scale. The gaps between the reference heights are of order `τ|log τ|`. -/
noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale

variable {n : ℕ → ℕ} {m : ℕ} {v : (i : ℕ) → Fin (n i+1) → Real.Angle} {q τ s C d : ℝ}
  {p : StackingNormalizedHeightInput n m}

/-- Error constant of the rim heights. -/
def rimError (n : ℕ → ℕ) (m : ℕ) (d : ℝ) : ℝ := 2 * stackSize n m * stackPoleBound (min (d/6) 1)

theorem rimError_nonneg (n : ℕ → ℕ) (m : ℕ) (d : ℝ) : 0 ≤ rimError n m d := by
  have := stackSize_pos n m
  have := stackPoleBound_nonneg (min (d/6) 1)
  unfold rimError
  positivity

/-- Upper bound for an interface field, and lower bound in terms of the distance
to its marks. -/
theorem stack_interface_two_sided (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < τ) (hd : 0 < d)
    (hp : ‖p.2.2‖ < C) (hs : 10*C < s) (sep : stackingPhaseMetricSeparated n m v p.2.1 d)
    (data : stackingPhysicalNormalizedEndData n m v q τ s p) (r : Fin (m+1))
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (x : stackCylinder)
    (haw : stackAway (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p) ε
      (r.val+1) x) :
    let I := stackingInterfaceField (m+2) (stackingHeightSourceCount n)
      (stackingPhysicalAngle n m v p) (stackingPhysicalWaist n m v q τ p) (r.val+1) x
    (-(rimError n m d * τ) - τ*q^r.val*(6/5)*|Real.log ε|) ≤ I ∧ I ≤ rimError n m d * τ := by
  intro I
  have hC := (norm_nonneg _).trans_lt hp
  have hs0 : 0 < s := by linarith
  let δ := min (d/6) 1
  let M := stackPoleBound δ
  have hM : 0 ≤ M := stackPoleBound_nonneg δ
  have hu : q^r.val ≤ 1 := pow_le_one₀ hq.le hq1
  have hiq : 0 < q^r.val := by positivity
  have act : 0 < r.val+1 ∧ r.val+1 < m+2 := by omega
  have H := stack_pole_sum (stackingPhysicalAngle n m v p (r.val+1))
    (stackingPhysicalWaist n m v q τ p (r.val+1)) (δ := δ) (ε := ε) (W := τ*q^r.val*(6/5))
    (by unfold δ; positivity) (min_le_right _ _) he he1 (by positivity) ?_ ?_ x (haw act)
  · have e : I = ∑ j, stackingPhysicalWaist n m v q τ p (r.val+1) j *
        boundaryCylinderPoleFieldExtension (4/5) (stackingPhysicalAngle n m v p (r.val+1) j) x := by
      unfold I stackingInterfaceField
      exact ite_eq_left act
    have hn : ((n r.val : ℝ)+1) ≤ stackSize n m :=
      Finset.single_le_sum (f := fun j : Fin (m+1) => (n j.val : ℝ)+1)
        (fun _ _ => by positivity) (Finset.mem_univ r)
    have hB : ((stackingHeightSourceCount n (r.val+1) : ℕ) : ℝ) * (τ*q^r.val*(6/5)*M) ≤
        rimError n m d * τ := by
      change ((↑(n r.val+1)) : ℝ) * _ ≤ _
      push_cast
      apply le_trans (mul_le_mul_of_nonneg_right hn (by positivity))
      have h0 : 0 ≤ stackSize n m * τ * M := by have := stackSize_pos n m; positivity
      change _ ≤ 2 * stackSize n m * M * τ
      linarith [mul_le_mul_of_nonneg_left hu h0]
    dsimp only at H
    rw [e]
    constructor <;> linarith [H.1,H.2]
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
    rw [stackingPhysicalAngle_active n m v p r j,stackingPhysicalAngle_active n m v p r j']
    exact le_trans (by unfold δ; linarith [min_le_left (d/6) (1:ℝ)]) (sep.1 r j j' ne).le

/-- The half gap heights are of order `τ|log τ|`. -/
theorem stack_half_height (hq : 0 < q) (ht : 0 < τ) (hp : ‖p.2.2‖ < C)
    (data : stackingPhysicalNormalizedEndData n m v q τ s p) (r : Fin (m+1)) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) s
    τ*q^r.val*(s-C) ≤ stackingHalfGapHeight α (r.val+1) ∧
      stackingHalfGapHeight α (r.val+1) ≤ τ*q^r.val*(s+C) := by
  intro α
  have h := abs_lt.mp ((stackingHeightVariables_radial_bound n m p.2.2 r).trans_lt hp)
  rw [data.2.2.1 r]
  constructor <;> exact mul_le_mul_of_nonneg_left (by linarith [h.1,h.2]) (by positivity)

theorem stack_boundary_unit (θ : AddCircle (2*Real.pi)) :
    upsilon (4/5) (boundaryCylinderPoint (4/5) θ).1 = 1 :=
  upsilon_boundary (by norm_num) (by norm_num)

/-- Points kept away from the marks of a sheet, in the parameter cylinder. -/
theorem stackBase_away {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {ell k : ℕ} {ρ : ℝ}
    (hr : 0 < ρ) (hr1 : ρ ≤ 1) {x : stackCylinder}
    (h : x ∈ stackBase a ell ρ k) {i : ℕ} (hik : i = k-1 ∨ i = k) :
    stackAway ell N a (ρ/4) i x := by
  intro hi j
  let J : stackMarks ell N k := ⟨⟨⟨i,hi.2⟩,hi.1,hik⟩,j⟩
  have H := stack_collar_chord hr hr1 h J
  change ρ/4 ≤ |(x.1 : ℝ) - Real.artanh (4/5)| + _
  rw [abs_of_nonneg (sub_nonneg.mpr (mem_Ici.mp x.1.property))]
  exact H

theorem stackAway_of_rim {N : ℕ → ℕ} {a : (i : ℕ) → Fin (N i) → Real.Angle} {ell i : ℕ} {ε : ℝ}
    {x : stackCylinder} (h : stackAway ell N a ε i (boundaryCylinderPoint (4/5) x.2)) :
    stackAway ell N a ε i x := by
  intro hi j
  refine (h hi j).trans ?_
  change |Real.artanh (4/5) - Real.artanh (4/5)| + _ ≤ |(x.1 : ℝ) - Real.artanh (4/5)| + _
  rw [sub_self,abs_zero]
  exact add_le_add_left (abs_nonneg _) _

/-- Sheet `k`: at least one half gap above the level of sheet `k-1`, and at least
one half gap below the level of sheet `k+1`, up to `O(τ)` and the variation `e` of
the background. -/
theorem stack_collar_bounds (n : ℕ → ℕ) (m : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (p : StackingNormalizedHeightInput n m), ‖p.2.2‖ < C →
      stackingPhaseMetricSeparated n m v p.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) |Real.log τ|
      let a := stackingPhysicalAngle n m v p
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ p) α
      let h := stackingHalfGapHeight α
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x ∈ stackBase a (m+2) (Real.sqrt τ) k,
        ∀ e : ℝ, |α k * upsilon (4/5) x.1 - α k| ≤ e →
        (2 ≤ k → α (k-1) + h (k-1) - 2*rimError n m d*τ - e ≤ u k x) ∧
        (k ≤ m+1 → u k x ≤ α (k+1) - h k + 2*rimError n m d*τ + e) := by
  have ht0 : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using ht0.sqrt
  filter_upwards [self_mem_nhdsWithin,ht0.eventually_lt_const one_pos,
    Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-(10*|C|+5*Real.log 4+1)),
    hr.eventually_lt_const one_pos] with τ ht ht1 hlog hρ1
  change 0 < τ at ht
  intro v p hp sep data α a u h k hk x hθ e' he'
  have back := abs_le.mp he'
  let s := |Real.log τ|
  have l4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hs : 10*|C|+5*Real.log 4+1 ≤ s := by unfold s; linarith [neg_le_abs (Real.log τ)]
  have hCs : 10*C < s := by linarith [le_abs_self C]
  have hC := (norm_nonneg _).trans_lt hp
  have hC' : |C| = C := abs_of_pos hC
  rw [hC'] at hs
  have pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr ht
  have E := rimError_nonneg n m d
  have hlogρ : |Real.log (Real.sqrt τ/4)| ≤ s/2 + Real.log 4 := by
    rw [Real.log_div pos.ne' (by norm_num),Real.log_sqrt ht.le]
    have hs' : s = -Real.log τ := abs_of_neg (Real.log_neg ht ht1)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨k1,k2⟩ := Finset.mem_Icc.mp hk
  have eu : u k x = α k * upsilon (4/5) x.1 + stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
      (stackingPhysicalWaist n m v q τ p) (k-1) x - stackingInterfaceField (m+2)
      (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ p) k x := by
    rfl
  have below (r : Fin (m+1)) (hrk : r.val+1 = k-1 ∨ r.val+1 = k) :=
    stack_interface_two_sided hq hq1 ht hd hp hCs sep data r (by positivity : 0 < Real.sqrt τ/4)
      (by linarith) x (stackBase_away pos hρ1.le hθ hrk)
  have eat (r : Fin (m+1)) : τ*q^r.val*(6/5)*|Real.log (Real.sqrt τ/4)| ≤ h (r.val+1) := by
    have h1 := (stack_half_height hq ht hp data r).1
    refine le_trans ?_ h1
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith
  have hh (i : ℕ) : h i = (α (i+1) - α i)/2 := rfl
  have zeroI (i : ℕ) (hi : ¬ (0 < i ∧ i < m+2)) : stackingInterfaceField (m+2)
      (stackingHeightSourceCount n) a (stackingPhysicalWaist n m v q τ p) i x = 0 := by
    unfold stackingInterfaceField
    exact ite_eq_right hi
  change (2 ≤ k → _ ≤ u k x) ∧ (k ≤ m+1 → u k x ≤ _)
  rw [eu]
  constructor
  · intro h2
    obtain ⟨r,rfl⟩ : ∃ r, k = r+2 := ⟨k-2,by omega⟩
    have A := (below ⟨r,by omega⟩ (Or.inl rfl)).1
    have B := eat ⟨r,by omega⟩
    have up : stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ p) (r+2) x ≤ rimError n m d*τ := by
      by_cases hi : r+2 < m+2
      · exact (below ⟨r+1,by omega⟩ (Or.inr rfl)).2
      · rw [zeroI (r+2) (by omega)]
        positivity
    have e := hh (r+1)
    change α (r+1) + h (r+1) - _ - e' ≤ α (r+2) * _ + stackingInterfaceField _ _ _ _ (r+1) x - _
    change _ ≤ stackingInterfaceField _ _ _ _ (r+1) x at A
    change _ ≤ h (r+1) at B
    change h (r+1) = (α (r+2) - α (r+1))/2 at e
    linarith [back.1]
  · intro h2
    obtain ⟨r,rfl⟩ : ∃ r, k = r+1 := ⟨k-1,by omega⟩
    have A := (below ⟨r,by omega⟩ (Or.inr rfl)).1
    have B := eat ⟨r,by omega⟩
    have up : stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ p) r x ≤ rimError n m d*τ := by
      by_cases hi : 0 < r
      · obtain ⟨t,rfl⟩ : ∃ t, r = t+1 := ⟨r-1,by omega⟩
        exact (below ⟨t,by omega⟩ (Or.inl rfl)).2
      · rw [zeroI r (by omega)]
        positivity
    have e := hh (r+1)
    change α (r+1) * _ + stackingInterfaceField _ _ _ _ r x - _ ≤ α (r+2) - h (r+1) + _ + e'
    change _ ≤ stackingInterfaceField _ _ _ _ (r+1) x at A
    change _ ≤ h (r+1) at B
    change h (r+1) = (α (r+2) - α (r+1))/2 at e
    linarith [back.2]

theorem stack_rim_bounds (n : ℕ → ℕ) (m : ℕ) {q C d : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hd : 0 < d) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (p : StackingNormalizedHeightInput n m), ‖p.2.2‖ < C →
      stackingPhaseMetricSeparated n m v p.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) |Real.log τ|
      let a := stackingPhysicalAngle n m v p
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ p) α
      let h := stackingHalfGapHeight α
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ θ : AddCircle (2*Real.pi),
        boundaryCylinderPoint (4/5) θ ∈ stackBase a (m+2) (Real.sqrt τ) k →
        (2 ≤ k → α (k-1) + h (k-1) - 2*rimError n m d*τ ≤ u k (boundaryCylinderPoint (4/5) θ)) ∧
        (k ≤ m+1 → u k (boundaryCylinderPoint (4/5) θ) ≤ α (k+1) - h k + 2*rimError n m d*τ) := by
  filter_upwards [stack_collar_bounds n m (C := C) hq hq1 hd] with τ H
  intro v p hp sep data α a u h k hk θ hθ
  have := H v p hp sep data k hk _ hθ 0 (by rw [stack_boundary_unit]; simp)
  simpa only [sub_zero,add_zero] using this

/-- Error constant next to a mark. -/
def markError (n : ℕ → ℕ) (m : ℕ) (d : ℝ) : ℝ :=
  2 * rimError n m d + 6/5*|Real.log (min (d/6) 1)|

/-- Boundary points close to a mark stay away from the neighbouring interfaces. -/
theorem stack_near_mark_away (hd : 0 < d) (sep : stackingPhaseMetricSeparated n m v p.2.1 d)
    (i : ℕ) (hi : 0 < i ∧ i < m+2) (j : Fin (stackingHeightSourceCount n i)) (θ : Real.Angle)
    (hθ : dist (stackingPhysicalAngle n m v p i j) θ ≤ d/2) {r : ℕ} (hr : r = i-1 ∨ r = i+1) :
    stackAway (m+2) (stackingHeightSourceCount n) (stackingPhysicalAngle n m v p) (min (d/6) 1) r
      (boundaryCylinderPoint (4/5) θ) := by
  let a := stackingPhysicalAngle n m v p
  have adj (r : ℕ) (hr : 0 < r) (hr' : r+1 < m+2)
      (l : Fin (stackingHeightSourceCount n (r+1))) (k : Fin (stackingHeightSourceCount n r)) :
      d < dist (a (r+1) l) (a r k) := by
    obtain ⟨t,rfl⟩ : ∃ t, r = t+1 := ⟨r-1,by omega⟩
    unfold a
    rw [stackingPhysicalAngle_active n m v p ⟨t+1,by omega⟩ l,
      stackingPhysicalAngle_active n m v p ⟨t,by omega⟩ k]
    exact sep.2 ⟨t,by omega⟩ l k
  intro h k
  have far : d < dist (a i j) (a r k) := by
    rcases hr with rfl|rfl
    · obtain ⟨t,rfl⟩ : ∃ t, i = t+1 := ⟨i-1,by omega⟩
      exact adj t h.1 hi.2 j k
    · rw [dist_comm]
      exact adj i hi.1 h.2 k j
  change _ ≤ |Real.artanh (4/5) - Real.artanh (4/5)| + angleChord (θ - a r k)
  rw [sub_self,abs_zero,zero_add]
  have h1 := dist_triangle (a i j) θ (a r k)
  have h2 := stack_dist_chord θ (a r k)
  change dist (a i j) θ ≤ d/2 at hθ
  linarith [min_le_left (d/6) (1:ℝ)]

/-- Next to a half centre of interface `i`, sheet `i+1` stays below its level,
sheet `i` above its level, and the middle value is the mean level, up to `O(τ)`. -/
theorem stack_mark_collar_levels (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < τ) (hd : 0 < d)
    (hp : ‖p.2.2‖ < C) (hs : 10*C < s) (sep : stackingPhaseMetricSeparated n m v p.2.1 d)
    (data : stackingPhysicalNormalizedEndData n m v q τ s p)
    (i : ℕ) (hi : 0 < i ∧ i < m+2) (j : Fin (stackingHeightSourceCount n i)) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) s
    let a := stackingPhysicalAngle n m v p
    let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
      (stackingPhysicalWaist n m v q τ p) α
    |stackMiddle a u i j - (α i + α (i+1))/2| ≤ markError n m d * τ ∧
    ∀ x : stackCylinder, dist (a i j) (show Real.Angle from x.2) ≤ d/2 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      stackAway (m+2) (stackingHeightSourceCount n) a ε i x →
      ∀ e : ℝ, |α i * upsilon (4/5) x.1 - α i| ≤ e →
        |α (i+1) * upsilon (4/5) x.1 - α (i+1)| ≤ e →
      α i - markError n m d * τ - e ≤ u i x ∧
        u (i+1) x ≤ α (i+1) + markError n m d * τ + e := by
  intro α a u
  let I := stackingInterfaceField (m+2) (stackingHeightSourceCount n) a
    (stackingPhysicalWaist n m v q τ p)
  let δ := min (d/6) 1
  have hδ : 0 < δ := by unfold δ; positivity
  have E := rimError_nonneg n m d
  have L : 0 ≤ |Real.log δ| := abs_nonneg _
  have side (x : stackCylinder) (hθ : dist (a i j) (show Real.Angle from x.2) ≤ d/2) (r : ℕ) (hr : r = i-1 ∨ r = i+1) :
      -((rimError n m d + 6/5*|Real.log δ|) * τ) ≤ I r x ∧
        I r x ≤ rimError n m d * τ := by
    by_cases act : 0 < r ∧ r < m+2
    · obtain ⟨t,rfl⟩ : ∃ t, r = t+1 := ⟨r-1,by omega⟩
      have H := stack_interface_two_sided hq hq1 ht hd hp hs sep data ⟨t,by omega⟩ hδ
        (min_le_right _ _) x
        (stackAway_of_rim (stack_near_mark_away hd sep i hi j _ hθ hr))
      refine ⟨le_trans ?_ H.1,H.2⟩
      have hu : q^t ≤ 1 := pow_le_one₀ hq.le hq1
      have := mul_le_mul_of_nonneg_right hu (show 0 ≤ τ*(6/5)*|Real.log δ| by positivity)
      change _ ≤ -(rimError n m d * τ) - τ*q^t*(6/5)*|Real.log δ|
      linarith
    · have e : I r x = 0 := by
        unfold I stackingInterfaceField
        exact ite_eq_right act
      rw [e]
      constructor
      · have : 0 ≤ (rimError n m d + 6/5*|Real.log δ|) * τ := by positivity
        linarith
      · positivity
  have eu (k : ℕ) (x : stackCylinder) : u k x =
      α k * upsilon (4/5) x.1 + I (k-1) x - I k x := rfl
  have hm : markError n m d * τ = 2*(rimError n m d * τ) + 6/5*|Real.log δ| * τ := by
    unfold markError δ
    ring
  have L' : 0 ≤ 6/5*|Real.log δ| * τ := by positivity
  have E' : 0 ≤ rimError n m d * τ := by positivity
  constructor
  · have h0 : dist (a i j) (a i j) ≤ d/2 := by rw [dist_self]; positivity
    obtain ⟨A1,A2⟩ := side (boundaryCylinderPoint (4/5) (a i j)) h0 (i-1) (Or.inl rfl)
    obtain ⟨B1,B2⟩ := side (boundaryCylinderPoint (4/5) (a i j)) h0 (i+1) (Or.inr rfl)
    have e : stackMiddle a u i j - (α i + α (i+1))/2 =
        (I (i-1) (boundaryCylinderPoint (4/5) (a i j)) -
          I (i+1) (boundaryCylinderPoint (4/5) (a i j)))/2 := by
      change (u i (boundaryCylinderPoint (4/5) (a i j)) +
        u (i+1) (boundaryCylinderPoint (4/5) (a i j)))/2 - _ = _
      rw [eu,eu,Nat.add_sub_cancel,stack_boundary_unit]
      ring
    rw [e,hm,abs_le]
    constructor <;> linarith
  · intro x hθ ε he he1 haw e e1 e2
    have e1' := abs_le.mp e1
    have e2' := abs_le.mp e2
    obtain ⟨A1,A2⟩ := side x hθ (i-1) (Or.inl rfl)
    obtain ⟨B1,B2⟩ := side x hθ (i+1) (Or.inr rfl)
    obtain ⟨t,rfl⟩ : ∃ t, i = t+1 := ⟨i-1,by omega⟩
    have H := (stack_interface_two_sided hq hq1 ht hd hp hs sep data ⟨t,by omega⟩ he he1
      x haw).2
    change I (t+1) x ≤ _ at H
    rw [eu,eu,Nat.add_sub_cancel (t+1) 1,hm]
    constructor <;> linarith

theorem stack_mark_levels (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < τ) (hd : 0 < d)
    (hp : ‖p.2.2‖ < C) (hs : 10*C < s) (sep : stackingPhaseMetricSeparated n m v p.2.1 d)
    (data : stackingPhysicalNormalizedEndData n m v q τ s p)
    (i : ℕ) (hi : 0 < i ∧ i < m+2) (j : Fin (stackingHeightSourceCount n i)) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) s
    let a := stackingPhysicalAngle n m v p
    let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
      (stackingPhysicalWaist n m v q τ p) α
    |stackMiddle a u i j - (α i + α (i+1))/2| ≤ markError n m d * τ ∧
    ∀ θ : Real.Angle, dist (a i j) θ ≤ d/2 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      stackAway (m+2) (stackingHeightSourceCount n) a ε i (boundaryCylinderPoint (4/5) θ) →
      α i - markError n m d * τ ≤ u i (boundaryCylinderPoint (4/5) θ) ∧
        u (i+1) (boundaryCylinderPoint (4/5) θ) ≤ α (i+1) + markError n m d * τ := by
  intro α a u
  obtain ⟨h1,h2⟩ := stack_mark_collar_levels hq hq1 ht hd hp hs sep data i hi j
  refine ⟨h1,fun θ hθ ε he he1 haw => ?_⟩
  have := h2 (boundaryCylinderPoint (4/5) θ) hθ ε he he1 haw 0
    (by rw [stack_boundary_unit]; simp) (by rw [stack_boundary_unit]; simp)
  simpa only [sub_zero,add_zero] using this

/-- The background varies by less than `τ` over the collar of width `384√τ`. -/
theorem stack_background_variation (n : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle) (q : ℝ)
      (z : StackingNormalizedHeightInput n m), 0 < q → q ≤ 1 →
      ‖z.2.2‖ < |Real.log τ| →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| z →
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v z) |Real.log τ|
      ∀ k ∈ Finset.Icc 1 (m+2), ∀ x : stackCylinder,
        (x.1 : ℝ) - Real.artanh (4/5) ≤ 384*Real.sqrt τ →
        |α k * upsilon (4/5) x.1 - α k| ≤ τ := by
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by simpa using h.sqrt
  have hl : Tendsto (fun t => |Real.log t * Real.sqrt t|) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    simpa using (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)).abs
  let K : ℝ := 12288*((m+2 : ℕ) : ℝ)
  have hK : 0 < K := by unfold K; positivity
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const one_pos,
    hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/768),
    hl.eventually_lt_const (by positivity : 0 < 1/K)] with τ ht ht1 hρ hs
  change 0 < τ at ht
  intro v q z hq hq1 hz data α k hk x hx
  have pos := Real.sqrt_pos.mpr ht
  have h0 : 0 ≤ (x.1 : ℝ) - Real.artanh (4/5) := sub_nonneg.mpr (mem_Ici.mp x.1.property)
  have d1 := upsilon_stack_difference (boundaryCylinderPoint (4/5) x.2) x (by linarith)
  rw [stack_boundary_unit] at d1
  have d2 : collarMetric (boundaryCylinderPoint (4/5) x.2) x = (x.1 : ℝ) - Real.artanh (4/5) := by
    simp [collarMetric,boundaryCylinderPoint,abs_of_nonneg h0]
  rw [d2] at d1
  have ba := (stack_physical_bounds hq hq1 ht hz (stacking_exp_neg_abs_log τ ht ht1) data).2 k hk
  change |α k| ≤ _ at ba
  rw [abs_mul,abs_of_pos pos] at hs
  have hs' := (lt_div_iff₀ hK).mp hs
  calc |α k * upsilon (4/5) x.1 - α k| = |α k| * |upsilon (4/5) x.1 - 1| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (4 * ((m+2 : ℕ) : ℝ) * (τ * (2*|Real.log τ|))) * (4*(384*Real.sqrt τ)) :=
        mul_le_mul ba (d1.trans (by linarith)) (abs_nonneg _) (by positivity)
    _ = τ * (|Real.log τ| * Real.sqrt τ * K) := by unfold K; ring
    _ ≤ τ * 1 := mul_le_mul_of_nonneg_left hs'.le ht.le
    _ = τ := mul_one τ

end SteklovLean.Realization.Finite.BridgeScale

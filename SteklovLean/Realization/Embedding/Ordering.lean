module

public import SteklovLean.Realization.Embedding.BaseTube
public import SteklovLean.Realization.Finite.ArticleMatchedPositive
public import SteklovLean.Realization.Finite.ArticleStackingCuts

@[expose] public section

/-! Quantitative order of the outer sheets: adjacent sheets are separated in auxiliary
height by a fixed multiple of `τ |log τ|` outside the disks of radius `√τ`. -/
noncomputable section
open Set Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)

/-- A gap of the coefficients that exceeds the pole fields by `D/2` gives a gap of the
sheets of at least `D (l-k) Υ`: apply the order theorem to `α i - D i`. -/
theorem stack_gap {ell : ℕ} {n : ℕ → ℕ}
    {a : (i : ℕ) → Fin (n i) → Real.Angle} {w : (i : ℕ) → Fin (n i) → ℝ}
    {α W : ℕ → ℝ} {δ ε B D : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (he : 0 < ε) (he1 : ε ≤ 1)
    (hb : 0 ≤ B)
    (hw : ∀ i, 0 < i ∧ i < ell → 0 ≤ W i ∧ (∀ j, 0 ≤ w i j ∧ w i j ≤ W i) ∧
      (∀ j k, j ≠ k → 6*δ ≤ dist (a i j) (a i k)) ∧
      n i * (W i * stackPoleBound δ) ≤ B ∧
      2*B + W i * |Real.log ε| + D/2 < stackingHalfGapHeight α i)
    {k l : ℕ} (hk : 0 < k) (hl : l ≤ ell) (hkl : k < l) (x : stackCylinder)
    (xk : x ∈ stackRetained ell n a ε k) (xl : x ∈ stackRetained ell n a ε l) :
    D * ((l:ℝ)-k) * upsilon (4/5) x.1 <
      stackingSheetField ell n a w α l x - stackingSheetField ell n a w α k x := by
  have h := stack_order (α := fun i => α i - D*i) hd hd1 he he1 hb (fun i hi => by
    obtain ⟨h1,h2,h3,h4,h5⟩ := hw i hi
    refine ⟨h1,h2,h3,h4,?_⟩
    unfold stackingHalfGapHeight at h5 ⊢
    push_cast
    linarith) hk hl hkl x xk xl
  unfold stackingSheetField at h ⊢
  linarith

theorem stack_physical_gap {n : ℕ → ℕ} {m : ℕ}
    {v : (i : ℕ) → Fin (n i+1) → Real.Angle} {q τ s C d : ℝ}
    {p : StackingNormalizedHeightInput n m}
    (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < τ) (hd : 0 < d)
    (hp : ‖p.2.2‖ < C) (hs : 10*C < s)
    (sep : stackingPhaseMetricSeparated n m v p.2.1 d)
    (data : stackingPhysicalNormalizedEndData n m v q τ s p)
    (big : 4 * stackSize n m * stackPoleBound (min (d/6) 1) < q^m * (s/20)) :
    let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
      (stackingPhysicalHeightOffset n m v p) s
    let a := stackingPhysicalAngle n m v p
    let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
      (stackingPhysicalWaist n m v q τ p) α
    let S := stackRetained (m+2) (stackingHeightSourceCount n) a (Real.exp (-(2*s/3)))
    (∀ i, 0 < i → i < m+2 → α i < α (i+1)) ∧
    ∀ k l, 0 < k → l ≤ m+2 → k < l → ∀ x ∈ S k, x ∈ S l →
      q^m/10 * (τ*s) * ((l:ℝ)-k) * upsilon (4/5) x.1 < u l x - u k x := by
  intro α a u S
  have hC := (norm_nonneg _).trans_lt hp
  have hs0 : 0 < s := by linarith
  let δ := min (d/6) 1
  let M := stackPoleBound δ
  have hM : 0 ≤ M := stackPoleBound_nonneg δ
  have hN := stackSize_pos n m
  have key : ∀ i, 0 < i ∧ i < m+2 → 0 ≤ τ * q^(i-1) * (6/5) ∧
      (∀ j, 0 ≤ stackingPhysicalWaist n m v q τ p i j ∧
        stackingPhysicalWaist n m v q τ p i j ≤ τ * q^(i-1) * (6/5)) ∧
      (∀ j k, j ≠ k → 6*δ ≤ dist (a i j) (a i k)) ∧
      stackingHeightSourceCount n i * (τ * q^(i-1) * (6/5) * stackPoleBound δ) ≤
        2 * τ * stackSize n m * M ∧
      2*(2 * τ * stackSize n m * M) + τ * q^(i-1) * (6/5) * |Real.log (Real.exp (-(2*s/3)))| +
        q^m/10 * (τ*s)/2 < stackingHalfGapHeight α i := by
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
      change 2 * (2 * τ * stackSize n m * M) + τ * q^i * (6/5) * (2*s/3) + q^m/10*(τ*s)/2 <
        τ * q^i * (s+(p.2.2 r).1)
      change 4 * stackSize n m * M < _ at big
      linarith only [mul_lt_mul_of_pos_left big ht,
        mul_le_mul_of_nonneg_left hv (show 0 ≤ τ*(s/10) by positivity),
        mul_lt_mul_of_pos_left (show -(s/10) < (p.2.2 r).1 by linarith) (mul_pos ht hiq)]
  constructor
  · intro i hi hi'
    obtain ⟨h1,_,_,_,h5⟩ := key i ⟨hi,hi'⟩
    unfold stackingHalfGapHeight at h5
    have h6 : 0 ≤ q^m/10 * (τ*s)/2 := by positivity
    have h7 : 0 ≤ 2*(2 * τ * stackSize n m * M) := by positivity
    linarith [mul_nonneg h1 (abs_nonneg (Real.log (Real.exp (-(2*s/3)))))]
  intro k l hk hl hkl x xk xl
  exact stack_gap (δ := δ) (by unfold δ; positivity) (min_le_right _ _)
    (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) (by positivity) key hk hl hkl x xk xl

/-- **Ordering, stacking.** One constant for all parameters of the force ball. The gap is
in auxiliary height, on the domain of the pregluing; on the ends it grows like `Υ`, and
the growth coefficients are strictly increasing. -/
theorem stacking_ordering (n : ℕ → ℕ) (m : ℕ) {q C d : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1) (hd : 0 < d) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (v : (i : ℕ) → Fin (n i+1) → Real.Angle)
      (p : StackingNormalizedHeightInput n m), ‖p.2.2‖ < C →
      stackingPhaseMetricSeparated n m v p.2.1 d →
      stackingPhysicalNormalizedEndData n m v q τ |Real.log τ| p →
      let s := |Real.log τ|
      let α := stackingPhysicalRadialGrowth (m+2) (fun r => q^(r-1))
        (stackingPhysicalHeightOffset n m v p) s
      let a := stackingPhysicalAngle n m v p
      let u := stackingSheetField (m+2) (stackingHeightSourceCount n) a
        (stackingPhysicalWaist n m v q τ p) α
      (∀ k l, 0 < k → l ≤ m+2 → k < l →
        ∀ x ∈ stackBase a (m+2) (Real.sqrt τ) k, x ∈ stackBase a (m+2) (Real.sqrt τ) l →
        c₁ * (τ*s) * upsilon (4/5) x.1 ≤
          baseOmega (4/5) x * u l x - baseOmega (4/5) x * u k x ∧
        c₁ * (τ*s) ≤ baseOmega (4/5) x * u l x - baseOmega (4/5) x * u k x) ∧
      (∀ k, 0 < k → k < m+2 → α k < α (k+1)) ∧
      ∀ k, Tendsto (fun x => u k x / (x.1 : ℝ)) (cylinderInfinity (4/5))
        (𝓝 (α k * (-criticality (4/5)))) := by
  let A := 4 * stackSize n m * stackPoleBound (min (d/6) 1)
  let R := max 12 (max (10*C) (20*A/q^m))
  have h : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨q^m/30,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const zero_lt_one,
    h.eventually_lt_const (Real.exp_pos (-R))] with τ ht ht1 small
  change 0 < τ at ht
  intro v p hp sep data s α a u
  have hs : R < s := by
    have hlog := (Real.log_lt_iff_lt_exp ht).mpr small
    unfold s
    linarith [neg_le_abs (Real.log τ)]
  obtain ⟨h12,hs'⟩ := max_lt_iff.mp hs
  obtain ⟨hc,ha⟩ := max_lt_iff.mp hs'
  have big : A < q^m * (s/20) := by
    linarith [(div_lt_iff₀ (by positivity : 0 < q^m)).mp ha]
  obtain ⟨inc,gap⟩ := stack_physical_gap hq hq1 ht hd hp hc sep data big
  refine ⟨?_,inc,fun k => stacking_uniform_growth _ _ _ _ _ k⟩
  intro k l hk hl hkl x xk xl
  have g := gap k l hk hl hkl x (stackBase_retained a ht ht1 h12 xk)
    (stackBase_retained a ht ht1 h12 xl)
  change _ < u l x - u k x at g
  have hy : 1 ≤ upsilon (4/5) x.1 := upsilon_ge_one (by norm_num) (by norm_num)
    (by norm_num [criticality]) x.1.property
  have hO := (baseOmega_bounds (c := 4/5) (by norm_num) (by norm_num) x).1
  have h1 : (1:ℝ) ≤ (l:ℝ)-k := by
    have : (k:ℝ)+1 ≤ l := by exact_mod_cast hkl
    linarith
  have hE : 0 ≤ q^m/10 * (τ*s) := by positivity
  have g1 : q^m/10 * (τ*s) * upsilon (4/5) x.1 ≤ u l x - u k x := by
    refine le_trans ?_ g.le
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact le_mul_of_one_le_right hE h1
  have hG : 0 ≤ q^m/10 * (τ*s) * upsilon (4/5) x.1 := mul_nonneg hE (by linarith)
  have g2 := mul_le_mul hO g1 hG (by linarith)
  have g3 : q^m/30 * (τ*s) * upsilon (4/5) x.1 ≤
      baseOmega (4/5) x * u l x - baseOmega (4/5) x * u k x := by linarith
  refine ⟨g3,le_trans ?_ g3⟩
  exact le_mul_of_one_le_right (by positivity) hy

/-- The two sheets `∓f` of a doubling, with `f > τ s / N`. -/
theorem doubling_gap {I L : Type} [Fintype I] [Fintype L] {c τ d s N : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (A : FiniteDoublingData c I L) (q : HalfCylinder (Real.artanh c))
    (hN : 0 < N) (hs : 0 ≤ τ*s) (h : τ*s/N ≤ finiteDoublingField τ d A q) :
    2/(3*N) * (τ*s) ≤
      baseOmega c q * doublingSheets τ d A 1 q - baseOmega c q * doublingSheets τ d A 0 q := by
  have hO := (baseOmega_bounds hc hc1 q).1
  have h0 : 0 ≤ τ*s/N := by positivity
  have h1 := mul_le_mul hO h h0 (by linarith)
  have e1 : doublingSheets τ d A 1 q = finiteDoublingField τ d A q := rfl
  have e0 : doublingSheets τ d A 0 q = -finiteDoublingField τ d A q := rfl
  rw [e1,e0]
  have e : 2/(3*N) * (τ*s) = 2*(1/3*(τ*s/N)) := by field_simp
  linarith

theorem doubling_growth {I L : Type} [Fintype I] [Fintype L] {c τ d : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (hd : criticality c ≠ 0) (A : FiniteDoublingData c I L) :
    Tendsto (fun q => doublingSheets τ d A 0 q / (q.1 : ℝ)) (cylinderInfinity c)
      (𝓝 (-doublingSlope τ d A)) ∧
    Tendsto (fun q => doublingSheets τ d A 1 q / (q.1 : ℝ)) (cylinderInfinity c)
      (𝓝 (doublingSlope τ d A)) := by
  have h := doubling_uniform_growth hc hc1 hd τ d A
  refine ⟨?_,h⟩
  have e : (fun q : HalfCylinder (Real.artanh c) => doublingSheets τ d A 0 q / (q.1 : ℝ)) =
      fun q => -(finiteDoublingField τ d A q / (q.1 : ℝ)) := by
    funext q
    exact neg_div _ _
  rw [e]
  exact h.neg

/-- The scale at zero force satisfies `|log τ| ≤ 2 Γ / d`. -/
theorem referenceWaist_log_le (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      |Real.log (ForceBallField.referenceWaist γ b d)| ≤ 2*doublingSourceGamma γ b/d := by
  have hg := doublingSourceGamma_pos γ b
  obtain ⟨_,_,_,e,he,E⟩ := Classical.choose_spec (ForceBallField.estimates γ b)
  filter_upwards [E,he.eventually_lt_const hg,self_mem_nhdsWithin] with d est small hd
  change 0 < d at hd
  have h1 := (est 0 (by rw [norm_zero]; positivity)).2.1
  have h2 := (doublingCoordinateDifference_abs_le
    (ForceBallField.input γ b (ForceBallField.branchRadius γ b) d 0)
    (regularPolygonDoublingCoordinates γ b)).1.trans (h1.trans small.le)
  change |doublingVarsigma (ForceBallField.input γ b (ForceBallField.branchRadius γ b) d 0) -
    (-doublingSourceGamma γ b)| ≤ _ at h2
  have e1 : Real.log (ForceBallField.referenceWaist γ b d) =
      doublingVarsigma (ForceBallField.input γ b (ForceBallField.branchRadius γ b) d 0) / d :=
    Real.log_exp _
  rw [e1,abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  obtain ⟨h3,h4⟩ := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- **Ordering, doubling with full bridges**, uniformly in the force ball. The two sheets
are `∓u`; the slope of `u` on the end is positive. -/
theorem matched_ordering (γ b : ℕ) [NeZero γ] [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d^2 →
      ∃ z : AdmissibleCriticalDoublingCoordinates γ b d,
        z.val = ForceBallField.input γ b (ForceBallField.branchRadius γ b) d F ∧
        criticalDoublingResidualMap d z = (0,0,F) ∧
        let A := ForceBallField.referenceData γ b d z
        let τ := ForceBallField.referenceWaist γ b d
        let u := doublingSheets τ d A
        let O := baseOmega (realizationCriticalParameter d)
        (∀ q ∈ baseAway A (Real.sqrt τ),
          1/150 * (τ*|Real.log τ|) ≤ O q * u 1 q - O q * u 0 q) ∧
        0 < doublingSlope τ d A ∧
        Tendsto (fun q => u 0 q / (q.1 : ℝ)) (cylinderInfinity (realizationCriticalParameter d))
          (𝓝 (-doublingSlope τ d A)) ∧
        Tendsto (fun q => u 1 q / (q.1 : ℝ)) (cylinderInfinity (realizationCriticalParameter d))
          (𝓝 (doublingSlope τ d A)) := by
  have hg := doublingSourceGamma_pos γ b
  filter_upwards [matched_field_positive γ b,matched_proper_cuts_weights γ b |>.choose_spec.choose_spec.2.2.2,
    referenceWaist_log_le γ b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d H P hlog hd hd1 F hF
  change 0 < d at hd
  obtain ⟨z,hz,heq,pos⟩ := H F hF
  obtain ⟨z',hz',_,slope,_⟩ := P F hF
  have hr := (matched_proper_cuts_weights γ b).choose_spec.choose_spec.1
  rw [hr] at hz'
  obtain rfl : z' = z := Subtype.ext (hz'.trans hz.symm)
  refine ⟨z',hz,heq,?_⟩
  intro A τ u O
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have he := realizationCriticalParameter_criticality (show d ≤ 1 by linarith)
  have hcr : criticality (realizationCriticalParameter d) ≠ 0 := by rw [he]; exact hd.ne'
  have ht : 0 < τ := ForceBallField.referenceWaist_pos γ b d
  refine ⟨fun q hq => ?_,slope,doubling_growth hc.1 hc.2 hcr A⟩
  have h := doubling_gap (N := 100) hc.1 hc.2 A q (by norm_num)
    (show 0 ≤ τ*|Real.log τ| by positivity) (by
      refine le_trans ?_ (pos q hq).le
      have h1 := mul_le_mul_of_nonneg_left hlog ht.le
      calc τ*|Real.log τ|/100 ≤ τ*(2*doublingSourceGamma γ b/d)/100 := by linarith
        _ = τ*(doublingSourceGamma γ b/(50*d)) := by field_simp; ring)
  norm_num at h ⊢
  exact h

/-- **Ordering, doubling with half bridges only.** -/
theorem genusZero_ordering (b : ℕ) [NeZero b] :
    ∀ᶠ d : ℝ in 𝓝[>] 0,
      let A := genusZeroNativeData b d
      let τ := genusZeroWaist b d
      let u := doublingSheets τ d A
      let O := baseOmega (realizationCriticalParameter d)
      (∀ q ∈ baseAway A (Real.sqrt τ),
        1/6 * (τ*|Real.log τ|) ≤ O q * u 1 q - O q * u 0 q) ∧
      0 < doublingSlope τ d A ∧
      Tendsto (fun q => u 0 q / (q.1 : ℝ)) (cylinderInfinity (realizationCriticalParameter d))
        (𝓝 (-doublingSlope τ d A)) ∧
      Tendsto (fun q => u 1 q / (q.1 : ℝ)) (cylinderInfinity (realizationCriticalParameter d))
        (𝓝 (doublingSlope τ d A)) := by
  have hg := genusZeroGamma_pos b
  filter_upwards [genusZero_field_positive b,genusZero_proper_cuts b,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds]
    with d pos P hd hd1
  change 0 < d at hd
  intro A τ u O
  have hc := realizationCriticalParameter_mem_Ioo (show d ∈ Ioo (0:ℝ) 1 from ⟨hd,by linarith⟩)
  have he := realizationCriticalParameter_criticality (show d ≤ 1 by linarith)
  have hcr : criticality (realizationCriticalParameter d) ≠ 0 := by rw [he]; exact hd.ne'
  have ht : 0 < τ := genusZeroWaist_pos b d
  have hlog : |Real.log τ| = genusZeroGamma b/d := by
    unfold τ
    rw [genusZeroWaist_log,abs_div,abs_neg,abs_of_pos hg,abs_of_pos hd]
  refine ⟨fun q hq => ?_,P.1,doubling_growth hc.1 hc.2 hcr A⟩
  have h := doubling_gap (N := 4) hc.1 hc.2 A q (by norm_num)
    (show 0 ≤ τ*|Real.log τ| by positivity) (by
      refine le_trans (le_of_eq ?_) (pos q hq).le
      rw [hlog]
      change _ = τ * (genusZeroGamma b/(4*d))
      field_simp)
  norm_num at h ⊢
  exact h

end SteklovLean.Realization.Embedding

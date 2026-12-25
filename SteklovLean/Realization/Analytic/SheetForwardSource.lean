module

public import SteklovLean.Realization.Analytic.SheetForwardBound
public import SteklovLean.Realization.Analytic.SheetSourceSpace

@[expose] public section

/-! **The source of a height as an element of the source space.** The function `ρ² (Δu + b ∂_t u + V u)` on the open sheet extends to the
closed sheet outside the open holes, up to the boundary `t = a` and up to the cuts, with the same type of bounds. -/
noncomputable section
open scoped NNReal Topology ContDiff
namespace Steklov.Realization.Analytic
open Holder Neck Set Filter
local instance localInstance_609ca47a_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

section extension
variable {X : Type*} [PseudoMetricSpace X] {O K : Set X} {q ρ w : X → ℝ} {α : ℝ≥0} {M c0 : ℝ}

/-- **Extension by limits.** A function on `O` with a weighted size bound and a Hölder bound at the scale `ρ` for `dist ≤ 2 c0 ρ` extends to
`K ⊆ closure O` with the same bounds for `dist ≤ c0 ρ`. -/
theorem exists_extension_of_bounds (hα : 0 < (α : ℝ)) (hc0 : 0 < c0) (hOK : O ⊆ K) (hKO : K ⊆ closure O)
    (hρ : ContinuousOn ρ K) (hρ0 : ∀ p ∈ K, 0 < ρ p) (hw : Continuous w) (hs : ∀ p ∈ O, |q p| ≤ M * w p)
    (hh : ∀ p ∈ O, ∀ p' ∈ O, dist p p' ≤ 2 * c0 * ρ p → |q p - q p'| ≤ M * w p * (dist p p' / ρ p) ^ (α : ℝ)) :
    ∃ Q : X → ℝ, (∀ p ∈ O, Q p = q p) ∧ (∀ p ∈ K, |Q p| ≤ M * w p) ∧
      ∀ p ∈ K, ∀ p' ∈ K, dist p p' ≤ c0 * ρ p → |Q p - Q p'| ≤ M * w p * (dist p p' / ρ p) ^ (α : ℝ) := by
  have hne {p : X} (hp : p ∈ K) : (𝓝[O] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hKO hp)
  have hρt {p : X} (hp : p ∈ K) : Tendsto ρ (𝓝[O] p) (𝓝 (ρ p)) := (hρ p hp).mono hOK
  -- the bound for pairs near `(p, p')`
  have pair {p p' : X} (hp : p ∈ K) (hd : dist p p' ≤ c0 * ρ p) :
      ∀ᶠ z : X × X in 𝓝[O] p ×ˢ 𝓝[O] p', |q z.1 - q z.2| ≤ M * w z.1 * (dist z.1 z.2 / ρ z.1) ^ (α : ℝ) := by
    have t1 : Tendsto (fun z : X × X => dist z.1 z.2) (𝓝[O] p ×ˢ 𝓝[O] p') (𝓝 (dist p p')) :=
      (tendsto_fst.mono_right nhdsWithin_le_nhds).dist (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have t2 : Tendsto (fun z : X × X => 2 * c0 * ρ z.1) (𝓝[O] p ×ˢ 𝓝[O] p') (𝓝 (2 * c0 * ρ p)) :=
      ((hρt hp).comp tendsto_fst).const_mul _
    have hlt : dist p p' < 2 * c0 * ρ p := by nlinarith [mul_pos hc0 (hρ0 p hp)]
    filter_upwards [t1.eventually_lt t2 hlt, tendsto_fst.eventually (self_mem_nhdsWithin (a := p) (s := O)),
      tendsto_snd.eventually (self_mem_nhdsWithin (a := p') (s := O))] with z h1 h2 h3
    exact hh z.1 h2 z.2 h3 h1.le
  have rhs {p p' : X} (hp : p ∈ K) : Tendsto (fun z : X × X => M * w z.1 * (dist z.1 z.2 / ρ z.1) ^ (α : ℝ)) (𝓝[O] p ×ˢ 𝓝[O] p')
      (𝓝 (M * w p * (dist p p' / ρ p) ^ (α : ℝ))) := by
    have t1 : Tendsto (fun z : X × X => dist z.1 z.2) (𝓝[O] p ×ˢ 𝓝[O] p') (𝓝 (dist p p')) :=
      (tendsto_fst.mono_right nhdsWithin_le_nhds).dist (tendsto_snd.mono_right nhdsWithin_le_nhds)
    have t2 : Tendsto (fun z : X × X => w z.1) (𝓝[O] p ×ˢ 𝓝[O] p') (𝓝 (w p)) :=
      (hw.tendsto p).comp (tendsto_fst.mono_right nhdsWithin_le_nhds)
    exact (t2.const_mul M).mul ((t1.div ((hρt hp).comp tendsto_fst) (hρ0 p hp).ne').rpow_const (Or.inr hα.le))
  have hlim (p : X) : ∃ y : ℝ, p ∈ K → Tendsto q (𝓝[O] p) (𝓝 y) := by
    by_cases hp : p ∈ K
    · have := hne hp
      have hc : Cauchy (map q (𝓝[O] p)) := by
        refine cauchy_map_iff'.mpr ?_
        rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
        have h1 := rhs (p' := p) hp
        rw [dist_self, zero_div, Real.zero_rpow hα.ne', mul_zero] at h1
        refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h1
        exact (pair hp (by rw [dist_self]; exact (mul_pos hc0 (hρ0 p hp)).le)).mono fun z hz => by
          change dist (q z.1) (q z.2) ≤ _
          rw [Real.dist_eq]
          exact hz
      obtain ⟨y, hy⟩ := CompleteSpace.complete hc
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose Q hQ using hlim
  refine ⟨Q, fun p hp => ?_, fun p hp => ?_, fun p hp p' hp' hd => ?_⟩
  · -- the point itself belongs to `O`
    have h1 := (hQ p (hOK hp)).mono_left (pure_le_nhdsWithin hp)
    exact tendsto_nhds_unique h1 (tendsto_pure_nhds q p)
  · have := hne hp
    refine le_of_tendsto_of_tendsto (hQ p hp).abs (((hw.tendsto p).mono_left nhdsWithin_le_nhds).const_mul M) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hs z hz
  · have := hne hp
    have := hne hp'
    exact le_of_tendsto_of_tendsto (((hQ p hp).comp tendsto_fst).sub ((hQ p' hp').comp tendsto_snd)).abs (rhs hp) (pair hp hd)
end extension

section periodic
variable {u : ℝ × ℝ → ℝ}

theorem partialD_periodic {g : ℝ × ℝ → ℝ} (hg : ∀ t θ, g (t, θ + 2 * Real.pi) = g (t, θ)) (v : ℝ × ℝ) (t θ : ℝ) :
    partialD v g (t, θ + 2 * Real.pi) = partialD v g (t, θ) := by
  have e : (fun p : ℝ × ℝ => g (p + (0, 2 * Real.pi))) = g := by
    funext p
    have := hg p.1 p.2
    rwa [show p + (0, 2 * Real.pi) = (p.1, p.2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl]
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (x := (t, θ)) (0, 2 * Real.pi)
  rw [e] at h
  unfold partialD
  rw [h, show ((t, θ) : ℝ × ℝ) + (0, 2 * Real.pi) = (t, θ + 2 * Real.pi) from Prod.ext (add_zero _) rfl]

theorem flatOp_periodic (hu : ∀ t θ, u (t, θ + 2 * Real.pi) = u (t, θ)) (b V : ℝ → ℝ) (t θ : ℝ) :
    flatOp b V u (t, θ + 2 * Real.pi) = flatOp b V u (t, θ) := by
  have h1 := partialD_periodic hu
  have h2 (v v' : ℝ × ℝ) := partialD_periodic (g := partialD v u) (h1 v) v'
  have k1 : smoothJet u 1 (t, θ + 2 * Real.pi) = smoothJet u 1 (t, θ) := h1 _ t θ
  have k3 : smoothJet u 3 (t, θ + 2 * Real.pi) = smoothJet u 3 (t, θ) := h2 _ _ t θ
  have k5 : smoothJet u 5 (t, θ + 2 * Real.pi) = smoothJet u 5 (t, θ) := h2 _ _ t θ
  unfold flatOp laplacian2
  rw [k1, k3, k5, hu]
end periodic

section sheet
variable {ι : Type*} {a S : ℝ} {τ c Sh κ : ι → ℝ}

/-- **Every point of the closed sheet outside the open holes is a limit of points of the open sheet.** -/
theorem mem_closure_openSheet [Finite ι] (hP : SheetPieces a S τ c Sh κ) {p : ℝ × ℝ} (ha : a ≤ p.1)
    (hp : ∀ j, Sh j ≤ holeDist (τ j) (c j) p) : p ∈ closure (openSheet a τ c Sh) := by
  have go (w : ℝ × ℝ) (hw : p.1 = a → 0 < w.1) (hj : ∀ j, holeDist (τ j) (c j) p = Sh j →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, Sh j < holeDist (τ j) (c j) (p + ε • w)) : p ∈ closure (openSheet a τ c Sh) := by
    have hc : Continuous fun ε : ℝ => p + ε • w := by fun_prop
    have ht : Tendsto (fun ε : ℝ => p + ε • w) (𝓝[>] 0) (𝓝 p) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    refine mem_closure_of_tendsto ht ?_
    have e1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, a < (p + ε • w).1 := by
      rcases ha.eq_or_lt with h | h
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        have : 0 < ε * w.1 := mul_pos hε (hw h.symm)
        change a < p.1 + ε * w.1
        linarith
      · exact ht.eventually ((isOpen_lt continuous_const continuous_fst).mem_nhds h)
    have e2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ j, Sh j < holeDist (τ j) (c j) (p + ε • w) := by
      refine eventually_all.mpr fun j => ?_
      rcases (hp j).eq_or_lt with h | h
      · exact hj j h.symm
      · exact ht.eventually ((isOpen_lt continuous_const (continuous_holeDist _ _)).mem_nhds h)
    filter_upwards [e1, e2] with ε h1 h2 using ⟨h1, h2⟩
  by_cases hi : ∃ i, holeDist (τ i) (c i) p = Sh i
  · obtain ⟨i, hi⟩ := hi
    obtain ⟨n, hn1, hn2⟩ := exists_centre_image (τ i) (c i) p
    set c' := c i + n * (2 * Real.pi)
    have hSi := hP.hole_pos i
    have hSκ : Sh i ≤ 1 / 2 := by linarith [hP.gap i, hP.le_one i]
    have hsq : 0 < (p.1 - τ i) ^ 2 + (p.2 - c') ^ 2 := Real.sqrt_pos.mp (by rw [← hn2, hi]; exact hSi)
    have hdt := (abs_le.mp (height_le_holeDist (τ i) (c i) p)).1
    -- a direction that increases the distance to the centre
    obtain ⟨η, hη0, hη, hηa⟩ : ∃ η : ℝ, 0 ≤ η ∧ 0 ≤ (p.1 - τ i) * η ∧ (p.1 = a → 0 < p.1 - τ i + η) := by
      rcases hP.side i with h | h
      · exact ⟨1, zero_le_one, by rw [h]; linarith, fun h' => by rw [h, h']; norm_num⟩
      · exact ⟨0, le_rfl, by simp, fun h' => by linarith⟩
    refine go (p.1 - τ i + η, p.2 - c') hηa fun j hj => ?_
    have hij : i = j := by
      by_contra hne
      have := hP.disjoint i j hne p (by linarith [hP.gap i])
      linarith [hP.gap j, hP.hole_pos j]
    subst hij
    have hcont : Continuous fun ε : ℝ => |(p + ε • (p.1 - τ i + η, p.2 - c')).2 - c'| := by fun_prop
    have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, |(p + ε • (p.1 - τ i + η, p.2 - c')).2 - c'| < Real.pi := by
      refine nhdsWithin_le_nhds (hcont.continuousAt.eventually (gt_mem_nhds ?_))
      simp only [zero_smul, add_zero]
      linarith [Real.pi_gt_three]
    filter_upwards [self_mem_nhdsWithin, hnear] with ε hε hlt
    have hε0 : 0 < ε := hε
    rw [← hi, ← holeDist_centre_shift (τ i) (c i) n p, ← holeDist_centre_shift (τ i) (c i) n (p + _), holeDist_of_abs_lt hlt,
      holeDist_centre_shift, hn2]
    refine Real.sqrt_lt_sqrt hsq.le ?_
    change _ < (p.1 + ε * (p.1 - τ i + η) - τ i) ^ 2 + (p.2 + ε * (p.2 - c') - c') ^ 2
    have e : (p.1 + ε * (p.1 - τ i + η) - τ i) ^ 2 + (p.2 + ε * (p.2 - c') - c') ^ 2 = ((p.1 - τ i) ^ 2 + (p.2 - c') ^ 2) +
        2 * ε * (((p.1 - τ i) ^ 2 + (p.2 - c') ^ 2) + (p.1 - τ i) * η) + ε ^ 2 * ((p.1 - τ i + η) ^ 2 + (p.2 - c') ^ 2) := by ring
    rw [e]
    have : 0 < 2 * ε * (((p.1 - τ i) ^ 2 + (p.2 - c') ^ 2) + (p.1 - τ i) * η) := by positivity
    have : 0 ≤ ε ^ 2 * ((p.1 - τ i + η) ^ 2 + (p.2 - c') ^ 2) := by positivity
    linarith
  · push Not at hi
    exact go (1, 0) (fun _ => one_pos) fun j hj => absurd hj (hi j)

/-- Two points of the cylinder have representatives at the same distance. -/
theorem exists_lifts (P P' : FilledCylinder a) : ∃ p p' : ℝ × ℝ, a ≤ p.1 ∧ a ≤ p'.1 ∧ sheetJetPoint a p = P ∧ sheetJetPoint a p' = P' ∧
    dist p p' = dist P P' := by
  obtain ⟨⟨t, ht⟩, x⟩ := P
  obtain ⟨⟨t', ht'⟩, x'⟩ := P'
  induction x using QuotientAddGroup.induction_on with | H θ =>
  induction x' using QuotientAddGroup.induction_on with | H θ' =>
  refine ⟨(t, θ), (t', θ - wrap (θ - θ')), ht, ht', Prod.ext (Subtype.ext (halfLineRetraction_eq ht)) rfl,
    Prod.ext (Subtype.ext (halfLineRetraction_eq ht')) ?_, ?_⟩
  · change ((θ - wrap (θ - θ') : ℝ) : AddCircle (2 * Real.pi)) = (θ' : AddCircle (2 * Real.pi))
    have e : θ - wrap (θ - θ') = θ' + (round ((θ - θ') / (2 * Real.pi)) : ℤ) • (2 * Real.pi) := by
      unfold wrap
      rw [zsmul_eq_mul]
      ring
    rw [e, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  · rw [Prod.dist_eq, Prod.dist_eq]
    congr 1
    rw [Real.dist_eq, sub_sub_cancel, abs_wrap_eq_norm, AddCircle.coe_sub, dist_eq_norm]

/-- **Local bounds define a source.** A periodic function on the open sheet with a weighted bound and a Hölder bound at the scale `ρ` extends to an element of the source
space. -/
theorem exists_source_of_bounds [Finite ι] (D : SheetSourceData ι a) {N : ℝ} {F : ℝ × ℝ → ℝ} (hα : 0 < (D.α : ℝ)) (hc0 : 0 < D.c0) (hN : 0 ≤ N)
    (hP : SheetPieces a S D.τ D.c D.Sh κ) (hF : ∀ t θ, F (t, θ + 2 * Real.pi) = F (t, θ))
    (hρ0 : ∀ P ∈ sheetClosedDomain D.τ D.c D.Sh, 0 < D.ρ P) (hρc : ContinuousOn D.ρ (sheetClosedDomain D.τ D.c D.Sh))
    (hsize : ∀ p ∈ openSheet a D.τ D.c D.Sh, |F p| ≤ N * Real.exp (-D.δ * p.1))
    (hhol : ∀ p ∈ openSheet a D.τ D.c D.Sh, ∀ p' ∈ openSheet a D.τ D.c D.Sh, dist p p' ≤ 2 * D.c0 * D.ρ (sheetJetPoint a p) →
      |F p - F p'| ≤ N * Real.exp (-D.δ * p.1) * (dist p p' / D.ρ (sheetJetPoint a p)) ^ (D.α : ℝ)) :
    ∃ q : D.Space, ‖q‖ ≤ N ∧ ∀ p ∈ openSheet a D.τ D.c D.Sh, D.toFun q (sheetJetPoint a p) = F p := by
  -- the function on the cylinder
  have hlift (P : FilledCylinder a) : ∃ p : ℝ × ℝ, a ≤ p.1 ∧ sheetJetPoint a p = P := by
    obtain ⟨p, -, h1, -, h2, -⟩ := exists_lifts P P
    exact ⟨p, h1, h2⟩
  choose L hL1 hL2 using hlift
  have hFL {p p' : ℝ × ℝ} (hp : a ≤ p.1) (hp' : a ≤ p'.1) (h : sheetJetPoint a p = sheetJetPoint a p') : F p = F p' := by
    have h1 : p.1 = p'.1 := by
      have := congrArg (fun P : FilledCylinder a => P.1.val) h
      change (halfLineRetraction a p.1).val = (halfLineRetraction a p'.1).val at this
      rwa [halfLineRetraction_eq hp, halfLineRetraction_eq hp'] at this
    have h2 : (p.2 : AddCircle (2 * Real.pi)) = (p'.2 : AddCircle (2 * Real.pi)) := congrArg Prod.snd h
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp h2)
    have hper : Function.Periodic (fun θ => F (p'.1, θ)) (2 * Real.pi) := fun θ => hF p'.1 θ
    have h3 := hper.int_mul n p.2
    have e : p' = (p'.1, p.2 + n * (2 * Real.pi)) := by
      refine Prod.ext rfl ?_
      simp only [zsmul_eq_mul] at hn
      dsimp only
      linarith
    rw [e, show p = (p'.1, p.2) from Prod.ext h1 rfl]
    exact h3.symm
  let O : Set (FilledCylinder a) := sheetJetPoint a '' openSheet a D.τ D.c D.Sh
  have hOL {p : ℝ × ℝ} (hp : a ≤ p.1) (h : sheetJetPoint a p ∈ O) : p ∈ openSheet a D.τ D.c D.Sh := by
    obtain ⟨p', hp', h'⟩ := h
    have h1 : p'.1 = p.1 := by
      have := congrArg (fun P : FilledCylinder a => P.1.val) h'
      change (halfLineRetraction a p'.1).val = (halfLineRetraction a p.1).val at this
      rwa [halfLineRetraction_eq hp, halfLineRetraction_eq hp'.1.le] at this
    refine ⟨h1 ▸ hp'.1, fun j => ?_⟩
    rw [← centreDist_sheetJetPoint (D.τ j) (D.c j) hp, ← h', centreDist_sheetJetPoint (D.τ j) (D.c j) hp'.1.le]
    exact hp'.2 j
  have hfst {p : ℝ × ℝ} (hp : a ≤ p.1) : (sheetJetPoint a p).1.val = p.1 := halfLineRetraction_eq hp
  obtain ⟨Q, hQ1, hQ2, hQ3⟩ := exists_extension_of_bounds (X := FilledCylinder a) (O := O) (K := sheetClosedDomain D.τ D.c D.Sh)
    (q := fun P => F (L P)) (ρ := D.ρ) (w := fun P => Real.exp (-D.δ * P.1.val)) (α := D.α) (M := N) (c0 := D.c0) hα hc0
    (by
      rintro _ ⟨p, hp, rfl⟩ j
      rw [centreDist_sheetJetPoint (D.τ j) (D.c j) hp.1.le]
      exact (hp.2 j).le)
    (fun P hP' => by
      have h1 := mem_closure_openSheet hP (hL1 P) fun j => by
        rw [← centreDist_sheetJetPoint (D.τ j) (D.c j) (hL1 P), hL2]
        exact hP' j
      have h2 := image_closure_subset_closure_image (continuous_sheetJetPoint a) (mem_image_of_mem _ h1)
      rwa [hL2] at h2)
    hρc hρ0 (by fun_prop)
    (fun P hP' => by
      have hp : L P ∈ openSheet a D.τ D.c D.Sh := hOL (hL1 P) (by rw [hL2]; exact hP')
      have h2 : (L P).1 = P.1.val := by rw [← hfst (hL1 P), hL2]
      have h1 := hsize _ hp
      rwa [h2] at h1)
    (fun P hP1 P' hP2 hd => by
      obtain ⟨p, p', hp, hp', e, e', hdist⟩ := exists_lifts P P'
      have h1 := hhol p (hOL hp (by rw [e]; exact hP1)) p' (hOL hp' (by rw [e']; exact hP2)) (by rw [hdist, e]; exact hd)
      have e1 : F (L P) = F p := hFL (hL1 P) hp (by rw [hL2, e])
      have e2 : F (L P') = F p' := hFL (hL1 P') hp' (by rw [hL2, e'])
      have h2 : p.1 = P.1.val := by rw [← hfst hp, e]
      rw [e1, e2, ← h2, ← hdist]
      rwa [e] at h1)
  have hbound : D.Bound N Q := ⟨fun P hP' => hQ2 P hP', fun P P' h1 h2 hd => hQ3 P h1 P' h2 hd⟩
  refine ⟨D.ofFun Q hN hbound, D.norm_ofFun_le Q hN hbound, fun p hp => ?_⟩
  rw [D.ofFun_apply Q hN hbound (fun j => by rw [centreDist_sheetJetPoint (D.τ j) (D.c j) hp.1.le]; exact (hp.2 j).le),
    hQ1 _ (mem_image_of_mem _ hp)]
  exact hFL (hL1 _) hp.1.le (hL2 _)

/-- **The source of a height.** For a height `u` of norm at most `M` on the sheet, `ρ² (Δu + b ∂_t u + V u)` is an element of the source
space of norm at most `C M`. -/
theorem exists_forward_source [Finite ι] (D : SheetSourceData ι a) {B Cu Λ M : ℝ} {b V : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hα : 0 < (D.α : ℝ)) (hα1 : (D.α : ℝ) ≤ 1) (hM : 0 ≤ M) (hS : 0 ≤ S) (hδ : 0 ≤ D.δ) (hδ1 : D.δ ≤ 1) (hc0 : 0 < D.c0)
    (hP : SheetPieces a S D.τ D.c D.Sh κ) (hu : IsSheetHeight D.α D.δ a S D.τ D.c D.Sh κ u M) (hc : FlatCoefficients D.δ a S B b V)
    (hρ : IsUpperScale a S D.τ D.c D.Sh Cu Λ fun p => D.ρ (sheetJetPoint a p)) (hρ0 : ∀ P ∈ sheetClosedDomain D.τ D.c D.Sh, 0 < D.ρ P)
    (hρc : ContinuousOn D.ρ (sheetClosedDomain D.τ D.c D.Sh)) :
    ∃ q : D.Space, ‖q‖ ≤ forwardConstant D.δ S Cu Λ B (2 * D.c0) * M ∧
      ∀ p ∈ openSheet a D.τ D.c D.Sh, D.toFun q (sheetJetPoint a p) = D.ρ (sheetJetPoint a p) ^ 2 * flatOp b V u p := by
  have hB := hc.nonneg
  have hC0 : 0 < Cu := by linarith [hρ.one_le]
  have hΛ := hρ.lip_nonneg
  have hKn : 0 ≤ forwardNear Cu Λ B := by unfold forwardNear; positivity
  have hKs : 0 ≤ forwardSize Cu B := by unfold forwardSize; positivity
  set F : ℝ × ℝ → ℝ := fun p => D.ρ (sheetJetPoint a p) ^ 2 * flatOp b V u p with hF
  set N := forwardConstant D.δ S Cu Λ B (2 * D.c0) with hN
  have hN1 : Real.exp (D.δ * S) * forwardSize Cu B ≤ N := by
    have h1 : 0 ≤ Real.exp (D.δ * (S + 1)) * forwardNear Cu Λ B := by positivity
    have h2 : 0 ≤ Real.exp (D.δ * S) * forwardSize Cu B * (16 * Cu * (1 + Real.exp (D.δ * (S + 2 * D.c0)))) := by positivity
    rw [hN]
    unfold forwardConstant
    linarith
  have hN0 : 0 ≤ N := le_trans (by positivity) hN1
  obtain ⟨q, hq1, hq2⟩ := exists_source_of_bounds D (F := F) hα hc0 (mul_nonneg hN0 hM) hP
    (fun t θ => by
      have e : sheetJetPoint a (t, θ + 2 * Real.pi) = sheetJetPoint a (t, θ) := Prod.ext rfl (AddCircle.coe_add_period (2 * Real.pi) θ)
      simp only [hF]
      rw [e, flatOp_periodic hu.periodic]) hρ0 hρc
    (fun p hp => (forward_size hα hα1 hM hS hδ hδ1 hP hu hc hρ hp).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN1 hM) (Real.exp_pos _).le))
    (fun p hp p' hp' hd => forward_holder (c0 := 2 * D.c0) hα hα1 hM hS hδ hδ1 hP hu hc hρ ha hp hp' hd)
  exact ⟨q, hq1, hq2⟩
end sheet


end Steklov.Realization.Analytic

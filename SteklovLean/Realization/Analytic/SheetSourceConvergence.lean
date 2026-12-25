module

public import SteklovLean.Realization.Analytic.HolderConvergence
public import SteklovLean.Realization.Analytic.SheetSourceSpace

@[expose] public section

/-! **prop:projected, continuity in the force: convergence in the weighted source space of a sheet.** Sources that are bounded in the norm with a larger exponent `β > α` and a larger weight `δ' > δ` and tend to zero at the points of a
dense subset of the closed sheet tend to zero in the norm of `α` and `δ`. The larger weight controls the end of the sheet. -/
noncomputable section
open scoped NNReal Topology
open Set Filter Metric
namespace Steklov.Realization.Analytic
set_option autoImplicit false
local instance localInstance_c79fc02e_1 : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {ι I : Type*} {l : Filter I} {a : ℝ}

/-- A normalized source with a scale bounded below is Hölder continuous on the whole closed sheet. -/
theorem IsMixNormalizedSource.global_holder {β : ℝ≥0} {δ : ℝ} {τ c Sh : ι → ℝ} {c0 B m : ℝ} {ρ q : FilledCylinder a → ℝ} (h : IsMixNormalizedSource β δ τ c Sh c0 B ρ q) (hδ : 0 ≤ δ) (hc0 : 0 < c0) (hB : 0 ≤ B) (hm : 0 < m)
    (hρ : ∀ p ∈ sheetClosedDomain τ c Sh, m ≤ ρ p) : ∀ p ∈ sheetClosedDomain τ c Sh, ∀ p' ∈ sheetClosedDomain τ c Sh, |q p - q p'| ≤ B * Real.exp (-δ * a) * (m⁻¹ ^ (β : ℝ) + 2 * (c0 * m)⁻¹ ^ (β : ℝ)) * dist p p' ^ (β : ℝ) := by
  intro p hp p' hp'
  have ex (x : FilledCylinder a) : Real.exp (-δ * x.1.val) ≤ Real.exp (-δ * a) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (show a ≤ x.1.val from x.1.property) hδ])
  have Wn : 0 ≤ B * Real.exp (-δ * a) := by positivity
  have mp := hρ p hp
  have k0 : 0 ≤ m⁻¹ ^ (β : ℝ) := by positivity
  have k1 : 0 ≤ (c0 * m)⁻¹ ^ (β : ℝ) := by positivity
  have dn : 0 ≤ dist p p' ^ (β : ℝ) := by positivity
  have pw {k : ℝ} (hk : 0 < k) : (dist p p' / k) ^ (β : ℝ) = k⁻¹ ^ (β : ℝ) * dist p p' ^ (β : ℝ) := by
    rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hk.le) dist_nonneg]
  rcases le_or_gt (dist p p') (c0 * ρ p) with hd | hd
  · have b1 : (dist p p' / ρ p) ^ (β : ℝ) ≤ (dist p p' / m) ^ (β : ℝ) := Real.rpow_le_rpow (div_nonneg dist_nonneg (hm.le.trans mp)) (div_le_div_of_nonneg_left dist_nonneg hm mp) β.coe_nonneg
    calc _ ≤ B * Real.exp (-δ * p.1.val) * (dist p p' / ρ p) ^ (β : ℝ) := h.holder p p' hp hp' hd
      _ ≤ B * Real.exp (-δ * a) * (dist p p' / m) ^ (β : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (ex p) hB) b1 (Real.rpow_nonneg (div_nonneg dist_nonneg (hm.le.trans mp)) _) Wn
      _ = B * Real.exp (-δ * a) * m⁻¹ ^ (β : ℝ) * dist p p' ^ (β : ℝ) := by rw [pw hm]; ring
      _ ≤ _ := by gcongr; linarith
  · have big : 1 ≤ (dist p p' / (c0 * m)) ^ (β : ℝ) := Real.one_le_rpow ((one_le_div (by positivity)).mpr ((mul_le_mul_of_nonneg_left mp hc0.le).trans hd.le)) β.coe_nonneg
    have s1 := (h.size p hp).trans (mul_le_mul_of_nonneg_left (ex p) hB)
    have s2 := (h.size p' hp').trans (mul_le_mul_of_nonneg_left (ex p') hB)
    calc _ ≤ 2 * (B * Real.exp (-δ * a)) * 1 := by linarith [abs_sub (q p) (q p')]
      _ ≤ 2 * (B * Real.exp (-δ * a)) * (dist p p' / (c0 * m)) ^ (β : ℝ) := mul_le_mul_of_nonneg_left big (by positivity)
      _ = B * Real.exp (-δ * a) * (2 * (c0 * m)⁻¹ ^ (β : ℝ)) * dist p p' ^ (β : ℝ) := by rw [pw (by positivity)]; ring
      _ ≤ _ := by gcongr; linarith

theorem totallyBounded_low (T : ℝ) (E : Set (FilledCylinder a)) : TotallyBounded (E ∩ {p | p.1.val < T}) := by
  have K : IsCompact ({t : Ici a | t.val ≤ T} ×ˢ (univ : Set (AddCircle (2 * Real.pi)))) := by
    refine IsCompact.prod ?_ isCompact_univ
    have : {t : Ici a | t.val ≤ T} = Subtype.val ⁻¹' Icc a T := by
      ext t
      exact ⟨fun h => ⟨t.property, h⟩, fun h => h.2⟩
    rw [this]
    exact (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
  refine K.totallyBounded.subset fun p hp => ?_
  have h : p.1.val < T := hp.2
  exact Set.mem_prod.mpr ⟨h.le, mem_univ _⟩

/-- `e^{-κ t}` is small for large `t`. -/
theorem exists_exp_small {κ C ε : ℝ} (hκ : 0 < κ) (hε : 0 < ε) : ∃ T : ℝ, ∀ t, T ≤ t → C * Real.exp (-κ * t) ≤ ε := by
  have h : Tendsto (fun t : ℝ => C * Real.exp (-κ * t)) atTop (𝓝 (C * 0)) := by
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    exact tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ)
  rw [mul_zero] at h
  exact eventually_atTop.mp ((h.eventually (gt_mem_nhds hε)).mono fun _ => le_of_lt)

/-- **Convergence to zero in the weighted source space.** -/
theorem SheetSourceData.tendsto_zero (D : SheetSourceData ι a) {β : ℝ≥0} {δ' B m : ℝ} (hαβ : (D.α : ℝ) < β) (hδ : 0 ≤ D.δ) (hδδ : D.δ < δ') (hc0 : 0 < D.c0) (hB : 0 ≤ B) (hm : 0 < m)
    (hρ : ∀ p ∈ sheetClosedDomain D.τ D.c D.Sh, m ≤ D.ρ p) {E : Set (FilledCylinder a)} (hE : E ⊆ sheetClosedDomain D.τ D.c D.Sh) (hD : sheetClosedDomain D.τ D.c D.Sh ⊆ closure E) {q : I → D.Space}
    (h1 : ∀ᶠ i in l, IsMixNormalizedSource β δ' D.τ D.c D.Sh D.c0 B D.ρ (D.toFun (q i))) (h2 : ∀ x ∈ E, Tendsto (fun i => D.toFun (q i) x) l (𝓝 0)) : Tendsto q l (𝓝 0) := by
  set Dm := sheetClosedDomain D.τ D.c D.Sh with hDm
  have hκ : 0 < δ' - D.δ := sub_pos.mpr hδδ
  have hβ : (0 : ℝ) < β := D.α.coe_nonneg.trans_lt hαβ
  have hγ : 0 < (β : ℝ) - D.α := sub_pos.mpr hαβ
  have split (t : ℝ) : Real.exp (-δ' * t) = Real.exp (-(δ' - D.δ) * t) * Real.exp (-D.δ * t) := by rw [← Real.exp_add]; congr 1; ring
  -- the size
  have size (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, ∀ p ∈ Dm, |D.toFun (q i) p| ≤ ε * Real.exp (-D.δ * p.1.val) := by
    obtain ⟨T, hT⟩ := exists_exp_small (C := B) hκ hε
    have sub : Dm ∩ {p | p.1.val < T} ⊆ closure (E ∩ {p | p.1.val < T}) := fun p hp =>
      (isOpen_lt (by fun_prop) continuous_const).closure_inter ⟨hD hp.1, hp.2⟩
    have low := Holder.eventually_abs_le_of_holder (l := l) (f := fun i p => D.toFun (q i) p) (totallyBounded_low T E) (inter_subset_inter_left _ hE) sub (B := B * Real.exp (-δ' * a) * (m⁻¹ ^ (β : ℝ) + 2 * (D.c0 * m)⁻¹ ^ (β : ℝ))) (by positivity) hβ
      (h1.mono fun i h p hp p' hp' => h.global_holder (hδ.trans hδδ.le) hc0 hB hm hρ p hp.1 p' hp'.1) (fun x hx => h2 x hx.1) (ε := ε * Real.exp (-D.δ * T)) (by positivity)
    filter_upwards [h1, low] with i h1 low p hp
    rcases lt_or_ge p.1.val T with h | h
    · exact (low p ⟨hp, h⟩).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hε.le)
    · refine (h1.size p hp).trans ?_
      rw [split, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hT _ h) (Real.exp_pos _).le
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  obtain ⟨ε, hε, hεε⟩ : ∃ ε, 0 < ε ∧ ε < ε₀ := ⟨ε₀ / 2, half_pos hε₀, half_lt_self hε₀⟩
  obtain ⟨T, hT⟩ := exists_exp_small (C := B * D.c0 ^ ((β : ℝ) - D.α)) hκ hε
  obtain ⟨s, hs, s0⟩ : ∃ s : ℝ, B * s ^ ((β : ℝ) - D.α) * Real.exp (-(δ' - D.δ) * a) ≤ ε ∧ 0 < s := by
    have t0 : Tendsto (fun s : ℝ => B * s ^ ((β : ℝ) - D.α) * Real.exp (-(δ' - D.δ) * a)) (𝓝 0) (𝓝 (B * 0 ^ ((β : ℝ) - D.α) * Real.exp (-(δ' - D.δ) * a))) :=
      (((Real.continuousAt_rpow_const 0 _ (Or.inr hγ.le)).tendsto).const_mul B).mul_const _
    rw [Real.zero_rpow hγ.ne', mul_zero, zero_mul] at t0
    obtain ⟨s, h, h'⟩ := (((t0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨s, h.le, h'⟩
  have sα := Real.rpow_pos_of_pos s0 (D.α : ℝ)
  set k := 1 + Real.exp (D.δ * (T - a)) with hk
  have k0 : 0 < k := by positivity
  filter_upwards [h1, size ε hε, size (ε * s ^ (D.α : ℝ) / k) (by positivity)] with i h1 sz1 sz2
  rw [dist_zero_right]
  refine (D.norm_le hε.le ⟨sz1, fun p p' hp hp' hd => ?_⟩).trans_lt hεε
  have r0 : 0 < D.ρ p := hm.trans_le (hρ p hp)
  set x := dist p p' / D.ρ p with hx
  have x0 : 0 ≤ x := div_nonneg dist_nonneg r0.le
  have xc : x ≤ D.c0 := (div_le_iff₀ r0).mpr hd
  have xα : 0 ≤ x ^ (D.α : ℝ) := Real.rpow_nonneg x0 _
  have e := h1.holder p p' hp hp' hd
  rw [split, ← hx, show (β : ℝ) = ((β : ℝ) - D.α) + D.α by ring, Real.rpow_add_of_nonneg x0 hγ.le D.α.coe_nonneg] at e
  have ea : Real.exp (-(δ' - D.δ) * p.1.val) ≤ Real.exp (-(δ' - D.δ) * a) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (show a ≤ p.1.val from p.1.property) hκ.le])
  -- the bound `y` of the power
  have case (y : ℝ) (hy : x ≤ y) (hy' : B * y ^ ((β : ℝ) - D.α) * Real.exp (-(δ' - D.δ) * p.1.val) ≤ ε) : |D.toFun (q i) p - D.toFun (q i) p'| ≤ ε * Real.exp (-D.δ * p.1.val) * x ^ (D.α : ℝ) := by
    refine e.trans ?_
    have b : x ^ ((β : ℝ) - D.α) ≤ y ^ ((β : ℝ) - D.α) := Real.rpow_le_rpow x0 hy hγ.le
    calc _ = B * x ^ ((β : ℝ) - D.α) * Real.exp (-(δ' - D.δ) * p.1.val) * (Real.exp (-D.δ * p.1.val) * x ^ (D.α : ℝ)) := by ring
      _ ≤ B * y ^ ((β : ℝ) - D.α) * Real.exp (-(δ' - D.δ) * p.1.val) * (Real.exp (-D.δ * p.1.val) * x ^ (D.α : ℝ)) := by gcongr
      _ ≤ ε * (Real.exp (-D.δ * p.1.val) * x ^ (D.α : ℝ)) := mul_le_mul_of_nonneg_right hy' (by positivity)
      _ = _ := by ring
  rcases le_or_gt T p.1.val with h | h
  · exact case D.c0 xc (hT _ h)
  rcases le_or_gt x s with h' | h'
  · exact case s h' ((mul_le_mul_of_nonneg_left ea (by positivity)).trans hs)
  · have s1 := sz2 p hp
    have s2 := sz2 p' hp'
    have e2 : Real.exp (-D.δ * p'.1.val) ≤ Real.exp (D.δ * (T - a)) * Real.exp (-D.δ * p.1.val) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (show a ≤ p'.1.val from p'.1.property) hδ, mul_le_mul_of_nonneg_left h.le hδ])
    have pw : s ^ (D.α : ℝ) ≤ x ^ (D.α : ℝ) := Real.rpow_le_rpow s0.le h'.le D.α.coe_nonneg
    calc _ ≤ ε * s ^ (D.α : ℝ) / k * Real.exp (-D.δ * p.1.val) + ε * s ^ (D.α : ℝ) / k * Real.exp (-D.δ * p'.1.val) := (abs_sub _ _).trans (add_le_add s1 s2)
      _ ≤ ε * s ^ (D.α : ℝ) / k * Real.exp (-D.δ * p.1.val) + ε * s ^ (D.α : ℝ) / k * (Real.exp (D.δ * (T - a)) * Real.exp (-D.δ * p.1.val)) := by gcongr
      _ = ε * s ^ (D.α : ℝ) * Real.exp (-D.δ * p.1.val) := by rw [hk]; field_simp
      _ ≤ ε * x ^ (D.α : ℝ) * Real.exp (-D.δ * p.1.val) := by gcongr
      _ = _ := by ring


end Steklov.Realization.Analytic

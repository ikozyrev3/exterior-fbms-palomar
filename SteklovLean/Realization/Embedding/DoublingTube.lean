module

public import SteklovLean.Realization.Embedding.DoublingDense
public import SteklovLean.Realization.Embedding.DoublingSheets
public import SteklovLean.Realization.Embedding.GluePieces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition on the whole surface of a doubling, from the tube condition on its bridges. -/
noncomputable section
open Set Filter Topology Metric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.StackOuter SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.FieldChord
open FraserSargentProperEmbedding (HalfCylinder)

private abbrev E := ExteriorAmbient
variable {U V : Type} [Fintype U] [Fintype V]

/-- What the gluing uses about one bridge `P` with the centre `X₀`, the horizontal radius `R` and the unit normal `ν`: it is
near the centre, it satisfies the tube condition, and a point of the bridge which is close to a point outside the seam
cylinder is close to the seam. -/
def bridgeTube (c K Λ τ : ℝ) (ν : E → E) (P : Set E) (X₀ : E) (R : E → ℝ) : Prop :=
  (∀ X ∈ P, ‖X-X₀‖ ≤ 15*Real.sqrt τ) ∧
  (∀ X ∈ P, ∀ Y ∈ P, ‖X-Y‖ ≤ c*τ → tubePair (K/τ) X Y (ν X) (ν Y)) ∧
  ∀ X ∈ P, ∀ Y : E, ‖X-Y‖ ≤ c*Real.sqrt τ → 4*Real.sqrt τ ≤ R Y → ∃ Z ∈ P, R Z = 4*Real.sqrt τ ∧ ‖X-Z‖ ≤ Λ*‖X-Y‖

theorem root_log_power (N : ℕ) : ∀ᶠ τ : ℝ in 𝓝[>] 0, Real.sqrt τ*|Real.log τ|^N ≤ 1 := by
  filter_upwards [(articleMatchingRadius_log_power_tendsto N).eventually_lt_const one_pos] with τ h
  change 5/2*Real.sqrt τ*|Real.log τ|^N < 1 at h
  have : 0 ≤ Real.sqrt τ*|Real.log τ|^N := by positivity
  linarith

/-- **The tube condition on the surface of a doubling.** The bridges satisfy `bridgeTube` with fixed constants, they have
mutual distance at least `δ`, and the auxiliary heights of the two sheets differ by at least `κ₀ τ`. -/
theorem doubling_tube {G L κ₀ δ c₀ K₀ Λ : ℝ} (hG : 0 < G) (hL : 0 < L) (hκ₀ : 0 < κ₀) (hδ : 0 < δ) (hc₀ : 0 < c₀)
    (hK₀ : 0 < K₀) (hΛ : 0 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData c U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      ∀ {P : U ⊕ V → Set E}, doublingSetting A τ d P → nearCentres A τ d →
      (∀ q ∈ baseAway A (Real.sqrt τ),
        κ₀*τ ≤ baseOmega c q*doublingSheets τ d A 1 q-baseOmega c q*doublingSheets τ d A 0 q) →
      (∀ e f, e ≠ f → ∀ X ∈ P e, ∀ Y ∈ P f, δ ≤ ‖X-Y‖) →
      (∀ e f, e ≠ f → δ ≤ ‖centrePoint A e-centrePoint A f‖) → raySeams A τ d P →
      (∀ e, ∀ X ∈ P e, centreRadius A e X = 4*Real.sqrt τ → X ∈ retainedSheets A τ d) →
      ∀ ν : E → E, unitNormalOn (doublingSurface A τ d P) ν →
      (∀ e, bridgeTube c₀ K₀ Λ τ ν (P e) (centrePoint A e) (centreRadius A e)) → surfaceTube (K/τ) (doublingSurface A τ d P) ν := by
  obtain ⟨c₂,K₂,hc₂,hK₂,sheet⟩ := doubling_sheet_normal (U := U) (V := V) hG hL one_pos
  obtain ⟨c₃,hc₃,two⟩ := doubling_sheets_apart (U := U) (V := V) hG hL hκ₀
  let e₀ := min (min c₀ (c₃/2)) (1/2)
  have he₀ : 0 < e₀ := by unfold e₀; positivity
  have b₁ : e₀ ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have b₂ : e₀ ≤ c₃/2 := (min_le_left _ _).trans (min_le_right _ _)
  have b₃ : e₀ ≤ 1/2 := min_le_right _ _
  obtain ⟨K,hK,glue⟩ := tube_of_pieces he₀ (show 0 < K₀+K₂ by positivity) hΛ
  refine ⟨K,hK,?_⟩
  filter_upwards [sheet,two,doubling_scale hG hc₂ one_pos,waist_eventually hG (root_log_power 21),
    waist_eventually_small hG (show 0 < min (min (δ/100) (1/10000000)) (min 1 δ) by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d sheet two scale lg small hd hd1
  change 0 < d at hd
  intro v hv c τ A hp hm P H N gap sep cen seam rim ν hν br
  have ht : 0 < τ := finiteDoublingWaistScale_pos v d
  let ρ := Real.sqrt τ
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ*ρ = τ := Real.mul_self_sqrt ht.le
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hc1 : c ≤ 4/5 := critical_le hd hd1
  have sm : ρ ≤ _ := small v hv
  simp only [le_min_iff] at sm
  obtain ⟨⟨r₁,r₂⟩,r₃,r₄⟩ := sm
  have τρ : τ ≤ ρ := by rw [← ρ2]; exact mul_le_of_le_one_left hρ.le r₃
  have lg : ρ*|Real.log τ|^21 ≤ 1 := lg v hv
  have lgτ : |Real.log τ|^21 ≤ 1/τ := by
    rw [le_div_iff₀ ht]
    calc |Real.log τ|^21*τ = ρ*|Real.log τ|^21*ρ := by rw [← ρ2]; ring
      _ ≤ 1*1 := mul_le_mul lg r₃ hρ.le one_pos.le
      _ = 1 := one_mul _
  obtain ⟨w₀,_,_,sc,_⟩ := scale v hv
  have τw : τ ≤ c₂*d^10*ρ := by
    have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
    rw [one_mul] at sc
    exact (le_mul_of_one_le_right ht.le (by linarith [abs_nonneg (Real.log (c₂*d^10*Real.sqrt τ))])).trans sc
  have eτ : e₀*τ < c₂*d^10*ρ := by
    have := mul_le_mul_of_nonneg_right b₃ ht.le
    linarith
  have sub (i : Fin 2) : outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i ⊆ doublingSurface A τ d P :=
    fun X hX => .inl (mem_iUnion.mpr ⟨i,hX⟩)
  refine glue ht (S := fun i => outerSheet c (doublingSheets τ d A i) '' verticalSheets A τ d i) (P := P)
    ?_ ?_ ?_ ?_ ?_
  · rintro i _ ⟨p,hp',rfl⟩ _ ⟨p',hp'',rfl⟩ near
    have res := pair_limit (κ := K₂*|Real.log τ|^21) hν (G := {q | verticalSheets A τ d i ∈ 𝓝 q}) (K := verticalSheets A τ d i)
      ((H.cont i).mono inter_subset_left) (sub i) (fun q hq => mem_of_mem_nhds hq)
      (fun q hq => vertical_dense H N (by linarith) (by linarith) (neckScale_window hc hc1) hρ r₂
        (fun e f hne => by have := cen e f hne; change 100*ρ ≤ _; linarith) seam hq) eτ
      (fun x hx y hy near => ?_) p hp' p' hp'' near
    · refine tubePair.mono res (?_ : K₂*|Real.log τ|^21 ≤ (K₀+K₂)/τ)
      calc K₂*|Real.log τ|^21 ≤ (K₀+K₂)*(1/τ) := mul_le_mul (by linarith) lgτ (by positivity) (by positivity)
        _ = _ := by ring
    · have ev {q : HalfCylinder (Real.artanh c)} (hq : verticalSheets A τ d i ∈ 𝓝 q) :
          ∀ᶠ z in 𝓝 q, outerSheet c (doublingSheets τ d A i) z ∈ doublingSurface A τ d P :=
        mem_of_superset hq fun z hz => sub i (mem_image_of_mem _ hz)
      have base {q : HalfCylinder (Real.artanh c)} (hq : verticalSheets A τ d i ∈ 𝓝 q) :
          q ∈ baseAway A (1*Real.sqrt τ) := by
        rw [one_mul]; exact (mem_of_mem_nhds hq).1
      exact sheet v hv A hp hm H.top i hν x (base hx) y (base hy) (ev hx) (ev hy) near
  · have key : ∀ X ∈ outerSheet c (doublingSheets τ d A 0) '' verticalSheets A τ d 0,
        ∀ Y ∈ outerSheet c (doublingSheets τ d A 1) '' verticalSheets A τ d 1, e₀*τ < ‖X-Y‖ := by
      rintro _ ⟨p,hp',rfl⟩ _ ⟨p',hp'',rfl⟩
      have h := two v hv A hp hm H.top gap p hp'.1 p' hp''.1
      change c₃*τ ≤ _ at h
      have h₁ := mul_le_mul_of_nonneg_right b₂ ht.le
      have h₂ : 0 < c₃*τ := by positivity
      linarith
    intro i j hij X hX Y hY
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key X hX Y hY
    · rw [norm_sub_rev]; exact key Y hY X hX
    · exact absurd rfl hij
  · intro e X hX Y hY near
    exact ((br e).2.1 X hX Y hY (near.trans (mul_le_mul_of_nonneg_right b₁ ht.le))).mono
      (div_le_div_of_nonneg_right (by linarith) ht.le)
  · intro e f hne X hX Y hY
    have h := sep e f hne X hX Y hY
    have := mul_le_mul_of_nonneg_right b₃ ht.le
    linarith
  · intro e X hX i Y hY near
    obtain ⟨n₁,_,n₃⟩ := br e
    obtain ⟨q,hq,rfl⟩ := hY
    have near' : ‖X-outerSheet c (doublingSheets τ d A i) q‖ ≤ 1/2*ρ := near.trans (mul_le_mul b₃ τρ ht.le (by norm_num))
    have out := vertical_outside N (by linarith) (by linarith) hρ (by change ρ ≤ _; linarith) hq e (by
      have h := norm_sub_le_norm_sub_add_norm_sub (outerSheet c (doublingSheets τ d A i) q) X (centrePoint A e)
      rw [norm_sub_rev _ X] at h
      have := n₁ X hX
      change _ ≤ 15*ρ at this
      change _ ≤ 31/2*ρ
      linarith)
    obtain ⟨Z,hZ,rZ,dZ⟩ := n₃ X hX _ (near.trans (mul_le_mul b₁ τρ ht.le hc₀.le)) out
    obtain ⟨j,hj⟩ := mem_iUnion.mp (rim e Z hZ rZ)
    exact ⟨j,Z,hj,hZ,dZ⟩

end SteklovLean.Realization.Embedding

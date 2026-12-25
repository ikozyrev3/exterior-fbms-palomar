module

public import SteklovLean.Realization.Embedding.DoublingSheetTube
public import SteklovLean.Realization.Embedding.SameSheet

@[expose] public section

/-! Two close points of one outer sheet of a doubling satisfy the tube condition. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.StackOuter
open SteklovLean.Realization.Finite.FieldChord SteklovLean.Realization.Finite.InitialError
open FraserSargentProperEmbedding (HalfCylinder)

variable {U V : Type} [Fintype U] [Fintype V]

/-- **Two close points of one outer sheet of a doubling.** The points have distance at least `κ√τ` from the
centres. If their distance is at most `c₀ d¹⁰ √τ`, they satisfy the tube condition with the constant
`C|log τ|²¹`, and they agree only if the base points agree. -/
theorem doubling_same_sheet {G L κ : ℝ} (hG : 0 < G) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ c₀ m₀ r₀ C : ℝ, 0 < c₀ ∧ 0 < m₀ ∧ 0 < r₀ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ v : ℝ, v ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v d
      ∀ A : FiniteDoublingData c U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) → ∀ i : Fin 2,
      let u := doublingSheets τ d A i
      ∀ p ∈ baseAway A (κ*Real.sqrt τ), ∀ p' ∈ baseAway A (κ*Real.sqrt τ),
        ‖outerSheet c u p-outerSheet c u p'‖ ≤ c₀*d^10*Real.sqrt τ →
        pairTube c m₀ (r₀*d^10*Real.sqrt τ) (C*|Real.log τ|^21) u
          (sheetFactor τ i • StripJacobi.translated d A) p p' := by
  obtain ⟨Cp,hCp,pair⟩ := pair_of_patches
  let K₀ := Real.exp (Real.artanh (Real.sqrt (1/2))+2)
  have hK₀ : 1 ≤ K₀ := by
    have : 0 ≤ Real.artanh (Real.sqrt (1/2)) := Real.artanh_nonneg (Real.sqrt_nonneg _)
    exact Real.one_le_exp (by linarith)
  let κ' := κ/(14*K₀)
  have hκ' : 0 < κ' := by positivity
  obtain ⟨δ,m₀,C,hδ,hm₀,hC,tube⟩ := doubling_sheet_tube (U := U) (V := V) hG hL hκ'
  obtain ⟨H,hH,jets⟩ := clear_jets (U := U) (V := V) 0 hL
  refine ⟨κ'/(8*Cp),m₀/2,κ'/4,2*C,by positivity,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [tube,jets,doubling_scale hG hκ' (show 0 < 1/(4*Cp*H) by positivity),
    waist_eventually_small hG (show 0 < 1/κ by positivity),
    waist_eventually_small hG (show 0 < δ/κ' by positivity),self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d tube jets scale sm₁ sm₂ hd hd1
  change 0 < d at hd
  intro v hv c τ A hp hm top i u p hpV p' hpV' near
  let ρ := Real.sqrt τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos v d
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hc1 : c ≤ 4/5 := critical_le hd hd1
  have d10 : 0 < d^10 := by positivity
  have d1 : d^10 ≤ 1 := pow_le_one₀ hd.le (by linarith)
  obtain ⟨w₀,w1,_,small,_⟩ := scale v hv
  let w := κ'*d^10*ρ
  change 0 < w at w₀
  change w ≤ 1 at w1
  change τ*(d⁻¹+|Real.log w|) ≤ 1/(4*Cp*H)*w at small
  have s₁ : κ*ρ ≤ 1 := by
    have h : ρ ≤ 1/κ := sm₁ v hv
    rw [le_div_iff₀ hκ] at h; rw [mul_comm]; exact h
  have s₂ : w ≤ δ := by
    have h : ρ ≤ δ/κ' := sm₂ v hv
    rw [le_div_iff₀ hκ'] at h
    have h' : ρ*κ'*d^10 ≤ ρ*κ' := mul_le_of_le_one_right (by positivity) d1
    calc w = ρ*κ'*d^10 := by unfold w; ring
      _ ≤ δ := h'.trans h
  obtain ⟨_,patch⟩ := tube v hv A hp hm top i
  have Ce : Cp*(1/(4*Cp)*w) = w/4 := by field_simp
  have R1 : 1/2 ≤ annulusRadius c p.1 :=
    hc.trans (annulusRadius_ge_boundary_radius (by linarith) (by linarith) p.1.2)
  have res := pair hc hc1 (u := u) (f := sheetFactor τ i • StripJacobi.translated d A)
    (S := clearRegion A w) (V := baseAway A (κ*ρ))
    (δ := δ) (m := m₀) (κ := C*|Real.log τ|^21) (r := w/4) (e := 1/(4*Cp)*w) hm₀.le (by positivity)
    (by linarith) (by positivity) Ce.le (by rw [Ce]; linarith) patch
    (fun x hx => ?_) (fun x hx hxV y hy => ⟨hy.1,fun j => ?_⟩) p hpV p' hpV' ?_
  · rw [show 2*C*|Real.log τ|^21 = 2*(C*|Real.log τ|^21) by ring,
      show κ'/4*d^10*Real.sqrt τ = w/4 by unfold w ρ; ring]
    exact res
  · obtain ⟨h₁,h₂,h₃⟩ := jets A hp hm top w w₀ w1 x hx
    have hr : 0 < annulusRadius c x.1 := annulusRadius_pos (by linarith) (by linarith) _
    refine ⟨hx.1,contDiffAt_const.smul (h₂.of_le (by simp)),?_,?_⟩
    · rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,div_one] at h₃
      change |sheetFactor τ i*StripJacobi.translated d A x| ≤ _
      rw [abs_mul,sheetFactor_abs ht.le]
      calc τ*|StripJacobi.translated d A x| ≤ τ*(H*(d⁻¹+|Real.log w|)*annulusRadius c x.1) :=
            mul_le_mul_of_nonneg_left h₃ ht.le
        _ = H*(τ*(d⁻¹+|Real.log w|))*annulusRadius c x.1 := by ring
        _ ≤ H*(1/(4*Cp*H)*w)*annulusRadius c x.1 := by gcongr
        _ = _ := by field_simp
    · change doublingSheets τ d A i _ = _
      rw [doublingSheets_factor]
      exact congrArg (sheetFactor τ i*·) h₁.symm
  · have low := separation_lower hc hc1 (show 0 < κ*ρ by positivity) s₁
      (show 1 ≤ K₀*d⁻¹^10 from one_le_mul_of_one_le_of_one_le hK₀
        (one_le_pow₀ (one_le_inv₀ hd |>.mpr (by linarith))))
      (seamPole A j) (cylinderPoint (Real.artanh c) x) (fun h => ?_) (hxV j)
    · have lip := (abs_le.mp (separation_lipschitz (seamPole A j) hx hy.1)).2
      have dxy : dist x y ≤ w/4 := by rw [dist_comm]; exact hy.2
      have e : κ*ρ/(7*(K₀*d⁻¹^10)) = 2*w := by unfold w κ'; field_simp; norm_num
      rw [e] at low
      linarith
    · refine (finiteDoublingAnnulus_scale_bound_of_end_window hd hd1 one_pos le_rfl
        (cylinderPoint (Real.artanh c) x).1.2 ?_).2.1
      have h' := top j
      unfold realizationCriticalHeight at h'
      rw [one_div] at h'
      change _ ≤ Real.artanh (realizationCriticalParameter d)+_+2
      linarith
  · refine near.trans ?_
    have := mul_le_mul_of_nonneg_left R1 (by positivity : 0 ≤ 1/(4*Cp)*w)
    refine le_trans (le_of_eq ?_) this
    change κ'/(8*Cp)*d^10*ρ = _
    unfold w; ring

end SteklovLean.Realization.Embedding

module

public import SteklovLean.Realization.Finite.DoublingSheetPatch
public import SteklovLean.Realization.Finite.EndGraphScale
public import SteklovLean.Realization.Finite.RadialSlope
public import SteklovLean.Realization.Finite.SheetSecond

@[expose] public section

/-!
# Pointwise estimates on the sheets of a doubling

`sheet_point_jet`: the first two derivatives of a sheet at a point at distance `8r` from the poles. `annulus_growth`: the
annulus leaves the ball linearly. `doubling_large_slope`: where the radius of the annulus is at least `8`, the normal part of
the position vector is at most `2(|X|-1)`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature AnnulusGraph InitialError FieldChord ScaledHolder FreeBoundary
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- The derivatives of the auxiliary graph of the field at one point, at distance at least `8r` from the poles. -/
theorem sheet_point_jet : ∃ r₀ ε K C : ℝ, 0 < r₀ ∧ r₀ ≤ 1/40 ∧ 0 < ε ∧ 1 ≤ K ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
    let c := realizationCriticalParameter d
    ∀ A : FiniteDoublingData c U V, (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
    ∀ {r a M : ℝ} {y : Plane}, y ∈ upperHalf (Real.artanh c) → y.1 ≤ realizationCriticalHeight d+2 → 0 < r → r ≤ r₀ →
    (∀ e, 8*r ≤ cylinderPoleChordSeparation (seamPole A e) (cylinderPoint (Real.artanh c) y)) →
    C*mass A*(d⁻¹+|Real.log (4*r)|) ≤ M → 1 ≤ M → |a| *M ≤ ε*r →
    let Ψ := auxSheet c (a • StripJacobi.translated d A)
    ContDiffAt ℝ 2 Ψ y ∧ (∀ v, ‖fderiv ℝ Ψ y v‖ ≤ K*annulusRadius c y.1*‖v‖) ∧
      (∀ v w, r*‖fderiv ℝ (fderiv ℝ Ψ) y v w‖ ≤ K*annulusRadius c y.1*(‖v‖*‖w‖)) ∧
      (∀ᶠ z in 𝓝[upperHalf (Real.artanh c)] y, a*normalizedFiniteDoublingField d A (cylinderPoint (Real.artanh c) z) =
        (a • StripJacobi.translated d A) z) ∧ |(a • StripJacobi.translated d A) y| ≤ |a| *M := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  have ha1 : (1/2:ℝ) < 1 := by norm_num
  obtain ⟨r₀,ε₁,C₁,K,hr₀,hr₁,hε₁,hC₁,hK,main⟩ := doubling_patch (I := U) (J := V) ha ha1
  obtain ⟨ρ₂,ε₂,K₂,hρ₂,hε₂,hK₂,second⟩ := aux_second ha ha1
  obtain ⟨C₂,hC₂,hold⟩ := region_holder (I := U) (J := V) 2 ha ha1
  obtain ⟨C₃,hC₃,jets⟩ := region_jets (I := U) (J := V) 0
  refine ⟨min r₀ (ρ₂/4),min ε₁ ε₂,K+K₂,C₁+C₂+C₃,by positivity,(min_le_left _ _).trans hr₁,by positivity,by linarith,
    by positivity,?_⟩
  filter_upwards [main,hold,jets,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d main hold jets hd hd1
  change 0 < d at hd
  intro c A src r a M x hx top hr hrr sep hM hM1 hsm Ψ
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have hc2 : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have q₁ : r ≤ r₀ := hrr.trans (min_le_left _ _)
  have q₂ : 4*r ≤ ρ₂ := by linarith [hrr.trans (min_le_right _ _)]
  have l1 : 1/2 ≤ annulusRadius c x.1 := hc2.trans (annulusRadius_ge_boundary_radius hc.1 hc.2 hx)
  have l0 : 0 < annulusRadius c x.1 := by linarith
  have mA := mass_nonneg A
  have log0 : 0 ≤ mass A*(d⁻¹+|Real.log (4*r)|) := by positivity
  have m₁ := mul_nonneg hC₁.le log0
  have m₂ := mul_nonneg hC₂.le log0
  have m₃ := mul_nonneg hC₃.le log0
  have reg0 : x ∈ chordRegion A (4*r) := ⟨hx,by change x.1 ≤ realizationCriticalHeight d+3; linarith,fun e => by linarith [sep e]⟩
  obtain ⟨est,reg⟩ := main A src hx top (by linarith : 4*r ≤ 1) (fun e => by linarith [sep e]) hr q₁ le_rfl
    (by linarith) hM1 (le_max_left 1 (|a|/r^2)) (by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 (|a|/r^2)) (sq_nonneg r)
      rwa [div_mul_cancel₀ _ (by positivity)] at this)
    (hsm.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le))
  obtain ⟨ho,hv,hT,hb,hdi,hxT⟩ := half_ball hr hx
  have smooth : ContDiffAt ℝ 2 Ψ x := (est.1 x hxT).2.1
  have reg' : interior (upperHalf (Real.artanh c) ∩ closedBall x r) ⊆ chordRegion A (4*r) := by
    intro y hy
    obtain ⟨y₁,y₂⟩ := interior_subset hy
    have y₃ : |y.1-x.1| ≤ r := (le_max_left _ _).trans (mem_closedBall.mp y₂)
    refine ⟨y₁,?_,fun e => ?_⟩
    · linarith [(abs_le.mp y₃).2]
    · have h := (abs_le.mp (separation_lipschitz (seamPole A e) hx y₁)).2
      have h₁ : dist x y ≤ r := mem_closedBall'.mp y₂
      linarith [sep e]
  obtain ⟨mem,nor⟩ := hold A src (4*r) r hr (by linarith) (by linarith) _ ho hv reg' hdi
  obtain ⟨_,j₁,j₂⟩ := jets A src (4*r) (by positivity) (by linarith) x reg0
  have two : ‖iteratedFDeriv ℝ 2 Ψ x‖ ≤ K₂*(annulusRadius c x.1/r) :=
    second hc.1 hc.2 hx l1 ho hv (hb.trans (ball_subset_ball (by linarith))) (hT hxT) hdi (by linarith) mem
      (nor.trans (by linarith)) (j₁.of_le (by simp))
      (hsm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le)) smooth
  refine ⟨smooth,fun v => ?_,fun v w => ?_,(reg x hxT).2,?_⟩
  · refine (half_deriv_upper hr hx (smooth.differentiableAt (by norm_num)) (fun y hy => (est.2.1 y hy x hxT).2) v).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) l0.le) (norm_nonneg v)
  · have h := (fderiv ℝ (fderiv ℝ Ψ) x).le_opNorm₂ v w
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,mul_assoc] at h
    have h₁ := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right two (by positivity))) hr.le
    have h₂ : r*(K₂*(annulusRadius c x.1/r)*(‖v‖*‖w‖)) = K₂*annulusRadius c x.1*(‖v‖*‖w‖) := by field_simp
    rw [h₂] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) l0.le) (by positivity))
  · rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Real.norm_eq_abs] at j₂
    change |a*StripJacobi.translated d A x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)

/-- The annulus leaves the ball linearly. -/
theorem annulus_growth {c t φ k : ℝ} (hc : 0 < c) (hc1 : c < 1) (hn : 1/4 ≤ neckScale c) (h0 : 0 ≤ k) (h1 : k ≤ 1)
    (hk : k ≤ t-Real.artanh c) : 1+k/24 ≤ ‖annulusPosition c t φ‖ := by
  have ht : 0 ≤ t-Real.artanh c := h0.trans hk
  have s0 := Real.sqrt_nonneg (1-c^2)
  have s1 : 1/4 ≤ Real.sqrt (1-c^2) := by
    unfold neckScale at hn
    nlinarith
  have ss := Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith)
  have hh : Real.sqrt (1-c^2)+k/4 ≤ annulusHeight c t := by
    unfold annulusHeight
    linarith [mul_le_mul_of_nonneg_right hn ht]
  have ha := pow_le_pow_left₀ hc.le (annulusRadius_ge_boundary_radius hc hc1 (sub_nonneg.mp ht)) 2
  have H := pow_le_pow_left₀ (by positivity) hh 2
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [annulusPosition_norm_sq c hc hc1]
  nlinarith

theorem slopeAt_two {M : Set ExteriorAmbient} {X : ExteriorAmbient} (hX : 2 ≤ ‖X‖) : slopeAt M X 2 := by
  have := slopeAt_of_far (M := M) (X := X) one_pos (by linarith)
  norm_num at this
  exact this

/-- **Points at large radius**, in particular the ends. -/
theorem doubling_large_slope {G L : ℝ} (hg : 0 < G) (hL : 0 < L) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
    let c := realizationCriticalParameter d
    let τ := finiteDoublingWaistScale u d
    ∀ A : FiniteDoublingData c U V, mass A ≤ L → ∀ (M : Set ExteriorAmbient) (i : Fin 2) (q : HalfCylinder (Real.artanh c)),
      poleSeparated A τ q → 8 ≤ annulusRadius c q.1 → slopeAt M (outerSheet c (doublingSheets τ d A i) q) 2 := by
  obtain ⟨ε,hε,E⟩ := endpoint_relative
  filter_upwards [relative_small hg hL hε,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d hs hd hd1 u hu c τ A hm M i q sep big
  change 0 < d at hd
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  obtain ⟨ht1,hsmall⟩ := hs u hu
  have m₁ := abs_nonneg A.background
  have m₂ : 0 ≤ ∑ j, |A.boundaryWeight j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have m₃ : 0 ≤ ∑ i, |A.fullWeight i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold mass at hm
  have hf : |doublingSheets τ d A i q| ≤ |τ| *(L*(34/d+3*(|Real.log τ|+modeConstant)))*‖annulusCylinderPosition c q‖ := by
    have h := doubling_relative (realizationCriticalParameter_ge_half hd1.le) hc.2 (critical_neck_lower hd hd1) ht ht1 q τ hd
      (realizationCriticalParameter_criticality (by linarith)) A (L := L) (by linarith) (by linarith) (by linarith) sep
    unfold doublingSheets
    split <;> simpa only [abs_neg] using h
  have hN : ‖articleAnnulusCylinderNormal c q‖ = 1 := by
    have h := articleAnnulusCylinderNormal_unit c q
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (articleAnnulusCylinderNormal c q)]
  have h := (E _ _ (doublingSheets τ d A i q) (annulusCylinderPosition_exterior hc.1 hc.2 q) hN
    (hf.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)))).2.2
  have W : 8 ≤ ‖annulusCylinderPosition c q‖ := by
    refine (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp ?_
    obtain ⟨t,φ⟩ := q
    obtain ⟨a,rfl⟩ := Quotient.exists_rep φ
    have e := annulusCylinderPosition_coe c t a
    change _ ≤ ‖annulusCylinderPosition c (t,(a : AddCircle (2*Real.pi)))‖^2
    rw [e,annulusPosition_norm_sq c hc.1 hc.2]
    have := pow_le_pow_left₀ (by norm_num) big 2
    linarith [sq_nonneg (annulusHeight c t)]
  refine slopeAt_two ?_
  change 2 ≤ ‖endpoint ((annulusCylinderPosition c q,articleAnnulusCylinderNormal c q),doublingSheets τ d A i q)‖
  linarith

end SteklovLean.Realization.Finite.StackOuter

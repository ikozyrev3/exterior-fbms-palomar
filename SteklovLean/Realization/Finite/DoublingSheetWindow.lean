module

public import SteklovLean.Realization.Finite.DoublingSheetPoint

@[expose] public section

/-!
# The sheets of a doubling under the window bounds

`window_doublingSetting` verifies `doublingSetting` for every finite doubling field in the window with a small
waist, and `doubling_sheet_window` is the estimate of the source at the sheet points with an explicit power of
`|log τ|`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale AnnulusGraph InitialError FieldChord
open FraserSargentProperEmbedding (HalfCylinder)
local notation "Plane" => ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- The logarithm of the waist dominates `1/d`. -/
theorem waist_log_lower {G d u : ℝ} (hg : 0 < G) (hd : 0 < d) (hu : u ≤ -G) :
    |Real.log (finiteDoublingWaistScale u d)| = -u/d ∧
      d⁻¹ ≤ |Real.log (finiteDoublingWaistScale u d)|/G := by
  have e : Real.log (finiteDoublingWaistScale u d) = u/d := Real.log_exp _
  have h : |Real.log (finiteDoublingWaistScale u d)| = -u/d := by
    rw [e,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),neg_div]
  refine ⟨h,?_⟩
  rw [h,le_div_iff₀ hg,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hd.le

/-- The waist is smaller than every power of `d` and of its logarithm. -/
theorem waist_power {G ε : ℝ} (hg : 0 < G) (hε : 0 < ε) (n k : ℕ) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      Real.sqrt τ*((d⁻¹+|Real.log τ|)^n*d⁻¹^k) ≤ ε := by
  let c := (2/G+2)^n*(2/G)^k
  have hc : 0 < c := by positivity
  have lim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n+k)).eventually_lt_const
    (show 0 < ε/c by positivity)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp lim
  have inv := tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  filter_upwards [self_mem_nhdsWithin,inv.eventually_ge_atTop (2*|Y|/G)] with d hd hY' u hu
  change 0 < d at hd
  intro τ
  obtain ⟨e₁,e₂⟩ := waist_log_lower hg hd hu
  change |Real.log τ| = _ at e₁
  change d⁻¹ ≤ |Real.log τ|/G at e₂
  set l := |Real.log τ| with hl
  let y := l/2
  have y0 : 0 ≤ y := by unfold y; positivity
  have root : Real.sqrt τ = Real.exp (-y) := by
    unfold τ finiteDoublingWaistScale
    rw [← Real.exp_half]
    congr 1
    unfold y
    rw [e₁]
    ring
  have b : d⁻¹ ≤ 2/G*y := by
    refine e₂.trans (le_of_eq ?_)
    unfold y
    ring
  have big : Y ≤ y := by
    have h := hY'.trans b
    have h' : 2*|Y|/G = 2/G*|Y| := by ring
    rw [h'] at h
    exact (le_abs_self Y).trans (le_of_mul_le_mul_left h (by positivity))
  have h₁ : (d⁻¹+l)^n ≤ ((2/G+2)*y)^n := by
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have : l = 2*y := by unfold y; ring
    linarith
  have h₂ : d⁻¹^k ≤ (2/G*y)^k := pow_le_pow_left₀ (by positivity) b k
  have h₃ := (hY y big).le
  rw [root]
  calc _ ≤ Real.exp (-y)*(((2/G+2)*y)^n*(2/G*y)^k) := by gcongr
    _ = c*(y^(n+k)*Real.exp (-y)) := by unfold c; rw [mul_pow,mul_pow,pow_add]; ring
    _ ≤ c*(ε/c) := mul_le_mul_of_nonneg_left h₃ hc.le
    _ = ε := by field_simp

/-- **The geometric facts about the sheets hold in the window.** -/
theorem window_doublingSetting {G L : ℝ} (hg : 0 < G) (hL : 0 < L) :
    ∃ ε κ : ℝ, 0 < ε ∧ 0 < κ ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V, mass A ≤ L →
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) →
      Real.sqrt τ ≤ ε → smallWindow d τ κ A → properCutPair τ d A →
      IsClosedEmbedding (verticalFamily A τ d) →
      ∀ P : U ⊕ V → Set ExteriorAmbient, (∀ e, IsClosed (P e)) →
        (Pairwise fun e f => Disjoint (P e) (P f)) →
        (∀ e, ∀ X ∈ retainedSheets A τ d, X ∈ P e →
          centreRadius A e X = 4*Real.sqrt τ ∧ ‖X-centrePoint A e‖ ≤ 16*Real.sqrt τ) →
        doublingSetting A τ d P := by
  obtain ⟨ε,κ,hε,hκ,shift⟩ := outer_sheet_shift
  obtain ⟨C,hC,jets⟩ := region_jets (I := U) (J := V) 0
  refine ⟨ε,κ,hε,hκ,?_⟩
  have pp : 0 < κ/(2*(C*L)) := by positivity
  filter_upwards [jets,baseAway_separated (U := U) (V := V) hg,waist_power hg pp 0 1,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d jets away pw hd hd1 u hu τ A hm hp top hs hw cut emb P pc pd con
  change 0 < d at hd
  let c := realizationCriticalParameter d
  have hc : c ∈ Ioo (0:ℝ) 1 := realizationCriticalParameter_mem_Ioo ⟨hd,by linarith⟩
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have hρ := Real.sqrt_pos.mpr ht
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have sep : ∀ q ∈ baseAway A (Real.sqrt τ), poleSeparated A τ q :=
    away u hu A fun i => (top (.inl i)).trans (by linarith)
  refine ⟨emb,pc,pd,con,?_,fun i => (cut i _ (baseAway_closed hc.1 hc.2 A _) sep).1,top⟩
  intro i q hq hqt
  refine shift hc.1 hc.2 hρ hs (doublingSheets τ d A i) q ?_
  have dbl : |doublingSheets τ d A i q| = |finiteDoublingField τ d A q| := by
    unfold doublingSheets
    split <;> simp
  rw [dbl]
  by_cases low : (q.1 : ℝ) ≤ realizationCriticalHeight d+2
  · exact hw q low (sep q hq)
  · push Not at low
    let x : Plane := (q.1,Real.Angle.toReal q.2)
    have hx : x ∈ upperHalf (Real.artanh c) := q.1.2
    have ex : cylinderPoint (Real.artanh c) x = q := by
      rw [cylinderPoint_eq hx]
      exact Prod.ext rfl (Real.Angle.coe_toReal q.2)
    have reg : x ∈ chordRegion A 1 := by
      refine ⟨hx,hqt,fun e => ?_⟩
      change 1 ≤ cylinderPoleChordSeparation (seamPole A e) (cylinderPoint (Real.artanh c) x)
      rw [ex]
      have h : |(q.1 : ℝ)-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e) q :=
        le_add_of_nonneg_right (norm_nonneg _)
      linarith [(abs_le.mp h).2,top e]
    obtain ⟨e₁,_,e₂⟩ := jets A hp 1 one_pos le_rfl x reg
    change _ = normalizedFiniteDoublingField d A (cylinderPoint (Real.artanh c) x) at e₁
    rw [norm_iteratedFDeriv_zero,e₁,ex,pow_zero,one_mul,Real.log_one,abs_zero,add_zero,Real.norm_eq_abs] at e₂
    have p₁ := pw u hu
    simp only [pow_zero,one_mul,pow_one] at p₁
    change Real.sqrt τ*d⁻¹ ≤ _ at p₁
    have e₃ : |normalizedFiniteDoublingField d A q| ≤ C*L*d⁻¹ := e₂.trans (by gcongr)
    change |τ*normalizedFiniteDoublingField d A q| ≤ _
    rw [abs_mul,abs_of_pos ht]
    have CL : 0 < C*L := by positivity
    have p₂ := mul_le_mul_of_nonneg_left p₁ CL.le
    have p₃ : C*L*(κ/(2*(C*L))) = κ/2 := by field_simp
    rw [p₃] at p₂
    have r : τ = Real.sqrt τ*Real.sqrt τ := (Real.mul_self_sqrt ht.le).symm
    calc τ*|normalizedFiniteDoublingField d A q| ≤ τ*(C*L*d⁻¹) := mul_le_mul_of_nonneg_left e₃ ht.le
      _ = (C*L*(Real.sqrt τ*d⁻¹))*Real.sqrt τ := by nth_rewrite 1 [r]; ring
      _ ≤ κ*Real.sqrt τ := mul_le_mul_of_nonneg_right (by linarith) hρ.le

/-- **The source of a doubling at the sheet points below the ends, outside the seams.** The bound is
`C |log τ|^23 τ²` with constants which do not depend on `d`. -/
theorem doubling_sheet_window {G L δ α : ℝ} (hg : 0 < G) (hL : 0 < L) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V, mass A ≤ L →
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) →
      ∀ {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ},
      doublingSetting A τ d P → nearCentres A τ d → doublingScale A τ d δ P s R →
      ∀ {ν : ExteriorAmbient → ExteriorAmbient} {H : ExteriorAmbient → ℝ},
        unitNormalOn (doublingSurface A τ d P) ν →
        (∀ X ∈ doublingSurface A τ d P, curvatureAt (doublingSurface A τ d P) (ν X) X (H X)) →
      ∀ i, ∀ q : HalfCylinder (Real.artanh c), doublingCleared A τ d i 2 (41/10) q →
        (q.1 : ℝ) ≤ realizationCriticalHeight d+2 →
        0 < R (outerSheet c (doublingSheets τ d A i) q) ∧
        sourceBoundAt (doublingSurface A τ d P) (R (outerSheet c (doublingSheets τ d A i) q)) α κ
          (C*|Real.log τ|^23*τ^2) (fun X => articleSectionTwoAuxiliaryAmbientOmega X*R X^2*H X)
          (outerSheet c (doublingSheets τ d A i) q) := by
  obtain ⟨κ,C,ε,hκ,hC,hε,main⟩ := doubling_sheet_point (U := U) (V := V) hδ hδ1 ha ha1 hL.le
  have pp : 0 < ε/(C+1) := by positivity
  refine ⟨κ,C*(1/G)^20*((C+1)*(1/G+1))^3,hκ,by positivity,?_⟩
  filter_upwards [main,waist_eventually_small hg hε,waist_power hg pp 1 10,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d main small pw hd hd1 u hu τ c A hm hp P s R set N hR ν H hν hH i q hq top
  change 0 < d at hd
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  have di : 1 ≤ d⁻¹ := (one_le_inv₀ hd).mpr (by linarith)
  have low : d⁻¹ ≤ |Real.log τ|/G := (waist_log_lower hg hd hu).2
  have l0 : 0 ≤ |Real.log τ| := abs_nonneg _
  let M := (C+1)*(d⁻¹+|Real.log τ|)
  have pw' : Real.sqrt τ*((d⁻¹+|Real.log τ|)^1*d⁻¹^10) ≤ ε/(C+1) := pw u hu
  have hM : Real.sqrt τ*M ≤ ε*d^10 := by
    have h := mul_le_mul_of_nonneg_left pw' (by positivity : 0 ≤ (C+1)*d^10)
    have e₁ : (C+1)*d^10*(ε/(C+1)) = ε*d^10 := by field_simp
    have e₂ : (C+1)*d^10*(Real.sqrt τ*((d⁻¹+|Real.log τ|)^1*d⁻¹^10)) = Real.sqrt τ*M := by
      unfold M; field_simp
    rwa [e₁,e₂] at h
  obtain ⟨R0,res⟩ := main A hp hm (M := M) ht (small u hu)
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hM set N hR hν hH i q hq top
  refine ⟨R0,res.mono R0 le_rfl ?_⟩
  have b₁ : d⁻¹^20 ≤ (|Real.log τ|/G)^20 := pow_le_pow_left₀ (by positivity) low 20
  have b₂ : M^3 ≤ ((C+1)*((1/G+1)*|Real.log τ|))^3 := by
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by linarith)) 3
    have : |Real.log τ|/G = 1/G*|Real.log τ| := by ring
    linarith
  calc C*d⁻¹^20*(τ^2*M^3) ≤
      C*(|Real.log τ|/G)^20*(τ^2*((C+1)*((1/G+1)*|Real.log τ|))^3) := by gcongr
    _ = _ := by ring

end SteklovLean.Realization.Finite.StackOuter

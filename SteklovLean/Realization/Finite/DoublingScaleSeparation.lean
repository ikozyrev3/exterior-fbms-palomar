module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import SteklovLean.Realization.Finite.ArticleDoublingScale
public import SteklovLean.Realization.Finite.FieldPatch

@[expose] public section

/-!
# The scale function and the distance to the poles in the coordinates `(t,θ)`

On every sheet of a doubling the scale `R` is at most `44 λ(t)` times the chord distance to each pole. Hence
half-balls of size `κ R/λ(t)` in `(t,θ)` stay away from the poles, also near the full centres where `λ` is
of order `d^{-10}`.
-/

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.BridgeScale
open FraserSargentProperEmbedding (HalfCylinder)
open StackOuter (radius_near neckScale_le_one)
variable {U V : Type} [Fintype U] [Fintype V]

/-- Upper bound for the ambient chord by the chord distance on the cylinder. -/
theorem pole_chord_upper {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hc2 : 1/2 ≤ c)
    (p q : HalfCylinder (Real.artanh c)) (h : cylinderPoleChordSeparation p q ≤ 1/4) :
    centreDistance p q ≤ 7*(annulusRadius c q.1*cylinderPoleChordSeparation p q) := by
  let s := cylinderPoleChordSeparation p q
  let A := angleChord ((q.2 : Real.Angle)-(p.2 : Real.Angle))
  let D := |(q.1 : ℝ)-p.1|
  have A0 : 0 ≤ A := norm_nonneg _
  have D0 : 0 ≤ D := abs_nonneg _
  have es : s = D+A := rfl
  have Ds : D ≤ s := by linarith
  have As : A ≤ s := by linarith
  have s0 : 0 ≤ s := by linarith
  have pq := annulusRadius_pos hc hc1 q.1
  have pp := annulusRadius_pos hc hc1 p.1
  have hD : D ≤ 1/4 := Ds.trans h
  have h₁ := radius_near hc hc1 (by linarith : D ≤ 1) (show |(p.1 : ℝ)-q.1| ≤ D by rw [abs_sub_comm])
  have h₂ := radius_near hc hc1 (by linarith : D ≤ 1) (show |(q.1 : ℝ)-p.1| ≤ D from le_rfl)
  have h₃ : annulusRadius c p.1 ≤ 3/2*annulusRadius c q.1 :=
    h₁.trans (mul_le_mul_of_nonneg_right (by linarith) pq.le)
  have dif : |annulusRadius c q.1-annulusRadius c p.1| ≤ 3*(annulusRadius c q.1*D) := by
    have k₁ := mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ 2*D)
    have k₂ : 0 ≤ annulusRadius c q.1*D := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have low : 1/2 ≤ annulusRadius c q.1 := hc2.trans (annulusRadius_ge_boundary_radius hc hc1 q.1.2)
  have n0 := (neckScale_pos hc hc1).le
  have n1 := neckScale_le_one hc hc1
  have e := ambient_chord_identity p q
  change centreDistance p q^2 = (annulusRadius c q.1-annulusRadius c p.1)^2+
    annulusRadius c p.1*annulusRadius c q.1*A^2+(neckScale c*((q.1 : ℝ)-p.1))^2 at e
  refine le_of_sq_le_sq ?_ (by positivity)
  change _ ≤ (7*(annulusRadius c q.1*s))^2
  rw [e]
  generalize annulusRadius c q.1 = l at *
  generalize annulusRadius c p.1 = m at *
  have ls : l*D ≤ l*s := mul_le_mul_of_nonneg_left Ds pq.le
  have lA : l*A ≤ l*s := mul_le_mul_of_nonneg_left As pq.le
  have b₁ : (l-m)^2 ≤ (3*(l*s))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (dif.trans (by linarith)) 2
  have b₂ : m*l*A^2 ≤ 3/2*(l*s)^2 := by
    have k₁ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ l*A^2)
    have k₂ := pow_le_pow_left₀ (by positivity) lA 2
    rw [mul_pow] at k₂
    linarith
  have b₃ : (neckScale c*((q.1 : ℝ)-p.1))^2 ≤ (2*(l*s))^2 := by
    rw [← sq_abs,abs_mul,abs_of_nonneg n0]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have k₁ : neckScale c*D ≤ D := mul_le_of_le_one_left D0 n1
    have k₂ : 1/2*s ≤ l*s := mul_le_mul_of_nonneg_right low s0
    change neckScale c*D ≤ _
    linarith
  have : 0 ≤ (l*s)^2 := sq_nonneg _
  linarith [show (3*(l*s))^2 = 9*(l*s)^2 by ring,show (2*(l*s))^2 = 4*(l*s)^2 by ring,
    show (7*(l*s))^2 = 49*(l*s)^2 by ring]

/-- **The scale on a sheet is controlled by the distance to every pole.** -/
theorem doublingScale_separation {c τ d δ : ℝ} {A : FiniteDoublingData c U V}
    {P : U ⊕ V → Set ExteriorAmbient} {s : U ⊕ V → ExteriorAmbient → ℝ} {R : ExteriorAmbient → ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hc2 : 1/2 ≤ c) (hn : 1/4 ≤ neckScale c) (hδ : 0 < δ) (hδ1 : 2*δ ≤ 1/8192)
    (ht : 0 < τ) (hτ : Real.sqrt τ ≤ δ) (N : nearCentres A τ d)
    (top : ∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) (hR : doublingScale A τ d δ P s R)
    (i : Fin 2) {q : HalfCylinder (Real.artanh c)} (hq : q ∈ verticalSheets A τ d i) (e : U ⊕ V) :
    R (outerSheet c (doublingSheets τ d A i) q) ≤
      44*(annulusRadius c q.1*cylinderPoleChordSeparation (seamPole A e) q) := by
  obtain ⟨_,_,H⟩ := hR
  obtain ⟨g₁,g₂,g₃,g₄⟩ := H i q hq
  let X := outerSheet c (doublingSheets τ d A i) q
  let σ := cylinderPoleChordSeparation (seamPole A e) q
  have σ0 : 0 ≤ σ := add_nonneg (abs_nonneg _) (norm_nonneg _)
  have low : 1/2 ≤ annulusRadius c q.1 := hc2.trans (annulusRadius_ge_boundary_radius hc hc1 q.1.2)
  -- within the ball of a centre the scale is at most five times the distance
  have ball (f) (h : ‖X-centrePoint A f‖ ≤ 2*δ) (hl : baseScale c (realizationCriticalHeight d) δ q.1 = δ) :
      R X ≤ 5*δ ∧ R X ≤ 5*‖X-centrePoint A f‖ := by
    rcases le_total ‖X-centrePoint A f‖ δ with h' | h'
    · have := (g₁ f h').2.2
      change R X ≤ _ at this
      constructor <;> linarith [norm_nonneg (X-centrePoint A f)]
    · have e₁ : R X = _ := g₄ f h
      rw [hl] at e₁
      obtain ⟨b₀,b₁⟩ := centreCut_mem δ (centrePoint A f) X
      have cr : centreRadius A f X ≤ 2*‖X-centrePoint A f‖ :=
        (N.radius hc hc1 hn ht hq f (h.trans hδ1)).2.2.1
      have k₁ := mul_le_mul_of_nonneg_left (cr.trans (by linarith : _ ≤ 4*δ)) b₀
      have k₂ := mul_le_mul_of_nonneg_right b₁ (by linarith : 0 ≤ 4*δ)
      have k₃ := mul_nonneg hδ.le b₀
      have : R X ≤ 5*δ := by
        rw [e₁]
        change δ*(1-centreCut δ (centrePoint A f) X)+centreCut δ (centrePoint A f) X*centreRadius A f X ≤ _
        linarith
      exact ⟨this,by linarith⟩
  have flat {x : ℝ} (hx : cylinderPoleChordSeparation (seamPole A e) q ≤ x) (hx1 : x ≤ 1/8) :
      baseScale c (realizationCriticalHeight d) δ q.1 = δ := by
    refine baseScale_low ?_
    have h₆ : |(q.1 : ℝ)-(seamPole A e).1| ≤ cylinderPoleChordSeparation (seamPole A e) q :=
      le_add_of_nonneg_right (norm_nonneg _)
    linarith [(abs_le.mp h₆).2,top e]
  have flat' (f) (h : ‖X-centrePoint A f‖ ≤ 2*δ) : baseScale c (realizationCriticalHeight d) δ q.1 = δ := by
    refine baseScale_low ?_
    have h4 := ((N i q hq f).1 (h.trans hδ1)).2.1
    have h5 := ambient_chord_lower hn (seamPole A f) q
    have h6 : |(q.1 : ℝ)-(seamPole A f).1| ≤ cylinderPoleChordSeparation (seamPole A f) q :=
      le_add_of_nonneg_right (norm_nonneg _)
    change dist _ _ ≤ _ at h4
    linarith [(abs_le.mp (h6.trans h5)).2,top f]
  change R X ≤ 44*(annulusRadius c q.1*σ)
  rcases le_total σ (1/8) with hσ | hσ
  · have hl := flat le_rfl hσ
    have D := pole_chord_upper hc hc1 hc2 (seamPole A e) q (hσ.trans (by norm_num))
    change centreDistance (seamPole A e) q ≤ 7*(annulusRadius c q.1*σ) at D
    have w : 0 ≤ annulusRadius c q.1*σ := by positivity
    by_cases h : ‖X-centrePoint A e‖ ≤ 2*δ
    · have h₁ := (ball e h hl).2
      have h₂ := ((N i q hq e).1 (h.trans hδ1)).2.2
      have h₃ : ‖X-centrePoint A e‖ ≤ ‖X-annulusCylinderPosition c q‖+centreDistance (seamPole A e) q := by
        have := norm_sub_le_norm_sub_add_norm_sub X (annulusCylinderPosition c q) (centrePoint A e)
        rwa [← dist_eq_norm (annulusCylinderPosition c q),dist_comm (annulusCylinderPosition c q)] at this
      change ‖X-annulusCylinderPosition c q‖ ≤ _ at h₂
      linarith
    · push Not at h
      have h₁ : R X ≤ 5*δ := by
        by_cases ex : ∃ f, ‖X-centrePoint A f‖ ≤ 2*δ
        · obtain ⟨f,hf⟩ := ex
          exact (ball f hf hl).1
        · push Not at ex
          have h₂ : R X = _ := g₂ fun f => (ex f).le
          rw [h₂,hl]
          linarith
      have h₂ : δ ≤ centreDistance (seamPole A e) q := by
        by_contra! hlt
        have h₃ := (N i q hq e).2 (by linarith)
        have h₄ := norm_sub_le_norm_sub_add_norm_sub X (annulusCylinderPosition c q) (centrePoint A e)
        rw [← dist_eq_norm (annulusCylinderPosition c q),dist_comm (annulusCylinderPosition c q)] at h₄
        change dist _ _ < _ at hlt
        change ‖X-annulusCylinderPosition c q‖ ≤ _ at h₃
        change _ ≤ _+dist (annulusCylinderPosition c (seamPole A e)) _ at h₄
        linarith
      linarith
  · have h₁ : R X ≤ 2*annulusRadius c q.1 := by
      by_cases ex : ∃ f, ‖X-centrePoint A f‖ ≤ 2*δ
      · obtain ⟨f,hf⟩ := ex
        have := (ball f hf (flat' f hf)).1
        linarith
      · push Not at ex
        have h₂ := (g₃ fun f => by linarith [ex f]).2
        change R X ≤ _ at h₂
        linarith
    have h₂ := mul_le_mul_of_nonneg_left hσ (by linarith : 0 ≤ annulusRadius c q.1)
    linarith

end SteklovLean.Realization.Finite.BridgeScale

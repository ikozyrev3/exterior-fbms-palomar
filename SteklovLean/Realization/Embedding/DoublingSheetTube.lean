module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Embedding.StackSheetTube
public import SteklovLean.Realization.Finite.DoublingEndPatch
public import SteklovLean.Realization.Finite.DoublingSheetWindow

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition on the outer sheets of the doublings, at chord distance at least `κ d¹⁰ √τ`
from the poles and up to infinity. The constant is `C |log τ|²¹/λ(t)`; powers of `d⁻¹` are bounded by powers
of `|log τ|`. -/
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
open SteklovLean.Realization.Finite.ForceBallField
open FraserSargentProperEmbedding (HalfCylinder)

private abbrev Plane := ℝ × ℝ
variable {U V : Type} [Fintype U] [Fintype V]

/-- The points at chord distance at least `ρ` from all poles, without a bound on the height. -/
def clearRegion {d : ℝ} (A : FiniteDoublingData (realizationCriticalParameter d) U V) (ρ : ℝ) : Set Plane :=
  {x | Real.artanh (realizationCriticalParameter d) ≤ x.1 ∧
    ∀ e, ρ ≤ cylinderPoleChordSeparation (seamPole A e)
      (cylinderPoint (Real.artanh (realizationCriticalParameter d)) x)}

theorem critical_le {d : ℝ} (hd : 0 < d) (hd1 : d < 1/2) : realizationCriticalParameter d ≤ 4/5 := by
  have h : realizationCriticalParameter d^2 = (1-d)/2 := by
    unfold realizationCriticalParameter
    rw [Real.sq_sqrt (by linarith : 0 ≤ (1-d)/2)]
  nlinarith

/-- The field and its derivatives everywhere away from the poles, in the unit `λ`. -/
theorem clear_jets (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A : FiniteDoublingData (realizationCriticalParameter d) U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ x ∈ clearRegion A ρ,
        StripJacobi.translated d A x = normalizedFiniteDoublingField d A
          (cylinderPoint (Real.artanh (realizationCriticalParameter d)) x) ∧
        ContDiffAt ℝ ∞ (StripJacobi.translated d A) x ∧
        ‖iteratedFDeriv ℝ n (StripJacobi.translated d A) x‖ ≤
          G*(d⁻¹+|Real.log ρ|)/ρ^n*annulusRadius (realizationCriticalParameter d) x.1 := by
  obtain ⟨C,hC,mid⟩ := region_jets (I := U) (J := V) n
  obtain ⟨M,hM,up⟩ := end_field_jets (U := U) (V := V) n hL
  obtain ⟨ε,_,hε,_,ends⟩ := doubling_end_estimate (U := U) (V := V) (δ := 0) (α := 1/2) one_pos
    (by norm_num) (by norm_num) hL
  refine ⟨4*(C*L)+16*M,by positivity,?_⟩
  filter_upwards [mid,up,ends,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d mid up ends hd hd1
  change 0 < d at hd
  intro A hp hm top ρ hρ hρ1 x hx
  let c := realizationCriticalParameter d
  let E := d⁻¹+|Real.log ρ|
  let r := annulusRadius c x.1
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hc1 : c ≤ 4/5 := critical_le hd hd1
  have x0 : 0 ≤ x.1 := (Real.artanh_nonneg (by linarith)).trans hx.1
  have di : 0 < d⁻¹ := inv_pos.mpr hd
  have hE : 0 < E := by positivity
  have r4 : 1 ≤ 4*r := by
    have h : 1/4*1 ≤ r := mul_le_mul (neckScale_window hc hc1) (Real.one_le_cosh _) zero_le_one
      ((by norm_num : (0:ℝ) ≤ 1/4).trans (neckScale_window hc hc1))
    linarith
  have hr : 0 < r := by linarith
  rcases le_total x.1 (realizationCriticalHeight d+3) with h | h
  · obtain ⟨e,s,b⟩ := mid A hp ρ hρ hρ1 x ⟨hx.1,h,hx.2⟩
    refine ⟨e,s,?_⟩
    change _ ≤ (4*(C*L)+16*M)*E/ρ^n*r
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    refine b.trans ?_
    have h₁ : C*mass A*E ≤ C*L*E := by gcongr
    have h₂ : C*L*E*1 ≤ C*L*E*(4*r) := mul_le_mul_of_nonneg_left r4 (by positivity)
    have h₃ : 0 ≤ 16*M*E*r := by positivity
    change C*mass A*E ≤ _
    linarith
  · obtain ⟨s,b⟩ := up A hp hm top x (by linarith)
    have e := (ends A hp hm top (ε*d) (by
      rw [abs_of_pos (by positivity),mul_assoc,mul_inv_cancel₀ hd.ne',mul_one])).1 x (by linarith)
    refine ⟨(mul_left_cancel₀ (show ε*d ≠ 0 by positivity) e).symm,s,b.trans ?_⟩
    change _ ≤ (4*(C*L)+16*M)*E/ρ^n*r
    have h₁ : 1+x.1 ≤ 16*r := height_le_radius hc hc1 x0 (by linarith)
    have pn : ρ^n ≤ 1 := pow_le_one₀ hρ.le hρ1
    have h₂ : d⁻¹ ≤ E := le_add_of_nonneg_right (abs_nonneg _)
    calc M/d*(1+x.1) ≤ M*E*(16*r) := by
          rw [div_eq_mul_inv]; gcongr
      _ ≤ (4*(C*L)+16*M)*E*r := by
          have : 0 ≤ 4*(C*L)*E*r := by positivity
          linarith
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hr.le
          exact le_div_self (by positivity) (by positivity) pn

/-- **The sheets of a doubling with the factor `a`.** -/
theorem clear_tube {L : ℝ} (hL : 0 < L) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0,
      let c := realizationCriticalParameter d
      ∀ A : FiniteDoublingData c U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) →
      ∀ a ρ : ℝ, 0 < ρ → ρ ≤ 1 → |a| *(d⁻¹+|Real.log ρ|) ≤ δ*ρ →
      ∀ {t₁ θ₁ : ℝ}, Real.artanh c ≤ t₁ → |θ₁| ≤ Real.pi → ∀ T : Set Plane, Convex ℝ T →
        T ⊆ ball (t₁,θ₁) δ → T ⊆ clearRegion A ρ →
        patchTube c (m*annulusRadius c t₁) (C*(1+|a| *(d⁻¹+|Real.log ρ|)/ρ^2)/annulusRadius c t₁)
          (a • StripJacobi.translated d A) T := by
  obtain ⟨δ,m,C,hδ,hm,hC,key⟩ := sheet_tube_smooth
  obtain ⟨G₀,hG₀,j₀⟩ := clear_jets (U := U) (V := V) 0 hL
  obtain ⟨G₁,hG₁,j₁⟩ := clear_jets (U := U) (V := V) 1 hL
  obtain ⟨G₂,hG₂,j₂⟩ := clear_jets (U := U) (V := V) 2 hL
  let G := 3*(G₀+G₁+G₂)+1
  have hG : 0 < G := by positivity
  refine ⟨min (min δ 1) (δ/(2*G)),m,C*(1+G),by positivity,hm,by positivity,?_⟩
  filter_upwards [j₀,j₁,j₂,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds] with d j₀ j₁ j₂ hd hd1
  change 0 < d at hd
  intro c A hp hm' top a ρ hρ hρ1 small t₁ θ₁ ht hθ T hT sub reg
  have hc : 1/2 ≤ c := realizationCriticalParameter_ge_half hd1.le
  have hc1 : c ≤ 4/5 := critical_le hd hd1
  let E := d⁻¹+|Real.log ρ|
  let r := annulusRadius c t₁
  have hr : 0 < r := annulusRadius_pos (by linarith) (by linarith) t₁
  have hE : 0 < E := by have := inv_pos.mpr hd; positivity
  have sm : |a| *E*(2*G) ≤ δ*ρ := by
    have h := small.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le)
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*G)
    refine h'.trans (le_of_eq ?_)
    field_simp
  -- the radius does not change much
  have rad (x) (hx : x ∈ T) : annulusRadius c x.1 ≤ 3*r := by
    have h := (mem_ball.mp (sub hx)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq] at h
    have h' := radius_near (c := c) (t := x.1) (h := t₁-x.1) (by linarith) (by linarith)
      (by rw [abs_sub_comm]; exact h.1.le)
    rw [add_sub_cancel] at h'
    change _ ≤ r at h'
    linarith
  have jet (n : ℕ) (g : ℝ) (hg : 0 < g) (hg' : g ≤ G₀+G₁+G₂) (x) (hx : x ∈ T)
      (h : ContDiffAt ℝ ∞ (StripJacobi.translated d A) x ∧
        ‖iteratedFDeriv ℝ n (StripJacobi.translated d A) x‖ ≤ g*E/ρ^n*annulusRadius c x.1) :
      ‖iteratedFDeriv ℝ n (a • StripJacobi.translated d A) x‖ ≤ G*(|a| *E)/ρ^n*r := by
    rw [iteratedFDeriv_const_smul_apply (h.1.of_le (by exact_mod_cast le_top)),norm_smul,Real.norm_eq_abs]
    have h₁ := h.2.trans (mul_le_mul_of_nonneg_left (rad x hx) (by positivity))
    refine (mul_le_mul_of_nonneg_left h₁ (abs_nonneg a)).trans ?_
    calc |a| *(g*E/ρ^n*(3*r)) = 3*g*(|a| *E)/ρ^n*r := by ring
      _ ≤ _ := by gcongr; unfold G; linarith
  have J₀ (x) (hx : x ∈ T) := (j₀ A hp hm' top ρ hρ hρ1 x (reg hx)).2
  have res := key hc hc1 ht hθ (f := a • StripJacobi.translated d A) (Λ := G*(|a| *E)/ρ^2) hT
    (by positivity) (sub.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))))
    (fun x hx => ((J₀ x hx).1.of_le (by simp)).const_smul a) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx => jet 2 G₂ hG₂ (by linarith) x hx (j₂ A hp hm' top ρ hρ hρ1 x (reg hx)).2)
  · obtain ⟨D,d₁,d₂⟩ := res
    refine ⟨D,d₁,fun x hx y hy => ⟨(d₂ x hx y hy).1,(d₂ x hx y hy).2.mono ?_⟩⟩
    change C*(1+G*(|a| *E)/ρ^2)/r ≤ C*(1+G)*(1+|a| *E/ρ^2)/r
    rw [mul_assoc C,mul_div_assoc G]
    have : 0 ≤ |a| *E/ρ^2 := by positivity
    gcongr
    linarith
  · have h := jet 0 G₀ hG₀ (by linarith) x hx (J₀ x hx)
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,div_one] at h
    refine h.trans_lt (mul_lt_mul_of_pos_right ?_ hr)
    have : δ*ρ ≤ δ := mul_le_of_le_one_right hδ.le hρ1
    linarith
  · refine (jet 1 G₁ hG₁ (by linarith) x hx (j₁ A hp hm' top ρ hρ hρ1 x (reg hx)).2).trans
      (mul_le_mul_of_nonneg_right ?_ hr.le)
    rw [pow_one,div_le_iff₀ hρ]
    have : 0 ≤ |a| *E*G := by positivity
    linarith

/-- The scale `w = κ d¹⁰ √τ` against the waist `τ`. -/
theorem doubling_scale {G κ ε : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let τ := finiteDoublingWaistScale u d
      let w := κ*d^10*Real.sqrt τ
      0 < w ∧ w ≤ 1 ∧ 1 ≤ |Real.log τ| ∧ τ*(d⁻¹+|Real.log w|) ≤ ε*w ∧
        τ*(d⁻¹+|Real.log w|)/w^2 ≤ (11/G+|Real.log κ|+1)/κ^2*(1/G)^20*|Real.log τ|^21 := by
  let K := 11/G+|Real.log κ|+1
  have hK : 0 < K := by positivity
  filter_upwards [waist_power hG (show 0 < ε*κ/(|Real.log κ|+11) by positivity) 1 10,
    waist_power hG (show 0 < min 1 (1/κ) by positivity) 0 0,self_mem_nhdsWithin,
    waist_eventually_small hG (show 0 < Real.exp (-1) by positivity),
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d p₁ p₀ hd sm hd1
  change 0 < d at hd
  intro u hu τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  let ρ := Real.sqrt τ
  let s := |Real.log τ|
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ^2 = τ := Real.sq_sqrt ht.le
  have low : d⁻¹ ≤ s/G := (waist_log_lower hG hd hu).2
  have p₀ : ρ*((d⁻¹+s)^0*d⁻¹^0) ≤ min 1 (1/κ) := p₀ u hu
  rw [pow_zero,pow_zero,mul_one,mul_one] at p₀
  have p₁ : ρ*((d⁻¹+s)^1*d⁻¹^10) ≤ ε*κ/(|Real.log κ|+11) := p₁ u hu
  rw [pow_one] at p₁
  have d1 : d^10 ≤ 1 := pow_le_one₀ hd.le (by linarith)
  have d10 : 0 < d^10 := by positivity
  let w := κ*d^10*ρ
  have w₀ : 0 < w := by positivity
  have δ1 : w ≤ 1 := by
    have h := p₀.trans (min_le_right _ _)
    rw [le_div_iff₀ hκ] at h
    have h' : κ*ρ*d^10 ≤ 1*1 := mul_le_mul (by rw [mul_comm]; exact h) d1 d10.le zero_le_one
    change κ*d^10*ρ ≤ 1
    linarith
  have lρ : |Real.log ρ| = s/2 := by
    change |Real.log (Real.sqrt τ)| = _
    rw [Real.log_sqrt ht.le,abs_div,abs_two]
  have s1 : 1 ≤ s := by
    have h : ρ ≤ Real.exp (-1) := sm u hu
    have h' := Real.log_le_log hρ h
    rw [Real.log_exp] at h'
    have := neg_abs_le (Real.log ρ)
    rw [lρ] at this
    linarith
  have di : 0 < d⁻¹ := inv_pos.mpr hd
  have ld : |Real.log d| ≤ d⁻¹ := by
    have h := Real.log_le_sub_one_of_pos di
    rw [Real.log_inv] at h
    rw [abs_of_nonpos (Real.log_nonpos hd.le (by linarith))]
    linarith
  have lg : |Real.log w| ≤ |Real.log κ|+10*d⁻¹+s := by
    change |Real.log (κ*d^10*ρ)| ≤ _
    rw [Real.log_mul (by positivity) hρ.ne',Real.log_mul hκ.ne' d10.ne',Real.log_pow]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (Real.log κ) (((10:ℕ):ℝ)*Real.log d)
    rw [abs_mul ((10:ℕ):ℝ),abs_of_nonneg (by positivity : (0:ℝ) ≤ ((10:ℕ):ℝ))] at this
    rw [lρ]
    push_cast at this ⊢
    linarith
  have lκ : |Real.log κ| ≤ |Real.log κ| * s := le_mul_of_one_le_right (abs_nonneg _) s1
  have hE : d⁻¹+|Real.log w| ≤ (|Real.log κ|+11)*(d⁻¹+s) := by
    have : 0 ≤ |Real.log κ| *d⁻¹ := by positivity
    linarith
  have hE' : d⁻¹+|Real.log w| ≤ K*s := by
    have : 11*(s/G) = 11/G*s := by ring
    unfold K; linarith
  have small : τ*(d⁻¹+|Real.log w|) ≤ ε*w := by
    have h₁ := mul_le_mul_of_nonneg_left hE ht.le
    have h₂ := mul_le_mul_of_nonneg_left p₁ (by positivity : 0 ≤ (|Real.log κ|+11)*ρ*d^10)
    have e₁ : (|Real.log κ|+11)*ρ*d^10*(ε*κ/(|Real.log κ|+11)) = ε*w := by
      change _ = ε*(κ*d^10*ρ); field_simp
    have e₂ : (|Real.log κ|+11)*ρ*d^10*(ρ*((d⁻¹+s)*d⁻¹^10)) = τ*((|Real.log κ|+11)*(d⁻¹+s)) := by
      rw [← ρ2]
      calc _ = ρ^2*((|Real.log κ|+11)*(d⁻¹+s))*(d*d⁻¹)^10 := by ring
        _ = _ := by rw [mul_inv_cancel₀ hd.ne',one_pow,mul_one]
    rw [e₁,e₂] at h₂
    exact h₁.trans h₂
  have e : τ*(d⁻¹+|Real.log w|)/w^2 ≤ K/κ^2*(1/G)^20*s^21 := by
    have e₁ : τ*(d⁻¹+|Real.log w|)/w^2 = (d⁻¹+|Real.log w|)*d⁻¹^20/κ^2 := by
      change _/(κ*d^10*ρ)^2 = _
      rw [mul_pow,ρ2]; field_simp
    have e₂ : d⁻¹^20 ≤ (s/G)^20 := pow_le_pow_left₀ di.le low 20
    rw [e₁]
    calc (d⁻¹+|Real.log w|)*d⁻¹^20/κ^2 ≤ K*s*(s/G)^20/κ^2 := by gcongr
      _ = _ := by ring
  exact ⟨w₀,δ1,s1,small,e⟩

/-- The outer sheets at the waist scale. Here `u` is the logarithmic waist parameter. The full poles lie at
the height where `λ` is comparable with `d⁻¹⁰`, so the distance `√τ` in space is a chord distance of order
`d¹⁰ √τ`; this is the reason for the factor `d^10` in the region. -/
theorem doubling_sheet_tube {G L κ : ℝ} (hG : 0 < G) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ δ m C : ℝ, 0 < δ ∧ 0 < m ∧ 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ u : ℝ, u ≤ -G →
      let c := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale u d
      ∀ A : FiniteDoublingData c U V,
      (∀ i, |((A.fullPole i).1.1 : ℝ)-realizationCriticalHeight d| ≤ 1) → mass A ≤ L →
      (∀ e, ((seamPole A e).1 : ℝ) ≤ realizationCriticalHeight d+1) → ∀ i : Fin 2,
      let f := sheetFactor τ i • StripJacobi.translated d A
      (∀ x ∈ clearRegion A (κ*d^10*Real.sqrt τ),
        outerSheet c (doublingSheets τ d A i) (cylinderPoint (Real.artanh c) x) = auxSheet c f x) ∧
      ∀ {t₁ θ₁ : ℝ}, Real.artanh c ≤ t₁ → |θ₁| ≤ Real.pi → ∀ T : Set Plane, Convex ℝ T →
        T ⊆ ball (t₁,θ₁) δ → T ⊆ clearRegion A (κ*d^10*Real.sqrt τ) →
        patchTube c (m*annulusRadius c t₁) (C*|Real.log τ|^21/annulusRadius c t₁) f T := by
  obtain ⟨δ,m,C,hδ,hm,hC,key⟩ := clear_tube (U := U) (V := V) hL
  obtain ⟨_,_,jets⟩ := clear_jets (U := U) (V := V) 0 hL
  let K := 11/G+|Real.log κ|+1
  have hK : 0 < K := by positivity
  refine ⟨δ,m,C*(1+K/κ^2*(1/G)^20),hδ,hm,by positivity,?_⟩
  filter_upwards [key,jets,doubling_scale hG hκ hδ,self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds]
    with d key jets scale hd hd1
  change 0 < d at hd
  intro u hu c τ A hp hm' top i f
  have ht : 0 < τ := finiteDoublingWaistScale_pos u d
  let s := |Real.log τ|
  obtain ⟨w₀,δ1,s1,small,e⟩ := scale u hu
  let w := κ*d^10*Real.sqrt τ
  have fa : |sheetFactor τ i| = τ := sheetFactor_abs ht.le i
  refine ⟨fun x hx => ?_,fun {t₁ θ₁} ht₁ hθ T hT sub reg => ?_⟩
  · refine outerSheet_lift _ _ hx.1 ?_
    rw [doublingSheets_factor]
    exact congrArg (sheetFactor τ i*·) (jets A hp hm' top w w₀ δ1 x hx).1.symm
  · obtain ⟨D,d₁,d₂⟩ := key A hp hm' top (sheetFactor τ i) w w₀ δ1 (by rw [fa]; exact small) ht₁ hθ T hT sub reg
    refine ⟨D,d₁,fun x hx y hy => ⟨(d₂ x hx y hy).1,(d₂ x hx y hy).2.mono ?_⟩⟩
    have hr : 0 < annulusRadius c t₁ := annulusRadius_pos
      (by linarith [realizationCriticalParameter_ge_half hd1.le]) (by linarith [critical_le hd hd1]) t₁
    rw [fa]
    have s3 : 1 ≤ s^21 := one_le_pow₀ s1
    refine div_le_div_of_nonneg_right ?_ hr.le
    rw [mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    change _ ≤ (1+K/κ^2*(1/G)^20)*s^21
    linarith

end SteklovLean.Realization.Embedding

module

public import SteklovLean.Realization.Analytic.DoublingFamily
public import SteklovLean.Realization.Analytic.MatchingActual
public import SteklovLean.Realization.Analytic.NeckConormal
public import SteklovLean.Realization.Analytic.NeckPiece
public import SteklovLean.Realization.Finite.InitialBridgeData

@[expose] public section

/-! **prop:operator, the necks of the actual constructions up to the cut.** The graphs in `neckPiece` are the interpolations of the pregluing, on `√τ/2 ≤ r ≤ 3 √τ`. Hence the comparison
of the whole neck with the reference neck holds for the bridges of the doubling and of the stacking. -/
noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature
open SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.BridgeTail SteklovLean.Realization.Finite.InitialError
open SteklovLean.Realization.Finite.AnnulusGraph SteklovLean.Realization.Finite.ForceBallField
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- The interpolation of the pregluing at a half centre, on `√τ/2 ≤ r ≤ 3 √τ`. -/
theorem half_interpolant_eq {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α N r₀ : ℝ} (hK : 1 ≤ N) (hr₀ : 0 < r₀) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c k t η : ℝ) (B : ℝ → ℝ → ℝ) (B' : ℝ × ℝ → ℝ) (v F : ℂ → ℝ), 0 < a → a ≤ N * τ → |0| + |c| ≤ N * a →
      EqOn (uncurry B) B' (closedBall 0 (4 * Real.sqrt τ)) → MiddleGraph true α N r₀ k t η B' → ∀ sign : ℝ, |sign| = 1 → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      IsBridgeTail true χ (Real.sqrt τ) a k 0 c sign B' F → IsBridgeTail true χ (Real.sqrt τ / 2) a k 0 c sign B' F →
      ∀ x : ℂ, Real.sqrt τ / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ → 0 < x.re →
        interpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient B) c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im) =
          physicalPregluingBlend (Real.sqrt τ) (2 * Real.sqrt τ) F (fun x => pull B' x + sign * v x) x := by
  have K0 : 0 < N := by linarith
  have N0 := K0
  have n1 := hK
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have small (e : ℝ) (h : 0 < e) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < e := hlim.eventually (gt_mem_nhds h)
  filter_upwards [self_mem_nhdsWithin, small (1 / (N * (56 + 3 * N))) (by positivity), small (1 / (2 * N * (Real.cosh 1 + 1))) (by positivity),
    small (1 / (24 * N ^ 2)) (by positivity), small 1 one_pos] with τ ht h₃ h₄ h₅ h₆
  intro a c k t η B B' v F hp haτ hc' eB mid sign hsg outer tail tail2 x hl hx3 hre
  let ρ := Real.sqrt τ
  change 0 < τ at ht
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  change ρ < _ at h₃; change ρ < _ at h₄; change ρ < _ at h₅; change ρ < 1 at h₆
  change ρ / 2 ≤ ‖x‖ at hl; change ‖x‖ ≤ 3 * ρ at hx3
  have hx4 : ‖x‖ ≤ 4 * ρ := by linarith
  have hxpos : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  have hk : |k| ≤ N := (mid.coeff hr₀).1
  have aN : a ≤ N * τ := haτ
  have aρ : a ≤ N * ρ := aN.trans (mul_le_mul_of_nonneg_left (by nlinarith) N0.le)
  let G := fun x : ℂ => pull B' x + sign * v x
  have ek := traceFree_eq (by positivity) eB mid
  have T := (le_total ρ ‖x‖).elim (fun h => tail x ⟨⟨h, hx4⟩, hre.le⟩) (fun h => tail2 x ⟨⟨hl, by linarith⟩, hre.le⟩)
  have hφ : |x.arg| ≤ Real.pi/2 := Complex.abs_arg_le_pi_div_two_iff.mpr hre.le
  have eray : ((x.re,x.im) : ℝ × ℝ) = ray x.arg ‖x‖ := by
    unfold ray
    rw [Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by rw [eray]; exact ray_square _ _
  -- numerical conditions
  have ak : a*(14+3*|k|/4) ≤ 1/4 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₃
    have : a*(14+3*|k|/4) ≤ N*ρ*(14+3*N/4) := by gcongr
    nlinarith
  have ac : |c| ≤ 1/24 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₅
    rw [abs_zero,zero_add] at hc'
    have : N*a ≤ N*(N*ρ) := mul_le_mul_of_nonneg_left aρ N0.le
    nlinarith
  have ar : a*(Real.cosh 1+1) ≤ ρ/2 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₄
    calc a*(Real.cosh 1+1) ≤ N*τ*(Real.cosh 1+1) := by gcongr
      _ = ρ*(ρ*(2*N*(Real.cosh 1+1)))/2 := by rw [← ρ2]; ring
      _ ≤ ρ*1/2 := by gcongr
      _ = ρ/2 := by ring
  -- the actual tail is the tail of the smooth middle graph
  have etail : tailHeight χ a k c sign B (x.re,x.im) = F x := by
    obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := T
    obtain ⟨u₁,u₂,_⟩ := tailParam_spec hc he hs hn hm hp ak ac (ar.trans hl) hsg hφ
    have eσ : tailParam χ a k c sign ‖x‖ x.arg = σ := s₃ _ (by linarith) u₂
    have ang : articlePregluingHalfAngle (x.re,x.im) = x.arg := by
      rw [eray]; exact ray_half_angle (hxpos) hφ
    have dev := (abs_le.mp (forced_deviation hc he hs hn hm hp ak ac σ hφ)).1
    have s₂' : forcedFactor χ a k c σ x.arg = ‖x‖ := s₂
    rw [s₂'] at dev
    have co : 0 < a*Real.cosh σ := mul_pos hp (Real.cosh_pos _)
    have aρ' : a ≤ ρ := ((le_mul_of_one_le_right hp.le (by linarith [Real.cosh_pos 1])).trans ar).trans (by linarith)
    have mem : ((a*Real.cosh σ*Real.cos x.arg,a*Real.cosh σ*Real.sin x.arg) : ℝ × ℝ) ∈
        closedBall (0:ℝ × ℝ) (4*ρ) := by
      rw [mem_closedBall_zero_iff,Prod.norm_def]
      refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs,abs_mul,abs_of_pos co]
      · exact (mul_le_of_le_one_right co.le (Real.abs_cos_le_one _)).trans (by linarith)
      · exact (mul_le_of_le_one_right co.le (Real.abs_sin_le_one _)).trans (by linarith)
    have eb := eB mem
    change B _ _ = _ at eb
    unfold tailHeight
    simp only [ang,esq,Real.sqrt_sq (norm_nonneg x),eσ]
    rw [← s₄]
    change (articleHalfBridgeRaw a k B σ x.arg+forceVector χ a 0 c σ x.arg) 2 =
      (articleHalfBridgeRaw a k (fun u v => B' (u,v)) σ x.arg+forceVector χ a 0 c σ x.arg) 2
    rw [PiLp.add_apply,PiLp.add_apply,articleHalfBridgeRaw_coord2,articleHalfBridgeRaw_coord2,eb]
  have eplate : articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re,x.im) = G x := by
    have : ((x.re,x.im) : ℝ × ℝ) ∈ closedBall (0:ℝ × ℝ) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx4
    unfold articlePregluingPlateauGraph
    rw [eB this]
    rfl
  have three : interpolant χ a k c ρ B (gapPlane v) outer sign (x.re,x.im) =
      articlePregluingGraphBlend ρ (2*ρ) (tailHeight χ a k c sign B)
        (articlePregluingPlateauGraph sign (uncurry B) (gapPlane v)) (x.re,x.im) := by
    have h : articlePregluingOuterInterpolation ρ
        (articlePregluingPlateauGraph sign (uncurry B) (gapPlane v)) (outer sign) (x.re,x.im) =
        articlePregluingPlateauGraph sign (uncurry B) (gapPlane v) (x.re,x.im) := by
      refine articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ ?_
      rw [esq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx3 2
    unfold interpolant articlePregluingThreeStageInterpolation
    simp only [articlePregluingGraphBlend] at h ⊢
    rw [h]
  change interpolant χ a _ c ρ B (gapPlane v) outer sign (x.re, x.im) = _
  rw [ek,three,physicalPregluingBlend_eq]
  simp only [articlePregluingGraphBlend]
  rw [etail,eplate]

/-- The interpolation of the pregluing at a full centre, on `√τ/2 ≤ r ≤ 3 √τ`. -/
theorem full_interpolant_eq {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {α N r₀ : ℝ} (hK : 1 ≤ N) (hr₀ : 0 < r₀) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a b c k t η : ℝ) (B gap B' : ℝ × ℝ → ℝ) (F : ℂ → ℝ), 0 < a → a ≤ N * τ → |b| + |c| ≤ N * a →
      EqOn B B' (closedBall 0 (4 * Real.sqrt τ)) → MiddleGraph false α N r₀ k t η B' → ∀ sign : ℝ, |sign| = 1 → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      IsBridgeTail false χ (Real.sqrt τ) a k b c sign B' F → IsBridgeTail false χ (Real.sqrt τ / 2) a k b c sign B' F →
      ∀ x : ℂ, Real.sqrt τ / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt τ →
        fullInterpolant χ a (articleBridgeMiddleGraphTraceFreeCoefficient (curry B)) b c (Real.sqrt τ) (curry B) gap outer sign (x.re, x.im) =
          physicalPregluingBlend (Real.sqrt τ) (2 * Real.sqrt τ) F (fun x => pull B' x + sign * pull gap x) x := by
  have K0 : 0 < N := by linarith
  have N0 := K0
  have n1 := hK
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have small (e : ℝ) (h : 0 < e) : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.sqrt t < e := hlim.eventually (gt_mem_nhds h)
  filter_upwards [self_mem_nhdsWithin, small (1 / (N * (56 + 3 * N))) (by positivity), small (1 / (2 * N * (Real.cosh 1 + 1))) (by positivity),
    small (1 / (24 * N ^ 2)) (by positivity), small 1 one_pos] with τ ht h₃ h₄ h₅ h₆
  intro a b c k t η B gap B' F hp haτ hc' eB mid sign hsg outer tail tail2 x hl hx3
  let ρ := Real.sqrt τ
  change 0 < τ at ht
  have hρ : 0 < ρ := Real.sqrt_pos.mpr ht
  have ρ2 : ρ * ρ = τ := Real.mul_self_sqrt ht.le
  change ρ < _ at h₃; change ρ < _ at h₄; change ρ < _ at h₅; change ρ < 1 at h₆
  change ρ / 2 ≤ ‖x‖ at hl; change ‖x‖ ≤ 3 * ρ at hx3
  have hx4 : ‖x‖ ≤ 4 * ρ := by linarith
  have hxpos : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  have hk : |k| ≤ N := (mid.coeff hr₀).1
  have aN : a ≤ N * τ := haτ
  have aρ : a ≤ N * ρ := aN.trans (mul_le_mul_of_nonneg_left (by nlinarith) N0.le)
  let G := fun x : ℂ => pull B' x + sign * (pull gap) x
  have ek := traceFree_eq (B := curry B) (by positivity) eB mid
  have T := (le_total ρ ‖x‖).elim (fun h => tail x ⟨h, hx4⟩) (fun h => tail2 x ⟨hl, by linarith⟩)
  have esq : articlePregluingRadiusSq (x.re,x.im) = ‖x‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [articlePregluingRadiusSq,sq]
  -- numerical conditions
  have ak : a*(14+3*|k|/4) ≤ 1/4 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₃
    have : a*(14+3*|k|/4) ≤ N*ρ*(14+3*N/4) := by gcongr
    nlinarith
  have ac : |b|+|c| ≤ 1/24 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₅
    have : N*a ≤ N*(N*ρ) := mul_le_mul_of_nonneg_left aρ N0.le
    nlinarith
  have ar : a*(Real.cosh 1+1) ≤ ρ/2 := by
    have h := (lt_div_iff₀ (by positivity)).mp h₄
    calc a*(Real.cosh 1+1) ≤ N*τ*(Real.cosh 1+1) := by gcongr
      _ = ρ*(ρ*(2*N*(Real.cosh 1+1)))/2 := by rw [← ρ2]; ring
      _ ≤ ρ*1/2 := by gcongr
      _ = ρ/2 := by ring
  -- the actual tail is the tail of the smooth middle graph
  have etail : fullTailHeight χ a k b c sign (curry B) (x.re,x.im) = F x := by
    obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := T
    obtain ⟨u₁,u₂,_⟩ := fullCut_spec hc he hs hn hm hp ak ac (ar.trans hl) hsg (x.arg : Real.Angle)
    rw [fullRadius_coe] at u₂
    have eσ : fullCut χ a k b c sign ‖x‖ (x.arg : Real.Angle) = σ := s₃ _ (by linarith) u₂
    have dev := (abs_le.mp (full_radius_error hc he hs hn hm hp ak ac σ (x.arg : Real.Angle))).1
    rw [fullRadius_coe,s₂] at dev
    have co : 0 < a*Real.cosh σ := mul_pos hp (Real.cosh_pos _)
    have aρ' : a ≤ ρ := ((le_mul_of_one_le_right hp.le (by linarith [Real.cosh_pos 1])).trans ar).trans (by linarith)
    have mem : ((a*Real.cosh σ*Real.cos x.arg,a*Real.cosh σ*Real.sin x.arg) : ℝ × ℝ) ∈
        closedBall (0:ℝ × ℝ) (4*ρ) := by
      rw [mem_closedBall_zero_iff,Prod.norm_def]
      refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs,abs_mul,abs_of_pos co]
      · exact (mul_le_of_le_one_right co.le (Real.abs_cos_le_one _)).trans (by linarith)
      · exact (mul_le_of_le_one_right co.le (Real.abs_sin_le_one _)).trans (by linarith)
    unfold fullTailHeight
    have ang : fullAngle (x.re,x.im) = (x.arg : Real.Angle) := rfl
    rw [ang,esq,Real.sqrt_sq (norm_nonneg x),eσ,← s₄,fullPoint_raw,
      rawPoint_congr (B := curry B) (C := fun u v => B' (u,v)) (eB mem)]
  have eplate : articlePregluingPlateauGraph sign (uncurry (curry B)) gap (x.re,x.im) = G x := by
    have : ((x.re,x.im) : ℝ × ℝ) ∈ closedBall (0:ℝ × ℝ) (4*ρ) := by
      rw [mem_closedBall_zero_iff]; exact (sup_le x).trans hx4
    unfold articlePregluingPlateauGraph
    rw [uncurry_curry,eB this]
    rfl
  have three : fullInterpolant χ a k b c ρ (curry B) gap outer sign (x.re,x.im) =
      articlePregluingGraphBlend ρ (2*ρ) (fullTailHeight χ a k b c sign (curry B))
        (articlePregluingPlateauGraph sign (uncurry (curry B)) gap) (x.re,x.im) := by
    have h : articlePregluingOuterInterpolation ρ
        (articlePregluingPlateauGraph sign (uncurry (curry B)) gap) (outer sign) (x.re,x.im) =
        articlePregluingPlateauGraph sign (uncurry (curry B)) gap (x.re,x.im) := by
      refine articlePregluingGraphBlend_eq_inner (by positivity) (by linarith) _ _ _ ?_
      rw [esq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx3 2
    unfold fullInterpolant articlePregluingThreeStageInterpolation
    simp only [articlePregluingGraphBlend] at h ⊢
    rw [h]
  change fullInterpolant χ a _ b c ρ (curry B) gap outer sign (x.re, x.im) = _
  rw [ek,three,physicalPregluingBlend_eq]
  simp only [articlePregluingGraphBlend]
  rw [etail,eplate]

/-- **The comparison of one whole neck with the reference neck.** The neck `|σ| ≤ S` is parametrized by `neckPiece`, with the graphs `I (±1)` over the ring on its two sides. On every
open convex part of a unit patch over `|σ| < S + 1/8` it is an immersion, and `𝔯² Ω J Ω⁻¹` differs from `L_cat` by `C 𝔯` from `C^{2,α}` to `C^{0,α}`, for every placement with the
centre at distance at least `1` from the origin. On every cut `{σ = v₀}` of the patch, in particular at the ends `v₀ = ±S`, the auxiliary conormal derivative `Ω⁻¹ ∂_η`, multiplied by the
constant `Ω(centre) a cosh v₀`, differs from `∂_σ` by `C 𝔯` from `C^{2,α}` to `C^{1,α}` of the cut. -/
def NeckPieceComparison (half : Bool) (χ ψ : ℝ → ℝ) (S a k b c α ρ C : ℝ) (B : ℝ × ℝ → ℝ) (I : ℝ → ℂ → ℝ) : Prop :=
  let Y := neckPiece half χ ψ S a k b c B I
  ∀ (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)), |x₀.2| ≤ 4 → IsOpen D → Convex ℝ D → D ⊆ ball x₀ 1 → a * Real.cosh x₀.1 ≤ 16 * ρ →
    (∀ x ∈ D, |x.1| < S + 1 / 8 ∧ (half = true → |x.2| < Real.pi / 2)) →
    ∀ (N : ℝ) (u : Fin 6 → ℝ × ℝ → ℝ), 0 ≤ N → (∀ m, HB D (hd α) N (u m)) →
    ∀ (P : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), 1 ≤ ‖P + Q (bridgeCentre half)‖ →
      let w := scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (P + Q (Y q))
      (∀ k, IsJet D (jetOf Y k)) ∧ IsJet D w ∧ (∀ q ∈ D, 0 < gdet (entries (jetOf Y) w q)) ∧
      (HB D (hd α) (C * (a * Real.cosh x₀.1) * N) fun q =>
        catOperator q.1 (fun m => u m q) - (a * Real.cosh q.1) ^ 2 * conjJacobi (entries (jetOf Y) w q) fun m => u m q) ∧
      (IsJet D u → ∀ v₀ : ℝ, HB1 {t | (v₀, t) ∈ D} α (C * (a * Real.cosh x₀.1) * N) fun t =>
        u 1 (v₀, t) - a * Real.cosh v₀ * (articleAuxiliaryRadialOmegaAmbient (P + Q (bridgeCentre half)) / articleAuxiliaryRadialOmegaAmbient (P + Q (Y (v₀, t))) *
          conormal (entries (jetOf Y) w (v₀, t)) fun m => u m (v₀, t))) ∧
      ∀ q ∈ D, ‖Y q - bridgeCentre half‖ ≤ C * (a * Real.cosh x₀.1)

/-- The catenoid at a point near `x₀` has the size `a cosh σ₀`. -/
theorem catenoid_size {a : ℝ} (ha : 0 < a) {x x₀ : ℝ × ℝ} (h : x ∈ ball x₀ 1) : ‖a • cat x.1 x.2‖ ≤ 6 * (a * Real.cosh x₀.1) := by
  have c := Real.cosh_pos x.1
  have h1 : |x.1| ≤ Real.cosh x.1 := by
    rw [← Real.cosh_abs]
    exact (Real.self_le_sinh_iff.mpr (abs_nonneg _)).trans (Real.sinh_lt_cosh _).le
  have h2 : ‖cat x.1 x.2‖ ≤ 2 * Real.cosh x.1 := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have e : ∑ i, ‖cat x.1 x.2 i‖ ^ 2 = Real.cosh x.1 ^ 2 + x.1 ^ 2 := by
      simp [Fin.sum_univ_three, cat, vec]
      linear_combination Real.cosh x.1 ^ 2 * Real.sin_sq_add_cos_sq x.2
    rw [e]
    have h3 : x.1 ^ 2 ≤ Real.cosh x.1 ^ 2 := by
      rw [← sq_abs x.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  have h4 : Real.cosh x.1 ≤ 3 * Real.cosh x₀.1 := cosh_le_three ((le_max_left _ _).trans (le_of_lt (mem_ball.mp h)))
  rw [norm_smul, Real.norm_of_nonneg ha.le]
  calc a * ‖cat x.1 x.2‖ ≤ a * (2 * (3 * Real.cosh x₀.1)) := mul_le_mul_of_nonneg_left (h2.trans (by linarith)) ha.le
    _ = _ := by ring

theorem NeckPieceComparison.mono {half : Bool} {χ ψ : ℝ → ℝ} {S a k b c α ρ C C' : ℝ} {B : ℝ × ℝ → ℝ} {I : ℝ → ℂ → ℝ} (hp : 0 < a) (h : C ≤ C')
    (m : NeckPieceComparison half χ ψ S a k b c α ρ C B I) : NeckPieceComparison half χ ψ S a k b c α ρ C' B I := fun x₀ D h1 h2 h3 h4 h5 h6 N u h7 h8 P Q h9 => by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m x₀ D h1 h2 h3 h4 h5 h6 N u h7 h8 P Q h9
  have := Real.cosh_pos x₀.1
  exact ⟨m1, m2, m3, m4.mono (hd_nonneg α) (by gcongr), fun ju v₀ => (m5 ju v₀).mono' (by gcongr), fun q hq => (m6 q hq).trans (by gcongr)⟩

/-- The comparison for a middle graph `B` that agrees with a smooth one on the matching disk, and for graphs `I` that agree with the interpolation on `√τ/2 ≤ r ≤ 3 √τ`. -/
theorem neck_piece_actual {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x)
    (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {α K r₀ : ℝ} (hK : 1 ≤ K) (hr₀ : 0 < r₀) (half : Bool) (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (a b c k s η S : ℝ) (B B' : ℝ × ℝ → ℝ) (v : ℂ → ℝ) (I : ℝ → ℂ → ℝ), 0 < a → a ≤ K * t → |b| + |c| ≤ K * a →
      EqOn B B' (closedBall 0 (4 * Real.sqrt t)) → MiddleGraph half α K r₀ k s η B' →
      MemScaledHolder (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) →
      scaledHolderNorm (matchingRing half (Real.sqrt t)) 4 α (Real.sqrt t)
        (fun x => v x - (articleCatenoidLogTail a ‖x‖ + sphericalTail half a x + (b * x.re + c * x.im))) ≤ K * (a * |Real.log t| ^ 2 * t) →
      (∀ sign : ℝ, |sign| = 1 → ∀ F : ℂ → ℝ, IsBridgeTail half χ (Real.sqrt t) a k b c sign B' F → IsBridgeTail half χ (Real.sqrt t / 2) a k b c sign B' F →
        ∀ x : ℂ, Real.sqrt t / 2 ≤ ‖x‖ → ‖x‖ ≤ 3 * Real.sqrt t → (half = true → 0 < x.re) →
          I sign x = physicalPregluingBlend (Real.sqrt t) (2 * Real.sqrt t) F (fun x => pull B' x + sign * v x) x) →
      0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt t → NeckPieceComparison half χ ψ S a k b c α (Real.sqrt t) C B I := by
  obtain ⟨C₁, hC₁, close⟩ := neck_piece_close hc he hs hn hm hψ h0 h1 hM hK hr₀ half ha ha1
  obtain ⟨ε₁, C₂, hε₁, hC₂, main⟩ := near_catenoid_omega hC₁
  obtain ⟨ε₂, C₃, hε₂, hC₃, trace⟩ := near_catenoid_aux hC₁
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  refine ⟨C₂ + C₃ + C₁ + 6, by positivity, ?_⟩
  have hlim : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  filter_upwards [close, self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (show 0 < min (min (ε / 16) (1 / 16)) (1 / (2 * K)) by positivity))] with t close ht small
  intro a b c k s η S B B' v I hp hat hbc eB mid mQ nQ hI hS hcut
  change 0 < t at ht
  obtain ⟨sm1, sm2⟩ := lt_min_iff.mp small
  obtain ⟨sm1, sm3⟩ := lt_min_iff.mp sm1
  obtain ⟨F, tail, bd⟩ := close a b c k s η S B' v hp hat hbc mid mQ nQ hS hcut
  have hR : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have R2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have S1 : 1 ≤ S := by
    by_contra q
    have q1 : Real.cosh S ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS, abs_one]; linarith)
    have q2 : Real.cosh 1 ≤ 2 := by
      have e := Real.exp_one_lt_d9
      have e' : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      rw [Real.cosh_eq]; linarith
    have q3 : a * Real.cosh S ≤ K * t * 2 := mul_le_mul hat (q1.trans q2) (Real.cosh_pos _).le (by positivity)
    rw [lt_div_iff₀ (by positivity)] at sm2
    rw [hcut, ← R2] at q3
    nlinarith
  delta NeckPieceComparison
  intro Y x₀ D hx₀ hD hDc hDb hρ hDR N u hN hu P Q hP
  obtain ⟨b1, b2⟩ := bd x₀ D hx₀ hD hDb hDR
  have ch := Real.cosh_pos x₀.1
  have hε' : a * Real.cosh x₀.1 ≤ ε := hρ.trans (by linarith)
  suffices m : C3Bound D (C₁ * (a * Real.cosh x₀.1)) fun x => (a * Real.cosh x₀.1)⁻¹ • (Y x - (bridgeCentre half + a • cat x.1 x.2)) by
    obtain ⟨m1, m2, m3, m4⟩ := main α a N x₀ D _ Y u hD hDc hDb ha.le ha1.le hp hx₀ (hε'.trans (min_le_left _ _)) hN m hu P Q hP
    refine ⟨m1, m2, m3, m4.mono (hd_nonneg α) (by gcongr; linarith), fun ju v₀ =>
      (trace α a N x₀ D _ Y u hD hDc hDb ha.le ha1.le hp hx₀ (hε'.trans (min_le_right _ _)) hN m hu ju P Q hP v₀).mono' (by gcongr; linarith), fun q hq => ?_⟩
    have p0 : 0 < a * Real.cosh x₀.1 := mul_pos hp ch
    have n1 := m.bound 0 (by norm_num) q hq
    rw [norm_iteratedFDeriv_zero] at n1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg p0.le, inv_mul_le_iff₀ p0] at n1
    have n2 := catenoid_size hp (hDb hq)
    have n3 : Y q - bridgeCentre half = (Y q - (bridgeCentre half + a • cat q.1 q.2)) + a • cat q.1 q.2 := by abel
    have n4 : a * Real.cosh x₀.1 * (C₁ * (a * Real.cosh x₀.1)) ≤ 1 * (C₁ * (a * Real.cosh x₀.1)) := mul_le_mul_of_nonneg_right (hρ.trans (by linarith)) (by positivity)
    rw [n3]
    refine (norm_add_le _ _).trans ((add_le_add (n1.trans n4) n2).trans ?_)
    nlinarith [mul_nonneg hC₂ p0.le, mul_nonneg hC₃ p0.le]
  refine b1.congr hD fun x hx => ?_
  congr 2
  by_cases q : |x.1| ≤ S - 1
  · simp only [Y, neckPiece, ite_eq_left q]
    have h4 : a * Real.cosh x.1 ≤ 4 * Real.sqrt t := by
      have := mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.mpr (by rw [abs_of_pos hS]; linarith : |x.1| ≤ |S|)) hp.le
      linarith
    have h5 := rawPoint_congr' half (k := k) x (eB (mem_closedBall_zero_iff.mpr ((InitialError.foot_norm hp x).trans h4)))
    unfold forcedBridge
    rw [h5]
  · simp only [Y, neckPiece, ite_eq_right q]
    have q := not_le.mp q
    have x0 : x.1 ≠ 0 := fun h => by rw [h, abs_zero] at q; linarith
    have hsg : |((SignType.sign x.1 : SignType) : ℝ)| = 1 := by
      rcases lt_or_gt_of_ne x0 with h | h
      · simp [sign_neg h]
      · simp [sign_pos h]
    obtain ⟨n1, n2⟩ := b2 x hx q
    have e := hI _ hsg _ (tail _ hsg).1 (tail _ hsg).2 (ringC a (x + endShift half χ ψ S a k b c x)) n1.le n2.le fun hh => by
      have f2 : (x + endShift half χ ψ S a k b c x).2 = x.2 := add_zero x.2
      have := Real.cos_pos_of_mem_Ioo (abs_lt.mp ((hDR x hx).2 hh))
      change 0 < a * (Real.cosh _ * Real.cos (x + endShift half χ ψ S a k b c x).2)
      rw [f2]
      exact mul_pos hp (mul_pos (Real.cosh_pos _) this)
    simp only [ringSurface, e]

/-- **The half necks up to the cut**, for every family of doublings. -/
theorem half_neck_pieces_family {U W : Type} [Fintype U] [Fintype W] {G₀ : ℝ} {Fm : DoublingDataFamily U W} (DF : DoublingFamily G₀ Fm) {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α K' : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ A v₀, Fm d A v₀ →
      let u := realizationCriticalParameter d
      let τ := finiteDoublingWaistScale v₀ d
      ∀ (j : W) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → NeckPieceComparison true χ ψ S a k 0 c α (Real.sqrt τ) C (uncurry B)
          fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im) := by
  obtain ⟨e₂, r₂, K₂, he₂, hr₂, hK₂, half⟩ := doubling_half_data ha ha1
  let N₀ := max 1 (max K₂ K')
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n3 : K₂ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n4' : K' ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n4 := n4'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  obtain ⟨C₂, c₂, bh⟩ := neck_piece_actual hc he hs hn hm hψ h0 h1 hM hN hr₂ true ha ha1
  have idh := half_interpolant_eq hc he hs hn hm (α := α) hN hr₂
  have gp := DF.pos
  refine ⟨C₂, c₂, ?_⟩
  filter_upwards [DF.waist, DF.above, DF.shells, waist_eventually gp (bh.and idh), waist_eventually gp (root_log_small he₂),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d waist above shells bh small hd hd1 A v₀ hA u τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  have hv := waist A v₀ hA
  have hp := above A v₀ hA
  have hsep := shells A v₀ hA
  have sm := (small _ hv).1
  have big (a : ℝ) (hp : 0 < a) : 0 ≤ a * |Real.log τ| ^ 2 * τ := by positivity
  intro j B v hdata outer a k c S hS hcut
  obtain ⟨B', k', eB, mid, _⟩ := half d hd hd1.le τ ht sm A hp K' j B v hdata
  obtain ⟨hp', hτa, haτ, hβ, _, _, _, _, _, hgap, _⟩ := hdata
  have ek : k = k' := traceFree_eq (by positivity) eB mid
  have hK0 : 0 ≤ N₀ := by linarith
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht hK0 hp' ha ha1 (halfGapEstimate_mono n4' hp' hgap)
  have hat := haτ.trans (mul_le_mul_of_nonneg_right n4 ht.le)
  have hbc : |(0 : ℝ)| + |c| ≤ N * a := by rw [abs_zero, zero_add]; exact hβ.trans (mul_le_mul_of_nonneg_right n4 hp'.le)
  have mid' := middleGraph_mono n3 mid
  refine NeckPieceComparison.mono hp' le_rfl ?_
  rw [ek]
  refine (bh _ hv).1 a 0 c k' 0 _ S (uncurry B) B' v _ hp' hat hbc eB mid' mQ (nQ.trans (mul_le_mul_of_nonneg_right (by simp only [N]; linarith) (big a hp')))
    (fun sign hsg F T T2 x x1 x2 x3 => ?_) hS hcut
  rw [← ek]
  exact (bh _ hv).2 a c k' 0 _ B B' v F hp' hat hbc eB mid' sign hsg outer T T2 x x1 x2 (x3 rfl)

/-- **The necks of the doubling up to the cut**, uniformly for forces `|F| ≤ d²`: every full and every half bridge with the interpolation used in the construction, over
`|σ| < S + 1/8` with `a cosh S = (5/2) √τ`. -/
theorem doubling_neck_pieces (γ b : ℕ) [NeZero γ] [NeZero b] {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ}
    (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) {α K K' : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ F : IndependentDoublingForces γ b, ‖F‖ ≤ d ^ 2 →
      ∀ z : AdmissibleCriticalDoublingCoordinates γ b d, z.val = input γ b (branchRadius γ b) d F →
      let u := realizationCriticalParameter d
      let A := referenceData γ b d z
      let τ := referenceWaist γ b d
      (∀ (i : ZMod γ) (B gap : ℝ × ℝ → ℝ), fullMatchedData A τ d α K i B gap → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.fullWeight i
        let l := annulusRadius u (A.fullPole i).val.1
        let k := articleBridgeMiddleGraphTraceFreeCoefficient (curry B)
        let b' := a / l * finiteDoublingFullRadialForce d A i
        let c := a / l * finiteDoublingFullAngularForce d A i
        ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → NeckPieceComparison false χ ψ S a k b' c α (Real.sqrt τ) C B
          fun sign x => fullInterpolant χ a k b' c (Real.sqrt τ) (curry B) gap outer sign (x.re, x.im)) ∧
      ∀ (j : ZMod b) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), forcedHalfData A τ d α K' j B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
        let a := τ * A.boundaryWeight j
        let k := articleBridgeMiddleGraphTraceFreeCoefficient B
        let c := a * finiteDoublingBoundaryForce d A j / u
        ∀ S : ℝ, 0 < S → a * Real.cosh S = 5 / 2 * Real.sqrt τ → NeckPieceComparison true χ ψ S a k 0 c α (Real.sqrt τ) C (uncurry B)
          fun sign x => interpolant χ a k c (Real.sqrt τ) B (gapPlane v) outer sign (x.re, x.im) := by
  obtain ⟨e₁, r₁, K₁, he₁, hr₁, hK₁, full⟩ := doubling_full_data (ZMod γ) (ZMod b) ha ha1
  obtain ⟨C₂, c₂, halves⟩ := half_neck_pieces_family (matched_doublingFamily γ b) hc he hs hn hm hψ h0 h1 hM (K' := K') ha ha1
  let N₀ := max 1 (max K₁ K)
  let N := 196 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n1 : K₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans NN
  have n2' : K ≤ N₀ := (le_max_right _ _).trans (le_max_right _ _)
  have n2 := n2'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  obtain ⟨C₁, c₁, bf⟩ := neck_piece_actual hc he hs hn hm hψ h0 h1 hM hN hr₁ false ha ha1
  have idf := full_interpolant_eq hc he hs hn hm (α := α) hN hr₁
  obtain ⟨_, _, win⟩ := matched_normal_window γ b one_pos one_pos
  have gp := half_pos (doublingSourceGamma_pos γ b)
  refine ⟨max C₁ C₂, c₁.trans (le_max_left _ _), ?_⟩
  filter_upwards [full, win, matched_centres γ b, waist_eventually gp (bf.and idf), halves, waist_eventually gp (root_log_small he₁),
    self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds]
    with d full win cen bf halves small hd hd1 F hF z hz u A τ
  have ht : 0 < τ := finiteDoublingWaistScale_pos _ _
  obtain ⟨hv, _, _, _, hp, _, _, _, _, _, _, hsep, _⟩ := win F hF z hz
  have sm := (small _ hv).1
  have big (a : ℝ) (hp : 0 < a) : 0 ≤ a * |Real.log τ| ^ 2 * τ := by positivity
  constructor
  · intro i B gap hdata outer a l k b' c S hS hcut
    obtain ⟨B', k', eB, mid, _⟩ := full τ ht sm A hp (cen F hF z hz) hsep K i B gap hdata
    obtain ⟨hp', haτ, hβ, _, _, _, _, _, _, hgap, _⟩ := hdata
    have ek : k = k' := traceFree_eq (B := curry B) (by positivity) eB mid
    have hK0 : 0 ≤ N₀ := by linarith
    obtain ⟨mQ, nQ⟩ := full_gap_ring ht hK0 hp' ha ha1 (Jets.fullGapEstimate_mono n2' hp' hgap)
    have hat := haτ.trans (mul_le_mul_of_nonneg_right n2 ht.le)
    have hbc := hβ.trans (mul_le_mul_of_nonneg_right n2 hp'.le)
    have mid' := middleGraph_mono n1 mid
    refine NeckPieceComparison.mono hp' (le_max_left _ _) ?_
    rw [ek]
    refine (bf _ hv).1 a b' c k' 0 _ S B B' (pull gap) _ hp' hat hbc eB mid' mQ nQ (fun sign hsg F T T2 x x1 x2 _ => ?_) hS hcut
    rw [← ek]
    exact (bf _ hv).2 a b' c k' 0 _ B gap B' F hp' hat hbc eB mid' sign hsg outer T T2 x x1 x2
  · intro j B v hdata outer a k c S hS hcut
    exact NeckPieceComparison.mono hdata.1 (le_max_right _ _) (halves _ _ ⟨⟨F, z, hF, hz, rfl⟩, rfl⟩ j B v hdata outer S hS hcut)

/-- **The half bridges of the stacking up to the cut.** -/
theorem stacking_neck_pieces {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h0 : ∀ x ≤ -1, ψ x = 0) (h1 : ∀ x, -(1 / 2) ≤ x → ψ x = 1) {M : ℝ} (hM : ∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M)
    {β A r : ℝ} (hr : 0 < r) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ (a c : ℝ) (B : ℝ → ℝ → ℝ) (v : ℂ → ℝ), halfInnerData A r τ a c β B v → ∀ outer : ℝ → ℝ × ℝ → ℝ,
      let D := halfBridgeOf χ a c B v outer
      ∀ S : ℝ, 0 < S → D.a * Real.cosh S = 5 / 2 * Real.sqrt τ → NeckPieceComparison true D.χ ψ S D.a D.k 0 D.c β (Real.sqrt τ) C (uncurry D.B)
        fun sign x => interpolant D.χ D.a D.k D.c (Real.sqrt τ) D.B D.gap D.outer sign (x.re, x.im) := by
  let N₀ := max 1 A
  let N := 28 * N₀
  have N1 : 1 ≤ N₀ := le_max_left _ _
  have NN : N₀ ≤ N := by simp only [N]; linarith
  have n2' : A ≤ N₀ := le_max_right _ _
  have n2 := n2'.trans NN
  have hN : 1 ≤ N := N1.trans NN
  obtain ⟨C, hC, main⟩ := neck_piece_actual hc he hs hn hm hψ h0 h1 hM hN hr true hβ hβ1
  refine ⟨C, hC, ?_⟩
  filter_upwards [main, half_interpolant_eq hc he hs hn hm (α := β) hN hr, self_mem_nhdsWithin] with τ main ident ht
  change 0 < τ at ht
  intro a c B v ⟨⟨k, t, mid⟩, hp, _, h2, h3, hgap, _⟩ outer D S hS hcut
  have mid := mid β hβ hβ1
  have ek : D.k = k := traceFree_eq (ρ := 1) one_pos (fun _ _ => rfl) mid
  obtain ⟨mQ, nQ⟩ := half_gap_ring ht (by linarith : 0 ≤ N₀) hp hβ hβ1 (halfGapEstimate_mono n2' hp hgap)
  have hat := h2.trans (mul_le_mul_of_nonneg_right n2 ht.le)
  have hbc : |(0 : ℝ)| + |c| ≤ N * a := by rw [abs_zero, zero_add]; exact h3.trans (mul_le_mul_of_nonneg_right n2 hp.le)
  have mid' := middleGraph_mono n2 mid
  rw [ek]
  refine main a 0 c k t _ S (uncurry B) (uncurry B) v _ hp hat hbc (fun _ _ => rfl) mid' mQ nQ (fun sign hsg F T T2 x x1 x2 x3 => ?_) hS hcut
  rw [← ek]
  exact ident a c k t _ B (uncurry B) v F hp hat hbc (fun _ _ => rfl) mid' sign hsg outer T T2 x x1 x2 (x3 rfl)


end Steklov.Realization.Analytic.Jets

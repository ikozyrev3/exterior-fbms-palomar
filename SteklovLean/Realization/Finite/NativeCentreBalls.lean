module

public import SteklovLean.Realization.Finite.NativeCentrePullback

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite

/-- Euclidean radius and the product norm in the radial-angular lift. -/
theorem nativeFixedSource_radius_bounds (a : ℝ) (w : ℝ × ℝ) :
    ‖w‖ ≤ ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖ ∧
      ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖ ≤ 2 * ‖w‖ := by
  have he := polePlaneCoordinates_norm
    (articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w))
  rw [nativeFixedSourceCoordinates_relative] at he
  rw [← he]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := le_max_left |w.1| |w.2|
  have h2 := le_max_right |w.1| |w.2|
  have h0 : 0 ≤ max |w.1| |w.2| := (abs_nonneg _).trans h1
  have hs : 0 ≤ w.1^2 + w.2^2 := by positivity
  have hs' := Real.sq_sqrt hs
  have hs0 := Real.sqrt_nonneg (w.1^2 + w.2^2)
  have ha := sq_abs w.1
  have hb := sq_abs w.2
  have h1' := abs_nonneg w.1
  have h2' := abs_nonneg w.2
  have h11 : |w.1|^2 ≤ (max |w.1| |w.2|)^2 := pow_le_pow_left₀ h1' h1 _
  have h22 : |w.2|^2 ≤ (max |w.1| |w.2|)^2 := pow_le_pow_left₀ h2' h2 _
  have hs1 : |w.1| ≤ Real.sqrt (w.1^2 + w.2^2) := by nlinarith [sq_nonneg w.2]
  have hs2 : |w.2| ≤ Real.sqrt (w.1^2 + w.2^2) := by nlinarith [sq_nonneg w.1]
  exact ⟨max_le hs1 hs2, by nlinarith⟩

theorem nativeFixedSource_dist (a : ℝ) (w : ℝ × ℝ) :
    dist (nativeFixedSourceCoordinates a w) (nativeFixedSourceCoordinates a 0) = ‖w‖ := by
  rw [dist_eq_norm, nativeFixedSourceCoordinates_sub]
  simp [nativeFixedSourceLinear, Prod.norm_def]

/-- A ball in the native four-coordinate space about a displaced point
stays in a controlled annulus about the pole. -/
theorem nativeCentre_ball_geometry (a : ℝ) (w : ℝ × ℝ)
    (r : ℝ) (hr : 0 < r)
    (hw : ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖ = r) :
    let δ := r / (4*(1+‖articlePoleRelativePlaneCLM‖))
    let t := Metric.ball (nativeFixedSourceCoordinates a w) δ
    let u := Metric.ball (nativeFixedSourceCoordinates a 0) (2*r)
    0 < δ ∧ t ⊆ u ∧
      (∀ x ∈ u, dist x (nativeFixedSourceCoordinates a 0) ≤ 2*r) ∧
      (∀ x ∈ t, ∀ y ∈ t, dist x y ≤ 2*r) ∧
      (∀ x ∈ t, r/2 ≤ ‖articlePoleRelativePlaneCLM x‖ ∧
        ‖articlePoleRelativePlaneCLM x‖ ≤ 2*r) := by
  dsimp only
  let L := articlePoleRelativePlaneCLM
  let δ := r / (4*(1+‖L‖))
  let q := nativeFixedSourceCoordinates a
  change 0 < δ ∧ Metric.ball (q w) δ ⊆ Metric.ball (q 0) (2*r) ∧ _
  have hL : 0 ≤ ‖L‖ := norm_nonneg _
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r/4 := by
    dsimp [δ]
    apply (div_le_iff₀ (by positivity : 0 < 4*(1+‖L‖))).2
    nlinarith
  have hqw : dist (q w) (q 0) ≤ r := by
    rw [nativeFixedSource_dist]
    exact (nativeFixedSource_radius_bounds a w).1.trans_eq hw
  refine ⟨hδ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : dist x (q w) < δ := hx
    exact (dist_triangle x (q w) (q 0)).trans_lt (by linarith)
  · intro x hx
    exact le_of_lt hx
  · intro x hx y hy
    have hx' : dist x (q w) < δ := hx
    have hy' : dist y (q w) < δ := hy
    have hh := dist_triangle x (q w) y
    rw [dist_comm (q w) y] at hh
    linarith
  · intro x hx
    have hx' : dist x (q w) < δ := hx
    have hl : ‖L (x-q w)‖ ≤ ‖L‖ * ‖x-q w‖ := L.le_opNorm _
    rw [map_sub] at hl
    have hh : ‖L x - L (q w)‖ ≤ r/4 := by
      rw [dist_eq_norm] at hx'
      have he : ‖L‖ * δ ≤ r/4 := by
        dsimp [δ]
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity : 0 < 4*(1+‖L‖))).2
        nlinarith
      exact hl.trans ((mul_le_mul_of_nonneg_left hx'.le hL).trans he)
    have hw' : ‖L (q w)‖ = r := hw
    have h1 := norm_sub_norm_le (L x) (L (q w))
    have h2 := norm_sub_norm_le (L (q w)) (L x)
    rw [norm_sub_rev] at h2
    change r/2 ≤ ‖L x‖ ∧ ‖L x‖ ≤ 2*r
    constructor <;> linarith

theorem nativeFixedSource_dist_eq (a : ℝ) (v w : ℝ × ℝ) :
    dist (nativeFixedSourceCoordinates a v) (nativeFixedSourceCoordinates a w) = dist v w := by
  simp [nativeFixedSourceCoordinates, dist_eq_norm, Prod.norm_def]

/-- Uniform estimates on explicit balls centred at every displaced point of
an original fixed-source lift. The source ranges over a bounded interval. -/
theorem exists_nativeForceCentredError_ball_bound (k : ℕ) (M α : ℝ)
    (_hM : 0 ≤ M) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ a : ℝ, |a| ≤ M →
      0 < realizationCriticalHeight d+a →
      Real.artanh (realizationCriticalParameter d) < realizationCriticalHeight d+a →
      ∀ w : ℝ × ℝ,
      let r := ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖
      0 < r → r ≤ 1/2 →
      let δ := r / (4*(1+‖articlePoleRelativePlaneCLM‖))
      ScaledHolder.MemScaledHolder (Metric.ball w δ) k α r (nativeForceCentredError d a) ∧
      ScaledHolder.scaledHolderNorm (Metric.ball w δ) k α r (nativeForceCentredError d a) ≤
        C*(1+realizationCriticalHeight d)*d^20*(1+|Real.log r|)*r^2 := by
  let K : Set ArticlePoleCoordinates := Metric.closedBall 0 (M+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C,hC,hbound⟩ := exists_nativeForceCentredError_holder_bound k hK
    (κ := 1/2) (Λ := 2) (by norm_num) hα hα1
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [hbound, nonreflectedCriticalParameters_eventually] with d hd hpar
  intro a ha hT hs w
  dsimp only
  intro hr hr1
  let r := ‖articlePoleRelativePlaneCLM (nativeFixedSourceCoordinates a w)‖
  let δ := r / (4*(1+‖articlePoleRelativePlaneCLM‖))
  let s := Metric.ball w δ
  let t := Metric.ball (nativeFixedSourceCoordinates a w) δ
  let u := Metric.ball (nativeFixedSourceCoordinates a 0) (2*r)
  obtain ⟨hδ,htu,huz,htt,hsep⟩ := nativeCentre_ball_geometry a w r hr rfl
  have hu : u ⊆ K := by
    intro x hx
    have hx' : dist x (nativeFixedSourceCoordinates a 0) < 2*r := hx
    have hz : dist (nativeFixedSourceCoordinates a 0) 0 ≤ M := by
      simpa [nativeFixedSourceCoordinates, dist_eq_norm, Prod.norm_def] using ha
    change dist x 0 ≤ M+1
    exact (dist_triangle x (nativeFixedSourceCoordinates a 0) 0).trans
      (by linarith)
  have hz : nativeFixedSourceCoordinates a 0 ∈ u := Metric.mem_ball_self (by positivity)
  have hmap : MapsTo (nativeFixedSourceCoordinates a) s t := by
    intro x hx
    change dist (nativeFixedSourceCoordinates a x) (nativeFixedSourceCoordinates a w) < δ
    rw [nativeFixedSource_dist_eq]
    exact hx
  have hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2*r := by
    intro x hx y hy
    rw [← nativeFixedSource_dist_eq a x y]
    exact htt _ (hmap hx) _ (hmap hy)
  have hsep' : ∀ x ∈ t, (1/2)*r ≤ ‖articlePoleRelativePlaneCLM x‖ ∧
      ‖articlePoleRelativePlaneCLM x‖ ≤ 1 ∧ ‖articlePoleRelativePlaneCLM x‖ ≤ 2*r ∧
      Complex.exp ((x.1.1 : ℂ) + (x.2.1 : ℂ)*Complex.I) ≠
        Complex.exp ((x.1.2 : ℂ) + (x.2.2 : ℂ)*Complex.I) := by
    intro x hx
    obtain ⟨hl,hh⟩ := hsep x hx
    have h1 : ‖articlePoleRelativePlaneCLM x‖ ≤ 1 := hh.trans (by linarith)
    exact ⟨by linarith, h1, hh, native_exp_ne_of_relativePlane (by linarith) h1⟩
  obtain ⟨hm,hn⟩ := hd a r hr (by linarith) s t u Metric.isOpen_ball (convex_ball _ _)
    Metric.isOpen_ball (convex_ball _ _) htu (convex_ball _ _) hu hz huz htt hmap hdiam hsep' hT hs
  refine ⟨hm, hn.trans ?_⟩
  have hl : Real.log ((1/2 : ℝ)) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hl' : |Real.log (1/2 : ℝ)| = Real.log 2 := by
    rw [abs_of_nonpos hl]
    rw [show (1/2 : ℝ) = (2:ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  -- Absorb the fixed inner-radius logarithm in the constant.
  have hl2 : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hT0 : 0 ≤ 1 + realizationCriticalHeight d := by linarith [hpar.1]
  have hcoef : 0 ≤ C * (1 + realizationCriticalHeight d) * d^20 * r^2 := by positivity
  rw [hl']
  have hh := mul_le_mul_of_nonneg_left
    (show 1 + Real.log 2 + |Real.log r| ≤ 2 * (1 + |Real.log r|) by
      linarith [abs_nonneg (Real.log r)]) hcoef
  calc
    _ = (C*(1+realizationCriticalHeight d)*d^20*r^2) *
        (1+Real.log 2+|Real.log r|) := by dsimp only [r]; ring
    _ ≤ (C*(1+realizationCriticalHeight d)*d^20*r^2) *
        (2*(1+|Real.log r|)) := hh
    _ = _ := by dsimp only [r]; ring

end SteklovLean.Realization.Finite



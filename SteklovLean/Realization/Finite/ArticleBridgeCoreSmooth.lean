module

public import SteklovLean.Realization.Finite.ArticleForcedFullImmersion

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The cores of the bridges are as smooth as their middle graphs. -/
noncomputable section
open Set Topology Filter
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Finite.BridgeScale
private abbrev Plane := ℝ × ℝ
variable {χ : ℝ → ℝ} {a k b c s φ : ℝ} {B : ℝ → ℝ → ℝ}

theorem ray_mem_ball {R : ℝ} (ha : 0 < a) (hw : a*Real.cosh s < R) :
    ray φ (a*Real.cosh s) ∈ Metric.ball (0 : ℝ × ℝ) R := by
  rw [Metric.mem_ball,dist_zero_right]
  refine lt_of_le_of_lt ((norm_prod_le_iff).mpr ?_) hw
  simp only [ray,Real.norm_eq_abs,abs_mul,abs_of_pos ha,abs_of_pos (Real.cosh_pos _)]
  exact ⟨mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _),
    mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)⟩

theorem polar_smooth (half : Bool) (hc : ContDiff ℝ ∞ χ) {F : Plane → ExteriorAmbient}
    (h0 : ∀ p, F p 0 = forcedRadius half χ a k b c p.2 p.1 * Real.cos p.2)
    (h1 : ∀ p, F p 1 = forcedRadius half χ a k b c p.2 p.1 * Real.sin p.2)
    (h2 : ∀ p, F p 2 = a*p.1 + Function.uncurry B (ray p.2 (a*Real.cosh p.1)) +
      (a*Real.cosh p.1 - forcedRadius half χ a k b c p.2 p.1) * Real.sinh p.1)
    (hB : ContDiffAt ℝ ∞ (Function.uncurry B) (ray φ (a*Real.cosh s))) :
    ContDiffAt ℝ ∞ F (s,φ) := by
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ => forcedRadius half χ a k b c p.2 p.1) :=
    forced_radius_smooth hc half a k b c
  have hP : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ray p.2 (a*Real.cosh p.1)) (s,φ) := by
    unfold ray
    fun_prop
  have hbg : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Function.uncurry B (ray p.2 (a*Real.cosh p.1))) (s,φ) :=
    ContDiffAt.comp (g := Function.uncurry B) (f := fun p : ℝ × ℝ => ray p.2 (a*Real.cosh p.1))
      (s,φ) hB hP
  apply (contDiffAt_piLp 2).2
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun p => F p 0) _
    simp only [h0]
    fun_prop
  · change ContDiffAt ℝ ∞ (fun p => F p 1) _
    simp only [h1]
    fun_prop
  · change ContDiffAt ℝ ∞ (fun p => F p 2) _
    simp only [h2]
    exact ((contDiffAt_const.mul contDiffAt_fst).add hbg).add (by fun_prop)

theorem forcedLift_smooth (hc : ContDiff ℝ ∞ χ)
    (hB : ContDiffAt ℝ ∞ (Function.uncurry B) (ray φ (a*Real.cosh s))) :
    ContDiffAt ℝ ∞ (forcedLift χ a k c B) (s,φ) :=
  polar_smooth true hc (b := 0) (c := c) (k := k)
    (fun p => (forced_horizontal true χ a k 0 c B p.1 p.2).1)
    (fun p => (forced_horizontal true χ a k 0 c B p.1 p.2).2)
    (fun p => forced_vertical_identity χ a k c p.1 p.2 B) hB

theorem fullLift_smooth (hc : ContDiff ℝ ∞ χ)
    (hB : ContDiffAt ℝ ∞ (Function.uncurry B) (ray φ (a*Real.cosh s))) :
    ContDiffAt ℝ ∞ (fullLift χ a k b c B) (s,φ) :=
  polar_smooth false hc (fun p => (full_horizontal χ a k b c B p).1)
    (fun p => (full_horizontal χ a k b c B p).2)
    (fun p => by simpa using full_vertical χ a k b c p.1 p.2 B) hB

variable (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hn : ∀ x, 0 ≤ χ x) (hm : 0 < forceMass χ)
    {ρ : ℝ} (ha : 0 < a) (hk : a*(14+3*|k|/4) ≤ 1/4) (hb : |c| ≤ 1/24)

include hc he hs hn hm ha hk hb in
theorem core_smooth (hsize : 2*a ≤ ρ) (hsmall : ρ < 1)
    (hB : ∀ x ∈ Metric.ball (0 : Plane) (5/2*ρ), ContDiffAt ℝ ∞ (Function.uncurry B) x)
    {p : ℝ × ℝ} (hp : p ∈ coreDomain χ a k c ρ) :
    ContDiffAt ℝ ∞ (sphereChart ∘ forcedLift χ a k c B) p := by
  rcases p with ⟨s,φ⟩
  obtain ⟨hφ,hp⟩ := hp
  change |φ| ≤ Real.pi/2 at hφ
  change forcedFactor χ a k c s φ ≤ ρ at hp
  have h := (abs_le.mp (forced_deviation hc he hs hn hm ha hk hb s hφ)).1
  have hw : a*Real.cosh s < 5/2*ρ := by linarith
  have hpos : 0 < forcedFactor χ a k c s φ := by
    linarith [mul_le_mul_of_nonneg_left (Real.one_le_cosh s) ha.le]
  have hd : 0 < sphereChartDenom (forcedLift χ a k c B (s,φ)) := by
    change 0 < sphereChartDenom (forcedHalf χ a k c B s φ)
    unfold sphereChartDenom
    rw [forced_first]
    linarith [mul_le_of_le_one_left hpos.le (Real.cos_le_one φ),
      sq_nonneg ‖forcedHalf χ a k c B s φ‖]
  exact ((sphereChart_contDiffAt_of_denom_ne _ hd.ne').of_le (by simp)).comp _
    (forcedLift_smooth hc (hB _ (ray_mem_ball ha hw)))

end SteklovLean.Realization.Finite.BridgeScale

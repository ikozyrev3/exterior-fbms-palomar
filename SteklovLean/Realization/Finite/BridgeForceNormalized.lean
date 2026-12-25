module

public import SteklovLean.Realization.Finite.BridgeForceMonotone
public import SteklovLean.Realization.Finite.BridgeFullInverse
public import SteklovLean.Realization.Finite.BridgeHalfInverse
public import SteklovLean.Realization.Finite.HorizontalSmoothInverse

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
set_option maxHeartbeats 2000000

abbrev ForceParams := Params × ℝ × ℝ

/-- The last parameter represents q²(K − log q) independently of q.
This keeps all partial derivatives regular at the limiting waist. -/
def forceRadial (z : ForceParams × ℝ) : ℝ :=
  let q := z.1.1.1
  let y := z.2
  let T := Real.sqrt (y^2-q^2)
  halfRadial (z.1.1,y) - q*z.1.2.1 *
    (T/y + (q^2*Real.log (y+T)+z.1.2.2)/y^2)

theorem force_inverse_order (n : ℕ) :
    ∃ (Y : ForceParams → ℝ) (ε : ℝ), 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ p : ForceParams, ‖p‖ < ε → ContDiffAt ℝ n Y p ∧ 1/2 < Y p ∧
        forceRadial (p,Y p) = 1 ∧
        ∀ y : ℝ, |y-1| < ε → forceRadial (p,y) = 1 → y = Y p := by
  have h : ContDiffAt ℝ ∞ forceRadial (0,1) := by
    unfold forceRadial halfRadial
    fun_prop (disch := norm_num)
  have hd : horizontalPartialDerivative forceRadial (0,1) =
      (1:ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    simp [horizontalPartialDerivative,forceRadial,halfRadial,show (fun x : ℝ => x) = id from rfl]
  obtain ⟨g,hg,h0,hr,hl⟩ := horizontal_exists_smooth_inverse (by norm_num : (0:ℝ)<1) h hd
  have hc : forceRadial (0,1) = 1 := by simp [forceRadial,halfRadial]
  rw [hc] at hg h0 hr hl
  have hm := (hg.of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hp : ∀ᶠ z in 𝓝 ((0:ForceParams),(1:ℝ)), 1/2 < g z :=
    hg.continuousAt.eventually_const_lt (by rw [h0]; norm_num)
  obtain ⟨u,hu,ha⟩ := Metric.mem_nhds_iff.mp (hm.and (hr.and hp))
  obtain ⟨v,hv,hb⟩ := Metric.mem_nhds_iff.mp hl
  let ε := min (min u v) (1/4)
  have he : 0 < ε := lt_min (lt_min hu hv) (by norm_num)
  refine ⟨fun p => g (p,1),ε,he,min_le_right _ _,?_⟩
  intro p hq
  have hd' : dist (p,(1:ℝ)) ((0:ForceParams),1) < ε := by
    rw [Prod.dist_eq,max_lt_iff,dist_self,dist_zero_right]
    exact ⟨hq,he⟩
  obtain ⟨h1,h2,h3⟩ := ha (Metric.mem_ball.mpr (lt_min_iff.mp (lt_min_iff.mp hd').1).1)
  refine ⟨h1.comp p (show ContDiffAt ℝ n (fun z : ForceParams => (z,(1:ℝ))) p by fun_prop),h3,h2,?_⟩
  intro y hy h
  have hh : ((p,(1:ℝ)),y) ∈ Metric.ball (((0:ForceParams),1),1) v := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(lt_min_iff.mp (lt_min_iff.mp hd').1).2,by
      rw [Real.dist_eq]; exact (lt_min_iff.mp (lt_min_iff.mp hy).1).2⟩
  exact ((hb hh).mp h).symm

def forceInputs (half : Bool) (a k b c K q φ : ℝ) : ForceParams :=
  ((q,if half then a*articleBridgeHalfA φ else 0,
    if half then a*articleBridgeHalfE φ else 0,a*k/4*Real.cos (2*φ)),
    b*Real.cos φ+c*Real.sin φ,q^2*(K-Real.log q))

theorem raw_restore (half : Bool) {a k r y : ℝ} (b c K φ : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hy : a/r < y) :
    rawRadius half a k (Real.arcosh (y*r/a)) φ =
      r*halfRadial ((forceInputs half a k b c K (a/r) φ).1,y) := by
  cases half
  · change articleFullBridgeRadialCoefficient _ _ _ _ = _
    rw [radial_restore _ ha hr hy,← Real.Angle.coe_nsmul,Real.Angle.cos_coe,two_nsmul,← two_mul]
    simp only [forceInputs,Bool.false_eq_true,ite_false,halfRadial,radial]
    ring
  · exact half_restore φ ha hr hy

theorem force_tail_radial {χ : ℝ → ℝ} {C : ℝ}
    (hC : ∀ s : ℝ, 1 ≤ s →
      forceW χ s = (Real.sinh s + s / Real.cosh s)/(4*Real.pi) + C / Real.cosh s)
    {y q : ℝ} (hq : 0 < q) (hy : q < y) (hs : 1 ≤ Real.arcosh (y/q)) :
    let s := Real.arcosh (y/q)
    let T := Real.sqrt (y^2-q^2)
    4*Real.pi*forceW χ s / Real.cosh s =
      T/y + (q^2*Real.log (y+T)+q^2*(4*Real.pi*C-Real.log q))/y^2 := by
  intro s T
  have hp := hq.trans hy
  have h1 : 1 ≤ y/q := (one_le_div hq).mpr hy.le
  have ht : 0 ≤ T := Real.sqrt_nonneg _
  have he : Real.sqrt ((y/q)^2-1) = T/q := by
    rw [show (y/q)^2-1 = (y^2-q^2)/q^2 by field_simp,Real.sqrt_div (by nlinarith),
      Real.sqrt_sq hq.le]
  have hl : s = Real.log (y+T)-Real.log q := by
    unfold s Real.arcosh
    rw [he,← add_div,Real.log_div (by positivity) hq.ne']
  rw [hC s hs,show Real.cosh s = y/q from Real.cosh_arcosh h1,
    show Real.sinh s = T/q from (Real.sinh_arcosh h1).trans he,hl]
  field_simp
  ring

theorem force_restore {χ : ℝ → ℝ} {C : ℝ}
    (hC : ∀ s : ℝ, 1 ≤ s →
      forceW χ s = (Real.sinh s + s / Real.cosh s)/(4*Real.pi) + C / Real.cosh s)
    (half : Bool) {a k r y : ℝ} (b c φ : ℝ) (ha : 0 < a) (hr : 0 < r)
    (hy : a/r < y) (hs : 1 ≤ Real.arcosh (y*r/a)) :
    forcedRadius half χ a k b c φ (Real.arcosh (y*r/a)) =
      r*forceRadial (forceInputs half a k b c (4*Real.pi*C) (a/r) φ,y) := by
  have he : y/(a/r) = y*r/a := by field_simp
  have h := force_tail_radial hC (div_pos ha hr) hy (by rwa [he])
  rw [he] at h
  unfold forcedRadius
  rw [raw_restore half b c (4*Real.pi*C) φ ha hr hy]
  unfold forceRadial
  dsimp only
  rw [mul_sub]
  congr 1
  unfold forceHeight forceAngle
  change _ = r*(a/r*(b*Real.cos φ+c*Real.sin φ)*_)
  dsimp only [forceInputs]
  rw [← h]
  field_simp

end SteklovLean.Realization.Finite.BridgeScale



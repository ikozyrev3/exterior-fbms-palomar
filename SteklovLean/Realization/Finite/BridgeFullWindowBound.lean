module

public import SteklovLean.Realization.Finite.BoundaryArticleMatchingScales
public import SteklovLean.Realization.Finite.BridgeFullAreaTransfer
public import SteklovLean.Realization.Finite.BridgeFullPrincipal

@[expose] public section

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Common bound for the constant log term of each full neck. -/
theorem fullWaist_log_bound {τ w H X : ℝ} (ht : 0 < τ)
    (hw : 1/2 ≤ w) (hH : w ≤ H) (hx : 1 ≤ X) (hs : |Real.log τ| ≤ 4*X) :
    |Real.log (2/(τ*w))| ≤ (4+|Real.log (2/H)|+|Real.log 4|)*X := by
  have hpos : 0 < w := by linarith
  have hpos' : 0 < H := hpos.trans_le hH
  have hlo := Real.log_le_log (by positivity : 0 < 2/H)
    (div_le_div_of_nonneg_left (by norm_num) hpos hH)
  have hhi := Real.log_le_log (by positivity : 0 < 2/w)
    (show 2/w ≤ 4 by rw [div_le_iff₀ hpos]; linarith)
  have hb : |Real.log (2/w)| ≤ |Real.log (2/H)|+|Real.log 4| := by
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (Real.log (2/H)),le_abs_self (Real.log 4),
      abs_nonneg (Real.log 4),abs_nonneg (Real.log (2/H))]
  rw [show 2/(τ*w) = 2/w/τ by ring,Real.log_div (by positivity) ht.ne']
  apply (abs_sub _ _).trans
  linarith [le_mul_of_one_le_right (abs_nonneg (Real.log (2/H))) hx,
    le_mul_of_one_le_right (abs_nonneg (Real.log 4)) hx]

/-- Combine the local Taylor estimate and the actual base graph estimate.
The constants are independent of the cutoff exponent and annular scale. -/
theorem fullGap_window_bound {α A D H : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hA : 0 < A) (hD : 0 < D) :
    ∃ E : ℝ, 0 < E ∧ ∀ (τ₀ τ w fr fa bs L r : ℝ) (B V : ℝ × ℝ → ℝ),
      0 < τ₀ → 1 ≤ |Real.log τ₀| → 0 < τ → |Real.log τ| ≤ 4*|Real.log τ₀| →
      1/2 ≤ w → w ≤ H → |fr| ≤ 1 → |fa| ≤ 1 → 1 ≤ bs →
      1 ≤ L → articleInitialErrorMatchingRadius τ₀/L ≤ r → 0 < r → r ≤ 1/8 →
      let a := τ*w
      let P := fullGapPrincipal a (a/bs*fr) (a/bs*fa)
      let T := Metric.ball (0:ℝ × ℝ) (3*r)
      let W := fun x => fullBaseDensity B x-1
      MemScaledHolder T 4 α r W → scaledHolderNorm T 4 α r W ≤ A*r^2 →
      (∀ x ∈ tangentRing r, let S := Metric.ball x (r/8)
        MemScaledHolder S 4 α r V ∧ scaledHolderNorm S 4 α r V ≤ D*a*(1+|Real.log r|)*r^2) →
      let Q := fun x => fullBaseDensity B x*(P x+V x)-P x
      MemScaledHolder (tangentRing r) 4 α r Q ∧
      scaledHolderNorm (tangentRing r) 4 α r Q ≤ E*a*((4+2*Real.log L)*|Real.log τ₀|^2)*r^2 := by
  obtain ⟨C,hC,hprincipal⟩ := fullGapPrincipal_patch hα hα1
  let J := 4+|Real.log (2/H)|+|Real.log 4|
  have hJ : 1 ≤ J := by unfold J; linarith [abs_nonneg (Real.log (2/H)),abs_nonneg (Real.log 4)]
  have hj : 0 < J := by linarith
  refine ⟨2^5*13*(D+productConstant 4*A*(C*J+D)),by positivity,?_⟩
  intro τ₀ τ w fr fa bs L r B V ht₀ hs ht ht' hw hH hfr hfa hbs hL hlo hr hr1 a P T W hm hn hv Q
  let X := (4+2*Real.log L)*|Real.log τ₀|^2
  have hlog := articleMatchingRadius_log_loss ht₀ hs hL hlo (show r ≤ 1 by linarith)
  have h1 : 1+|Real.log r| ≤ X :=
    (le_mul_of_one_le_left (by positivity) (show 1 ≤ 1+|Real.log τ₀| by simp)).trans hlog
  have h2 : |Real.log τ₀| ≤ X := (show |Real.log τ₀| ≤ 1+|Real.log τ₀| by linarith).trans
    ((le_mul_of_one_le_right (by positivity) (show 1 ≤ 1+|Real.log r| by simp)).trans hlog)
  have hx : 0 < X := zero_lt_one.trans_le (hs.trans h2)
  have ha : 0 < a := mul_pos ht (by linarith)
  have hb (f : ℝ) (hf : |f| ≤ 1) : |a/bs*f| ≤ a := by
    have hbp : 0 < bs := by linarith
    rw [abs_mul,abs_of_pos (by positivity : 0 < a/bs)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans (div_le_self ha.le hbs)
  have hp := hprincipal a _ _ r (J*X) ha (hb fr hfr) (hb fa hfa) hr hr1
    (h1.trans (le_mul_of_one_le_left hx.le hJ))
    (fullWaist_log_bound ht hw hH (hs.trans h2)
      (ht'.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))))
  have hloc (x) (h : x ∈ tangentRing r) := (hv x h).2.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (mul_pos hD ha).le) (sq_nonneg r))
  obtain ⟨hq,hqn⟩ := tangentRing_area_transfer hα hα1 hr (by linarith) hA.le
    (by positivity : 0 ≤ C*a*(J*X)) (by positivity : 0 ≤ D*a*X) hm hn
    (fun x h => ⟨(hp x h).1,(hp x h).2,(hv x h).1,hloc x h⟩)
  exact ⟨hq,hqn.trans_eq (by unfold X; ring)⟩

end SteklovLean.Realization.Finite.BridgeScale

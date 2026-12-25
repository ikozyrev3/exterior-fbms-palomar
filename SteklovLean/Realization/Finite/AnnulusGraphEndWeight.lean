module

public import SteklovLean.Realization.Finite.AnnulusGraphEndJet
public import SteklovLean.Realization.Finite.EndWeightNorm
public import SteklovLean.Realization.Finite.ResidualHolderNorm

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
set_option backward.isDefEq.respectTransparency false
open Metric ScaledHolder
local notation "Plane" => ℝ × ℝ

def patchWeight (δ : ℝ) (z : Plane) :=
  Real.exp (δ*z.2) * (Real.cosh z.2 + z.1*Real.sinh z.2)^2

theorem patchWeight_eq (c : ℝ) (δ t s : ℝ) :
    patchWeight δ (Real.tanh t,s-t) * (Real.exp (δ*t)*annulusRadius c t^2) =
      Real.exp (δ*s)*annulusRadius c s^2 := by
  have h : annulusRadius c s = annulusRadius c t *
      (Real.cosh (s-t)+Real.tanh t*Real.sinh (s-t)) := by
    have he := Real.cosh_add t (s-t)
    rw [add_sub_cancel] at he
    rw [annulusRadius,annulusRadius,he,Real.tanh_eq_sinh_div_cosh]
    field_simp [(Real.cosh_pos t).ne']
  simp only [patchWeight,h,mul_mul_mul_comm (Real.exp _) _ (Real.exp _),
    ← Real.exp_add,show δ*(s-t)+δ*t = δ*s by ring]
  ring

theorem pair_norm {α M H : ℝ} {T : Set Plane} (ha : 0 < α) (ha1 : α < 1)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (u : Plane → ℝ)
    (hm : ∀ x ∈ T, |u x| ≤ M) (hh : ∀ x ∈ T, ∀ y ∈ T, |u x-u y| ≤ H*dist x y^α) :
    MemScaledHolder T 0 α 1 u ∧ scaledHolderNorm T 0 α 1 u ≤ M+H := by
  have hc : ContinuousOn u T := by
    intro x hx
    rw [ContinuousWithinAt,Metric.tendsto_nhds]
    intro ε hε
    have he : ContinuousAt (fun y : Plane => H*dist y x^α) x :=
      continuousAt_const.mul ((continuousAt_id.dist continuousAt_const).rpow_const (Or.inr ha.le))
    have hl : H*dist x x^α < ε := by simpa [Real.zero_rpow ha.ne'] using hε
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (he.eventually
      (gt_mem_nhds hl))] with y hy h
    rw [Real.dist_eq]
    exact (hh y hy x hx).trans_lt h
  simpa using memScaledHolder_zero_of_bounds u ha ha1 one_pos hM hH hc hm
    (fun x hx y hy => by simpa only [dist_eq_norm,Real.norm_eq_abs] using hh x hx y hy)

theorem patch_weight_norm (δ : ℝ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : Set Plane} {t : ℝ}, (∀ x ∈ T, |x.1-t| ≤ 1) →
      let w := fun x : Plane => patchWeight δ (Real.tanh t,x.1-t)
      MemScaledHolder T 0 α 1 w ∧ scaledHolderNorm T 0 α 1 w ≤ C := by
  let K := closedBall (0 : Plane) 1
  have hk : IsCompact K := isCompact_closedBall _ _
  have hd : ContDiff ℝ 1 (patchWeight δ) := by unfold patchWeight; fun_prop
  obtain ⟨L,hL⟩ := hd.contDiffOn.exists_lipschitzOnWith (by norm_num) (convex_closedBall _ _) hk
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hd.continuous.continuousOn
  let M := max B 0
  have hm : 0 ≤ M := le_max_right _ _
  refine ⟨M+((L:ℝ)+2*M),by positivity,?_⟩
  intro T t ht w
  let z := fun x : Plane => (Real.tanh t,x.1-t)
  have hz (x) (hx : x ∈ T) : z x ∈ K := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨(Real.abs_tanh_lt_one t).le,ht x hx⟩
  have hb (x) (hx : x ∈ T) : |w x| ≤ M := (hB _ (hz x hx)).trans (le_max_left _ _)
  apply pair_norm ha ha1 hm (by positivity) w hb
  intro x hx y hy
  rcases le_total (dist x y) 1 with h | h
  · have he : dist (z x) (z y) ≤ dist x y := by
      simp only [z,Prod.dist_eq,dist_self,Real.dist_eq,sub_sub_sub_cancel_right]
      exact max_le ((abs_nonneg _).trans (le_max_left _ _)) (le_max_left _ _)
    have hd : dist x y ≤ dist x y^α := by
      rcases eq_or_ne x y with rfl|hne
      · simp [Real.zero_rpow ha.ne']
      simpa using Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hne) h ha1.le
    rw [← Real.dist_eq]
    exact (hL.dist_le_mul _ (hz x hx) _ (hz y hy)).trans
      (mul_le_mul (by linarith) (he.trans hd) dist_nonneg (by positivity))
  · apply (abs_sub _ _).trans
    exact (add_le_add (hb x hx) (hb y hy)).trans ((show M+M ≤ (L:ℝ)+2*M by
      linarith [L.coe_nonneg]).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow h ha.le)))

def weightedTrace (δ c : ℝ) (f : Plane → ℝ) (x : Plane) :=
  Real.exp (δ*x.1) * annulusRadius c x.1^2 * euclideanTrace c f x

theorem weighted_end_holder (δ : ℝ) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ {S T : Set Plane} {c t θ M a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      MemScaledHolder S 2 α 1 u → scaledHolderNorm S 2 α 1 u ≤ M →
      (∀ x ∈ T, EndJacobiAt c t u x) → 0 < M → |a/annulusRadius c t| * M ≤ ε →
      let F := weightedTrace δ c (a • u)
      MemScaledHolder T 0 α 1 F ∧
      scaledHolderNorm T 0 α 1 F ≤ C * (a*M)^2 * Real.exp (δ*t) / annulusRadius c t := by
  obtain ⟨ε,L,hε,hL,h⟩ := end_jacobi_holder ha ha1
  obtain ⟨K,hK,hk⟩ := patch_weight_norm δ ha ha1
  refine ⟨ε,K*(L+L),hε,by positivity,?_⟩
  intro S T c t θ M a u hc hc1 ht hl ho hv hs hT hu hn hg hM hsmall F
  obtain ⟨hv₁,hv₂⟩ := h hc hc1 ht hl ho hv hs hT hu hn hg hM hsmall
  let R := annulusRadius c t
  have hp : 0 < R := annulusRadius_pos hc hc1 t
  let g := fun x => R * euclideanTrace c (a • u) x
  let w := fun x : Plane => patchWeight δ (Real.tanh t,x.1-t)
  let b := Real.exp (δ*t)*R
  have hb : 0 < b := by unfold b; positivity
  have he : F = fun x => w x * (b*g x) := by
    funext x
    unfold F weightedTrace w b g R
    rw [← patchWeight_eq c δ t]
    ring
  have h₁ (x) (hx : x ∈ T) : |b*g x| ≤ b*(L*(|a/R| * M)^2) := by
    rw [abs_mul,abs_of_pos hb]
    exact mul_le_mul_of_nonneg_left (hv₁ x hx) hb.le
  have h₂ (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      |b*g x-b*g y| ≤ b*(L*(|a/R| * M)^2)*dist x y^α := by
    rw [← mul_sub,abs_mul,abs_of_pos hb,mul_assoc b]
    exact mul_le_mul_of_nonneg_left (hv₂ x hx y hy) hb.le
  obtain ⟨hm,hm'⟩ := pair_norm ha ha1 (by positivity) (by positivity) (fun x => b*g x) h₁ h₂
  obtain ⟨hw,hw'⟩ := hk (T := T) (t := t) (fun x hx => (hg x hx).2.2.1)
  rw [he]
  refine ⟨hw.mul_zero_order T α 1 hm,(scaledHolderNorm_zero_order_mul_le T α 1 hw hm).trans ?_⟩
  apply (mul_le_mul hw' hm' ENNReal.toReal_nonneg hK).trans_eq
  unfold b
  change _ = _ / R
  rw [mul_pow |a/R|,sq_abs]
  field_simp

theorem polynomial_end_holder (N : ℕ) {δ α : ℝ} (hd : δ < 1) (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ {S T : Set Plane} {c t θ A a : ℝ} {u : Plane → ℝ},
      0 < c → c < 1 → Real.artanh c ≤ t → 1/2 ≤ annulusRadius c t →
      IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
      MemScaledHolder S 2 α 1 u → scaledHolderNorm S 2 α 1 u ≤ A*(1+t)^N →
      (∀ x ∈ T, EndJacobiAt c t u x) → 0 < A → |a| * A ≤ ε*neckScale c →
      let F := weightedTrace δ c (a • u)
      MemScaledHolder T 0 α 1 F ∧ scaledHolderNorm T 0 α 1 F ≤ C * (a*A)^2 / neckScale c := by
  obtain ⟨ε,L,hε,hL,h⟩ := weighted_end_holder δ ha ha1
  obtain ⟨B,hB,hb⟩ := EndWeight.decay_bound N (δ := 0) zero_lt_one
  obtain ⟨D,hD,hD'⟩ := EndWeight.decay_bound (N*2) hd
  refine ⟨ε/(2*B),2*L*D,by positivity,by positivity,?_⟩
  intro S T c t θ A a u hc hc1 ht hl ho hv hs hT hu hn hg hA hsmall F
  have ht0 := (Real.artanh_nonneg hc.le).trans ht
  have hp := neckScale_pos hc hc1
  have hR := annulusRadius_pos hc hc1 t
  have hr : neckScale c / 2 * Real.exp t ≤ annulusRadius c t := by
    rw [annulusRadius,Real.cosh_eq]
    nlinarith [mul_pos hp (Real.exp_pos (-t))]
  have hm : (1+t)^N ≤ B * Real.exp t := by
    have hh := hb t ht0
    simpa [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos t)] using hh
  have hsm : |a/annulusRadius c t| * (A*(1+t)^N) ≤ ε := by
    rw [abs_div,abs_of_pos hR,div_mul_eq_mul_div,div_le_iff₀ hR,← mul_assoc]
    apply (mul_le_mul hsmall hm (by positivity) (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hr hε.le)
    exact le_of_eq (by field_simp)
  obtain ⟨hf,hf'⟩ := h hc hc1 ht hl ho hv hs hT hu hn hg (by positivity) hsm
  refine ⟨hf,hf'.trans ?_⟩
  have hbase := div_le_div_of_nonneg_left
    (show 0 ≤ L*(a*(A*(1+t)^N))^2*Real.exp (δ*t) by positivity) (by positivity) hr
  apply hbase.trans
  have hh := mul_le_mul_of_nonneg_left (hD' t ht0)
    (show 0 ≤ 2*L*(a*A)^2/neckScale c by positivity)
  rw [Real.exp_neg,pow_mul] at hh
  convert hh using 1 <;> field_simp

end SteklovLean.Realization.Finite.AnnulusGraph



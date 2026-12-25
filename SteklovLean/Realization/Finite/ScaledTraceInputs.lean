module

public import Mathlib.LinearAlgebra.CrossProduct
public import SteklovLean.Realization.Finite.AnnulusGraphJacobiJet
public import SteklovLean.Realization.Finite.AnnulusGraphJetHolder
public import SteklovLean.Realization.Finite.ScaledHolderRadiusComparison

@[expose] public section

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ
set_option maxHeartbeats 1500000

variable {S T : Set Plane} {a r M : ℝ} {u : Plane → ℝ}
theorem scalar_pair {S : Set Plane} {a B r : ℝ} {v : Plane → ℝ}
    (ho : IsOpen S) (hv : Convex ℝ S) (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r)
    (hm : MemScaledHolder S 2 a r v) (hn : scaledHolderNorm S 2 a r v ≤ B)
    {x y : Plane} (hx : x ∈ closure S) (hy : y ∈ closure S)
    (h₁ : ContinuousAt v x) (h₂ : ContinuousAt v y) :
    r^a * ‖v x - v y‖ ≤ 2*B*dist x y^a := by
  have hr := hm.2.2.1
  have hb : 0 ≤ B := ENNReal.toReal_nonneg.trans hn
  have he : eScaledHolderNorm S 2 a r v ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hm.2.2.2.2.ne]
    exact ENNReal.ofReal_le_ofReal hn
  have ht := hm.weighted_lower_jet_holder_le hv ho.uniqueDiffOn hd (by decide : 0 < 2)
  rw [eHolderSeminormOn_jet_zero,Nat.cast_zero,zero_add] at ht
  have hh := ht.trans (mul_le_mul_right he _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hh
  have hl : (1:ℝ) ≤ 2 := by norm_num
  have hh' : ENNReal.ofReal (r^a) * eHolderSeminormOn S a v ≤ ENNReal.ofReal (2*B) := by
    exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le hl (show 1-a ≤ 1 by linarith [hm.1])) hb))
  have hxy : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have : NeBot (𝓝[S ×ˢ S] (x,y)) := mem_closure_iff_nhdsWithin_neBot.mp hxy
  have hleft : ContinuousAt (fun z : Plane × Plane => r^a * ‖v z.1-v z.2‖) (x,y) :=
    continuousAt_const.mul ((h₁.comp (f := Prod.fst) continuousAt_fst).sub (h₂.comp (f := Prod.snd) continuousAt_snd)).norm
  have hright : ContinuousAt (fun z : Plane × Plane => 2*B * dist z.1 z.2^a) (x,y) :=
    continuousAt_const.mul ((continuousAt_fst.dist continuousAt_snd).rpow_const (Or.inr hm.1.le))
  refine le_of_tendsto_of_tendsto (hleft.continuousWithinAt (s := S ×ˢ S)) hright.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun z hz => ?_)
  exact holder_pair (by positivity) (by positivity) hh' hz.1 hz.2

theorem scalar_gradient_pair (ho : IsOpen S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r)
    (hm : MemScaledHolder S 2 a r u) (hn : scaledHolderNorm S 2 a r u ≤ M)
    {x y : Plane} (hx : x ∈ closure S) (hy : y ∈ closure S)
    (h₁ : ContDiffAt ℝ 2 u x) (h₂ : ContDiffAt ℝ 2 u y) :
    r^a * (r * ‖fderiv ℝ u x - fderiv ℝ u y‖) ≤ 2*M*dist x y^a := by
  have hr := hm.2.2.1
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans hn
  have he : eScaledHolderNorm S 2 a r u ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hm.2.2.2.2.ne]
    exact ENNReal.ofReal_le_ofReal hn
  have ht := hm.weighted_lower_jet_holder_le hv ho.uniqueDiffOn hd (by decide : 1 < 2)
  rw [eHolderSeminormOn_jet_one S ho.uniqueDiffOn] at ht
  have hh := ht.trans (mul_le_mul_right he _)
  rw [← ENNReal.ofReal_mul (by positivity)] at hh
  have hxy : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have : NeBot (𝓝[S ×ˢ S] (x,y)) := mem_closure_iff_nhdsWithin_neBot.mp hxy
  have hleft : ContinuousAt (fun z : Plane × Plane =>
      r^a * (r * ‖fderiv ℝ u z.1-fderiv ℝ u z.2‖)) (x,y) :=
    continuousAt_const.mul (continuousAt_const.mul
      (((h₁.fderiv_right (m := 1) (by norm_num)).continuousAt.comp
        (f := Prod.fst) continuousAt_fst).sub
       ((h₂.fderiv_right (m := 1) (by norm_num)).continuousAt.comp
        (f := Prod.snd) continuousAt_snd)).norm)
  have hright : ContinuousAt (fun z : Plane × Plane => 2*M * dist z.1 z.2^a) (x,y) :=
    continuousAt_const.mul ((continuousAt_fst.dist continuousAt_snd).rpow_const (Or.inr hm.1.le))
  refine le_of_tendsto_of_tendsto (hleft.continuousWithinAt (s := S ×ˢ S)) hright.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun z hz => ?_)
  have hi := holder_pair (by positivity) (by positivity) hh hz.1 hz.2
  rw [fderivWithin_of_isOpen ho hz.1,fderivWithin_of_isOpen ho hz.2,Real.rpow_add hr,
    Real.rpow_natCast,pow_one,mul_comm r,mul_assoc] at hi
  have hpow : (2:ℝ)^(1-a) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show 1-a ≤ 1 by linarith [hm.1])
  exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hM) (by positivity))

def scaledVariation (r : ℝ) (u : Plane → ℝ) (x : Plane) :=
  r • jet 0 (fun z => u z • annulusNormal z.1 z.2) x.1 x.2 r

theorem variation_control (ha : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {c t θ r M : ℝ} {S T : Set Plane} {u : Plane → ℝ},
    0 < c → c < 1 → ‖annulusPosition c t θ‖ ≤ 4 →
    IsOpen S → Convex ℝ S → S ⊆ ball (t,θ) 1 → T ⊆ closure S →
    (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) → r ≤ 1 →
    MemScaledHolder S 2 a r u → scaledHolderNorm S 2 a r u ≤ M →
    (∀ x ∈ T, ContDiffAt ℝ 2 u x) →
    (∀ x ∈ T, ‖scaledVariation r u x‖ ≤ C*M) ∧
    ∀ x ∈ T, ∀ y ∈ T, r^a * dist (scaledVariation r u x) (scaledVariation r u y) ≤
      2*(C*M)*dist x y^a := by
  obtain ⟨B,_,hB,_,_,hphase⟩ := phase_control 2 ha ha1
  let C := (productConstant 2 : ℝ)*B
  refine ⟨C,by unfold C; positivity,?_⟩
  intro c t θ r M S T u hc hc1 hp ho hv hs ht hd hr1 hu hn hg
  have hr := hu.2.2.1
  obtain ⟨h,hh,_⟩ := hphase c t θ hc hc1 hp
  have h₀ := memScaledHolder_subset ho.uniqueDiffOn isOpen_ball.uniqueDiffOn hs h
  have h₀' := (scaledHolderNorm_subset_le ho.uniqueDiffOn isOpen_ball.uniqueDiffOn hs h).trans hh
  let L := ContinuousLinearMap.snd ℝ E E
  have hl : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ..
  have h₁ := memScaledHolder_linear_post ho.uniqueDiffOn L h₀
  have hv' := h₁.change_radius hr
  have hv'' : scaledHolderNorm S 2 a r (L ∘ normalPhase c) ≤ B := by
    apply (scaledHolderNorm_radius_le h₁ hr le_rfl (by simpa using hr1 : r ≤ 1*1)).trans
    rw [one_pow,one_mul]
    exact (scaledHolderNorm_linear_post_le ho.uniqueDiffOn L h₀).trans
      ((mul_le_of_le_one_left ENNReal.toReal_nonneg hl).trans h₀')
  let g := fun x : Plane => u x • annulusNormal x.1 x.2
  have hm : MemScaledHolder S 2 a r g := hu.smul hv ho.uniqueDiffOn (by positivity : 0 < 2*r) hd hv'
  have hM := ENNReal.toReal_nonneg.trans hn
  have hm' : scaledHolderNorm S 2 a r g ≤ C*M := by
    apply (scaledHolderNorm_bilinear_le hv ho.uniqueDiffOn 2 (ContinuousLinearMap.lsmul ℝ ℝ)
      hu hv' hd).trans
    unfold C
    rw [mul_right_comm _ B M]
    exact mul_le_mul (mul_le_mul (mul_le_of_le_one_right (by positivity)
      ContinuousLinearMap.opNorm_lsmul_le) hn ENNReal.toReal_nonneg (by positivity))
      hv'' ENNReal.toReal_nonneg (by positivity)
  have hgg (x) (hx : x ∈ T) : ContDiffAt ℝ 2 g x :=
    (hg x hx).smul ((global_phase_smooth c x).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).snd
  constructor
  · intro x hx
    have hj (j : ℕ) (hj : j ≤ 2) := (closed_jet_bound ho hm hj (ht hx) (hgg x hx)).trans hm'
    have hb := jet_bound (t := x.1) (θ := x.2) (hgg x hx) hr (M := C*M) (by simpa using hj 1 (by decide)) (hj 2 le_rfl)
    rw [scaledVariation,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_comm]
    exact (le_div_iff₀ hr).mp hb
  intro x hx y hy
  rw [dist_eq_norm,scaledVariation,scaledVariation,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  exact closed_jet_pair ho hv hd hm hm' (ht hx) (ht hy) (hgg x hx) (hgg y hy)



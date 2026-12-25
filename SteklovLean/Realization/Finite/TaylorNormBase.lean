module

public import SteklovLean.Realization.Finite.GraphTaylorVariableJet
public import SteklovLean.Realization.Finite.ShiftZeroNorm

@[expose] public section

/-! Zero-order Taylor estimate from actual derivative and shift bounds. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set
namespace SteklovLean.Realization.Finite
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local instance taylorBaseNormedGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
local instance taylorBaseNormedSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance

/-- Quadratic control of the actual Taylor remainder in the zero-order
scaled norm, using bounds on the second and third base derivatives. -/
theorem graphTaylorRemainder_zero_bound
    {S T : Set E} (hS : Convex ℝ S) (ho : IsOpen S)
    (hT : Convex ℝ T) (ht : IsOpen T)
    (f : E → F) (d : E → E) {a r K H η : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hr : 0 < r)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hη : 0 ≤ η)
    (hf : ContDiffOn ℝ 2 f T) (hd : DifferentiableOn ℝ d S)
    (hk : ∀ x ∈ T, ∀ y ∈ T, ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ K*‖x-y‖)
    (hh : ∀ x ∈ T, ∀ y ∈ T,
      ‖fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ f) y‖ ≤ H*‖x-y‖)
    (hds : ∀ x ∈ S, ‖d x‖ ≤ η*r)
    (hdd : ∀ x ∈ S, ‖fderiv ℝ d x‖ ≤ η)
    (hb : S ⊆ T) (hs : ∀ x ∈ S, x+d x ∈ T) :
    ScaledHolder.MemScaledHolder S 0 a r (fun x => graphTaylorRemainder f x (d x)) ∧
      ScaledHolder.scaledHolderNorm S 0 a r (fun x => graphTaylorRemainder f x (d x)) ≤
        (K*r^2 + (H*r^3+K*r^2)*2^(1-a))*η^2 := by
  let V := fun x => graphTaylorRemainder f x (d x)
  have hdiff (x) (hx : x ∈ S) : DifferentiableAt ℝ V x :=
    (graphTaylorRemainder_variable_hasFDerivAt f d x
      (hf.contDiffAt (ht.mem_nhds (hb hx)))
      ((hf.differentiableOn (by norm_num) _ (hs x hx)).differentiableAt
        (ht.mem_nhds (hs x hx)))
      ((hd x hx).differentiableAt (ho.mem_nhds hx))).differentiableAt
  have hv (x) (hx : x ∈ S) : ‖V x‖ ≤ (K*r^2)*η^2 := by
    have h := convex_taylor_remainder_bound hT f
      (fun z hz => (hf.differentiableOn (by norm_num) z hz).differentiableAt (ht.mem_nhds hz))
      hK hk (hb hx) (hs x hx)
    have h' : ‖V x‖ ≤ K*‖d x‖^2 := by
      simpa only [V, graphTaylorRemainder, add_sub_cancel_left] using h
    calc
      _ ≤ K*(η*r)^2 := h'.trans (by gcongr; exact hds x hx)
      _ = _ := by ring
  have hvd (x) (hx : x ∈ S) : ‖fderiv ℝ V x‖ ≤ ((H*r^2+K*r)*η^2) := by
    have h := graphTaylorRemainder_variable_fderiv_bound hT ht f d hf hK hH hk hh x
      (hb hx) (hs x hx) ((hd x hx).differentiableAt (ho.mem_nhds hx))
    calc
      _ ≤ H*‖d x‖^2+K*‖d x‖*‖fderiv ℝ d x‖ := h
      _ ≤ H*(η*r)^2+K*(η*r)*η := by gcongr <;> first | exact hds x hx | exact hdd x hx
      _ = _ := by ring
  have hvl (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖V x-V y‖ ≤ ((H*r^2+K*r)*η^2)*‖x-y‖ :=
    hS.norm_image_sub_le_of_norm_fderiv_le hdiff hvd hy hx
  have hh' (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖V x-V y‖ ≤ (((H*r^3+K*r^2)*2^(1-a))*η^2)*(‖x-y‖/r)^a := by
    by_cases he : x = y
    · subst y
      simp only [sub_self, norm_zero]
      positivity
    have hp : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hxy : ‖x-y‖ ≤ 2*r ∨ 2*r ≤ ‖x-y‖ := le_or_gt _ _ |>.imp_right le_of_lt
    rcases hxy with hxy|hxy
    · have hpow : (‖x-y‖/r) ≤ 2^(1-a)*(‖x-y‖/r)^a := by
        have hq : 0 < ‖x-y‖/r := div_pos hp hr
        calc
          _ = (‖x-y‖/r)^(1-a)*(‖x-y‖/r)^a := by rw [← Real.rpow_add hq]; simp
          _ ≤ _ := by
            gcongr
            exact (div_le_iff₀ hr).mpr (by linarith)
      calc
        _ ≤ ((H*r^2+K*r)*η^2)*‖x-y‖ := hvl x hx y hy
        _ = ((H*r^3+K*r^2)*η^2)*(‖x-y‖/r) := by field_simp
        _ ≤ ((H*r^3+K*r^2)*η^2)*(2^(1-a)*(‖x-y‖/r)^a) := by gcongr
        _ = _ := by ring
    · have hq : 1 ≤ ‖x-y‖/r := (le_div_iff₀ hr).mpr (by linarith)
      have hpow : 1 ≤ (‖x-y‖/r)^a := Real.one_le_rpow hq ha.le
      have h2 : 2 ≤ (‖x-y‖/r) := (le_div_iff₀ hr).mpr hxy
      have hfac : 1 ≤ (2:ℝ)^(1-a) := Real.one_le_rpow (by norm_num) (by linarith)
      calc
        _ ≤ ‖V x‖+‖V y‖ := norm_sub_le _ _
        _ ≤ 2*(K*r^2)*η^2 := by linarith [hv x hx,hv y hy]
        _ ≤ _ := by
          have hbig : 2 ≤ (2:ℝ)^(1-a)*(‖x-y‖/r)^a := by
            calc
              (2:ℝ) = 2^(1-a)*2^a := by rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]; simp
              _ ≤ _ := by gcongr
          have hcoef : K*r^2 ≤ H*r^3+K*r^2 := by nlinarith [show 0 ≤ H*r^3 by positivity]
          have := mul_le_mul_of_nonneg_right hbig (show 0 ≤ (K*r^2)*η^2 by positivity)
          have := mul_le_mul_of_nonneg_right hcoef
            (show 0 ≤ ((2:ℝ)^(1-a)*(‖x-y‖/r)^a)*η^2 by positivity)
          nlinarith only [this, ‹2 * (K*r^2*η^2) ≤ _›]
  obtain ⟨hm,hn⟩ := scaledHolder_zero_bound ha ha1 hr
    (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
    (show 0 ≤ (K*r^2)*η^2 by positivity)
    (show 0 ≤ ((H*r^3+K*r^2)*2^(1-a))*η^2 by positivity) hv hh'
  exact ⟨hm,hn.trans_eq (by ring)⟩

end SteklovLean.Realization.Finite



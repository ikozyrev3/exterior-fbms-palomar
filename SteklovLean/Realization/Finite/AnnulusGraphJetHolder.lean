module

public import SteklovLean.Realization.Finite.AnnulusGraphTraceDifference
public import SteklovLean.Realization.Finite.AnnulusGraphTraceTransfer

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

variable {S : Set Plane} {a r M : ℝ} {X : Plane → E}

theorem holder_pair {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Plane → F}
    {w : ℝ} (hw : 0 ≤ w) (hM : 0 ≤ M)
    (h : ENNReal.ofReal w * eHolderSeminormOn S a f ≤ ENNReal.ofReal M)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    w * ‖f x - f y‖ ≤ M * dist x y ^ a := by
  by_cases he : x = y
  · rw [he,sub_self,norm_zero,mul_zero]; positivity
  have hh := (mul_le_mul_right (ofReal_holderQuotient_le S a f x y hx hy)
    (ENNReal.ofReal w)).trans h
  rw [← ENNReal.ofReal_mul hw,← mul_div_assoc,ENNReal.ofReal_le_ofReal_iff hM,
    div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr he) a)] at hh
  exact hh

theorem derivative_pair (ho : IsOpen S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r)
    (hm : MemScaledHolder S 2 a r X) (hn : scaledHolderNorm S 2 a r X ≤ M)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    r^a * (r * ‖fderiv ℝ X x-fderiv ℝ X y‖) ≤ (2:ℝ)^(1-a)*M * dist x y^a ∧
    r^a * (r^2 * ‖fderiv ℝ (fderiv ℝ X) x-fderiv ℝ (fderiv ℝ X) y‖) ≤ M * dist x y^a := by
  have hr := hm.2.2.1
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans hn
  have he : eScaledHolderNorm S 2 a r X ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hm.2.2.2.2.ne]
    exact ENNReal.ofReal_le_ofReal hn
  have h₁ := hm.weighted_lower_jet_holder_le hv ho.uniqueDiffOn hd (by decide : 1 < 2)
  rw [eHolderSeminormOn_jet_one S ho.uniqueDiffOn] at h₁
  have h₂ : ENNReal.ofReal (r^((↑(2:ℕ):ℝ)+a)) *
      eHolderSeminormOn S a (iteratedFDerivWithin ℝ 2 X S) ≤ ENNReal.ofReal M :=
    (le_add_self (a := _) (b := _)).trans he
  rw [← eHolderSeminormOn_derivative_jet S ho.uniqueDiffOn X 1,
    eHolderSeminormOn_jet_one S ho.uniqueDiffOn] at h₂
  have eq {z : Plane} (hz : z ∈ S) :
      fderivWithin ℝ (fderivWithin ℝ X S) S z = fderiv ℝ (fderiv ℝ X) z := by
    rw [fderivWithin_of_isOpen ho hz]
    exact Filter.EventuallyEq.fderiv_eq (Filter.Eventually.mono (ho.mem_nhds hz)
      fun _ hw => fderivWithin_of_isOpen ho hw)
  have h₁' := h₁.trans (mul_le_mul_right he _)
  rw [← ENNReal.ofReal_mul (by positivity)] at h₁'
  have hi := holder_pair (by positivity) (by positivity) h₁' hx hy
  have hj := holder_pair (by positivity) hM h₂ hx hy
  rw [fderivWithin_of_isOpen ho hx,fderivWithin_of_isOpen ho hy,Real.rpow_add hr,
    Real.rpow_natCast,pow_one,mul_comm r,mul_assoc] at hi
  rw [eq hx,eq hy,Real.rpow_add hr,Real.rpow_natCast,mul_comm (r^2),mul_assoc] at hj
  exact ⟨hi,hj⟩

theorem jet_pair (ho : IsOpen S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r)
    (hm : MemScaledHolder S 2 a r X) (hn : scaledHolderNorm S 2 a r X ≤ M)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) :
    r^a * (r * ‖jet 0 X x.1 x.2 r - jet 0 X y.1 y.2 r‖) ≤
      2*M * dist x y^a := by
  have hr := hm.2.2.1
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans hn
  obtain ⟨h₁,h₂⟩ := derivative_pair ho hv hd hm hn hx hy
  let A := fderiv ℝ X x - fderiv ℝ X y
  let B := fderiv ℝ (fderiv ℝ X) x - fderiv ℝ (fderiv ℝ X) y
  have hp (v : Plane) (h : ‖v‖ = 1) :
      r^a * (r * ‖A v‖) ≤ 2*M * dist x y^a := by
    have ht : (2:ℝ)^(1-a) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show 1-a ≤ 1 by linarith [hm.1])
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (by simpa [h] using A.le_opNorm v : ‖A v‖ ≤ ‖A‖) hr.le) (by positivity)).trans
      (h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hM) (by positivity)))
  have hq (v w : Plane) (h : ‖v‖ = 1) (h' : ‖w‖ = 1) :
      r^a * (r * ‖r • B v w‖) ≤ 2*M * dist x y^a := by
    have hl : ‖B v w‖ ≤ ‖B‖ := (by simpa [h'] using (B v).le_opNorm w : ‖B v w‖ ≤ ‖B v‖).trans
      (by simpa [h] using B.le_opNorm v)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,← mul_assoc r r,← sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (sq_nonneg _))
      (by positivity)).trans (h₂.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  have ht : ‖((1,0) : Plane)‖ = 1 := by simp [Prod.norm_def]
  have ha : ‖((0,1) : Plane)‖ = 1 := by simp [Prod.norm_def]
  have hj : jet 0 X x.1 x.2 r - jet 0 X y.1 y.2 r = linearJet 0 r A B := by
    rw [jet_eq (hm.2.2.2.1.contDiffAt (ho.mem_nhds hx)),jet_eq (hm.2.2.2.1.contDiffAt (ho.mem_nhds hy))]
    simp [linearJet,A,B,smul_sub]
  rw [hj]
  simp only [linearJet,Prod.norm_def,norm_zero,mul_max_of_nonneg _ _ hr.le,
    mul_max_of_nonneg _ _ (show 0 ≤ r^a by positivity),max_le_iff,mul_zero]
  exact ⟨by positivity,hp _ ht,hp _ ha,hq _ _ ht ht,hq _ _ ha ha,hq _ _ ht ha⟩

theorem jet_continuous {x : Plane} (h : ContDiffAt ℝ 2 X x) (r : ℝ) :
    ContinuousAt (fun z : Plane => jet 0 X z.1 z.2 r) x := by
  have h₁ := h.fderiv_right (m := 1) (by norm_num)
  have h₂ := h₁.fderiv_right (m := 0) (by norm_num)
  have hc : ContinuousAt (fun z => linearJet 0 r (fderiv ℝ X z)
      (fderiv ℝ (fderiv ℝ X) z)) x := by
    have ha := h₁.continuousAt
    have hb := h₂.continuousAt
    unfold linearJet
    fun_prop
  exact hc.congr (Filter.Eventually.mono (h.eventually (by simp))
    fun z hz => (jet_eq (t := z.1) (θ := z.2) hz 0 r).symm)

set_option maxHeartbeats 900000 in
theorem closed_jet_pair (ho : IsOpen S) (hv : Convex ℝ S)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r)
    (hm : MemScaledHolder S 2 a r X) (hn : scaledHolderNorm S 2 a r X ≤ M)
    {x y : Plane} (hx : x ∈ closure S) (hy : y ∈ closure S)
    (hX : ContDiffAt ℝ 2 X x) (hY : ContDiffAt ℝ 2 X y) :
    r^a * (r * ‖jet 0 X x.1 x.2 r - jet 0 X y.1 y.2 r‖) ≤
      2*M * dist x y^a := by
  have hxy : (x,y) ∈ closure (S ×ˢ S) := by rw [closure_prod_eq]; exact ⟨hx,hy⟩
  have : NeBot (𝓝[S ×ˢ S] (x,y)) := mem_closure_iff_nhdsWithin_neBot.mp hxy
  let J := fun z : Plane => jet 0 X z.1 z.2 r
  have hl : ContinuousAt (fun z : Plane × Plane => r^a * (r * ‖J z.1 - J z.2‖)) (x,y) :=
    continuousAt_const.mul (continuousAt_const.mul
      (((jet_continuous hX r).comp (f := Prod.fst) (x := (x,y)) continuousAt_fst).sub
        ((jet_continuous hY r).comp (f := Prod.snd) (x := (x,y)) continuousAt_snd)).norm)
  have hu : ContinuousAt (fun z : Plane × Plane => 2*M * dist z.1 z.2^a) (x,y) :=
    continuousAt_const.mul ((continuousAt_fst.dist continuousAt_snd).rpow_const (Or.inr hm.1.le))
  exact le_of_tendsto_of_tendsto (hl.continuousWithinAt (s := S ×ˢ S)) hu.continuousWithinAt
    (eventually_mem_nhdsWithin.mono fun z hz => jet_pair ho hv hd hm hn hz.1 hz.2)

set_option maxHeartbeats 1000000 in
theorem trace_holder_transfer (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧ ∀ {S T : Set Plane} {r a M B : ℝ}
      (X Y n : Plane → E), IsOpen S → Convex ℝ S → T ⊆ closure S →
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2*r) →
      MemScaledHolder S 2 a r (Y-X) → scaledHolderNorm S 2 a r (Y-X) ≤ M →
      0 ≤ B → 2*M ≤ δ*r →
      let J := fun x : Plane => jet (n x) X x.1 x.2 r
      (∀ x ∈ T, ContDiffAt ℝ 2 X x ∧ ContDiffAt ℝ 2 Y x ∧
        ‖J x‖ ≤ R ∧ regularJet (J x) ∧ b ≤ detJet (J x)) →
      (∀ x ∈ T, ∀ y ∈ T, r^a * ‖J x-J y‖ ≤ B * dist x y^a) →
      ENNReal.ofReal (r^a) * eHolderSeminormOn T a
        (fun x => r^2 * jetTrace (jet (n x) Y x.1 x.2 1) -
          r^2 * jetTrace (jet (n x) X x.1 x.2 1)) ≤
        ENNReal.ofReal (L*(B+δ+1)*(2*M)) := by
  obtain ⟨δ,L,hδ,hL,h⟩ := trace_holder_difference R hb
  refine ⟨δ,L,hδ,hL,?_⟩
  intro S T r a M B X Y n ho hv ht hd hm hn hB hs J hj hp
  let U := fun x : Plane => jet 0 (Y-X) x.1 x.2 r
  have hr := hm.2.2.1
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans hn
  have hu (x) (hx : x ∈ T) : ContDiffAt ℝ 2 (Y-X) x := (hj x hx).2.1.sub (hj x hx).1
  have hb' (x) (hx : x ∈ T) : r*‖U x‖ ≤ 2*M := by
    have hk (j : ℕ) (hj' : j ≤ 2) := (closed_jet_bound ho hm hj' (ht hx) (hu x hx)).trans hn
    have hh : ‖U x‖ ≤ M/r := jet_bound (hu x hx) hr (by simpa using hk 1 (by decide)) (hk 2 le_rfl)
    rw [mul_comm]
    exact (le_div_iff₀ hr).mp hh |>.trans (by linarith)
  have hh := h (S := T) (a := a) J U hr (by positivity) hB hs
    (fun x hx => ⟨(hj x hx).2.2.1,(hj x hx).2.2.2.1,(hj x hx).2.2.2.2,hb' x hx⟩)
    (fun x hx y hy => ⟨hp x hx y hy,closed_jet_pair ho hv hd hm hn (ht hx) (ht hy)
      (hu x hx) (hu y hy)⟩)
  have he (x) (hx : x ∈ T) :
      r * (jetTrace (J x+U x)-jetTrace (J x)) =
      r^2 * jetTrace (jet (n x) Y x.1 x.2 1) - r^2 * jetTrace (jet (n x) X x.1 x.2 1) := by
    have hj' : J x+U x = jet (n x) Y x.1 x.2 r := by
      unfold J U
      rw [← jet_sub (hx := (hj x hx).1) (hy := (hj x hx).2.1) (n x),add_sub_cancel]
    rw [hj']
    unfold J jet
    rw [trace_scale _ _ _ _ r,trace_scale _ _ _ _ r]
    ring
  refine le_trans (le_of_eq ?_) hh
  congr 1
  unfold eHolderSeminormOn
  refine iSup_congr fun x => iSup_congr fun y => ?_
  dsimp only
  rw [he x x.2,he y y.2]

end SteklovLean.Realization.Finite.AnnulusGraph



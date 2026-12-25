module

public import SteklovLean.Realization.Finite.AnnulusGraphTraceJet
public import SteklovLean.Realization.Finite.NativeCentrePullback

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.AnnulusGraph
open ScaledHolder
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

variable {X Y : Plane → E} {t θ r : ℝ}

def jet (n : E) (X : Plane → E) (t θ r : ℝ) :=
  surfaceJet n (fun x y => X (x,y)) t θ r

theorem partial_two {g : ℝ → Plane} {x : Plane} {s : ℝ} {v w : Plane}
    (h : ContDiffAt ℝ 2 X x) (hg : HasDerivAt g v s) (he : g s = x)
    {b : ℝ → E} (hb : b =ᶠ[𝓝 s] fun y => fderiv ℝ X (g y) w) :
    deriv b s = fderiv ℝ (fderiv ℝ X) x v w := by
  subst x
  have hd : ContDiffAt ℝ 1 (fderiv ℝ X) (g s) := h.fderiv_right (by norm_num)
  have ha := (hd.differentiableAt_one.hasFDerivAt.comp_hasDerivAt s hg).clm_apply
    (hasDerivAt_const s w)
  simp only [map_zero,add_zero,Function.comp_apply] at ha
  exact (ha.congr_of_eventuallyEq hb).deriv

def linearJet (n : E) (r : ℝ) (A : Plane →L[ℝ] E) (B : Plane →L[ℝ] Plane →L[ℝ] E) :
    SurfaceJet :=
  (n,A (1,0),A (0,1),r • B (1,0) (1,0),r • B (0,1) (0,1),r • B (1,0) (0,1))

theorem jet_eq (h : ContDiffAt ℝ 2 X (t,θ)) (n : E) (r : ℝ) :
    jet n X t θ r = linearJet n r (fderiv ℝ X (t,θ)) (fderiv ℝ (fderiv ℝ X) (t,θ)) := by
  have ht (x : ℝ) := (hasDerivAt_id' x).prodMk (hasDerivAt_const x θ)
  have ha (x y : ℝ) := (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  have hn := (h.eventually (by simp)).mono (fun _ h' => h'.differentiableAt (by simp))
  have ht' := (ht t).continuousAt.eventually hn
  have ha' := (ha t θ).continuousAt.eventually hn
  have htt := partial_two h (ht t) rfl (w := (1,0)) (b := deriv fun x => X (x,θ))
    (ht'.mono fun x h' => (h'.hasFDerivAt.comp_hasDerivAt x (ht x)).deriv)
  have haa := partial_two h (ha t θ) rfl (w := (0,1)) (b := deriv fun y => X (t,y))
    (ha'.mono fun y h' => (h'.hasFDerivAt.comp_hasDerivAt y (ha t y)).deriv)
  have hta := partial_two h (ht t) rfl (w := (0,1)) (b := fun x => deriv (fun y => X (x,y)) θ)
    (ht'.mono fun x h' => (h'.hasFDerivAt.comp_hasDerivAt θ (ha x θ)).deriv)
  have hd := (h.differentiableAt (by simp)).hasFDerivAt
  unfold jet surfaceJet linearJet
  rw [htt,haa,hta]
  exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk (hd.comp_hasDerivAt t (ht t)).deriv
    (congrArg₂ Prod.mk (hd.comp_hasDerivAt θ (ha t θ)).deriv rfl))

theorem jet_sub (hx : ContDiffAt ℝ 2 X (t,θ)) (hy : ContDiffAt ℝ 2 Y (t,θ))
    (n : E) (r : ℝ) :
    jet n Y t θ r - jet n X t θ r = jet 0 (Y-X) t θ r := by
  have he : fderiv ℝ (Y-X) =ᶠ[𝓝 (t,θ)] fderiv ℝ Y - fderiv ℝ X := by
    filter_upwards [hy.eventually (by simp),hx.eventually (by simp)] with x h₁ h₂
    exact fderiv_sub (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
  have hd {f : Plane → E} (h : ContDiffAt ℝ 2 f (t,θ)) :
      DifferentiableAt ℝ (fderiv ℝ f) (t,θ) :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  rw [jet_eq hy,jet_eq hx,jet_eq (X := Y-X) (hy.sub hx),he.fderiv_eq,he.eq_of_nhds,fderiv_sub (hd hy) (hd hx)]
  simp [linearJet,smul_sub]

theorem jet_bound (hx : ContDiffAt ℝ 2 X (t,θ)) (hr : 0 < r) {M : ℝ}
    (h1 : r * ‖iteratedFDeriv ℝ 1 X (t,θ)‖ ≤ M)
    (h2 : r^2 * ‖iteratedFDeriv ℝ 2 X (t,θ)‖ ≤ M) :
    ‖jet 0 X t θ r‖ ≤ M/r := by
  let A := fderiv ℝ X (t,θ)
  let B := fderiv ℝ (fderiv ℝ X) (t,θ)
  rw [norm_iteratedFDeriv_one] at h1
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at h2
  have mp := (mul_nonneg hr.le (norm_nonneg _)).trans h1
  have p (v : Plane) (hv : ‖v‖ = 1) : ‖A v‖ ≤ M/r := by
    rw [le_div_iff₀ hr,mul_comm]
    exact (mul_le_mul_of_nonneg_left (by simpa [hv] using A.le_opNorm v : ‖A v‖ ≤ ‖A‖) hr.le).trans h1
  have q (v w : Plane) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : ‖r • B v w‖ ≤ M/r := by
    have hl : ‖B v w‖ ≤ ‖B‖ := (by simpa [hw] using (B v).le_opNorm w : ‖B v w‖ ≤ ‖B v‖).trans
      (by simpa [hv] using B.le_opNorm v)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,le_div_iff₀ hr,mul_right_comm,← sq]
    exact (mul_le_mul_of_nonneg_left hl (sq_nonneg r)).trans h2
  have ht : ‖((1,0) : Plane)‖ = 1 := by simp [Prod.norm_def]
  have ha : ‖((0,1) : Plane)‖ = 1 := by simp [Prod.norm_def]
  rw [jet_eq hx]
  simp only [linearJet,Prod.norm_def,max_le_iff,norm_zero]
  exact ⟨div_nonneg mp hr.le,p _ ht,p _ ha,q _ _ ht ht,q _ _ ha ha,q _ _ ht ha⟩

theorem closed_jet_bound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set Plane} {x : Plane} {u : Plane → F} {a : ℝ} {j : ℕ}
    (ho : IsOpen S) (hm : MemScaledHolder S 2 a r u) (hj : j ≤ 2)
    (hx : x ∈ closure S) (hu : ContDiffAt ℝ 2 u x) :
    r^j * ‖iteratedFDeriv ℝ j u x‖ ≤ scaledHolderNorm S 2 a r u := by
  have : NeBot (𝓝[S] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hc : ContinuousAt (fun y => r^j * ‖iteratedFDeriv ℝ j u y‖) x :=
    continuousAt_const.mul (hu.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  exact le_of_tendsto (hc.continuousWithinAt (s := S))
    (eventually_mem_nhdsWithin.mono fun _ hy => scaled_jet_le_scaledHolderNorm ho hm hj hy)

theorem trace_transfer (R : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 ≤ L ∧
    ∀ {S : Set Plane} {t θ r a M : ℝ} {X Y : Plane → E} (n : E),
      IsOpen S → (t,θ) ∈ closure S → ContDiffAt ℝ 2 X (t,θ) →
      ContDiffAt ℝ 2 (Y-X) (t,θ) →
      MemScaledHolder S 2 a r (Y-X) → scaledHolderNorm S 2 a r (Y-X) ≤ M →
      M < δ*r →
      let x := jet n X t θ r
      let y := jet n Y t θ r
      ‖x‖ ≤ R → regularJet x → b ≤ detJet x →
      0 < detJet y ∧ ‖oriented y‖ = 1 ∧ inner ℝ (oriented y) y.2.1 = 0 ∧
      inner ℝ (oriented y) y.2.2.1 = 0 ∧ 0 < inner ℝ (oriented y) n ∧
      |r^2 * jetTrace (jet n Y t θ 1) - r^2 * jetTrace (jet n X t θ 1)| ≤ L*M := by
  obtain ⟨δ,L,hδ,hL,h⟩ := stable_trace R hb
  refine ⟨δ,L,hδ,hL,?_⟩
  intro S t θ r a M X Y n ho ht hx hdiff hm hn hsmall x y hR hreg hd
  have hr := hm.2.2.1
  have hy : ContDiffAt ℝ 2 Y (t,θ) := by
    rw [← sub_add_cancel Y X]
    exact hdiff.add hx
  have he : dist y x ≤ M/r := by
    rw [dist_eq_norm,jet_sub hx hy]
    refine jet_bound hdiff hr ?_ ((closed_jet_bound ho hm (le_refl 2) ht hdiff).trans hn)
    simpa only [pow_one] using (closed_jet_bound ho hm (show 1 ≤ 2 by decide) ht hdiff).trans hn
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h x hR hreg hd y (he.trans_lt ((div_lt_iff₀ hr).mpr hsmall))
  refine ⟨h₀,h₁,h₂,h₃,h₄,?_⟩
  calc
    _ = r * |jetTrace y - jetTrace x| := by
      unfold x y jet
      rw [trace_scale n (fun i j => Y (i,j)) t θ r,trace_scale n (fun i j => X (i,j)) t θ r,
        ← mul_sub,abs_mul,← mul_sub,abs_mul,abs_of_pos hr,
        abs_of_pos (sq_pos_of_pos hr),sq,mul_assoc]
    _ ≤ r * (L*(M/r)) := mul_le_mul_of_nonneg_left
      (h₅.trans (mul_le_mul_of_nonneg_left he hL)) hr.le
    _ = L*M := by field_simp



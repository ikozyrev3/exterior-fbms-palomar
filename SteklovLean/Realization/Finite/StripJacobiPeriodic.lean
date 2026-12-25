module

public import SteklovLean.Realization.Finite.PoleGlobalProductWeak
public import SteklovLean.Realization.Finite.StripJacobiWeak

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.StripJacobi

local notation "P" => (2 * Real.pi)
theorem pos : 0 < P := by positivity

def repeatTest (a : ℝ) (f : Plane → ℝ) (x : Plane) :=
  f (x.1,toIcoMod pos a x.2)

variable {a : ℝ} {f : Plane → ℝ}

theorem periodic (a : ℝ) (f : Plane → ℝ) (t : ℝ) :
    Function.Periodic (fun y => repeatTest a f (t,y)) P := by
  intro y
  simp only [repeatTest,toIcoMod_add_right]

theorem repeat_germ (hs : ∀ x ∈ tsupport f, x.2 ∈ Ioo a (a+P))
    {x : Plane} (hx : x.2 ∈ Icc a (a+P)) :
    repeatTest a f =ᶠ[𝓝 x] f := by
  have shift (b : ℝ) (h : x.2+b ∉ Ioo a (a+P)) :
      ∀ᶠ y : Plane in 𝓝 x, f (y.1,y.2+b) = 0 := by
    have hn : (x.1,x.2+b) ∉ tsupport f := fun hm => h (hs _ hm)
    have hc : Continuous (fun y : Plane => (y.1,y.2+b)) := by fun_prop
    filter_upwards [hc.continuousAt ((isClosed_tsupport f).isOpen_compl.mem_nhds hn)] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have mid : ∀ᶠ y : Plane in 𝓝 x, a-P < y.2 ∧ y.2 < a+P+P :=
    continuous_snd.continuousAt (Ioo_mem_nhds (by linarith [hx.1,pos] : a-P < x.2)
      (by linarith [hx.2,pos] : x.2 < a+P+P))
  have lo : ∀ᶠ y : Plane in 𝓝 x, y.2 < a → f (y.1,y.2+P) = f y := by
    rcases hx.1.eq_or_lt with h|h
    · filter_upwards [shift P (by simp [h]),shift 0 (by simp [h])] with y h₁ h₂ _
      simpa using h₁.trans h₂.symm
    · filter_upwards [continuous_snd.continuousAt (lt_mem_nhds h)] with y hy hl
      exact False.elim (not_lt_of_ge (le_of_lt hy) hl)
  have hi : ∀ᶠ y : Plane in 𝓝 x, a+P ≤ y.2 → f (y.1,y.2+(-P)) = f y := by
    rcases hx.2.eq_or_lt with h|h
    · filter_upwards [shift (-P) (by simp [h]),shift 0 (by simp [h])] with y h₁ h₂ _
      simpa using h₁.trans h₂.symm
    · filter_upwards [continuous_snd.continuousAt (gt_mem_nhds h)] with y hy hl
      exact False.elim (not_lt_of_ge hl hy)
  filter_upwards [mid,lo,hi] with y hm hl hh
  unfold repeatTest
  rcases lt_or_ge y.2 a with h|h
  · rw [← toIcoMod_add_right pos a y.2,(toIcoMod_eq_self pos).mpr
      ⟨by linarith [hm.1],by linarith⟩]
    exact hl h
  rcases lt_or_ge y.2 (a+P) with h'|h'
  · rw [(toIcoMod_eq_self pos).mpr ⟨h,h'⟩]
  · rw [show toIcoMod pos a y.2 = y.2+(-P) from (toIcoMod_eq_iff pos).mpr
      ⟨⟨by linarith,by linarith [hm.2]⟩,1,by simp⟩]
    exact hh h'

theorem repeat_smooth (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ tsupport f, x.2 ∈ Ioo a (a+P)) : ContDiff ℝ ∞ (repeatTest a f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let m := toIcoDiv pos a x.2
  let g := fun y : Plane => (y.1,y.2-m • P)
  have hx : (g x).2 ∈ Icc a (a+P) := Ico_subset_Icc_self (toIcoMod_mem_Ico pos a x.2)
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have he := (repeat_germ hs hx).comp_tendsto (hg.continuous.continuousAt)
  apply (hf.comp hg).contDiffAt.congr_of_eventuallyEq
  unfold repeatTest
  simpa only [Function.comp_def,g,repeatTest,toIcoMod_sub_zsmul] using he

theorem op_germ {g : Plane → ℝ} {x : Plane} (he : f =ᶠ[𝓝 x] g) : op f x = op g x := by
  have hh (v : Plane) : second v f x = second v g x := by
    have h : (fun y => fderiv ℝ f y v) =ᶠ[𝓝 x] fun y => fderiv ℝ g y v := by
      filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
      rw [hy]
    unfold second
    rw [h.fderiv_eq]
  unfold op
  rw [hh,hh,he.eq_of_nhds]

theorem repeat_integral (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∈ tsupport f, x.2 ∈ Ioo a (a+P)) (u : Plane → ℝ) :
    (∫ x : Plane, u x * cylinderJacobi (fun t θ => repeatTest a f (t,θ)) x.1 x.2
      ∂volume.prod (volume.restrict (Icc a (a+P)))) =
    ∫ x : Plane, u x * cylinderJacobi (fun t θ => f (t,θ)) x.1 x.2 := by
  have hh (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (x : Plane) :
      cylinderJacobi (fun t θ => g (t,θ)) x.1 x.2 = op g x :=
    (op_eq isOpen_univ hg.contDiffOn (mem_univ _)).symm
  simp_rw [hh _ (repeat_smooth hf hs),hh _ hf]
  let S : Set Plane := univ ×ˢ Icc a (a+P)
  have hμ : volume.prod (volume.restrict (Icc a (a+P))) = (volume : Measure Plane).restrict S := by
    change _ = (volume.prod volume).restrict (univ ×ˢ Icc a (a+P))
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hμ]
  have hsup : Function.support (fun x => u x * op f x) ⊆ S := by
    intro x hx
    have hm : x ∈ tsupport f := by
      by_contra hn
      have h0 : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hn] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      apply hx
      change u x * op f x = 0
      rw [op_germ h0]
      simp [op,second]
    exact ⟨mem_univ _,Ioo_subset_Icc_self (hs x hm)⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := S) (f := fun x => u x * op f x) (fun x hx => not_ne_iff.mp (fun h => hx (hsup h)))]
  apply setIntegral_congr_fun (MeasurableSet.prod MeasurableSet.univ measurableSet_Icc)
  intro x hx
  dsimp only
  rw [op_germ (repeat_germ hs hx.2)]

variable {c : ℝ} {s : Set Plane}

theorem boundary_strong (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (ϑ : AddCircle P) (hs : IsOpen s)
    (hsub : s ⊆ Ioi (Real.artanh c) ×ˢ Ioo a (a+P))
    (hu : ContDiffOn ℝ ∞ (fun x : Plane => boundaryCylinderPolePullback c ϑ x.1 x.2) s)
    {t θ : ℝ} (hx : (t,θ) ∈ s) :
    cylinderJacobi (boundaryCylinderPolePullback c ϑ) t θ = 0 := by
  let u := fun x : Plane => boundaryCylinderPolePullback c ϑ x.1 x.2
  apply cylinder_strong (u := u) hs hu _ hx
  intro ψ hψ hK ht
  have hθ : ∀ x ∈ tsupport ψ, x.2 ∈ Ioo a (a+P) := fun _ hm => (hsub (ht hm)).2
  rw [← repeat_integral hψ hθ u]
  refine (boundaryPole_smooth_periodic_product_zero hc hc1 hd ϑ (repeatTest a ψ)
    (repeat_smooth hψ hθ) (periodic a ψ) (Prod.fst '' tsupport ψ)
    (hK.image continuous_fst) ?_ ?_ a).2
  · rintro _ ⟨x,hx,rfl⟩
    exact (hsub (ht hx)).1
  · intro r hr y
    change ψ (r,toIcoMod pos a y) = 0
    exact image_eq_zero_of_notMem_tsupport (fun h => hr ⟨(r,toIcoMod pos a y),h,rfl⟩)

theorem interior_strong (hc : 0 < c) (hc1 : c < 1) (hd : criticality c ≠ 0)
    (p : InteriorCylinderPole c) (hs : IsOpen s)
    (hsub : s ⊆ Ioi (Real.artanh c) ×ˢ Ioo a (a+P))
    (hoff : ∀ m : ℤ, ((p.1.1 : ℝ),m • P) ∉ s)
    (hu : ContDiffOn ℝ ∞ (fun x : Plane => interiorCylinderPolePullback c p x.1 x.2) s)
    {t θ : ℝ} (hx : (t,θ) ∈ s) :
    cylinderJacobi (interiorCylinderPolePullback c p) t θ = 0 := by
  let u := fun x : Plane => interiorCylinderPolePullback c p x.1 x.2
  apply cylinder_strong (u := u) hs hu _ hx
  intro ψ hψ hK ht
  have hθ : ∀ x ∈ tsupport ψ, x.2 ∈ Ioo a (a+P) := fun _ hm => (hsub (ht hm)).2
  rw [← repeat_integral hψ hθ u]
  have hrad : Prod.fst '' tsupport ψ ⊆ Ioi (Real.artanh c) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hsub (ht hx)).1
  have hz : ∀ r ∉ Prod.fst '' tsupport ψ, ∀ y, repeatTest a ψ (r,y) = 0 :=
    fun r hr y => show ψ (r,toIcoMod pos a y) = 0 from image_eq_zero_of_notMem_tsupport (fun h => hr ⟨(r,toIcoMod pos a y),h,rfl⟩)
  have h0 : repeatTest a ψ (p.1.1,0) = 0 := by
    unfold repeatTest
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hoff (-toIcoDiv pos a 0)
    rw [neg_smul,← zero_sub]
    exact ht h
  exact (interiorPole_smooth_periodic_product_delta hc hc1 hd p (repeatTest a ψ)
    (repeat_smooth hψ hθ) (periodic a ψ) _ (hK.image continuous_fst) hrad hz a).2.trans
    (by rw [h0,mul_zero])



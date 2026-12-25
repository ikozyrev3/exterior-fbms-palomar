module

public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
public import SteklovLean.Realization.Flux.AnnulusFlux

@[expose] public section

/-!
# Level curves in polar coordinates

`level_graph`: the level set of a function `q(φ,r)` of class `C²` that increases in `r` is a graph `r = g(φ)` of class `C²`, also
when `φ` runs through a closed interval and `q` is only given there. `extend_two`: a `C²` function on a closed interval has a `C²`
extension to the line.
-/

noncomputable section
open Set Filter Topology Metric Function
open scoped ContDiff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Flux
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale SteklovLean.Realization.Finite.StackOuter
local notation "Plane" => ℝ × ℝ

theorem extend_step {a b : ℝ} (hab : a < b) {f G : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Icc a b)) (hG : Continuous G)
    (e : EqOn G (derivWithin f (Icc a b)) (Icc a b)) :
    ∃ F : ℝ → ℝ, (∀ x, HasDerivAt F (G x) x) ∧ EqOn F f (Icc a b) := by
  let F := fun x => f a+∫ t in a..x, G t
  have d (x : ℝ) : HasDerivAt F (G x) x := (hG.integral_hasStrictDerivAt a x).hasDerivAt.const_add _
  refine ⟨F,d,fun x hx => ?_⟩
  refine eq_of_derivWithin_eq (a := a) (b := b) (fun x _ => (d x).differentiableAt.differentiableWithinAt) hf (fun x hx => ?_) (by simp [F]) x hx
  rw [(d x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab x (Ico_subset_Icc_self hx))]
  exact e (Ico_subset_Icc_self hx)

/-- **Extension of a `C²` function from a closed interval.** -/
theorem extend_two {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 2 F ∧ EqOn F f (Icc a b) := by
  have u := uniqueDiffOn_Icc hab
  have h₁ : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) := hf.derivWithin u (by norm_num)
  have h₂ : ContinuousOn (derivWithin (derivWithin f (Icc a b)) (Icc a b)) (Icc a b) := h₁.continuousOn_derivWithin u le_rfl
  obtain ⟨F₁,d₁,e₁⟩ := extend_step hab (h₁.differentiableOn (by norm_num)) (h₂.domRestrict.Icc_extend' (h := hab.le))
    fun x hx => IccExtend_of_mem hab.le _ hx
  have c₁ : Continuous F₁ := continuous_iff_continuousAt.mpr fun x => (d₁ x).continuousAt
  obtain ⟨F,d,e⟩ := extend_step hab (hf.differentiableOn (by norm_num)) c₁ e₁
  refine ⟨F,?_,e⟩
  have e₂ : deriv F = F₁ := funext fun x => (d x).deriv
  have e₃ : deriv F₁ = _ := funext fun x => (d₁ x).deriv
  have s₁ : ContDiff ℝ 1 F₁ := contDiff_one_iff_deriv.mpr ⟨fun x => (d₁ x).differentiableAt,by
    rw [e₃]; exact h₂.domRestrict.Icc_extend'⟩
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_deriv]
  exact ⟨fun x => (d x).differentiableAt,by simp,by rw [e₂]; exact s₁⟩

/-- **The level curve** of a function that increases in the second variable. -/
theorem level_graph {I : Set ℝ} (uI : UniqueDiffOn ℝ I) {a b lo hi c : ℝ} {q : Plane → ℝ} (hq : ContDiffOn ℝ 2 q (I ×ˢ Ioo a b))
    (pos : ∀ y ∈ I ×ˢ Ioo a b, 0 < fderivWithin ℝ q (I ×ˢ Ioo a b) y (0,1)) (h₁ : a < lo) (h₂ : lo ≤ hi) (h₃ : hi < b)
    (val : ∀ φ ∈ I, q (φ,lo) ≤ c ∧ c ≤ q (φ,hi)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g I ∧ ∀ φ ∈ I, g φ ∈ Icc lo hi ∧ ∀ r ∈ Ioo a b, q (φ,r) = c ↔ r = g φ := by
  set W := I ×ˢ Ioo a b with hW
  have uW : UniqueDiffOn ℝ W := uI.prod isOpen_Ioo.uniqueDiffOn
  have dq {y : Plane} (hy : y ∈ W) : HasFDerivWithinAt q (fderivWithin ℝ q W y) W y :=
    (hq.differentiableOn (by norm_num) y hy).hasFDerivWithinAt
  have slice {φ r : ℝ} (hφ : φ ∈ I) (hr : r ∈ Ioo a b) : HasDerivAt (fun t => q (φ,t)) (fderivWithin ℝ q W (φ,r) (0,1)) r := by
    have l : HasDerivWithinAt (fun t : ℝ => ((φ,t) : Plane)) (0,1) (Ioo a b) r :=
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)).hasDerivWithinAt
    exact ((dq ⟨hφ,hr⟩).comp_hasDerivWithinAt r l fun t ht => ⟨hφ,ht⟩).hasDerivAt (isOpen_Ioo.mem_nhds hr)
  have mono {φ : ℝ} (hφ : φ ∈ I) : StrictMonoOn (fun t => q (φ,t)) (Ioo a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo a b) (fun r hr => (slice hφ hr).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioo] at hr
    rw [(slice hφ hr).deriv]
    exact pos _ ⟨hφ,hr⟩
  have sub : Icc lo hi ⊆ Ioo a b := fun r hr => ⟨h₁.trans_le hr.1,hr.2.trans_lt h₃⟩
  have ex : ∀ φ, ∃ r, φ ∈ I → r ∈ Icc lo hi ∧ q (φ,r) = c := fun φ => by
    by_cases hφ : φ ∈ I
    · obtain ⟨r,hr,e⟩ := intermediate_value_Icc h₂ (f := fun t => q (φ,t))
        (fun r hr => (slice hφ (sub hr)).continuousAt.continuousWithinAt) (val φ hφ)
      exact ⟨r,fun _ => ⟨hr,e⟩⟩
    · exact ⟨0,fun h => (hφ h).elim⟩
  choose g hg using ex
  have mem {φ : ℝ} (hφ : φ ∈ I) : ((φ,g φ) : Plane) ∈ W := ⟨hφ,sub (hg φ hφ).1⟩
  have cφ {φ r : ℝ} (hφ : φ ∈ I) (hr : r ∈ Ioo a b) : Tendsto (fun t => q (t,r)) (𝓝[I] φ) (𝓝 (q (φ,r))) := by
    have l : ContinuousWithinAt (fun t : ℝ => ((t,r) : Plane)) I φ := by fun_prop
    exact ContinuousWithinAt.comp (g := q) (f := fun t : ℝ => ((t,r) : Plane)) (t := W) (x := φ)
      (hq.continuousOn (φ,r) ⟨hφ,hr⟩) l fun t ht => ⟨ht,hr⟩
  have cg : ContinuousOn g I := fun φ hφ => by
    have g₀ := sub (hg φ hφ).1
    refine tendsto_order.mpr ⟨fun l hl => ?_,fun l hl => ?_⟩
    · obtain ⟨r,r₁,r₂⟩ := exists_between (max_lt hl g₀.1)
      have hr : r ∈ Ioo a b := ⟨(le_max_right _ _).trans_lt r₁,r₂.trans g₀.2⟩
      have v := mono hφ hr g₀ r₂
      simp only [(hg φ hφ).2] at v
      filter_upwards [(cφ hφ hr).eventually_lt_const v,self_mem_nhdsWithin] with t ht hI
      rw [← (hg t hI).2] at ht
      exact ((le_max_left _ _).trans_lt r₁).trans (((mono hI).lt_iff_lt hr (sub (hg t hI).1)).mp ht)
    · obtain ⟨r,r₁,r₂⟩ := exists_between (lt_min hl g₀.2)
      have hr : r ∈ Ioo a b := ⟨g₀.1.trans r₁,r₂.trans_le (min_le_right _ _)⟩
      have v := mono hφ g₀ hr r₁
      simp only [(hg φ hφ).2] at v
      filter_upwards [(cφ hφ hr).eventually_const_lt v,self_mem_nhdsWithin] with t ht hI
      rw [← (hg t hI).2] at ht
      exact (((mono hI).lt_iff_lt (sub (hg t hI).1) hr).mp ht).trans (r₂.trans_le (min_le_left _ _))
  let H := fun y : Plane => -(fderivWithin ℝ q W y (1,0))/fderivWithin ℝ q W y (0,1)
  have dg (φ : ℝ) (hφ : φ ∈ I) : HasDerivWithinAt g (H (φ,g φ)) I φ := by
    have m := mem hφ
    set A := fderivWithin ℝ q W (φ,g φ) with hA
    have p := pos _ m
    let B : Plane →L[ℝ] Plane := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod A
    have det : planeDet B ≠ 0 := by
      have : planeDet B = A (0,1) := by simp [planeDet,B]
      rw [this]; exact p.ne'
    let B' : Plane ≃L[ℝ] Plane := (LinearEquiv.ofInjectiveEndo B.toLinearMap (inj_of_det det)).toContinuousLinearEquiv
    have eB : (B' : Plane →L[ℝ] Plane) = B := by ext <;> rfl
    let G : Plane → Plane := fun y => (y.1,g y.1)
    have cG : Tendsto G (𝓝[I ×ˢ {c}] (φ,c)) (𝓝[W] (G (φ,c))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have t : Tendsto (Prod.fst : Plane → ℝ) (𝓝[I ×ˢ {c}] (φ,c)) (𝓝[I] φ) :=
          tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
            by filter_upwards [self_mem_nhdsWithin] with y hy using hy.1⟩
        exact (t.mono_right nhdsWithin_le_nhds).prodMk_nhds ((cg φ hφ).tendsto.comp t)
      · filter_upwards [self_mem_nhdsWithin] with y hy using mem hy.1
    have dQ : HasFDerivWithinAt (fun y : Plane => ((y.1,q y) : Plane)) (B' : Plane →L[ℝ] Plane) W (G (φ,c)) := by
      rw [eB]
      exact hasFDerivWithinAt_fst.prodMk (dq m)
    have dG := HasFDerivWithinAt.of_local_left_inverse (f := fun y : Plane => ((y.1,q y) : Plane)) (g := G) (a := (φ,c))
      (s := I ×ˢ {c}) cG dQ ⟨hφ,rfl⟩ (by
      filter_upwards [self_mem_nhdsWithin] with y hy
      refine Prod.ext rfl ?_
      change q (y.1,g y.1) = y.2
      rw [(hg _ hy.1).2]
      exact hy.2.symm)
    have l : HasDerivWithinAt (fun t : ℝ => ((t,c) : Plane)) (1,0) I φ :=
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)).hasDerivWithinAt
    have mt : MapsTo (fun t : ℝ => ((t,c) : Plane)) I (I ×ˢ {c}) := fun t ht => ⟨ht,rfl⟩
    have dγ := HasFDerivWithinAt.comp_hasDerivWithinAt (l := G) (f := fun t : ℝ => ((t,c) : Plane)) φ dG l mt
    have dg₀ : HasDerivWithinAt g ((B'.symm : Plane →L[ℝ] Plane) (1,0)).2 I φ :=
      HasFDerivAt.comp_hasDerivWithinAt (l := (Prod.snd : Plane → ℝ)) (f := G ∘ fun t : ℝ => ((t,c) : Plane)) φ
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)) dγ
    refine dg₀.congr_deriv ?_
    set k := ((B'.symm : Plane →L[ℝ] Plane) (1,0)).2 with hk
    have dc := (dq m).comp_hasDerivWithinAt φ (((hasDerivAt_id' φ).hasDerivWithinAt).prodMk dg₀) fun t ht => mem ht
    have zero := (uI φ hφ).eq_deriv I dc ((hasDerivWithinAt_const φ I c).congr (fun t ht => (hg t ht).2) (hg φ hφ).2)
    rw [show ((1,k) : Plane) = (1,0)+k • ((0,1) : Plane) by ext <;> simp,map_add,map_smul,smul_eq_mul] at zero
    change k = -(A (1,0))/A (0,1)
    rw [eq_div_iff p.ne']
    linarith
  have cH : ContDiffOn ℝ 1 H W := by
    have h := hq.fderivWithin uW (m := 1) (by norm_num)
    exact ((h.clm_apply contDiffOn_const).neg).div (h.clm_apply contDiffOn_const) fun y hy => (pos y hy).ne'
  have eg : EqOn (derivWithin g I) (fun φ => H (φ,g φ)) I := fun φ hφ => (dg φ hφ).derivWithin (uI φ hφ)
  have dif : DifferentiableOn ℝ g I := fun φ hφ => (dg φ hφ).differentiableWithinAt
  have g₁ : ContDiffOn ℝ 1 g I := by
    rw [show (1 : WithTop ℕ∞) = 0+1 by norm_num,contDiffOn_succ_iff_derivWithin uI]
    refine ⟨dif,by simp,contDiffOn_zero.mpr ?_⟩
    exact (cH.continuousOn.comp (continuousOn_id.prodMk cg) fun φ hφ => mem hφ).congr eg
  refine ⟨g,?_,fun φ hφ => ⟨(hg φ hφ).1,fun r hr => ⟨fun e => ?_,fun e => by rw [e]; exact (hg φ hφ).2⟩⟩⟩
  · rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_derivWithin uI]
    exact ⟨dif,by simp,(cH.comp (contDiffOn_id.prodMk g₁) fun φ hφ => mem hφ).congr eg⟩
  · exact (mono hφ).injOn hr (sub (hg φ hφ).1) (e.trans (hg φ hφ).2.symm)

end SteklovLean.Realization.Flux

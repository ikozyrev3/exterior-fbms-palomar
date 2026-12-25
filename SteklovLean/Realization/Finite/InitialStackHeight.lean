module

public import SteklovLean.Realization.Finite.InitialStackShift

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The height of the midpoint of two sheets over the critical annulus

The vertical height of the midpoint field is linear in the growth and the weights of the poles, so
all its jets near the mark are bounded by these parameters, uniformly in the position of the poles.
-/

noncomputable section
open Set Filter Metric Function
open scoped Topology ContDiff NNReal
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
private abbrev Plane := ℝ × ℝ

/-- **Jets of the midpoint height.** They are at most `C max(|β|,‖w‖)`, for all positions of the
poles in a compact part of the punctured circle. -/
theorem middleHeight_jets {W : Plane → Plane} {δ : ℝ} (hW : marksInverse W δ) {J : Type} [Fintype J]
    {l u : ℝ} (hl : 0 < l) (hu : u < 2*Real.pi) (n : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (β : ℝ) (w ψ : J → ℝ), |β| < r → (∀ j, |w j| < r) →
      (∀ j, ψ j ∈ Icc l u) → ∀ y : Plane, ‖y‖ < r →
        ContDiffAt ℝ n (fun y => middleHeight W ((β,(w,ψ)),y)) y ∧
        ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => middleHeight W ((β,(w,ψ)),y)) y‖ ≤ C*max |β| ‖w‖ := by
  let K : Set (J → ℝ) := Set.pi univ fun _ => Icc l u
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have loc (ψ₀ : J → ℝ) (h₀ : ψ₀ ∈ K) : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (β : ℝ) (w ψ : J → ℝ), |β| < r →
      (∀ j, |w j| < r) → ψ ∈ ball ψ₀ r → ∀ y : Plane, ‖y‖ < r →
        ContDiffAt ℝ n (fun y => middleHeight W ((β,(w,ψ)),y)) y ∧
        ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => middleHeight W ((β,(w,ψ)),y)) y‖ ≤ C*max |β| ‖w‖ := by
    let f : (ℝ × (J → ℝ)) × ((J → ℝ) × Plane) → ℝ := fun z =>
      middleHeight W ((z.1.1,(z.1.2,ψ₀+z.2.1)),z.2.2)
    have sf : ContDiffAt ℝ ∞ f (0,0) := by
      refine ContDiffAt.comp (g := middleHeight (J := J) W)
        (f := fun z : (ℝ × (J → ℝ)) × ((J → ℝ) × Plane) => ((z.1.1,(z.1.2,ψ₀+z.2.1)),z.2.2)) _ ?_
        (by fun_prop)
      have := middleHeight_smooth hW 0 (0 : J → ℝ) ψ₀ (fun j =>
        ⟨hl.trans_le (h₀ j (mem_univ j)).1,(h₀ j (mem_univ j)).2.trans_lt hu⟩)
      simpa using this
    obtain ⟨r,C,hr,hC,H⟩ := family_jets sf (Eventually.of_forall fun y => middleHeight_trivial _ _) n
    refine ⟨r,C,hr,hC,fun β w ψ hβ hw hψ y hy => ?_⟩
    have nw : ‖w‖ < r := (pi_norm_lt_iff hr).mpr hw
    have np : ‖((β,w) : ℝ × (J → ℝ))-0‖ = max |β| ‖w‖ := by
      rw [sub_zero,Prod.norm_def,Real.norm_eq_abs]
    have ny : ‖((ψ-ψ₀,y) : (J → ℝ) × Plane)‖ < r := by
      rw [Prod.norm_def]
      exact max_lt (by rwa [mem_ball,dist_eq_norm] at hψ) hy
    obtain ⟨c,j⟩ := H (β,w) (by rw [np]; exact max_lt hβ nw) (ψ-ψ₀,y) ny
    have c' : ContDiffAt ℝ n (fun z : (J → ℝ) × Plane => f ((β,w),z)) (ψ-ψ₀,y) :=
      ContDiffAt.comp (g := f) (f := fun z : (J → ℝ) × Plane => ((β,w),z)) _ c (by fun_prop)
    have e : (fun y => middleHeight W ((β,(w,ψ)),y)) = fun y => f ((β,w),(ψ-ψ₀,y)) := by
      funext y; simp only [f,add_sub_cancel]
    rw [e]
    refine ⟨ContDiffAt.comp (g := fun z : (J → ℝ) × Plane => f ((β,w),z))
      (f := fun y : Plane => (ψ-ψ₀,y)) y c' (by fun_prop),fun i hi => ?_⟩
    have h := finite_slice_norm_le (f := fun z : (J → ℝ) × Plane => f ((β,w),z)) (ψ-ψ₀) y i
      (c'.of_le (by exact_mod_cast hi))
    refine h.trans ?_
    rw [← np]; exact j i hi
  choose! r C hr hC H using loc
  obtain ⟨t,ht,cov⟩ := hK.elim_nhds_subcover (fun ψ => ball ψ (r ψ))
    fun ψ hψ => ball_mem_nhds ψ (hr ψ hψ)
  have low : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ψ ∈ t, r₀ ≤ r ψ := by
    clear cov
    induction t using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | insert a s _ ih =>
      obtain ⟨e,he,h⟩ := ih fun x hx => ht x (Finset.mem_insert_of_mem hx)
      refine ⟨min e (r a),lt_min he (hr a (ht a (Finset.mem_insert_self _ _))),fun ψ hψ => ?_⟩
      rcases Finset.mem_insert.mp hψ with rfl|hψ
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h ψ hψ)
  obtain ⟨r₀,hr₀,low⟩ := low
  refine ⟨r₀,∑ ψ ∈ t, C ψ,hr₀,Finset.sum_nonneg fun ψ hψ => hC ψ (ht ψ hψ),?_⟩
  intro β w ψ hβ hw hψ y hy
  obtain ⟨ψ₀,h₀,mem⟩ := mem_iUnion₂.mp (cov (show ψ ∈ K from fun j _ => hψ j))
  have le := low ψ₀ h₀
  obtain ⟨c,j⟩ := H ψ₀ (ht ψ₀ h₀) β w ψ (hβ.trans_le le) (fun j => (hw j).trans_le le) mem y
    (hy.trans_le le)
  refine ⟨c,fun i hi => (j i hi).trans (mul_le_mul_of_nonneg_right ?_ (le_max_of_le_left (abs_nonneg _)))⟩
  exact Finset.single_le_sum (f := C) (fun ψ hψ => hC ψ (ht ψ hψ)) h₀

end SteklovLean.Realization.Finite.InitialError

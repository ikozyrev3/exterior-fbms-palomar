module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.Convex
public import SteklovLean.HuberCircleWinding

@[expose] public section

/-! # A frontier point of a convex set is not an interior point of a surface

A convex set `D` with interior points is a neighbourhood model of a surface with boundary. A point `z` of `D` which is not an
interior point has no neighbourhood in `D` homeomorphic to a planar disc: the image of a small circle can be contracted
in `D ∖ {z}` along straight lines, while the circle has winding number one. -/

noncomputable section
set_option autoImplicit false
open Set Topology Filter Metric
namespace SteklovLean.Realization.Assembly

local notation "𝕀" => unitInterval

/-- A circle is not freely contractible in the punctured plane. -/
theorem circle_not_null (H : C(𝕀 × 𝕀,ℂ)) (nz : ∀ p, H p ≠ 0) {r : ℝ} (hr : 0 < r)
    (h₀ : ∀ t : 𝕀, H (0,t) = r*Circle.exp ((t:ℝ)*(2*Real.pi))) {c : ℂ} (h₁ : ∀ t, H (1,t) = c)
    (cl : ∀ s, H (s,1) = H (s,0)) : False := by
  have nq : ∀ p : 𝕀 × 𝕀, H p/H (p.1,0) ≠ 0 := fun p => div_ne_zero (nz _) (nz _)
  have nn : ∀ p : 𝕀 × 𝕀, (‖H p/H (p.1,0)‖:ℂ) ≠ 0 := fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (nq p))
  have uC : Continuous fun p : 𝕀 × 𝕀 => H p/H (p.1,0)/(‖H p/H (p.1,0)‖:ℂ) := by
    have a : Continuous fun p : 𝕀 × 𝕀 => H p/H (p.1,0) :=
      H.continuous.div (H.continuous.comp (by fun_prop)) fun p => nz _
    exact a.div (Complex.continuous_ofReal.comp a.norm) nn
  have um : ∀ p : 𝕀 × 𝕀, H p/H (p.1,0)/(‖H p/H (p.1,0)‖:ℂ) ∈ Submonoid.unitSphere ℂ := fun p => by
    refine mem_sphere_zero_iff_norm.mpr ?_
    rw [norm_div,Complex.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr (nq p))]
  let K : C(𝕀 × 𝕀,Circle) := ⟨fun p => ⟨_,um p⟩,uC.subtype_mk um⟩
  have Kv (p : 𝕀 × 𝕀) : (K p:ℂ) = H p/H (p.1,0)/(‖H p/H (p.1,0)‖:ℂ) := rfl
  have K0 (s : 𝕀) : K (s,0) = 1 := by ext; rw [Kv,div_self (nz (s,0))]; simp
  have K1 (s : 𝕀) : K (s,1) = 1 := by ext; rw [Kv]; dsimp only; rw [cl s,div_self (nz (s,0))]; simp
  let γ₀ : C(𝕀,Circle) := ⟨fun t => Circle.exp ((t:ℝ)*(2*Real.pi)),by fun_prop⟩
  let γ₁ : C(𝕀,Circle) := .const 𝕀 1
  have e₀ (t : 𝕀) : K (0,t) = γ₀ t := by
    ext
    have r₀ : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have q : H (0,t)/H (0,0) = Circle.exp ((t:ℝ)*(2*Real.pi)) := by
      rw [h₀,h₀,mul_div_mul_left _ _ r₀]
      simp
    rw [Kv]
    dsimp only
    rw [q,Circle.norm_coe,Complex.ofReal_one,div_one]
    rfl
  have e₁ (t : 𝕀) : K (1,t) = γ₁ t := by
    ext
    have c₀ : c ≠ 0 := by rw [← h₁ 0]; exact nz _
    rw [Kv]
    dsimp only
    rw [h₁,h₁,div_self c₀]
    simp [γ₁]
  have hom : γ₀.HomotopicRel γ₁ {0,1} := by
    refine ⟨⟨⟨K,e₀,e₁⟩,?_⟩⟩
    intro s t ht
    change K (s,t) = γ₀ t
    rw [← e₀]
    rcases ht with rfl | ht
    · rw [K0,K0]
    · rw [mem_singleton_iff.mp ht,K1,K1]
  have cl₀ : γ₀ 1 = γ₀ 0 := by rw [← e₀,← e₀,K0,K1]
  have w := HuberCircleWinding.winding_homotopy cl₀ rfl hom
  rw [HuberCircleWinding.winding_const] at w
  have l := HuberCircleWinding.winding_reading_of_lift γ₀ cl₀ ⟨fun t => (t:ℝ)*(2*Real.pi),by fun_prop⟩ fun t => rfl
  rw [w] at l
  simp [Real.pi_ne_zero] at l

/-- **Invariance of the boundary for convex sets.** Let `z ∈ D` have a neighbourhood in `D` which is homeomorphic to a
neighbourhood of `0` in the plane, with `z` over `0`. Then `z` is an interior point of `D`. -/
theorem convex_interior_of_disc {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : Set P} (hD : Convex ℝ D)
    (fat : (interior D).Nonempty) {z : P} (hz : z ∈ D) {e : ℂ → P} {g : P → ℂ} (e₀ : e 0 = z)
    (he : ∀ᶠ x in 𝓝 (0:ℂ), ContinuousAt e x ∧ e x ∈ D ∧ g (e x) = x)
    (hg : ∀ᶠ w in 𝓝[D] z, ContinuousWithinAt g D w ∧ e (g w) = w) : z ∈ interior D := by
  by_contra out
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point hD.interior isOpen_interior out
  have hf' : ∀ w ∈ D, f w ≤ f z := by
    intro w hw
    have m : w ∈ closure (interior D) := by rw [hD.closure_interior_eq_closure_of_nonempty_interior fat]; exact subset_closure hw
    exact closure_minimal (fun a ha => (hf a ha).le) (isClosed_le f.continuous continuous_const) m
  obtain ⟨ε,hε,near⟩ := Metric.mem_nhdsWithin_iff.mp hg
  have eC : ContinuousAt e 0 := he.self_of_nhds.1
  have ev : ∀ᶠ x in 𝓝 (0:ℂ), e x ∈ ball z ε := by
    have := eC.tendsto
    rw [e₀] at this
    exact this.eventually (ball_mem_nhds z hε)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (he.and ev)
  obtain ⟨w₀,w₁,w₂⟩ : ∃ w, w ∈ ball z ε ∧ w ∈ interior D := by
    have m : z ∈ closure (interior D) := by rw [hD.closure_interior_eq_closure_of_nonempty_interior fat]; exact subset_closure hz
    exact mem_closure_iff_nhds.mp m _ (ball_mem_nhds z hε)
  let x : 𝕀 → ℂ := fun t => r*Circle.exp ((t:ℝ)*(2*Real.pi))
  have xC : Continuous x := by fun_prop
  have xn (t : 𝕀) : ‖x t‖ = r := by rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have xm (t : 𝕀) : x t ∈ closedBall (0:ℂ) r := by rw [mem_closedBall_zero_iff,xn]
  let q : 𝕀 × 𝕀 → P := fun p => (1-(p.1:ℝ)) • e (x p.2)+(p.1:ℝ) • w₀
  have qC : Continuous q := by
    have a : Continuous fun t => e (x t) := continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (hr' (xm t)).1.1 xC.continuousAt
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (a.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have qm (p : 𝕀 × 𝕀) : q p ∈ ball z ε ∩ D := by
    have a := hr' (xm p.2)
    have i := p.1.2
    exact ⟨convex_ball z ε a.2 w₁ (sub_nonneg.mpr i.2) i.1 (by ring),
      hD a.1.2.1 (interior_subset w₂) (sub_nonneg.mpr i.2) i.1 (by ring)⟩
  have qz (p : 𝕀 × 𝕀) : q p ≠ z := by
    intro h
    have a := hr' (xm p.2)
    rcases p.1.2.1.eq_or_lt with s | s
    · have b : e (x p.2) = e 0 := by rw [e₀,← h]; simp [q,← s]
      have c := congrArg g b
      rw [a.1.2.2,he.self_of_nhds.2.2] at c
      have := xn p.2
      rw [c,norm_zero] at this
      exact hr.ne this
    · have b := congrArg f h
      simp only [q,map_add,map_smul,smul_eq_mul] at b
      nlinarith [hf' _ a.1.2.1,hf _ w₂,p.1.2.2,mul_pos s (sub_pos.mpr (hf _ w₂)),
        mul_nonneg (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr (hf' _ a.1.2.1))]
  have gC : Continuous fun p => g (q p) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have a := (near (qm p)).1
    exact Tendsto.comp a (tendsto_nhdsWithin_iff.mpr ⟨qC.continuousAt,Eventually.of_forall fun p => (qm p).2⟩)
  refine circle_not_null ⟨fun p => g (q p),gC⟩ (fun p h => qz p ?_) hr (c := g w₀) (fun t => ?_) (fun t => ?_) fun s => ?_
  · have a := (near (qm p)).2
    change g (q p) = 0 at h
    rw [h,e₀] at a
    exact a.symm
  · change g (q (0,t)) = _
    simp only [q,Icc.coe_zero,sub_zero,one_smul,zero_smul,add_zero]
    exact (hr' (xm t)).1.2.2
  · change g (q (1,t)) = _
    simp [q]
  · change g (q (s,1)) = g (q (s,0))
    have : x 1 = x 0 := by simp [x]
    simp only [q,this]


end SteklovLean.Realization.Assembly

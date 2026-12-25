module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Topology
namespace SteklovLean.HuberCircleWinding
local notation "𝕀" => unitInterval

/-- A real phase constructed through the actual exponential covering map.
The initial value is canonical; no phase-lift premise is supplied. -/
def phaseLift (γ : C(𝕀,Circle)) : C(𝕀,ℝ) :=
  Circle.isCoveringMap_exp.liftPath γ (Complex.arg (γ 0)) (Circle.exp_arg (γ 0)).symm

theorem phaseLift_exp (γ : C(𝕀,Circle)) (t : 𝕀) :
    Circle.exp (phaseLift γ t)=γ t :=
  congr_fun (Circle.isCoveringMap_exp.liftPath_lifts γ _ _) t

theorem phaseLift_zero (γ : C(𝕀,Circle)) : phaseLift γ 0=Complex.arg (γ 0) :=
  Circle.isCoveringMap_exp.liftPath_zero γ _ _

/-- Any two actual continuous real lifts have the SAME endpoint increment,
even if their initial phases differ. -/
theorem lift_increment_eq (γ : C(𝕀,Circle)) (θ φ : C(𝕀,ℝ))
    (Hθ : ∀ t,Circle.exp (θ t)=γ t) (Hφ : ∀ t,Circle.exp (φ t)=γ t) :
    θ 1-θ 0=φ 1-φ 0 := by
  have Hconst : ∀ t u : 𝕀,Circle.exp (θ t-φ t)=Circle.exp (θ u-φ u) := by
    intro t u
    rw [Circle.exp_sub,Circle.exp_sub,Hθ t,Hφ t,Hθ u,Hφ u]
    simp
  have H := Circle.isCoveringMap_exp.const_of_comp
    (θ.continuous.sub φ.continuous) Hconst (1:𝕀) (0:𝕀)
  change θ 1-φ 1=θ 0-φ 0 at H
  linarith

/-- Actual closure produces a unique integer endpoint increment. -/
theorem integer_increment_unique (γ : C(𝕀,Circle)) (Hclosed : γ 1=γ 0)
    (θ : C(𝕀,ℝ)) (Hθ : ∀ t,Circle.exp (θ t)=γ t) :
    ∃! n : ℤ,θ 1-θ 0=(n:ℝ)*(2*Real.pi) := by
  have HE : Circle.exp (θ 1)=Circle.exp (θ 0) :=
    (Hθ 1).trans (Hclosed.trans (Hθ 0).symm)
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp HE
  refine ⟨n,by linarith,?_⟩
  intro m hm
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (show 2*Real.pi≠0 by positivity)
  linarith

/-- Intrinsic integer of the actual continuous closed direction path.
No Euler value or simple-curve turning theorem is built into this definition. -/
def winding (γ : C(𝕀,Circle)) (Hclosed : γ 1=γ 0) : ℤ :=
  (integer_increment_unique γ Hclosed (phaseLift γ) (phaseLift_exp γ)).choose

theorem winding_reading (γ : C(𝕀,Circle)) (Hclosed : γ 1=γ 0) :
    phaseLift γ 1-phaseLift γ 0=(winding γ Hclosed:ℝ)*(2*Real.pi) :=
  (integer_increment_unique γ Hclosed (phaseLift γ) (phaseLift_exp γ)).choose_spec.1

/-- The constructed index is read by EVERY actual continuous phase lift. -/
theorem winding_reading_of_lift (γ : C(𝕀,Circle)) (Hclosed : γ 1=γ 0)
    (θ : C(𝕀,ℝ)) (Hθ : ∀ t,Circle.exp (θ t)=γ t) :
    θ 1-θ 0=(winding γ Hclosed:ℝ)*(2*Real.pi) :=
  (lift_increment_eq γ θ (phaseLift γ) Hθ (phaseLift_exp γ)).trans (winding_reading γ Hclosed)

/-- Genuine endpoint-relative homotopy preserves the integer; this uses
covering homotopy lifting, not a supplied phase or degree equality. -/
theorem winding_homotopy {γ₀ γ₁ : C(𝕀,Circle)}
    (H₀ : γ₀ 1=γ₀ 0) (H₁ : γ₁ 1=γ₁ 0)
    (H : γ₀.HomotopicRel γ₁ {0,1}) : winding γ₀ H₀=winding γ₁ H₁ := by
  have HB : γ₀ 0=γ₁ 0 := H.fst_eq_snd (by simp)
  have h₀ : γ₀ 0=Circle.exp (Complex.arg (γ₀ 0)) := (Circle.exp_arg _).symm
  have h₁ : γ₁ 0=Circle.exp (Complex.arg (γ₀ 0)) := HB.symm.trans h₀
  have HL : phaseLift γ₁=Circle.isCoveringMap_exp.liftPath γ₁ (Complex.arg (γ₀ 0)) h₁ := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' h₁).mpr
    constructor
    · exact funext (phaseLift_exp γ₁)
    · rw [phaseLift_zero,←HB]
  have HE : phaseLift γ₀ 1=phaseLift γ₁ 1 := by
    rw [HL]
    exact Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel H _ h₀ h₁
  have HZ : phaseLift γ₀ 0=phaseLift γ₁ 0 := by rw [phaseLift_zero,phaseLift_zero,HB]
  have HR₀ := winding_reading γ₀ H₀
  have HR₁ := winding_reading γ₁ H₁
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ (show 2*Real.pi≠0 by positivity)
  rw [←HR₀,←HR₁,HE,HZ]


/-- An actually closed real lift forces zero index. -/
theorem winding_zero_of_closed_lift (γ : C(𝕀,Circle)) (Hclosed : γ 1=γ 0)
    (θ : C(𝕀,ℝ)) (Hθ : ∀ t,Circle.exp (θ t)=γ t) (Hend : θ 1=θ 0) :
    winding γ Hclosed=0 := by
  have HR := winding_reading_of_lift γ Hclosed θ Hθ
  rw [Hend,sub_self] at HR
  have Hz : (winding γ Hclosed:ℝ)=0 := (mul_eq_zero.mp HR.symm).resolve_right (by positivity)
  exact_mod_cast Hz

/-- Actual constant directions have zero index. -/
theorem winding_const (z : Circle) : winding (.const 𝕀 z) rfl=0 := by
  apply winding_zero_of_closed_lift _ _ (.const 𝕀 (Complex.arg z))
  · intro t
    exact Circle.exp_arg z
  · rfl

end SteklovLean.HuberCircleWinding

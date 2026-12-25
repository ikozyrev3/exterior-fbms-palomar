module

public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-! A punctured coordinate disk in real dimension at least two is connected.
This is the local topological fact needed when identifying compactification
punctures with the native ends of the deleted surface. -/

namespace SteklovLean.Realization.Finite

open Set Metric

theorem isConnected_ball_diff_center_of_one_lt_rank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hRank : 1 < Module.rank ℝ E) (x : E) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball x r \ {x}) := by
  let U : E ≃ₜ ball (0 : E) 1 := Homeomorph.unitBall
  let V : ball (0 : E) 1 ≃ₜ ball x r :=
    (OpenPartialHomeomorph.unitBallBall (E := E) (P := E) x r hr).toHomeomorphSourceTarget
  let H : E ≃ₜ ball x r := U.trans V
  have hH0 : H 0 = ⟨x, mem_ball_self hr⟩ := by
    apply Subtype.ext
    change (OpenPartialHomeomorph.unitBallBall (E := E) (P := E) x r hr) (U 0) = x
    rw [Homeomorph.coe_unitBall_apply_zero]
    simp [OpenPartialHomeomorph.unitBallBall]
  have hpath : IsPathConnected ({0}ᶜ : Set E) :=
    isPathConnected_compl_singleton_of_one_lt_rank hRank 0
  let B : Set (ball x r) := (Subtype.val : ball x r → E) ⁻¹' (ball x r \ {x})
  have himage : H '' ({0}ᶜ : Set E) = B := by
    rw [H.image_compl {0}, Set.image_singleton, hH0]
    ext y
    change y ≠ (⟨x, mem_ball_self hr⟩ : ball x r) ↔ y.val ∈ ball x r \ {x}
    constructor
    · intro hy
      exact ⟨y.property, fun he => hy (Subtype.ext he)⟩
    · rintro ⟨_, hy⟩ he
      exact hy (congrArg Subtype.val he)
  have hpathImage : IsPathConnected (H '' ({0}ᶜ : Set E)) :=
    hpath.image H.continuous
  have hconn : IsConnected B := by
    rw [← himage]
    exact hpathImage.isConnected
  have hval : Subtype.val '' B = ball x r \ {x} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y,hy.1⟩,hy,rfl⟩
  rw [← hval]
  exact hconn.image Subtype.val continuous_subtype_val.continuousOn

end SteklovLean.Realization.Finite



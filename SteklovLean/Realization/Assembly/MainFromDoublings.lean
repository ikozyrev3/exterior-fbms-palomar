module

public import SteklovLean.Realization.Assembly.StackingExistence
public import SteklovLean.Realization.Nonlinear.GenusZeroHeights

@[expose] public section

/-! # The premise of thm:main, reduced to the doublings with `γ ≥ 1`

The heights exist on the stackings (`stackingHeights_all`) and on the doublings of genus zero (`genusZeroHeights_all`). `heightsExist_of_doublings`: the premise `heightsExist` of thm:main, thm:doubling and cor:classification follows from its part for the doublings with `γ ≥ 1`. That part is proved in `Analytic.DoublingExistence` (`doublingHeights_all`); see `Assembly.MainTheoremProved`. -/
noncomputable section
set_option autoImplicit false
namespace SteklovLean.Realization.Assembly

theorem heightsExist_of_doublings (h : ∀ (γ b : ℕ) [NeZero γ] [NeZero b], doublingHeights γ b) : heightsExist :=
  ⟨fun gamma B m _ => stackingHeights_all gamma B m, h, fun b _ => Steklov.Realization.Nonlinear.genusZeroHeights_all b⟩


end SteklovLean.Realization.Assembly

module

public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Complex.Determinant
public import Mathlib.Order.KonigLemma
public import Mathlib.RingTheory.Complex
public import SteklovLean.Realization.Finite.HorizontalSmoothInverse

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeScale

/-- Horizontal projection divided by the centre radius, in time and angle
increments. The parameter b is tanh of the centre height. -/
def normalized (z : ℝ × (ℝ × ℝ)) : ℝ × ℝ :=
  let b := z.1
  let u := z.2.1
  let v := z.2.2
  let R := Real.cosh u + b * Real.sinh u
  (b * (R * Real.cos v - 1) + (1-b^2)*u, R * Real.sin v)

theorem normalized_smooth : ContDiff ℝ ∞ normalized := by
  unfold normalized
  fun_prop

theorem normalized_center (b : ℝ) : normalized (b,0) = 0 := by
  simp [normalized]

theorem normalized_partial (b : ℝ) :
    horizontalPartialDerivative normalized (b,0) = (1 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have hu : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have hv : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := hasFDerivAt_snd
  have hr := hu.cosh.add (hu.sinh.const_mul b)
  have hd := ((((hr.mul hv.cos).sub_const 1).const_mul b).add
    (hu.const_mul (1-b^2))).prodMk (hr.mul hv.sin)
  apply hd.fderiv.trans
  ext <;> simp
  ring

/-- A single inverse on a common target disk near the limiting parameter.
Both identities are uniform, including the source-side uniqueness region. -/
theorem normalized_inverse (m : ℕ) :
    ∃ (g : ℝ × (ℝ × ℝ) → ℝ × ℝ) (ε : ℝ), 0 < ε ∧
      ∀ b : ℝ, dist b 1 < ε → g (b,0) = 0 ∧
        ∀ z ∈ Metric.ball (0 : ℝ × ℝ) ε,
          ContDiffAt ℝ m g (b,z) ∧ normalized (b,g (b,z)) = z ∧
          ‖g (b,z)‖ < 1 ∧
          ∀ q ∈ Metric.ball (0 : ℝ × ℝ) ε, normalized (b,q) = z ↔ g (b,z) = q := by
  obtain ⟨g,hg,h0,hr,hl⟩ := horizontal_exists_smooth_inverse
    (by norm_num : (0:ℝ) < 1) normalized_smooth.contDiffAt (normalized_partial 1)
  rw [normalized_center] at hg h0 hr hl
  have hm := (hg.of_le (show (m : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  have hn : ∀ᶠ z in 𝓝 ((1:ℝ),(0:ℝ × ℝ)), ‖g z‖ < 1 :=
    hg.continuousAt.norm.eventually_lt_const (by simp [h0])
  obtain ⟨u,hu,ha⟩ := Metric.mem_nhds_iff.mp (hm.and (hr.and hn))
  obtain ⟨v,hv,hb⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨g,min u v,lt_min hu hv,?_⟩
  intro b h
  have hi (z q : ℝ × ℝ) (hz : dist z 0 < min u v) (hq : dist q 0 < min u v) :
      normalized (b,q) = z ↔ g (b,z) = q := by
    apply hb (a := ((b,z),q))
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨⟨(lt_min_iff.mp h).2,(lt_min_iff.mp hz).2⟩,(lt_min_iff.mp hq).2⟩
  have hzero : dist (0:ℝ × ℝ) 0 < min u v := by simpa using lt_min hu hv
  refine ⟨(hi 0 0 hzero hzero).mp (normalized_center b),?_⟩
  intro z hz
  have hh : (b,z) ∈ Metric.ball ((1:ℝ),(0:ℝ × ℝ)) u := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(lt_min_iff.mp h).1,(lt_min_iff.mp (Metric.mem_ball.mp hz)).1⟩
  obtain ⟨h1,h2,h3⟩ := ha hh
  exact ⟨h1,h2,h3,fun q hq => hi z q hz hq⟩

end SteklovLean.Realization.Finite.BridgeScale



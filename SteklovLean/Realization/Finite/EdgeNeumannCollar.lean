module

public import Batteries.Tactic.OpenPrivate
public import SteklovLean.Realization.Finite.EdgeNeumann
public import SteklovLean.Realization.Finite.StackCollarChart

@[expose] public section

/-!
# The Neumann condition of the collar of a half bridge

The collar interpolates radially between the tail, the plateau and the outer sheet, so it inherits the Neumann condition.
At the radii where the pieces meet the condition follows by continuity.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open AnnulusGraph ScaledHolder BridgeScale InitialError BridgeCurvature StackHalfBridge
local notation "Plane" => ℝ × ℝ

/-- The condition does not depend on the extension. -/
theorem edgeNeumann.extension {h G : Plane → ℝ} {y : ℝ} (n : edgeNeumann h y) (s : DifferentiableAt ℝ G (0,y))
    (e : h =ᶠ[𝓝[halfPlane] (0,y)] G) : fderiv ℝ G (0,y) (1,0) = 0 := by
  obtain ⟨H,sH,eH,dH⟩ := n
  have m : ((0,y) : Plane) ∈ halfPlane := le_refl (0:ℝ)
  have u : UniqueDiffWithinAt ℝ halfPlane ((0,y) : Plane) :=
    uniqueDiffWithinAt_convex halfPlane_convex halfPlane_fat (subset_closure m)
  have a := s.hasFDerivAt.hasFDerivWithinAt (s := halfPlane)
  have b := (sH.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt (s := halfPlane)
  have e' : G =ᶠ[𝓝[halfPlane] (0,y)] H := e.symm.trans eH
  rw [u.eq a (b.congr_of_eventuallyEq e' (e'.self_of_nhdsWithin m))]
  exact dH

/-- The condition passes to limits along the edge. -/
theorem edgeNeumann.limit {h G : Plane → ℝ} {y : ℝ} (s : ContDiffAt ℝ 6 G (0,y)) (e : h =ᶠ[𝓝[halfPlane] (0,y)] G)
    (n : ∀ᶠ z in 𝓝[≠] y, edgeNeumann h z) : edgeNeumann h y := by
  refine ⟨G,s.of_le (by norm_num),e,?_⟩
  let ι := fun z : ℝ => ((0,z) : Plane)
  have cι : Continuous ι := by unfold ι; fun_prop
  have c : ContinuousAt (fun z => fderiv ℝ G (ι z) (1,0)) y := by
    have h₁ : ContinuousAt (fderiv ℝ G) (ι y) := (s.fderiv_right (m := 0) (by norm_num)).continuousAt
    exact (h₁.comp (f := ι) cι.continuousAt).clm_apply continuousAt_const
  have near : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ G (ι z) ∧ h =ᶠ[𝓝[halfPlane] (ι z)] G := by
    have h₁ : ∀ᶠ x in 𝓝 (ι y), DifferentiableAt ℝ G x :=
      (s.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
    have h₂ : ∀ᶠ x in 𝓝 (ι y), ∀ᶠ z in 𝓝 x, z ∈ halfPlane → h z = G z :=
      eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e)
    filter_upwards [cι.continuousAt.eventually h₁,cι.continuousAt.eventually h₂] with z a b
    exact ⟨a,eventually_nhdsWithin_iff.mpr b⟩
  have z : ∀ᶠ z in 𝓝[≠] y, fderiv ℝ G (ι z) (1,0) = 0 := by
    filter_upwards [n,near.filter_mono nhdsWithin_le_nhds] with z a b
    exact a.extension b.1 b.2
  exact tendsto_nhds_unique (c.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (z.mono fun _ h => h.symm))

variable {D : StackHalfBridge} {ρ d : ℝ}

/-- **The collar of a half bridge satisfies the Neumann condition** if its three pieces do. -/
theorem collar_neumann (hv : D.valid ρ) (hd : |d| = 1) (reg : heightsRegular D ρ)
    (nT : ∀ y, D.a*(Real.cosh 1+1) < |y| → |y| ≤ 2*ρ → edgeNeumann (tailHeight D.χ D.a D.k D.c d D.B) y)
    (nP : ∀ y, ρ < |y| → |y| < 4*ρ → edgeNeumann (articlePregluingPlateauGraph d (uncurry D.B) D.gap) y)
    (nO : ∀ y, 3*ρ < |y| → |y| < 4*ρ → edgeNeumann (D.outer d) y) {y : ℝ}
    (h₁ : D.a*(Real.cosh 1+1) < |y|) (h₂ : |y| < 4*ρ) : edgeNeumann (D.collar ρ d) y := by
  have fy (z : ℝ) : flatRadius (0,z) = |z| := by
    unfold flatRadius articlePregluingRadiusSq
    rw [show ((0:ℝ),z).1^2+((0:ℝ),z).2^2 = z^2 by simp,Real.sqrt_sq_eq_abs]
  have hρ : 0 < ρ := lt_of_lt_of_le (mul_pos hv.2.1.1 (by positivity)) hv.2.1.2.2.2
  have rad (y : Plane) (c : ℝ) (hc : 0 ≤ c) (h : flatRadius y ≤ c) : articlePregluingRadiusSq y ≤ c^2 := by
    rw [← flatRadius_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have rad' (y : Plane) (c : ℝ) (hc : 0 ≤ c) (h : c ≤ flatRadius y) : c^2 ≤ articlePregluingRadiusSq y := by
    rw [← flatRadius_sq]; exact pow_le_pow_left₀ hc h 2
  have up (z c : ℝ) (h : |z| < c) : ∀ᶠ x in 𝓝[halfPlane] ((0,z) : Plane), flatRadius x < c :=
    (flatRadius_continuous.continuousAt.eventually_lt_const (by rwa [fy])).filter_mono nhdsWithin_le_nhds
  have low (z c : ℝ) (h : c < |z|) : ∀ᶠ x in 𝓝[halfPlane] ((0,z) : Plane), c < flatRadius x :=
    (flatRadius_continuous.continuousAt.eventually_const_lt (by rwa [fy])).filter_mono nhdsWithin_le_nhds
  -- the points between the seams
  have gen (z : ℝ) (z₁ : D.a*(Real.cosh 1+1) < |z|) (z₂ : |z| < 4*ρ) (n₁ : |z| ≠ ρ) (n₂ : |z| ≠ 2*ρ) (n₃ : |z| ≠ 3*ρ) :
      edgeNeumann (D.collar ρ d) z := by
    rcases lt_or_gt_of_ne n₁ with a | a
    · refine (nT z z₁ (by linarith)).congr ?_
      filter_upwards [up z _ a] with x hx
      exact collar_tail hρ hx.le
    rcases lt_or_gt_of_ne n₂ with b | b
    · refine ((nT z z₁ b.le).blend (r₀ := ρ) (r₁ := 2*ρ) (nP z a z₂)).congr ?_
      filter_upwards [up z _ b] with x hx
      unfold StackHalfBridge.collar interpolant
      rw [articlePregluingThreeStageInterpolation_eq_inner hρ _ _ _ _ (rad x _ (by positivity) hx.le)]
      rfl
    rcases lt_or_gt_of_ne n₃ with c | c
    · refine (nP z a z₂).congr ?_
      filter_upwards [low z _ b,up z _ c] with x hx hx'
      unfold StackHalfBridge.collar interpolant
      rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (rad' x _ (by positivity) hx.le)]
      exact articlePregluingOuterInterpolation_eq_plateau hρ _ _ _ (rad x _ (by positivity) hx'.le)
    · refine ((nP z a z₂).blend (r₀ := 3*ρ) (r₁ := 4*ρ) (nO z c z₂)).congr ?_
      filter_upwards [low z _ b] with x hx
      unfold StackHalfBridge.collar interpolant
      rw [articlePregluingThreeStageInterpolation_eq_outer hρ _ _ _ _ (rad' x _ (by positivity) hx.le)]
      rfl
  obtain ⟨G,sG,eG⟩ := collar_extension hv hd reg (x := (0,y)) (le_refl (0:ℝ)) (by rwa [fy]) (by rwa [fy])
  refine edgeNeumann.limit sG eG ?_
  have c₁ : ∀ᶠ z in 𝓝 y, D.a*(Real.cosh 1+1) < |z| := continuous_abs.continuousAt.eventually_const_lt h₁
  have c₂ : ∀ᶠ z in 𝓝 y, |z| < 4*ρ := continuous_abs.continuousAt.eventually_lt_const h₂
  have av (c : ℝ) : ∀ᶠ z in 𝓝[≠] y, |z| ≠ c := by
    have f : ({c,-c} : Set ℝ).Finite := by simp
    have h : (({c,-c} : Set ℝ) \ {y})ᶜ ∈ 𝓝 y :=
      (f.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin] with z hz hz' e
    exact hz ⟨by rcases abs_choice z with q | q <;> rw [q] at e <;> simp [← e],hz'⟩
  filter_upwards [c₁.filter_mono nhdsWithin_le_nhds,c₂.filter_mono nhdsWithin_le_nhds,av ρ,av (2*ρ),av (3*ρ)]
    with z a b n₁ n₂ n₃
  exact gen z a b n₁ n₂ n₃

end SteklovLean.Realization.Finite.StackOuter

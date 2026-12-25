module

public import SteklovLean.Realization.Finite.GraphScale

@[expose] public section

/-!
# The collars of a half bridge have bounded geometry

The analogue of `FullCollarRings.graphScale` for the half bridges, in the sphere chart. The estimate holds up to the unit
sphere, because the points of the closed half plane are limits of interior points.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.FreeBoundary
open BridgeScale InitialError StackOuter BridgeCurvature
local notation "Plane" => ℝ × ℝ

theorem flatMap_norm_le (f : ℂ → ℝ) (y : Plane) : ‖flatMap f y‖ ≤ flatRadius y+|f (planeC y)| := by
  have h : ‖flatMap f y‖^2 = flatRadius y^2+f (planeC y)^2 := by
    have q : flatRadius y^2 = articlePregluingRadiusSq y :=
      Real.sq_sqrt (by unfold articlePregluingRadiusSq; positivity)
    rw [← flatMap_graph f (fun z => f (planeC z)) rfl,q,EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three,flatGraph,articlePregluingVerticalGraphPoint,articlePregluingRadiusSq]
  refine abs_le_of_sq_le_sq' ?_ (by have := Real.sqrt_nonneg (articlePregluingRadiusSq y); unfold flatRadius; positivity) |>.2
  rw [h,← sq_abs (f (planeC y))]
  have : 0 ≤ flatRadius y := Real.sqrt_nonneg _
  nlinarith [abs_nonneg (f (planeC y)),mul_nonneg this (abs_nonneg (f (planeC y)))]

/-- Interior points of a half disc close to a given point. -/
theorem half_approach {ρ : ℝ} {y₀ : Plane} (hy : y₀ ∈ halfPlane) (r0 : 0 < flatRadius y₀)
    (h₂ : flatRadius y₀ ≤ 4*ρ) {p : Plane → Prop} (hp : ∀ᶠ z in 𝓝 y₀, p z) :
    y₀ ∈ closure {z : Plane | 0 < z.1 ∧ flatRadius z < 4*ρ ∧ flatRadius z ≠ ρ ∧ 3/4*flatRadius y₀ < flatRadius z ∧ p z} := by
  let r := flatRadius y₀
  let q : ℝ → Plane := fun t => t • y₀+((1-t)*(r/2),0)
  have qc : Tendsto q (𝓝[<] 1) (𝓝 y₀) := by
    have c : Continuous q := by fun_prop
    have := c.tendsto 1
    have e : q 1 = y₀ := by ext <;> simp [q]
    rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  have fc := flatRadius_continuous
  have small : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < (q t).1 ∧ flatRadius (q t) < r := by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds one_pos).filter_mono nhdsWithin_le_nhds] with t ht t0
    have t1 : t < 1 := ht
    have a : 0 < (1-t)*(r/2) := mul_pos (by linarith) (by linarith)
    have b : 0 ≤ t*y₀.1 := mul_nonneg t0.le hy
    refine ⟨?_,?_⟩
    · change 0 < t*y₀.1+(1-t)*(r/2)
      linarith
    · have e : flatRadius ((1-t)*(r/2),0) = (1-t)*(r/2) := by
        unfold flatRadius articlePregluingRadiusSq
        simp [Real.sqrt_sq a.le]
      have n : flatRadius (q t) ≤ flatRadius (t • y₀)+flatRadius ((1-t)*(r/2),0) := by
        simp only [← planeC_norm]
        rw [show planeC (q t) = planeC (t • y₀)+planeC ((1-t)*(r/2),0) from map_add _ _ _]
        exact norm_add_le _ _
      rw [e,flatRadius_smul,abs_of_pos t0] at n
      change _ ≤ t*r+_ at n
      nlinarith
  have ne : ∀ᶠ t : ℝ in 𝓝[<] 1, flatRadius (q t) ≠ ρ := by
    by_cases k : r = ρ
    · filter_upwards [small] with t ht
      exact (ht.2.trans_eq k).ne
    · exact (fc.continuousAt.tendsto.comp qc).eventually_ne k
  refine mem_closure_of_tendsto qc ?_
  filter_upwards [small,ne,qc.eventually hp,
    qc.eventually (fc.continuousAt.eventually_const_lt (show 3/4*r < flatRadius y₀ by linarith))] with t t₁ t₂ t₃ t₄
  exact ⟨t₁.1,t₁.2.trans_le h₂,t₂,t₄,t₃⟩

/-- **The collars of a half bridge**, up to and including the sphere and the seam, have bounded geometry at the scale
`|y|`, with a universal constant. -/
theorem collarRings_graphScale : ∃ C : ℝ, 0 < C ∧ ∀ {T : StackHalfBridge} {ρ e lo α E : ℝ}, CollarRings T ρ e lo α E →
    0 < lo → 0 < ρ → ρ ≤ 1/100 → ∀ {y₀ : Plane}, y₀ ∈ halfPlane → 2*lo ≤ flatRadius y₀ → flatRadius y₀ ≤ 4*ρ →
    ∀ {Ψ : Plane → ExteriorAmbient}, ContDiffAt ℝ 2 Ψ y₀ → ∀ L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient,
    (∀ᶠ z in 𝓝[halfPlane] y₀, flatRadius z ≤ 4*ρ → L (collarGraph T ρ e z) = Ψ z) →
    graphScale Ψ y₀ (flatRadius y₀) C := by
  obtain ⟨A,hA,jets⟩ := sphereChart_jets
  refine ⟨A*32*(1+32),by positivity,?_⟩
  intro T ρ e lo α E rings hlo hρ hρ1 y₀ hy₀ h₁ h₂ Ψ s L ev
  obtain ⟨f,ef,bf⟩ := rings.tail
  obtain ⟨g,sg,_,eg⟩ := rings.inner
  obtain ⟨g',sg',_,eg'⟩ := rings.outer
  have r0 : 0 < flatRadius y₀ := by linarith
  have fc := flatRadius_continuous
  -- one ring
  have ring {k : ℂ → ℝ} {R : ℝ} {y : Plane} (hR : 0 < R) (hR1 : R ≤ 4*ρ) (jk : BridgeTail.ringJet true R k) (y1 : 0 < y.1)
      (hy : R < flatRadius y) (hy' : flatRadius y < 4*R) (hy₂ : flatRadius y < 4*ρ) (near : flatRadius y₀ ≤ 2*flatRadius y)
      (ek : ∀ᶠ z in 𝓝 y, T.collar ρ e z = k (planeC z))
      (evy : ∀ᶠ z in 𝓝 y, L (collarGraph T ρ e z) = Ψ z) :
      graphScale Ψ y (flatRadius y₀) (A*32*(1+32)) := by
    have m : planeC y ∈ BridgeTail.ringP true R :=
      ⟨by rwa [planeC_norm],by rwa [planeC_norm],fun _ => y1⟩
    have h₃ : flatRadius y₀*‖fderiv ℝ (fderiv ℝ k) (planeC y)‖ ≤ 8 := by
      have := jk.second _ m
      have := mul_le_mul_of_nonneg_right (show flatRadius y₀ ≤ 8*R by linarith)
        (norm_nonneg (fderiv ℝ (fderiv ℝ k) (planeC y)))
      linarith
    have main := flat_chartScale r0 (K := 8) (by norm_num)
      ((jk.smooth.contDiffAt ((BridgeTail.ringP_open true hR).mem_nhds m)).of_le (by simp)) (jk.slope _ m) h₃
    rw [show (4:ℝ)*8 = 32 by norm_num] at main
    have e₀ : flatMap k (y+flatRadius y₀ • (0:Plane)) = flatMap k y := by simp
    obtain ⟨j₁,j₂,j₃,j₄⟩ := jets (flatMap k (y+flatRadius y₀ • (0:Plane))) (by
      rw [e₀]
      linarith [flatMap_norm_le k y,jk.value _ m])
    have main' := main.comp r0 (by linarith) (by norm_num) hA j₁ j₂ j₃ j₄
    refine graphScale.congr (Φ := fun z => 0+L (graphMap k z)) (graphScale.place (Φ := graphMap k) main' 0 L) ?_
    filter_upwards [ek,evy] with z z₁ z₂
    rw [← z₂,zero_add]
    exact congrArg (fun Y => L (sphereChart Y)) (flatMap_graph k _ z₁)
  refine graphScale_closure s (closure_mono ?_ (half_approach hy₀ r0 h₂
    ((s.eventually (by simp)).and (eventually_nhdsWithin_iff.mp ev).eventually_nhds)))
  rintro y ⟨y1,lt,ne,gt,st,evt⟩
  have hp : ∀ᶠ z : Plane in 𝓝 y, 0 < z.1 := continuous_fst.continuousAt.eventually_const_lt y1
  have evy : ∀ᶠ z in 𝓝 y, L (collarGraph T ρ e z) = Ψ z := by
    filter_upwards [evt,hp,fc.continuousAt.eventually_lt_const lt] with z z₁ z₂ z₃ using z₁ z₂.le z₃.le
  refine ⟨st,?_⟩
  rcases lt_or_gt_of_ne ne with k | k
  · refine ring (R := 2/3*flatRadius y) (by linarith) (by linarith) (bf _ (by linarith) (by linarith)).1 y1 (by linarith)
      (by linarith) lt (by linarith) ?_ evy
    filter_upwards [hp,fc.continuousAt.eventually_lt_const k,
      fc.continuousAt.eventually_const_lt (show lo < flatRadius y by linarith)] with z z₀ z₁ z₂ using ef z z₀.le z₂.le z₁.le
  have inR (z : Plane) (z₀ : 0 < z.1) (z₁ : ρ < flatRadius z) (z₂ : flatRadius z < 4*ρ) :
      planeC z ∈ BridgeTail.ringP true ρ := ⟨by rwa [planeC_norm],by rwa [planeC_norm],fun _ => z₀⟩
  rcases lt_or_ge (flatRadius y) (3*ρ) with k' | k'
  · refine ring hρ (by linarith) sg y1 k lt lt (by linarith) ?_ evy
    filter_upwards [hp,fc.continuousAt.eventually_const_lt k,fc.continuousAt.eventually_lt_const k'] with z z₀ z₁ z₂
    exact eg z (inR z z₀ z₁ (by linarith)) z₂.le
  · refine ring hρ (by linarith) sg' y1 k lt lt (by linarith) ?_ evy
    filter_upwards [hp,fc.continuousAt.eventually_const_lt (show 2*ρ < flatRadius y by linarith),
      fc.continuousAt.eventually_lt_const lt] with z z₀ z₁ z₂
    exact eg' z (inR z z₀ (by linarith) z₂) z₁.le

end SteklovLean.Realization.Finite.FreeBoundary

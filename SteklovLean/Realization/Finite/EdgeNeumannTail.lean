module

public import Batteries.Tactic.OpenPrivate
public import SteklovLean.Realization.Finite.EdgeNeumann
public import SteklovLean.Realization.Finite.StackCollarChart

@[expose] public section

/-!
# The Neumann condition of the tails and the cores of a half bridge

The derivative of the half bridge in the angle, at the edge angles, is a multiple of the first axis as soon as the middle
graph satisfies the Neumann condition at the point below. For the tail this is the Neumann condition of the graph.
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

open SteklovLean.Realization.Finite (bridgeVerticalAxis) in
/-- The dependence of the half bridge on the middle graph. -/
theorem forcedHalf_middle (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) (σ θ : ℝ) :
    forcedHalf χ a k c B σ θ = forcedHalf χ a k c (fun _ _ => 0) σ θ+
      B (a*Real.cosh σ*Real.cos θ) (a*Real.cosh σ*Real.sin θ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rw [show EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = bridgeVerticalAxis from rfl]
  unfold forcedHalf articleHalfBridgeRaw
  simp only [articleBridgeCatenoid_coord0,articleBridgeCatenoid_coord1,Real.Angle.cos_coe,Real.Angle.sin_coe,zero_smul]
  abel

/-- **The angular derivative at the edges** needs the Neumann condition only at the point below. -/
theorem forced_angular_local (χ : ℝ → ℝ) (a k c : ℝ) (B : ℝ → ℝ → ℝ) (σ φ : ℝ) (hφ : φ = Real.pi/2 ∨ φ = -Real.pi/2)
    (hB : DifferentiableAt ℝ (uncurry B) (0,a*Real.cosh σ*Real.sin φ))
    (hN : fderiv ℝ (uncurry B) (0,a*Real.cosh σ*Real.sin φ) (1,0) = 0) :
    HasDerivAt (forcedHalf χ a k c B σ) ((-Real.sin φ*forcedFactor χ a k c σ φ) • sphereChartXAxis) φ := by
  have h₀ := forced_angular χ a k c (fun _ _ => 0) σ φ contDiff_const (fun y => by simp) hφ
  have cφ : Real.cos φ = 0 := by rcases hφ with rfl | rfl <;> simp [neg_div]
  let γ := fun θ : ℝ => ((a*Real.cosh σ*Real.cos θ,a*Real.cosh σ*Real.sin θ) : Plane)
  have dγ : HasDerivAt γ (a*Real.cosh σ*(-Real.sin φ),0) φ := by
    have := ((Real.hasDerivAt_cos φ).const_mul (a*Real.cosh σ)).prodMk ((Real.hasDerivAt_sin φ).const_mul (a*Real.cosh σ))
    simpa [cφ] using this
  have γ0 : γ φ = (0,a*Real.cosh σ*Real.sin φ) := by simp [γ,cφ]
  have h₁ : HasDerivAt (fun θ => uncurry B (γ θ)) 0 φ := by
    rw [← γ0] at hB hN
    refine (hB.hasFDerivAt.comp_hasDerivAt φ dγ).congr_deriv ?_
    rw [show ((a*Real.cosh σ*(-Real.sin φ),0) : Plane) = (a*Real.cosh σ*(-Real.sin φ)) • (1,0) by ext <;> simp,map_smul,hN,
      smul_zero]
  have h := h₀.add (h₁.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [zero_smul,add_zero] at h
  exact h.congr_of_eventuallyEq (.of_forall fun θ => forcedHalf_middle χ a k c B σ θ)

variable {D : StackHalfBridge} {ρ d : ℝ}

/-- **The tail of a half bridge satisfies the Neumann condition.** -/
theorem tail_neumann (hv : D.valid ρ) (hd : |d| = 1) {r α : ℝ} (hr : 5/2*ρ ≤ r)
    (hB : MemScaledHolder (ball (0 : Plane) r) 6 α r (uncurry D.B))
    (dB : ∀ y, |y| < r → DifferentiableAt ℝ (uncurry D.B) (0,y))
    (nB : ∀ y, |y| < r → fderiv ℝ (uncurry D.B) (0,y) (1,0) = 0) {y : ℝ}
    (h₁ : D.a*(Real.cosh 1+1) < |y|) (h₂ : |y| ≤ 2*ρ) : edgeNeumann (tailHeight D.χ D.a D.k D.c d D.B) y := by
  have fy : flatRadius (0,y) = |y| := by
    unfold flatRadius articlePregluingRadiusSq
    rw [show ((0:ℝ),y).1^2+((0:ℝ),y).2^2 = y^2 by simp,Real.sqrt_sq_eq_abs]
  obtain ⟨G,sG,eG⟩ := tail_extension hv hd hr hB (x := (0,y)) (le_refl (0:ℝ)) (by rwa [fy]) (by rwa [fy])
  refine ⟨G,sG.of_le (by norm_num),eG,?_⟩
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,_,_⟩ := hv
  have ch := Real.one_le_cosh 1
  have y0 : 0 < |y| := lt_trans (by positivity) h₁
  -- the edge angle of the point
  obtain ⟨e,e1,ey⟩ : ∃ e : ℝ, |e| = 1 ∧ e*|y| = y := by
    rcases le_total 0 y with h | h
    · exact ⟨1,by simp,by rw [abs_of_nonneg h,one_mul]⟩
    · exact ⟨-1,by simp,by rw [abs_of_nonpos h]; ring⟩
  have ee : e*e = 1 := by nlinarith [sq_abs e]
  have e' : e = 1 ∨ e = -1 := (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp e1
  let φ := e*(Real.pi/2)
  have hφ : φ = Real.pi/2 ∨ φ = -Real.pi/2 := by
    rcases e' with h | h
    · left; simp [φ,h]
    · right; simp [φ,h,neg_div]
  have aφ : |φ| ≤ Real.pi/2 := by
    unfold φ
    rw [abs_mul,e1,one_mul,abs_of_pos (by positivity)]
  have sφ : Real.sin φ = e := by rcases e' with h | h <;> simp [φ,h]
  let σ := tailParam D.χ D.a D.k D.c d |y| φ
  obtain ⟨σ1,fσ,_⟩ := tailParam_spec (χ := D.χ) (a := D.a) (k := D.k) (c := D.c) (sign := d) c1 c2 c3 c4 c5 d1 d2 d3 h₁.le hd aφ
  change 1 < d*σ at σ1
  change forcedFactor D.χ D.a D.k D.c σ φ = |y| at fσ
  let f := forcedFactor D.χ D.a D.k D.c σ
  have small : D.a*Real.cosh σ < r := by
    have h := (abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 σ aφ)).1
    rw [fσ] at h
    have : D.a*2 ≤ D.a*(Real.cosh 1+1) := mul_le_mul_of_nonneg_left (by linarith) d1.le
    linarith
  have pos : 0 < D.a*Real.cosh σ := mul_pos d1 (Real.cosh_pos σ)
  have in' : |D.a*Real.cosh σ*Real.sin φ| < r := by rwa [abs_mul,sφ,e1,mul_one,abs_of_pos pos]
  have der := forced_angular_local D.χ D.a D.k D.c D.B σ φ hφ (dB _ in') (nB _ in')
  rw [fσ,sφ] at der
  -- the curve
  let ψ := fun s : ℝ => φ-e*s
  have dψ : HasDerivAt ψ (-e) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).const_mul e).const_sub φ
    simpa using this
  have ψ0 : ψ 0 = φ := by simp [ψ]
  let X := fun s : ℝ => forcedHalf D.χ D.a D.k D.c D.B σ (ψ s)
  have dX : HasDerivAt X (|y| • sphereChartXAxis) 0 := by
    rw [← ψ0] at der
    have h := HasDerivAt.scomp (0:ℝ) der dψ
    refine h.congr_deriv ?_
    rw [smul_smul]
    congr 1
    linear_combination (abs y)*ee
  have coord (i : Fin 3) : HasDerivAt (fun s => X s i) ((|y| • sphereChartXAxis) i) 0 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt (0:ℝ) dX
  let γ := fun s : ℝ => ray (ψ s) (f (ψ s))
  have eγ (s : ℝ) : γ s = (X s 0,X s 1) := by
    have h := forced_horizontal true D.χ D.a D.k 0 D.c D.B σ (ψ s)
    exact (Prod.ext h.1 h.2).symm
  have dγ : HasDerivAt γ (|y|,0) 0 := by
    have h := (coord 0).prodMk (coord 1)
    rw [show γ = fun s => (X s 0,X s 1) from funext eγ]
    refine h.congr_deriv ?_
    simp [sphereChartXAxis]
  have γ0 : γ 0 = (0,y) := by
    change ray (ψ 0) (f (ψ 0)) = _
    rw [ψ0]
    change ray φ (forcedFactor D.χ D.a D.k D.c σ φ) = _
    rw [fσ]
    unfold ray
    rw [sφ]
    refine Prod.ext ?_ (by change (abs y)*e = y; rw [mul_comm]; exact ey)
    rcases hφ with h | h <;> simp [h,neg_div]
  have val : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), G (γ s) = X s 2 := by
    have cf : ContinuousAt (fun s => f (ψ s)) 0 := by
      have : Continuous f := by
        have h := (forced_radius_smooth c1 true D.a D.k 0 D.c).continuous
        exact h.comp (continuous_const.prodMk continuous_id)
      exact (this.comp (by unfold ψ; fun_prop)).continuousAt
    have big : ∀ᶠ s in 𝓝 (0:ℝ), D.a*(Real.cosh 1+1) < f (ψ s) := by
      refine cf.eventually_const_lt ?_
      change _ < f (ψ 0)
      rw [ψ0]
      change _ < forcedFactor D.χ D.a D.k D.c σ φ
      rwa [fσ]
    have ang : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), |ψ s| ≤ Real.pi/2 := by
      have : ∀ᶠ s in 𝓝 (0:ℝ), s < Real.pi/2 := eventually_lt_nhds (by positivity)
      filter_upwards [self_mem_nhdsWithin,this.filter_mono nhdsWithin_le_nhds] with s (hs : 0 ≤ s) hs'
      rw [show ψ s = e*(Real.pi/2-s) by unfold ψ φ; ring,abs_mul,e1,one_mul,abs_of_nonneg (by linarith)]
      linarith
    have lim : Tendsto γ (𝓝[Ici 0] 0) (𝓝[halfPlane] (0,y)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by
        have := dγ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ici 0))
        rwa [γ0] at this,?_⟩
      filter_upwards [ang,big.filter_mono nhdsWithin_le_nhds] with s h h'
      have p : 0 ≤ f (ψ s) := le_trans (by positivity) h'.le
      exact mul_nonneg p (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp h).1],(abs_le.mp h).2⟩)
    filter_upwards [lim.eventually eG,ang,big.filter_mono nhdsWithin_le_nhds] with s g h h'
    have p : 0 < f (ψ s) := lt_trans (by positivity) h'
    rw [← g]
    unfold tailHeight
    simp only [γ]
    rw [ray_square,Real.sqrt_sq p.le,ray_half_angle p h]
    have u := (tailParam_spec (χ := D.χ) (a := D.a) (k := D.k) (c := D.c) (sign := d) c1 c2 c3 c4 c5 d1 d2 d3 h'.le hd h).2.2
      σ (by linarith) rfl
    rw [← u]
  have fin := neumann_of_curve (G := G) (γ := γ) y0.ne' (by rw [γ0]; exact sG.differentiableAt (by simp))
    dγ.hasDerivWithinAt (((coord 2).hasDerivWithinAt.congr_deriv (by simp [sphereChartXAxis])).congr_of_eventuallyEq_of_mem
      val self_mem_Ici)
  rwa [γ0] at fin

end SteklovLean.Realization.Finite.StackOuter

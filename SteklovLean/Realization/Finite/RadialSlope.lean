module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import SteklovLean.Realization.Finite.BridgeCoreJet
public import SteklovLean.Realization.Finite.EdgeNeumannTail

@[expose] public section

/-!
# The normal part of the position vector near the sphere

`slopeAt M X K`: the normals `N` of `M` at `X` with `|N| ≤ 1` satisfy `|⟨X,N⟩| ≤ K(|X|-1)`. This is the quantity in the
condition for the auxiliary graphs to stay outside the ball. It is estimated along a curve in `M` which starts on the sphere
in the direction of the position vector (`curve_slope`): the bound is the length of the curve times its second derivative.
Here: the cores of the half bridges (`core_slope`), with `K = C/a`.
-/

noncomputable section
open Set Filter Metric Topology Function
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace SteklovLean.Realization.Finite.StackOuter
open BridgeScale BridgeCurvature InitialError AnnulusGraph StackHalfBridge
local notation "Plane" => ℝ × ℝ

/-- Near the sphere the position vector is almost tangent to `M`. -/
def slopeAt (M : Set ExteriorAmbient) (X : ExteriorAmbient) (K : ℝ) : Prop :=
  ∀ N, normalAt M X N → ‖N‖ ≤ 1 → |⟪X,N⟫| ≤ K*(‖X‖-1)

theorem slopeAt.enlarge {M M' : Set ExteriorAmbient} {X : ExteriorAmbient} {K : ℝ} (h : slopeAt M X K) (s : M ⊆ M') :
    slopeAt M' X K := fun N hN => h N (hN.mono s)

theorem slopeAt.le {M : Set ExteriorAmbient} {X : ExteriorAmbient} {K K' : ℝ} (h : slopeAt M X K) (hX : 1 ≤ ‖X‖) (k : K ≤ K') :
    slopeAt M X K' := fun N hN n => (h N hN n).trans (mul_le_mul_of_nonneg_right k (by linarith))

/-- Away from the sphere the estimate is trivial. -/
theorem slopeAt_of_far {M : Set ExteriorAmbient} {X : ExteriorAmbient} {k : ℝ} (hk : 0 < k) (hX : k ≤ ‖X‖-1) :
    slopeAt M X (1/k+1) := fun N _ n => by
  have h₁ : |⟪X,N⟫| ≤ ‖X‖ := (abs_real_inner_le_norm X N).trans (mul_le_of_le_one_right (norm_nonneg _) n)
  have h₂ : 1 ≤ 1/k*(‖X‖-1) := by rw [one_div_mul_eq_div,le_div_iff₀ hk]; linarith
  linarith

theorem slopeAt.image {M : Set ExteriorAmbient} {X : ExteriorAmbient} {K : ℝ} (h : slopeAt M X K)
    (L : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient) : slopeAt (L '' M) (L X) K := fun N hN n => by
  have h₁ : normalAt M X (L.symm N) := by
    have t : Tendsto L (𝓝[M] X) (𝓝[L '' M] (L X)) :=
      L.continuous.continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ _)
    refine ((hN.comp_tendsto t).congr_left fun y => ?_).trans_isBigO (Asymptotics.IsBigO.of_bound 1 (.of_forall fun y => ?_))
    · change ⟪L y-L X,N⟫ = ⟪y-X,L.symm N⟫
      rw [← L.map_sub,← L.inner_map_map (y-X),L.apply_symm_apply]
    · change ‖L y-L X‖ ≤ 1*‖y-X‖
      rw [← L.map_sub,L.norm_map,one_mul]
  have h₂ := h _ h₁ (by rwa [L.symm.norm_map])
  rwa [← L.inner_map_map,L.apply_symm_apply,← L.norm_map X] at h₂

/-- The velocity of a curve in `M` is orthogonal to the normals. -/
theorem normalAt.velocity {M : Set ExteriorAmbient} {γ : ℝ → ExteriorAmbient} {v N : ExteriorAmbient} {t : ℝ} {I : Set ℝ}
    (u : UniqueDiffWithinAt ℝ I t) (n : normalAt M (γ t) N) (d : HasDerivWithinAt γ v I t)
    (m : ∀ᶠ s in 𝓝[I] t, γ s ∈ M) : ⟪v,N⟫ = 0 := by
  have o := n.comp_tendsto (tendsto_nhdsWithin_iff.mpr ⟨d.continuousWithinAt.tendsto,m⟩)
  have o' : (fun s : ℝ => ⟪γ s-γ t,N⟫) =o[𝓝[I] t] fun s : ℝ => s-t := o.trans_isBigO (d.differentiableWithinAt.isBigO_sub)
  have D : HasDerivWithinAt (fun s => ⟪γ s-γ t,N⟫) ⟪v,N⟫ I t := by
    have := (d.sub_const (γ t)).inner ℝ (hasDerivWithinAt_const t I N)
    simpa using this
  have D₀ : HasDerivWithinAt (fun s => ⟪γ s-γ t,N⟫) 0 I t := by
    rw [hasDerivWithinAt_iff_isLittleO]
    simpa using o'
  exact u.eq_deriv _ D D₀

/-- The curve `γ` on `[0,T]` is locally `C²`, with velocity at most `B` and second derivative at most `K`. -/
def tameCurve (γ : ℝ → ExteriorAmbient) (T B K : ℝ) : Prop :=
  ∀ s ∈ Icc 0 T, ∃ g : ℝ → ExteriorAmbient, ContDiffAt ℝ 2 g s ∧ γ =ᶠ[𝓝[Icc 0 T] s] g ∧ ‖deriv g s‖ ≤ B ∧
    ‖deriv (deriv g) s‖ ≤ K

/-- The velocity of such a curve. -/
theorem tameCurve.velocity {γ : ℝ → ExteriorAmbient} {T B K : ℝ} (hT : 0 < T) (loc : tameCurve γ T B K) :
    ∃ V W : ℝ → ExteriorAmbient, ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (V s) (Icc 0 T) s ∧ ‖V s‖ ≤ B ∧
      HasDerivWithinAt V (W s) (Icc 0 T) s ∧ ‖W s‖ ≤ K := by
  have ud := uniqueDiffOn_Icc hT
  let V := fun s => derivWithin γ (Icc 0 T) s
  have key (s) (hs : s ∈ Icc 0 T) : ∃ w : ExteriorAmbient, HasDerivWithinAt γ (V s) (Icc 0 T) s ∧ ‖V s‖ ≤ B ∧
      HasDerivWithinAt V w (Icc 0 T) s ∧ ‖w‖ ≤ K := by
    obtain ⟨g,sg,eg,g₁,g₂⟩ := loc s hs
    have val {x : ℝ} (hx : x ∈ Icc 0 T) (e : γ =ᶠ[𝓝[Icc 0 T] x] g) (d : DifferentiableAt ℝ g x) :
        HasDerivWithinAt γ (deriv g x) (Icc 0 T) x :=
      d.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq e (e.self_of_nhdsWithin hx)
    have h := val hs eg (sg.differentiableAt (by norm_num))
    have e₀ : V s = deriv g s := h.derivWithin (ud s hs)
    have ev : V =ᶠ[𝓝[Icc 0 T] s] deriv g := by
      filter_upwards [eventually_eventually_nhdsWithin.mpr eg,self_mem_nhdsWithin,
        (sg.eventually (by simp)).filter_mono nhdsWithin_le_nhds] with x a b c
      exact (val b a (c.differentiableAt (by norm_num))).derivWithin (ud x b)
    have d2 : DifferentiableAt ℝ (deriv g) s := by
      have h₁ : ContDiffAt ℝ 1 (fderiv ℝ g) s := sg.fderiv_right (by norm_num)
      exact (h₁.differentiableAt one_ne_zero).clm_apply (differentiableAt_const (1:ℝ))
    exact ⟨_,by rw [e₀]; exact h,by rw [e₀]; exact g₁,
      d2.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq ev e₀,g₂⟩
  choose! W h using key
  exact ⟨V,W,h⟩

/-- **The estimate along a curve** which starts in the direction of the position vector. -/
theorem curve_slope {M : Set ExteriorAmbient} {γ : ℝ → ExteriorAmbient} {N : ExteriorAmbient} {T K B l : ℝ} (hT : 0 < T)
    (loc : tameCurve γ T B K)
    (l0 : l ≠ 0) (start : HasDerivWithinAt γ (l • γ 0) (Icc 0 T) 0) (m : ∀ᶠ s in 𝓝[Icc 0 T] T, γ s ∈ M)
    (n : normalAt M (γ T) N) (hN : ‖N‖ ≤ 1) : |⟪γ T,N⟫| ≤ (B+K/|l|)*T := by
  have ud := uniqueDiffOn_Icc hT
  obtain ⟨V,W,h⟩ := loc.velocity hT
  have m0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have mT : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have h₁ := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs => (h s hs).1) (fun s hs => (h s hs).2.1) m0 mT
  have h₂ := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs => (h s hs).2.2.1)
    (fun s hs => (h s hs).2.2.2) m0 mT
  rw [sub_zero,Real.norm_eq_abs,abs_of_pos hT] at h₁ h₂
  have e₀ : V 0 = l • γ 0 := (ud 0 m0).eq_deriv _ (h 0 m0).1 start
  have o : ⟪V T,N⟫ = 0 := normalAt.velocity (ud T mT) n (h T mT).1 m
  have e : γ T-l⁻¹ • V T = (γ T-γ 0)-l⁻¹ • (V T-V 0) := by
    rw [e₀,smul_sub,smul_smul,inv_mul_cancel₀ l0,one_smul]; abel
  have e' : ⟪γ T,N⟫ = ⟪γ T-l⁻¹ • V T,N⟫ := by rw [inner_sub_left,real_inner_smul_left,o,mul_zero,sub_zero]
  rw [e',e]
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hN).trans ((norm_sub_le _ _).trans ?_))
  rw [norm_smul,norm_inv,Real.norm_eq_abs]
  have h₃ : |l|⁻¹*‖V T-V 0‖ ≤ |l|⁻¹*(K*T) := mul_le_mul_of_nonneg_left h₂ (by positivity)
  calc _ ≤ B*T+|l|⁻¹*(K*T) := add_le_add h₁ h₃
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Such a curve, if it starts on the sphere to the outside, leaves the ball linearly. -/
theorem curve_growth {γ : ℝ → ExteriorAmbient} {T K B l : ℝ} (hT : 0 < T) (loc : tameCurve γ T B K) (l0 : 0 ≤ l)
    (start : HasDerivWithinAt γ (l • γ 0) (Icc 0 T) 0) (n : ‖γ 0‖ = 1) : l*T-K*T*T ≤ ‖γ T‖-1 := by
  obtain ⟨V,W,h⟩ := loc.velocity hT
  have m0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have mT : T ∈ Icc 0 T := ⟨hT.le,le_rfl⟩
  have K0 : 0 ≤ K := (norm_nonneg _).trans (h 0 m0).2.2.2
  have e₀ : V 0 = l • γ 0 := (uniqueDiffOn_Icc hT 0 m0).eq_deriv _ (h 0 m0).1 start
  have h₂ (s) (hs : s ∈ Icc 0 T) : ‖V s-V 0‖ ≤ K*T := by
    have := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs => (h s hs).2.2.1)
      (fun s hs => (h s hs).2.2.2) m0 hs
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at this
    exact this.trans (mul_le_mul_of_nonneg_left hs.2 K0)
  have h₃ := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => γ s-s • V 0)
    (f' := fun s => V s-V 0) (fun s hs => by
      have := (h s hs).1.sub ((hasDerivWithinAt_id s (Icc 0 T)).smul_const (V 0))
      rw [one_smul] at this
      exact this) h₂ m0 mT
  rw [sub_zero,Real.norm_eq_abs,abs_of_pos hT,zero_smul,sub_zero] at h₃
  have e : (1+T*l) • γ 0 = γ T-(γ T-T • V 0-γ 0) := by rw [e₀,smul_smul,add_smul,one_smul]; abel
  have h₄ : 1+T*l ≤ ‖γ T‖+K*T*T := by
    calc 1+T*l = ‖(1+T*l) • γ 0‖ := by
          rw [norm_smul,n,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      _ ≤ _ := by rw [e]; exact (norm_sub_le _ _).trans (add_le_add le_rfl h₃)
  linarith

/-- The derivatives of a map along a line. -/
theorem line_jet {Φ : Plane → ExteriorAmbient} {p v : Plane} {s : ℝ} (h : ContDiffAt ℝ 2 Φ (p+s • v)) :
    ContDiffAt ℝ 2 (fun t : ℝ => Φ (p+t • v)) s ∧ deriv (fun t : ℝ => Φ (p+t • v)) s = fderiv ℝ Φ (p+s • v) v ∧
      deriv (deriv fun t : ℝ => Φ (p+t • v)) s = fderiv ℝ (fderiv ℝ Φ) (p+s • v) v v := by
  have dι (t : ℝ) : HasDerivAt (fun t : ℝ => p+t • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add p
  have cι : ContDiff ℝ 2 (fun t : ℝ => p+t • v) := by fun_prop
  have one {t : ℝ} (k : DifferentiableAt ℝ Φ (p+t • v)) : HasDerivAt (fun t : ℝ => Φ (p+t • v)) (fderiv ℝ Φ (p+t • v) v) t :=
    k.hasFDerivAt.comp_hasDerivAt t (dι t)
  refine ⟨h.comp s cι.contDiffAt,(one (h.differentiableAt (by norm_num))).deriv,?_⟩
  have ev : deriv (fun t : ℝ => Φ (p+t • v)) =ᶠ[𝓝 s] fun t => fderiv ℝ Φ (p+t • v) v :=
    (cι.continuous.continuousAt.eventually (h.eventually (by simp))).mono fun t k => (one (k.differentiableAt (by norm_num))).deriv
  rw [ev.deriv_eq]
  have d2 := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (dι s)
  exact (d2.clm_apply (hasDerivAt_const s v)).deriv.trans (by simp)

/-- The distance to the ball in the sphere chart. -/
theorem sphereChart_height {Y : ExteriorAmbient} (hY : ‖Y‖ ≤ 1/2) (h0 : 0 ≤ Y.ofLp 0) :
    Y.ofLp 0/2 ≤ ‖sphereChart Y‖-1 := by
  have h : |Y.ofLp 0| ≤ ‖Y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y (0 : Fin 3)
  have h' := (le_abs_self _).trans (h.trans hY)
  have h₃ : ‖Y‖^2 ≤ (1/2)^2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
  have d₁ : 1/2 ≤ sphereChartDenom Y := by unfold sphereChartDenom; linarith [sq_nonneg ‖Y‖]
  have d₂ : sphereChartDenom Y ≤ 17/16 := by unfold sphereChartDenom; linarith
  have e := sphereChart_norm_sq_sub_one Y (by linarith : (0:ℝ) < sphereChartDenom Y).ne'
  rw [eq_div_iff (by linarith : (0:ℝ) < sphereChartDenom Y).ne'] at e
  have n0 := norm_nonneg (sphereChart Y)
  by_contra! k
  have : (‖sphereChart Y‖^2-1)*sphereChartDenom Y < 2*Y.ofLp 0 := by
    by_cases q : ‖sphereChart Y‖^2-1 ≤ 0
    · rcases h0.lt_or_eq with z | z
      · nlinarith
      · nlinarith
    · push Not at q
      have a : ‖sphereChart Y‖ < 1+Y.ofLp 0/2 := by linarith
      nlinarith
  linarith

variable {D : StackHalfBridge} {ρ : ℝ}

/-- **The cores of the half bridges**: the normal part of the position vector is at most `C(|X|-1)/a`. -/
theorem core_slope {τ α S ε E : ℝ} (hv : D.valid ρ) (hρ : ρ ≤ 1/100) (small : 4*(D.a*Real.cosh (S+1)) ≤ ρ)
    (err : bridgeError true D.χ D.a D.k 0 D.c α τ S ε E (uncurry D.B))
    (nB : ∀ y, |y| < 4*ρ → DifferentiableAt ℝ (uncurry D.B) (0,y) ∧ fderiv ℝ (uncurry D.B) (0,y) (1,0) = 0)
    {x : Plane} (hx : x ∈ halfStrip) (hxS : |x.1| ≤ S) (off : 1 < ‖coreChart D x‖) :
    slopeAt (range (D.rectangle ρ)) (coreChart D x) (1000/D.a) := by
  obtain ⟨⟨c1,c2,c3,c4,c5⟩,⟨d1,d2,d3,d4⟩,hb,_⟩ := id hv
  obtain ⟨σ,φ⟩ := x
  let r := D.a*Real.cosh σ
  have r1 : D.a ≤ r := le_mul_of_one_le_right d1.le (Real.one_le_cosh _)
  have r0 : 0 < r := d1.trans_le r1
  have r2 : 4*r ≤ ρ := by
    refine le_trans ?_ small
    have : r ≤ D.a*Real.cosh (S+1) := mul_le_mul_of_nonneg_left (by
      rw [Real.cosh_le_cosh,abs_of_pos (show 0 < S+1 by linarith [abs_nonneg σ,show |σ| ≤ S from hxS])]
      linarith [show |σ| ≤ S from hxS]) d1.le
    linarith
  have hφ : |φ| ≤ Real.pi/2 := hx
  -- the factor and the size of the chart
  have dev {ψ : ℝ} (h : |ψ| ≤ Real.pi/2) : r/2 ≤ forcedFactor D.χ D.a D.k D.c σ ψ ∧
      forcedFactor D.χ D.a D.k D.c σ ψ ≤ 2*r := by
    have := abs_le.mp (forced_deviation c1 c2 c3 c4 c5 d1 d2 d3 σ h)
    constructor <;> linarith
  have size {ψ : ℝ} (h : |ψ| ≤ Real.pi/2) : ‖forcedHalf D.χ D.a D.k D.c D.B σ ψ‖ ≤ 1/2 := by
    obtain ⟨f₁,f₂⟩ := dev h
    have h₂ := hb.1 σ ψ h (by linarith)
    obtain ⟨e₁,e₂⟩ := forced_horizontal true D.χ D.a D.k 0 D.c D.B σ ψ
    have e₁' : (forcedHalf D.χ D.a D.k D.c D.B σ ψ).ofLp 0 = forcedFactor D.χ D.a D.k D.c σ ψ*Real.cos ψ := e₁
    have e₂' : (forcedHalf D.χ D.a D.k D.c D.B σ ψ).ofLp 1 = forcedFactor D.χ D.a D.k D.c σ ψ*Real.sin ψ := e₂
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [sphereChart_norm_sq_coords,e₁',e₂',mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,
      ← sq_abs ((forcedHalf D.χ D.a D.k D.c D.B σ ψ).ofLp 2)]
    nlinarith [abs_nonneg ((forcedHalf D.χ D.a D.k D.c D.B σ ψ).ofLp 2)]
  have jet {ψ : ℝ} (h : |ψ| ≤ Real.pi/2) := InitialError.nearCatenoid.jet (Y := coreChart D) d1
    (err.1 (σ,ψ) hxS (show |ψ| ≤ 4 by linarith [Real.pi_le_four])).1 (mem_ball_self one_pos)
  -- the nearest edge
  obtain ⟨e,e1,eφ⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ e*φ = |φ| := by
    rcases le_total 0 φ with h | h
    · exact ⟨1,.inl rfl,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,.inr rfl,by rw [abs_of_nonpos h]; ring⟩
  have ee : e*e = 1 := by rcases e1 with rfl | rfl <;> norm_num
  have ae : |e| = 1 := by rcases e1 with rfl | rfl <;> norm_num
  let T := Real.pi/2-|φ|
  let φ₀ := e*(Real.pi/2)
  have eφ' : φ = φ₀-T*e := by
    have : φ = e*(e*φ) := by rw [← mul_assoc,ee,one_mul]
    rw [this,eφ]; simp only [φ₀,T]; ring
  have cosT : Real.cos φ = Real.sin T := by rw [← Real.cos_abs,Real.sin_pi_div_two_sub]
  have T0 : 0 < T := by
    rcases (show 0 ≤ T by unfold T; linarith).lt_or_eq with h | h
    · exact h
    exfalso
    have c0 : Real.cos φ = 0 := by rw [cosT,← h,Real.sin_zero]
    have h₁ := sphereChart_norm_sq_sub_one (forcedHalf D.χ D.a D.k D.c D.B σ φ)
      (by
        have h₂ : (forcedHalf D.χ D.a D.k D.c D.B σ φ).ofLp 0 = 0 := (forced_first _ _ _ _ _ _ _).trans (by rw [c0,zero_mul])
        have : 0 < sphereChartDenom (forcedHalf D.χ D.a D.k D.c D.B σ φ) := by unfold sphereChartDenom; rw [h₂]; positivity
        exact this.ne')
    have h₂ : (forcedHalf D.χ D.a D.k D.c D.B σ φ).ofLp 0 = 0 := (forced_first _ _ _ _ _ _ _).trans (by rw [c0,zero_mul])
    rw [h₂,mul_zero,zero_div] at h₁
    have h₃ : 1 < ‖sphereChart (forcedHalf D.χ D.a D.k D.c D.B σ φ)‖ := off
    nlinarith
  have T1 : T ≤ Real.pi/2 := by unfold T; linarith [abs_nonneg φ]
  have strip {s : ℝ} (hs : s ∈ Icc 0 T) : |φ₀-s*e| ≤ Real.pi/2 := by
    rw [show φ₀-s*e = e*(Real.pi/2-s) by simp only [φ₀]; ring,abs_mul,ae,one_mul,abs_of_nonneg (by linarith [hs.2])]
    linarith [hs.1]
  let γ := fun s : ℝ => coreChart D ((σ,φ₀)+s • (0,-e))
  have pt (s : ℝ) : ((σ,φ₀)+s • ((0,-e) : Plane) : Plane) = (σ,φ₀-s*e) := by ext <;> simp [sub_eq_add_neg]
  have nv : ‖((0,-e) : Plane)‖ = 1 := by simp [Prod.norm_def,ae]
  have γT : γ T = coreChart D (σ,φ) := by simp only [γ]; rw [pt,← eφ']
  -- the start
  have h₀ : φ₀ = Real.pi/2 ∨ φ₀ = -Real.pi/2 := by
    rcases e1 with h | h
    · exact .inl (by simp only [φ₀]; rw [h,one_mul])
    · exact .inr (by simp only [φ₀]; rw [h]; ring)
  have s₀ : |φ₀| ≤ Real.pi/2 := by simpa using strip (s := 0) ⟨le_rfl,T0.le⟩
  have sφ : |Real.sin φ₀| = 1 := by rcases h₀ with h | h <;> rw [h] <;> simp [neg_div]
  have cφ : Real.cos φ₀ = 0 := by rcases h₀ with h | h <;> rw [h] <;> simp [neg_div]
  obtain ⟨f₁,f₂⟩ := dev s₀
  have in' : |D.a*Real.cosh σ*Real.sin φ₀| < 4*ρ := by
    rw [abs_mul,sφ,mul_one,abs_of_pos r0]; linarith
  have der := forced_angular_local D.χ D.a D.k D.c D.B σ φ₀ h₀ (nB _ in').1 (nB _ in').2
  let Y := forcedHalf D.χ D.a D.k D.c D.B σ φ₀
  have Y0 : Y.ofLp 0 = 0 := (forced_first _ _ _ _ _ _ _).trans (by rw [cφ,zero_mul])
  have den : 0 < sphereChartDenom Y := by rw [sphereChartDenom,Y0]; positivity
  have den2 : sphereChartDenom Y ≤ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (size s₀) 2
    rw [sphereChartDenom,Y0]
    change ‖Y‖^2 ≤ _ at this
    linarith
  let l := -e*(-Real.sin φ₀*forcedFactor D.χ D.a D.k D.c σ φ₀*(sphereChartDenom Y)⁻¹)
  have l1 : r/4 ≤ |l| := by
    unfold l
    rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_neg,ae,sφ,one_mul,one_mul,abs_of_pos (by linarith),abs_of_pos (inv_pos.mpr den),
      ← div_eq_mul_inv,le_div_iff₀ den]
    nlinarith
  have l0 : l ≠ 0 := abs_pos.mp (by linarith)
  have start : HasDerivWithinAt γ (l • γ 0) (Icc 0 T) 0 := by
    have h := (sphereChart_hasFDerivAt Y den.ne').comp_hasDerivAt φ₀ der
    rw [map_smul,sphereChartDerivative_boundary_axis Y Y0,smul_smul] at h
    have dψ : HasDerivAt (fun s : ℝ => φ₀-s*e) (-e) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const e).const_sub φ₀
    have ψ0 : φ₀-0*e = φ₀ := by ring
    rw [← ψ0] at h
    have h' := HasDerivAt.scomp (0:ℝ) h dψ
    rw [smul_smul,ψ0] at h'
    refine (h'.congr_of_eventuallyEq (.of_forall fun s => ?_)).hasDerivWithinAt.congr_deriv ?_
    · simp only [γ]; rw [pt]; rfl
    · simp only [γ]; rw [pt,ψ0]; rfl
  have loc : tameCurve γ T (3*r) (5*r) := by
    intro s hs
    obtain ⟨j₀,j₁,j₂⟩ := jet (strip hs)
    rw [← pt] at j₀ j₁ j₂
    obtain ⟨g₀,g₁,g₂⟩ := line_jet j₀
    refine ⟨γ,g₀,.rfl,?_,?_⟩
    · rw [show deriv γ s = _ from g₁]
      refine (j₁ _).2.trans (le_of_eq ?_)
      rw [nv,mul_one,pt]
    · rw [show deriv (deriv γ) s = _ from g₂]
      refine (j₂ _ _).trans (le_of_eq ?_)
      rw [nv,mul_one,mul_one,pt]
  intro N hN n
  have near : ∀ᶠ s in 𝓝[Icc 0 T] T, γ s ∈ range (D.rectangle ρ) := by
    have cc : ContinuousAt (coreChart D) (σ,φ) := (jet hφ).1.continuousAt
    have nh := core_nhds hv hx (by linarith [(dev hφ).2] : forcedFactor D.χ D.a D.k D.c σ φ < ρ) cc
    have t : Tendsto (coreChart D) (𝓝[halfStrip] (σ,φ)) (𝓝[range (D.rectangle ρ)] (coreChart D (σ,φ))) := nh.le
    have lim : Tendsto (fun s : ℝ => ((σ,φ₀)+s • ((0,-e) : Plane) : Plane)) (𝓝[Icc 0 T] T) (𝓝[halfStrip] (σ,φ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · have c : Continuous (fun s : ℝ => ((σ,φ₀)+s • ((0,-e) : Plane) : Plane)) := by fun_prop
        have := c.continuousAt.tendsto (x := T)
        rw [pt,← eφ'] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [pt]; exact strip hs
    exact (t.comp lim).eventually self_mem_nhdsWithin
  have main := curve_slope T0 loc l0 start near (N := N) (by rw [γT]; exact hN) n
  rw [γT] at main
  -- comparison with the distance to the ball
  have h₁ : (3*r+5*r/|l|)*T ≤ 21*T := by
    refine mul_le_mul_of_nonneg_right ?_ T0.le
    have : 5*r/|l| ≤ 20 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h₂ : 2/Real.pi*T ≤ Real.cos φ := by rw [cosT]; exact Real.mul_le_sin T0.le T1
  have h₃ : T/2 ≤ Real.cos φ := by
    refine le_trans ?_ h₂
    have : 1/2 ≤ 2/Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  have co : (forcedHalf D.χ D.a D.k D.c D.B σ φ).ofLp 0 = Real.cos φ*forcedFactor D.χ D.a D.k D.c σ φ := forced_first _ _ _ _ _ _ _
  have f₀ := (dev hφ).1
  have h₄ : T*r/4 ≤ (forcedHalf D.χ D.a D.k D.c D.B σ φ).ofLp 0 := by
    rw [co]
    calc T*r/4 = T/2*(r/2) := by ring
      _ ≤ _ := mul_le_mul h₃ f₀ (by linarith) (by linarith)
  have h₅ : T*r/8 ≤ ‖coreChart D (σ,φ)‖-1 := by
    have := sphereChart_height (size hφ) (le_trans (by positivity) h₄)
    change _ ≤ ‖sphereChart _‖-1
    linarith
  refine main.trans (h₁.trans ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ d1]
  nlinarith [mul_le_mul_of_nonneg_left r1 T0.le]

end SteklovLean.Realization.Finite.StackOuter

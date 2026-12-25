module

public import SteklovLean.Realization.Finite.BridgeExactTails
public import SteklovLean.Realization.Finite.BridgeHalfChartPhysicalTrace
public import SteklovLean.Realization.Finite.BridgeInterpolation
public import SteklovLean.Realization.Finite.BridgeTailScaled
public import SteklovLean.Realization.Finite.BridgeTailSmooth
public import SteklovLean.Realization.Finite.GraphCurvatureLipschitz

@[expose] public section

/-!
# Curvature of the bridge tails

Items (2) and (3) of the bridge curvature lemma for the actual tails: over the whole range
`C₀ a ≤ r ≤ 4ρ` they are the graphs `B ± (𝔥₀+𝔥₁) + w`, and their normalized mean curvature is
bounded by that of the middle graph plus `(a r²+a²)(1+log (r/a))`.
-/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.BridgeTail
open ScaledHolder BridgeScale
set_option maxHeartbeats 1000000

/-- The Euclidean mean curvature of the graph of `f` at a full centre, and of its image under the
sphere chart at a half centre. -/
def graphCurv (half : Bool) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  if half then articleSphereChartGraphEuclideanTrace f x else heightGraphMeanCurvatureTrace f x

theorem jetOf_dilate {f : ℂ → ℝ} {R : ℝ} (hR : 0 < R) {u : ℂ} (hf : ContDiffAt ℝ 2 f (R • u)) :
    jetOf (fun y => R⁻¹*f (R • y)) u = ⟨R⁻¹*f (R • u),fderiv ℝ f (R • u) 1,
      fderiv ℝ f (R • u) Complex.I,R*fderiv ℝ (fderiv ℝ f) (R • u) 1 1,
      R*fderiv ℝ (fderiv ℝ f) (R • u) 1 Complex.I,
      R*fderiv ℝ (fderiv ℝ f) (R • u) Complex.I Complex.I⟩ := by
  have dil (y : ℂ) : HasFDerivAt (fun y : ℂ => R • y) (R • ContinuousLinearMap.id ℝ ℂ) y :=
    (hasFDerivAt_id y).const_smul R
  have cont : ContinuousAt (fun y : ℂ => R • y) u := (dil u).continuousAt
  have ev : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ f (R • y) :=
    cont.eventually ((hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp))
  have e : fderiv ℝ (fun y => R⁻¹*f (R • y)) =ᶠ[𝓝 u] fun y => fderiv ℝ f (R • y) := by
    filter_upwards [ev] with y hy
    have := ((hy.hasFDerivAt.comp y (dil y)).const_mul R⁻¹).fderiv
    refine this.trans ?_
    ext <;> simp [hR.ne']
  have h₂ := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have e₂ := (h₂.comp u (dil u)).fderiv
  have e₃ : fderiv ℝ (fderiv ℝ fun y => R⁻¹*f (R • y)) u =
      (fderiv ℝ (fderiv ℝ f) (R • u)).comp (R • ContinuousLinearMap.id ℝ ℂ) := by
    rw [e.fderiv_eq]; exact e₂
  simp only [jetOf,e.eq_of_nhds,e₃]
  simp

theorem trace_eq (R : ℝ) (x : J) :
    graphCurvatureJetTrace (x.p,x.s,x.A,x.B,x.C) = x.E/Real.sqrt x.D := by
  have hD := x.D_one
  have h0 : 0 < x.D := by linarith
  have hs := Real.sq_sqrt h0.le
  have hs0 := Real.sqrt_pos.mpr h0
  unfold graphCurvatureJetTrace J.E J.N
  dsimp only
  rw [show 1+x.p^2+x.s^2 = x.D from rfl]
  have e : Real.sqrt x.D^3 = x.D*Real.sqrt x.D := by rw [pow_succ,hs]
  rw [e]
  field_simp
  simp only [J.lap,J.cub,J.D]; ring

/-- The scaled quantity is the normalized physical curvature. -/
theorem curv_scale (half : Bool) {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {R : ℝ} (hR : 0 < R) {u : ℂ} (hu : R • u ∈ U)
    (hs : half = true → ‖horizontalEndGraphPoint f (R • u)‖ < 1/4) :
    R^2*graphCurv half f (R • u) = curv half R (fun y => R⁻¹*f (R • y)) u := by
  have cf := hf.contDiffAt (hU.mem_nhds hu)
  let v : J := jetOf (fun y => R⁻¹*f (R • y)) u
  have ev : v = _ := jetOf_dilate hR (cf.of_le (by simp))
  have hD : 0 < v.D := by linarith [v.D_one]
  have sD := Real.sqrt_pos.mpr hD
  have tr : R*heightGraphMeanCurvatureTrace f (R • u) = v.E/Real.sqrt v.D := by
    rw [heightGraphMeanCurvatureTrace_eq_jet hU hf hu,← graphCurvatureJetTrace_hessianScale,
      ← trace_eq R,ev]
    rfl
  have hW : ‖heightGraphNormal (fderiv ℝ f (R • u))‖ = Real.sqrt v.D := by
    rw [← Real.sqrt_sq (norm_nonneg _),heightGraphNormal_norm_sq,ev]
    rfl
  cases half
  · simp only [graphCurv,Bool.false_eq_true,ite_false,curv,op]
    change _ = R*v.E/Real.sqrt v.D
    rw [mul_div_assoc,← tr]; ring
  · have hY := hs rfl
    have hd : sphereChartDenom (horizontalEndGraphPoint f (R • u)) = chartDen R u.re u.im v := by
      have : ‖horizontalEndGraphPoint f (R • u)‖^2 = (R*u.re)^2+(R*u.im)^2+(f (R • u))^2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [horizontalEndGraphPoint,Fin.sum_univ_succ]; ring
      have o : v.o = R⁻¹*f (R • u) := by rw [ev]
      unfold sphereChartDenom chartDen
      rw [this,o]
      simp [horizontalEndGraphPoint]
      field_simp
    have hd0 : chartDen R u.re u.im v ≠ 0 := by
      rw [← hd]; exact (sphereChartDenom_pos_of_norm_lt_one _ (by linarith)).ne'
    have pot : articleBridgeHalfChartPotential (R • u).re (R • u).im (f (R • u))
        (fderiv ℝ f (R • u) 1) (fderiv ℝ f (R • u) Complex.I)*chartDen R u.re u.im v =
        R*v.o+(2-R*u.re)*v.p-R*u.im*v.s := by
      have dd : articleBridgeHalfChartDenominator (R • u).re (R • u).im (f (R • u)) =
          chartDen R u.re u.im v := by
        have o : v.o = R⁻¹*f (R • u) := by rw [ev]
        unfold articleBridgeHalfChartDenominator chartDen
        rw [o]; simp; field_simp
      unfold articleBridgeHalfChartPotential
      rw [dd,div_mul_cancel₀ _ hd0,ev]
      unfold articleBridgeHalfChartNumerator
      simp; field_simp
    simp only [graphCurv,ite_true,curv,op]
    rw [articleSphereChartGraphEuclideanTrace_eq hU hf hu hY,hd,hW]
    change _ = R*halfOp R u.re u.im v/Real.sqrt v.D
    unfold halfOp
    rw [eq_div_iff sD.ne']
    have tr' : R*heightGraphMeanCurvatureTrace f (R • u)*Real.sqrt v.D = v.E := by
      rw [tr]; field_simp
    have g (d t h p : ℝ) (ht : t ≠ 0) :
        R^2*(d/t*(t*h+p))*t = d*R*(R*h*t)+R^2*(p*d) := by field_simp
    rw [g _ _ _ _ sD.ne',tr',pot]
    ring

/-- The open ring of radius `R`. -/
def ringP (half : Bool) (R : ℝ) : Set ℂ := {x | R < ‖x‖ ∧ ‖x‖ < 4*R ∧ (half = true → 0 < x.re)}

theorem ringP_smul {half : Bool} {R : ℝ} (hR : 0 < R) (u : ℂ) :
    R • u ∈ ringP half R ↔ u ∈ ringT half := by
  simp only [ringP,ringT,mem_setOf_eq,norm_smul,Real.norm_eq_abs,abs_of_pos hR,Complex.smul_re,
    smul_eq_mul]
  rw [lt_mul_iff_one_lt_right hR,mul_comm 4 R,mul_lt_mul_iff_right₀ hR,mul_pos_iff_of_pos_left hR]

/-- A bounded scale-invariant `C^{0,α}` quantity of size `δ` on the ring of radius `R`. -/
def RingBound (half : Bool) (α R δ : ℝ) (g : ℂ → ℝ) : Prop :=
  ∀ x ∈ ringP half R, |g x| ≤ δ ∧ ∀ y ∈ ringP half R, |g x-g y| ≤ δ*(dist x y/R)^α

/-- The middle graph read on the unit ring. -/
theorem middle_ring (half : Bool) {α M : ℝ} (ha : 0 < α) (ha1 : α < 1) (hM : 0 < M) :
    ∃ K : ℝ, ∀ (R : ℝ) (B : ℝ × ℝ → ℝ), 0 < R → B 0 = 0 →
      MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B →
      scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2 →
      MemScaledHolder (matchingRing half 1) 4 α 1 (fun y => (R^2)⁻¹*pull B (R • y)) ∧
      scaledHolderNorm (matchingRing half 1) 4 α 1 (fun y => (R^2)⁻¹*pull B (R • y)) ≤ K := by
  let f : ℝ × ℂ → ℝ × ℝ := fun p => (1/16*p.1*p.2.re,1/16*p.1*p.2.im)
  have re : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have im : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hf : ContDiff ℝ ∞ f :=
    ((contDiff_const.mul contDiff_fst).mul re).prodMk ((contDiff_const.mul contDiff_fst).mul im)
  let X : Set (ℝ × ℂ) := Metric.closedBall 0 4
  have hX : IsCompact X := isCompact_closedBall _ _
  have hD : ∃ D : ℝ, 1 ≤ D ∧ ∀ i : ℕ, i ≤ 6 → ∀ z ∈ X, ‖iteratedFDeriv ℝ i f z‖ ≤ D := by
    have h (i : ℕ) : ∃ C, ∀ z ∈ X, ‖iteratedFDeriv ℝ i f z‖ ≤ C :=
      hX.exists_bound_of_continuousOn (hf.continuous_iteratedFDeriv (by simp)).continuousOn
    choose C hC using h
    refine ⟨1+∑ i ∈ Finset.range 7, |C i|,?_,fun i hi z hz => ?_⟩
    · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range 7) => abs_nonneg (C i)]
    · have := Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg (C i))
        (Finset.mem_range.mpr (by omega : i < 7))
      linarith [hC i z hz,le_abs_self (C i)]
  obtain ⟨D,hD1,hD⟩ := hD
  refine ⟨(5+(1+Real.pi)*(2*4:ℝ)^(1-α))*(720*(M*16^2)*D^6),fun R B hR hB0 mB nB => ?_⟩
  have hS : matchingRing half 1 = complexHalfAnnulus 1 4 ∨
      matchingRing half 1 = closedAnnulus 1 4 := by
    cases half
    · right; simp [matchingRing]
    · left; simp [matchingRing]
  have h := background_difference_on (P := ℝ) (R := 16*R) (f := f) (p := 1) (q := 0) (by positivity)
    ha ha1 hM hD1 mB nB hS (fun x hx z hz => by
      have hx4 := (matching_norm hx).2
      have z₂ : z.2 = x := by
        obtain ⟨s,t,_,_,e,rfl⟩ := hz
        change s • x+t • x = x
        exact (add_smul s t x).symm.trans (by rw [e,one_smul])
      have z₁ : |z.1| ≤ 1 := by
        obtain ⟨s,t,hs,ht,e,rfl⟩ := hz
        simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_zero,mul_one,zero_add]
        rw [abs_of_nonneg ht]; linarith
      have hzX : z ∈ X := by
        rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,z₂]
        exact max_le (by rw [Real.norm_eq_abs]; linarith) hx4
      refine ⟨?_,hf.contDiffAt.of_le (by simp),fun i _ hi => hD i hi z hzX⟩
      have b (c : ℝ) (hc : |c| ≤ ‖x‖) : |1/16*z.1*c| < 1 := by
        rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/16)]
        have := mul_le_mul z₁ (hc.trans hx4) (abs_nonneg _) zero_le_one
        linarith
      simp only [f,z₂,Prod.norm_def,Real.norm_eq_abs]
      exact max_lt (b _ (Complex.abs_re_le_norm x)) (b _ (Complex.abs_im_le_norm x)))
  have e : (fun y => B ((16*R) • f (1,y))-B ((16*R) • f (0,y))) = fun y => pull B (R • y) := by
    funext y
    have e0 : (16*R) • f (0,y) = 0 := by simp [f]
    have e1 : (16*R) • f (1,y) = (R*y.re,R*y.im) := by
      simp only [f,Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]; constructor <;> ring
    rw [e0,e1,hB0,sub_zero]; simp [pull]
  dsimp only at h
  rw [e] at h
  have hu := matching_unique half one_pos
  have m := h.1.const_smul hu (R^2)⁻¹
  have n := scaledHolderNorm_smul _ hu h.1 (R^2)⁻¹
  refine ⟨m,?_⟩
  change scaledHolderNorm _ 4 α 1 ((R^2)⁻¹ • fun y => pull B (R • y)) ≤ _
  rw [n,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine h.2.trans (le_of_eq ?_)
  simp only [sub_zero,norm_one]; ring

/-- The error read on the unit ring. -/
theorem error_ring_order (k : ℕ) (half : Bool) {α R L a : ℝ} (hR : 0 < R) (ha : 0 < a) {w : ℂ → ℝ}
    (hw : MemScaledHolder (matchingRing half R) k α R w)
    (hn : scaledHolderNorm (matchingRing half R) k α R w ≤ L*a^2) :
    MemScaledHolder (matchingRing half 1) k α 1 (fun y => (a^2)⁻¹*w (R • y)) ∧
    scaledHolderNorm (matchingRing half 1) k α 1 (fun y => (a^2)⁻¹*w (R • y)) ≤ L := by
  have hu := matching_unique half hR
  have hu1 := matching_unique half one_pos
  have m := (memScaledHolder_dilation_iff _ hu w hR k α).mpr hw
  have n := scaledHolderNorm_dilation _ hu w hR k α hw
  rw [matching_dilate half hR] at m n
  refine ⟨m.const_smul hu1 (a^2)⁻¹,?_⟩
  change scaledHolderNorm _ k α 1 ((a^2)⁻¹ • fun y => w (R • y)) ≤ _
  rw [scaledHolderNorm_smul _ hu1 m,n,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  linarith

theorem error_ring (half : Bool) {α R L a : ℝ} (hR : 0 < R) (ha : 0 < a) {w : ℂ → ℝ}
    (hw : MemScaledHolder (matchingRing half R) 4 α R w)
    (hn : scaledHolderNorm (matchingRing half R) 4 α R w ≤ L*a^2) :
    MemScaledHolder (matchingRing half 1) 4 α 1 (fun y => (a^2)⁻¹*w (R • y)) ∧
    scaledHolderNorm (matchingRing half 1) 4 α 1 (fun y => (a^2)⁻¹*w (R • y)) ≤ L :=
  error_ring_order 4 half hR ha hw hn

/-- The scaled tail is bounded. -/
theorem height_bound (half : Bool) {α : ℝ} (ha : 0 < α) (ha1 : α < 1) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : TailData half α M, ∀ u ∈ ringT half,
      |d.height u| ≤ C ∧ |d.b u| ≤ C := by
  let ι := TailData half α M
  have hqI (i : ι) : i.q ∈ Icc (0:ℝ) (1/8) := ⟨i.q_pos.le,i.q_le⟩
  obtain ⟨_,⟨A,hA,a⟩,_⟩ := ring_jets half (fun i : ι => i.mem_b) (fun i => i.norm_b)
  obtain ⟨_,⟨B,hB,b⟩,_⟩ := ring_jets half (fun i : ι => i.mem_w) (fun i => i.norm_w)
  obtain ⟨_,⟨C,hC,c⟩,_⟩ := family_ring half ha ha1 (f := catLog)
    (fun q h z hz => catLog_smooth h hz) hqI
  obtain ⟨_,⟨D,hD,e⟩,_⟩ := family_ring half ha ha1 (f := fun _ => corr half)
    (fun q h z hz => by
      cases half
      · exact contDiffAt_const
      · exact angular_smooth hz) hqI
  refine ⟨A+(2+C+D)+B,by positivity,fun d u hu => ?_⟩
  have a₁ : |d.b u| ≤ A := (a d u hu).1
  have b₁ : |d.w u| ≤ B := (b d u hu).1
  have c₁ : |catLog d.q u| ≤ C := (c d u hu).1
  have e₁ : |corr half u| ≤ D := (e d u hu).1
  refine ⟨?_,by linarith⟩
  have R0 := d.R_pos; have R1 := d.R_le; have q0 := d.q_pos; have q1 := d.q_le
  have hσ : |d.σ| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs,d.sign,one_pow]
  obtain ⟨l1,l2⟩ := lg_bounds q0 q1
  have t (r x K : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (h : |x| ≤ K) : |r*x| ≤ K := by
    rw [abs_mul,abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans h
  have t₁ := t d.R _ _ R0.le R1 a₁
  have t₂ := t (d.R*d.q^2) _ _ (by positivity) (by nlinarith [mul_pos q0 q0]) b₁
  have t₃ := t d.q _ _ q0.le (by linarith) c₁
  have t₄ := t (d.R*d.q) _ _ (by positivity) (by nlinarith) e₁
  have t₅ : |d.q*Real.log d.q⁻¹| ≤ 2 := by
    have : Real.log d.q⁻¹ = lg d.q-1 := by unfold lg; ring
    rw [abs_of_nonneg (mul_nonneg q0.le (by linarith)),this]; linarith
  have t₆ : |d.σ*(d.q*(Real.log d.q⁻¹+catLog d.q u)+d.R*d.q*corr half u)| ≤ 2+C+D := by
    rw [abs_mul,hσ,one_mul,mul_add]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t₅ t₃)) t₄)
  unfold TailData.height
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t₁ t₆)) t₂)

/-- **Items (2) and (3) of the bridge curvature lemma.** With `C₀ = 1/ε`, over `C₀ a ≤ r ≤ 4ρ`
each tail of the bridge is a graph `f = B ± (𝔥₀+𝔥₁) + w`, smooth in the interior, with
`‖w‖_{4,α;r} ≤ C a²`; and on the ring of radius `R` the `C^{0,α}` size of `R² H` is at most
`C ((a R²+a²)(1+log (R/a)) + δ)`, where `δ` is the size of `R² H` for the middle graph. -/
theorem tail_curvature {α M U : ℝ} (hM : 0 < M) (hU : 1 ≤ U) (half : Bool)
    (ha : 0 < α) (ha1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ a k ρ sign : ℝ, 0 < a → |sign| = 1 →
      a/ε ≤ ρ → ρ ≤ ε → |k| ≤ U →
      ∀ B : ℝ × ℝ → ℝ, B 0 = 0 → ContDiffOn ℝ ∞ B (Metric.ball 0 (16*ρ)) →
      (∀ R, 0 < R → R ≤ ρ → MemScaledHolder (Metric.ball 0 (16*R)) 6 α (16*R) B ∧
        scaledHolderNorm (Metric.ball 0 (16*R)) 6 α (16*R) B ≤ M*(16*R)^2) →
      ∃ f w : ℂ → ℝ,
        (∀ x : ℂ, a/ε ≤ ‖x‖ → ‖x‖ ≤ 4*ρ → (half = true → 0 ≤ x.re) → ∃ σ : ℝ, 1 < sign*σ ∧
          rawRadius half a k σ x.arg = ‖x‖ ∧
          (∀ t, 0 ≤ sign*t → rawRadius half a k t x.arg = ‖x‖ → t = σ) ∧
          let X := rawPoint half a k (fun u v => B (u,v)) σ x.arg
          X 0 = x.re ∧ X 1 = x.im ∧ X 2 = f x) ∧
        (∀ x, f x = B (x.re,x.im)+sign*(a*Real.arcosh (‖x‖/a)+sphericalTail half a x)+w x) ∧
        ∀ R, a/ε ≤ R → R ≤ ρ →
          (MemScaledHolder (matchingRing half R) 4 α R w ∧
            scaledHolderNorm (matchingRing half R) 4 α R w ≤ C*a^2) ∧
          ContDiffOn ℝ ∞ f (ringP half R) ∧
          ∀ δ : ℝ, RingBound half α R δ (fun x => R^2*graphCurv half (pull B) x) →
            RingBound half α R (C*((a*R^2+a^2)*(1+Real.log (R/a))+δ))
              (fun x => R^2*graphCurv half f x) := by
  obtain ⟨ε₀,L,hε₀,hL,tails⟩ := exact_tails hM hU half ha ha1
  obtain ⟨K,middle⟩ := middle_ring half ha ha1 hM
  let M' := max K L
  obtain ⟨C,hC,scaled⟩ := scaled_tail half ha ha1 M'
  obtain ⟨H,hH,hb⟩ := height_bound half ha ha1 M'
  let ε := min ε₀ (min (1/8) (min (1/(32*(H+1))) (1/(4*(14+3*U/4)))))
  have U0 : 0 < U := by linarith
  have hε : 0 < ε := by unfold ε; positivity
  have e₁ : ε ≤ ε₀ := min_le_left _ _
  have e₂ : ε ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have e₃ : ε ≤ 1/(32*(H+1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e₄ : ε ≤ 1/(4*(14+3*U/4)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,max C L,hε,hC.trans (le_max_left _ _),?_⟩
  intro a k ρ sign hp hsg haρ hρε hk B hB0 hBs hB
  have hρ : 0 < ρ := (div_pos hp hε).trans_le haρ
  have aρ : a ≤ ε*ρ := by have := (div_le_iff₀ hε).mp haρ; linarith
  have aε : a ≤ ε := aρ.trans (mul_le_of_le_one_right hε.le (by linarith))
  have mono (t : ℝ) (h : a/ε ≤ t) : a/ε₀ ≤ t :=
    (div_le_div_of_nonneg_left hp.le hε e₁).trans h
  obtain ⟨w,hw,graph⟩ := tails a k ρ sign hp hsg (aε.trans e₁) (mono ρ haρ) (by linarith) hk B hB
  let f : ℂ → ℝ := fun x => B (x.re,x.im)+sign*(a*Real.arcosh (‖x‖/a)+sphericalTail half a x)+w x
  have ak : a*(14+3*|k|/4) ≤ 1/4 := by
    have h1 : a*(14+3*|k|/4) ≤ ε*(14+3*U/4) :=
      mul_le_mul aε (by linarith) (by positivity) hε.le
    have h2 := (le_div_iff₀ (by positivity : 0 < 4*(14+3*U/4))).mp e₄
    linarith
  refine ⟨f,w,fun x h₁ h₂ h₃ => graph x (mono _ h₁) h₂ h₃,fun x => rfl,fun R h₁ h₂ => ?_⟩
  have hR : 0 < R := (div_pos hp hε).trans_le h₁
  obtain ⟨mw,nw⟩ := hw R (mono R h₁) h₂
  have ha2 : 0 ≤ a^2 := sq_nonneg a
  have open_ring : IsOpen (ringP half R) := by
    have e : ringP half R = (fun x : ℂ => R⁻¹ • x) ⁻¹' ringT half := by
      ext x
      rw [mem_preimage,← ringP_smul hR,smul_inv_smul₀ hR.ne']
    rw [e]; exact (ringT_open half).preimage (continuous_const_smul _)
  have sub (x) (hx : x ∈ ringP half R) : (x.re,x.im) ∈ Metric.ball (0:ℝ × ℝ) (16*ρ) := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    have := hx.2.1
    exact max_lt ((Complex.abs_re_le_norm x).trans_lt (by linarith))
      ((Complex.abs_im_le_norm x).trans_lt (by linarith))
  have smooth : ContDiffOn ℝ ∞ f (ringP half R) := by
    refine tail_smooth half hp ak hsg open_ring (fun x hx => ⟨?_,hx.2.2⟩) (fun x hx => ?_)
      (k := k) (B := B)
    · exact norm_pos_iff.mp (hR.trans hx.1)
    · obtain ⟨σ,s₁,s₂,s₃,_,_,s₄⟩ := graph x ((mono R h₁).trans hx.1.le)
        (by linarith [hx.2.1]) (fun e => (hx.2.2 e).le)
      refine ⟨σ,s₁,s₂,s₃,hBs.contDiffAt (Metric.isOpen_ball.mem_nhds ?_),s₄.symm⟩
      have hφ : half = true → |x.arg| ≤ Real.pi/2 := fun e =>
        Complex.abs_arg_le_pi_div_two_iff.mpr (hx.2.2 e).le
      obtain ⟨χ,c₁,c₂,c₃,c₄,c₅⟩ := exists_force_cutoff
      have hax : a*(Real.cosh 1+1) ≤ ‖x‖ := by
        have c1 : Real.cosh 1 ≤ 3 := by
          rw [Real.cosh_eq]
          linarith [Real.exp_one_lt_d9,Real.exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)]
        have : a*8 ≤ R := by
          have := (div_le_iff₀ hε).mp h₁
          nlinarith
        nlinarith [hx.1]
      obtain ⟨τ,u₁,u₂,u₃,_,_⟩ := forced_inverse c₁ c₂ c₃ c₄ c₅ hp ak (b := 0) (c := 0)
        (by norm_num) hφ hax hsg (half := half) (k := k)
      have fr : forcedRadius half χ a k 0 0 x.arg τ = rawRadius half a k τ x.arg := by
        simp [forcedRadius,forceHeight_zero]
      have eτ : τ = σ := s₃ τ (by linarith) (by rw [← fr]; exact u₂)
      rw [eτ] at u₃
      have small : a*Real.cosh σ < 16*ρ := by
        have h := (abs_le.mp u₃).1
        have : a^2*(10+|k|/4) ≤ a*(1/4) := by
          rw [sq,mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg k]) hp.le
        norm_num at h
        nlinarith [hx.2.1]
      have c0 : 0 ≤ a*Real.cosh σ := by positivity
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
      refine max_lt ?_ ?_ <;> rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg c0]
      · exact (mul_le_of_le_one_right c0 (Real.abs_cos_le_one _)).trans_lt small
      · exact (mul_le_of_le_one_right c0 (Real.abs_sin_le_one _)).trans_lt small
  refine ⟨⟨mw,nw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha2)⟩,smooth,?_⟩
  intro δ hδ
  obtain ⟨mB,nB⟩ := hB R hR h₂
  obtain ⟨mb,nb⟩ := middle R B hR hB0 mB nB
  obtain ⟨me,ne⟩ := error_ring half hR hp mw nw
  let d : TailData half α M' :=
    { R := R, q := a/R, σ := sign
      b := fun y => (R^2)⁻¹*pull B (R • y), w := fun y => (a^2)⁻¹*w (R • y)
      R_pos := hR, R_le := by linarith, q_pos := div_pos hp hR
      q_le := by
        rw [div_le_iff₀ hR]
        have := (div_le_iff₀ hε).mp h₁
        nlinarith
      sign := by rw [← sq_abs,hsg,one_pow]
      mem_b := mb, norm_b := nb.trans (le_max_left _ _)
      mem_w := me, norm_w := ne.trans (le_max_right _ _) }
  have hq : d.q = a/R := rfl
  have height (y : ℂ) (hy : y ∈ ringT half) : R⁻¹*f (R • y) = d.height y := by
    have n0 : 0 < ‖y‖ := by linarith [hy.1]
    have hqy : a/R ≤ ‖y‖ := by have := d.q_le; rw [hq] at this; linarith [hy.1]
    have ar : Real.arcosh (‖R • y‖/a) = Real.log (a/R)⁻¹+catLog (a/R) y := by
      rw [← arcosh_eq (div_pos hp hR) hqy]
      congr 1
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]; field_simp
    have sp : sphericalTail half a (R • y) = a*R*corr half y := by
      cases half
      · simp [sphericalTail,corr]
      · simp only [sphericalTail,corr,ite_true,angular]
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,Complex.real_smul,Complex.arg_real_mul _ hR]
        ring
    simp only [f,ar,sp]
    change _ = R*((R^2)⁻¹*pull B (R • y))+sign*(a/R*(Real.log (a/R)⁻¹+catLog (a/R) y)+
      R*(a/R)*corr half y)+R*(a/R)^2*((a^2)⁻¹*w (R • y))
    simp only [pull]
    field_simp
  have mid (y : ℂ) : R⁻¹*pull B (R • y) = d.R*d.b y := by
    change _ = R*((R^2)⁻¹*pull B (R • y)); field_simp
  have R1 : R*(H+1) ≤ 1/32 := by
    have := (le_div_iff₀ (by positivity : 0 < 32*(H+1))).mp (h₂.trans (hρε.trans e₃))
    linarith
  have small (g : ℂ → ℝ) (u : ℂ) (hu : u ∈ ringT half) (hg : |R⁻¹*g (R • u)| ≤ H) :
      half = true → ‖horizontalEndGraphPoint g (R • u)‖ < 1/4 := by
    intro e
    have n : ‖horizontalEndGraphPoint g (R • u)‖^2 = ‖R • u‖^2+(g (R • u))^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Complex.sq_norm,Complex.normSq_apply]
      simp [horizontalEndGraphPoint,Fin.sum_univ_succ]; ring
    have b₁ : |g (R • u)| ≤ 1/32 := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hR),inv_mul_le_iff₀ hR] at hg
      nlinarith
    have b₂ : ‖R • u‖ ≤ 1/8 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
      nlinarith [hu.2.1,norm_nonneg u]
    have b₃ := sq_le_sq' (by linarith [(abs_le.mp b₁).1]) (abs_le.mp b₁).2
    have b₄ := pow_le_pow_left₀ (norm_nonneg _) b₂ 2
    by_contra! hc
    nlinarith
  have hpull : ContDiffOn ℝ ∞ (pull B) (ringP half R) := by
    have : ContDiff ℝ ∞ fun z : ℂ => (z.re,z.im) :=
      Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff
    exact hBs.comp this.contDiffOn sub
  have curv_congr {g h : ℂ → ℝ} {u : ℂ} (hu : u ∈ ringT half) (e : ∀ y ∈ ringT half, g y = h y) :
      curv half R g u = curv half R h u := by
    unfold curv
    rw [jetOf_congr (Filter.eventuallyEq_of_mem ((ringT_open half).mem_nhds hu) e)]
  have cB (u) (hu : u ∈ ringT half) : R^2*graphCurv half (pull B) (R • u) =
      curv half d.R (fun z => d.R*d.b z) u := by
    rw [curv_scale half open_ring hpull hR ((ringP_smul hR u).mpr hu) (small _ u hu ?_)]
    · exact curv_congr hu fun y _ => mid y
    · rw [mid,abs_mul,abs_of_pos d.R_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) d.R_le).trans (hb d u hu).2
  have cf (u) (hu : u ∈ ringT half) : R^2*graphCurv half f (R • u) = curv half d.R d.height u := by
    rw [curv_scale half open_ring smooth hR ((ringP_smul hR u).mpr hu) (small _ u hu ?_)]
    · exact curv_congr hu height
    · rw [height u hu]; exact (hb d u hu).1
  have dst (u v : ℂ) : dist (R • u) (R • v)/R = dist u v := by
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hR,← dist_eq_norm]
    field_simp
  have main := scaled d δ (fun u hu => by
    obtain ⟨r₁,r₂⟩ := hδ (R • u) ((ringP_smul hR u).mpr hu)
    refine ⟨by rw [← cB u hu]; exact r₁,fun v hv => ?_⟩
    have := r₂ (R • v) ((ringP_smul hR v).mpr hv)
    rw [dst] at this
    rw [← cB u hu,← cB v hv]; exact this)
  have size : d.R*(d.R*d.q*lg d.q)*(d.R+d.q) = (a*R^2+a^2)*(1+Real.log (R/a)) := by
    change R*(R*(a/R)*lg (a/R))*(R+a/R) = _
    unfold lg
    rw [inv_div]; field_simp
  rw [size] at main
  have δ0 : 0 ≤ δ := by
    have hu : (2:ℂ) ∈ ringT half := by simp [ringT]; norm_num
    exact (abs_nonneg _).trans (hδ (R • 2) ((ringP_smul hR 2).mpr hu)).1
  have lg0 : 0 ≤ 1+Real.log (R/a) := by
    have := (lg_bounds d.q_pos d.q_le).1
    unfold lg at this
    rw [hq,inv_div] at this
    linarith
  have tot : 0 ≤ (a*R^2+a^2)*(1+Real.log (R/a))+δ := by positivity
  have Cm := mul_le_mul_of_nonneg_right (le_max_left C L) tot
  intro x hx
  obtain ⟨u,rfl⟩ : ∃ u : ℂ, R • u = x := ⟨R⁻¹ • x,smul_inv_smul₀ hR.ne' x⟩
  have hu := (ringP_smul hR u).mp hx
  obtain ⟨r₁,r₂⟩ := main u hu
  refine ⟨by dsimp only; rw [cf u hu]; exact r₁.trans Cm,fun y hy => ?_⟩
  obtain ⟨v,rfl⟩ : ∃ v : ℂ, R • v = y := ⟨R⁻¹ • y,smul_inv_smul₀ hR.ne' y⟩
  have hv := (ringP_smul hR v).mp hy
  rw [dst]
  dsimp only
  rw [cf u hu,cf v hv]
  exact (r₂ v hv).trans (mul_le_mul_of_nonneg_right Cm (by positivity))

end SteklovLean.Realization.Finite.BridgeTail

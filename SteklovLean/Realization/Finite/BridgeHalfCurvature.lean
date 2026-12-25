module

public import SteklovLean.Realization.Finite.BridgeFullCurvature

@[expose] public section

/-! Curvature of the half bridge on unit patches of the whole neck.  The
quadratic term of the sphere chart is absorbed by the normal correction, and the
rest of the chart is an explicit smooth function at the cubic scale. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace SteklovLean.Realization.Finite.BridgeCurvature
open AnnulusGraph ScaledHolder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

theorem JetBound.linear {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {T : Set Plane} {M : ℝ} {f : Plane → F}
    (h : JetBound T M f) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1) : JetBound T M (fun x => L (f x)) := by
  intro x hx
  refine ⟨L.contDiff.contDiffAt.comp x (h x hx).1,fun j hj => ?_⟩
  have e := L.norm_iteratedFDeriv_comp_left ((h x hx).1.of_le (by simp : (j : ℕ∞ω) ≤ ∞))
    (le_refl (j : ℕ∞ω))
  exact e.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans ((h x hx).2 j hj))

theorem JetBound.pair {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {T : Set Plane} {M N : ℝ} {f : Plane → F}
    {g : Plane → G} (hf : JetBound T M f) (hg : JetBound T N g) :
    JetBound T (M+N) (fun x => (f x,g x)) := by
  have h := (hf.linear (ContinuousLinearMap.inl ℝ F G) (ContinuousLinearMap.norm_inl_le_one ..)).add
    (hg.linear (ContinuousLinearMap.inr ℝ F G) (ContinuousLinearMap.norm_inr_le_one ..))
  simpa using h

/-- First coordinate of a vector. -/
def fstc : E →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0

abbrev ChartData := ℝ × E × E

def chartM (z : ChartData) : ℝ :=
  let y := z.2.1+z.1 • z.2.2
  fstc y-1/4*z.1*‖y‖^2

/-- The cubic part of the sphere chart at `ρ(y₀+ρw)`, divided by `ρ³`. -/
def chartRest (z : ChartData) : E :=
  let y := z.2.1+z.1 • z.2.2
  let m := chartM z
  (-(1/4*‖y‖^2)) • y+(-(1/2*‖y‖^2*m)) • sphereChartXAxis +
    (m^2*(1-z.1*m)⁻¹) • (y-(1/2*z.1*‖y‖^2) • sphereChartXAxis) +
    (fstc z.2.1 • z.2.2+fstc z.2.2 • z.2.1-(inner ℝ z.2.1 z.2.2 : ℝ) • sphereChartXAxis) +
    z.1 • articleBridgeQuadraticTerm z.2.2

theorem chart_expansion (r : ℝ) (y w : E) (hD : 1-r*chartM (r,y,w) ≠ 0) :
    sphereChart (r • (y+r • w)) = sphereChartXAxis+r • y+
      r^2 • (w+articleBridgeQuadraticTerm y)+r^3 • chartRest (r,y,w) := by
  let Y := y+r • w
  let m := chartM (r,y,w)
  have hn : ‖r • Y‖^2 = r^2*‖Y‖^2 := by rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have hd : sphereChartDenom (r • Y) = 1-r*m := by
    simp only [sphereChartDenom,hn]
    have h0 : (r • Y).ofLp 0 = r*fstc Y := rfl
    have h1 : m = fstc Y-1/4*r*‖Y‖^2 := rfl
    rw [h0,h1]
    ring
  have hN : sphereChartNumerator (r • Y) = r • (Y-(1/2*r*‖Y‖^2) • sphereChartXAxis) := by
    simp only [sphereChartNumerator,hn]
    module
  have hq : ‖Y‖^2 = ‖y‖^2+2*r*inner ℝ y w+r^2*‖w‖^2 := by
    change ‖y+r • w‖^2 = _
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]; ring
  have hf : fstc Y = fstc y+r*fstc w := by simp [Y]
  have inv : (1-r*m)⁻¹ = 1+r*m+r^2*m^2*(1-r*m)⁻¹ := by
    have : 1-r*m ≠ 0 := hD
    field_simp; ring
  have hm : m = fstc Y-1/4*r*‖Y‖^2 := rfl
  have key : sphereChart (r • Y) = sphereChartXAxis +
      (1+r*m) • (r • (Y-(1/2*r*‖Y‖^2) • sphereChartXAxis)) +
      (r^3*(m^2*(1-r*m)⁻¹)) • (Y-(1/2*r*‖Y‖^2) • sphereChartXAxis) := by
    unfold sphereChart
    rw [hd,hN]
    have h := congrArg (fun c : ℝ => c • (r • (Y-(1/2*r*‖Y‖^2) • sphereChartXAxis))) inv
    rw [h]
    module
  change sphereChart (r • Y) = _
  rw [key]
  have cr : chartRest (r,y,w) = (-(1/4*‖Y‖^2)) • Y+(-(1/2*‖Y‖^2*m)) • sphereChartXAxis +
    (m^2*(1-r*m)⁻¹) • (Y-(1/2*r*‖Y‖^2) • sphereChartXAxis) +
    (fstc y • w+fstc w • y-(inner ℝ y w : ℝ) • sphereChartXAxis) +
    r • articleBridgeQuadraticTerm w := rfl
  rw [cr]
  have q1 (z : E) : articleBridgeQuadraticTerm z = fstc z • z-(‖z‖^2/2) • sphereChartXAxis := rfl
  rw [q1,q1]
  have low : (1+r*m) • (r • (Y-(1/2*r*‖Y‖^2) • sphereChartXAxis)) =
      r • Y+r^2 • (fstc Y • Y-(‖Y‖^2/2) • sphereChartXAxis) +
      r^3 • ((-(1/4*‖Y‖^2)) • Y+(-(1/2*‖Y‖^2*m)) • sphereChartXAxis) := by
    rw [hm]; module
  have quad : fstc Y • Y-(‖Y‖^2/2) • sphereChartXAxis =
      (fstc y • y-(‖y‖^2/2) • sphereChartXAxis) +
      r • (fstc y • w+fstc w • y-(inner ℝ y w : ℝ) • sphereChartXAxis) +
      r^2 • (fstc w • w-(‖w‖^2/2) • sphereChartXAxis) := by
    rw [hf,hq]; simp only [Y]; module
  rw [low,quad]
  simp only [Y]
  module

theorem chartRest_smooth {z : ChartData} (hz : 1-z.1*chartM z ≠ 0) :
    ContDiffAt ℝ ∞ chartRest z := by
  have hr : ContDiffAt ℝ ∞ (fun z : ChartData => z.1) z := contDiffAt_fst
  have h₁ : ContDiffAt ℝ ∞ (fun z : ChartData => z.2.1) z := contDiffAt_snd.fst
  have h₂ : ContDiffAt ℝ ∞ (fun z : ChartData => z.2.2) z := contDiffAt_snd.snd
  have hy : ContDiffAt ℝ ∞ (fun z : ChartData => z.2.1+z.1 • z.2.2) z := h₁.add (hr.smul h₂)
  have hn := hy.norm_sq ℝ
  have f {g : ChartData → E} (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (fun z => fstc (g z)) z :=
    fstc.contDiff.contDiffAt.comp z hg
  have hm : ContDiffAt ℝ ∞ chartM z := (f hy).sub ((contDiffAt_const.mul hr).mul hn)
  have hi : ContDiffAt ℝ ∞ (fun z => (1-z.1*chartM z)⁻¹) z :=
    (contDiffAt_const.sub (hr.mul hm)).inv hz
  exact (((((contDiffAt_const.mul hn).neg.smul hy).add
    (((contDiffAt_const.mul hn).mul hm).neg.smul contDiffAt_const)).add
    (((hm.pow 2).mul hi).smul (hy.sub (((contDiffAt_const.mul hr).mul hn).smul contDiffAt_const)))).add
    ((((f h₁).smul h₂).add ((f h₂).smul h₁)).sub ((h₁.inner ℝ h₂).smul contDiffAt_const))).add
    (hr.smul (quadratic_smooth.contDiffAt.comp z h₂))

/-- Along bounded jets the rescaled cubic part has bounded jets. -/
theorem chartRest_jets (M : ℝ) (hM : 1 ≤ M) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C ∧ ∀ {T : Set Plane} {r : ℝ} {f : Plane → E × E}, IsOpen T →
      0 ≤ r → r ≤ ε → JetBound T M f →
      (∀ x ∈ T, 1-r*chartM (r,f x) ≠ 0) ∧ JetBound T C (fun x => chartRest (r,f x)) := by
  let N := M+1
  let A := 2*N+4*N^2
  have hN : 1 ≤ N := by unfold N; linarith
  have hA : 1 ≤ A := by unfold A; nlinarith
  have den {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1/(2*A)) {p : E × E} (hp : ‖p‖ ≤ N) :
      0 < 1-r*chartM (r,p) := by
    have r1 : r ≤ 1 := h1.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
    have hy : ‖p.1+r • p.2‖ ≤ 2*N := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
      have a1 := (norm_fst_le p).trans hp
      have a2 := (norm_snd_le p).trans hp
      nlinarith [norm_nonneg p.2]
    have hm : |chartM (r,p)| ≤ A := by
      have c1 : |fstc (p.1+r • p.2)| ≤ ‖p.1+r • p.2‖ :=
        PiLp.norm_apply_le (p.1+r • p.2) (0 : Fin 3)
      have c2 : ‖p.1+r • p.2‖^2 ≤ (2*N)^2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      have c3 : |1/4*r*‖p.1+r • p.2‖^2| ≤ N^2 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [sq_nonneg ‖p.1+r • p.2‖]
      refine (abs_sub _ _).trans ?_
      unfold A
      nlinarith [sq_nonneg N]
    have : r*chartM (r,p) ≤ 1/2 := by
      calc r*chartM (r,p) ≤ 1/(2*A)*A :=
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hm) h0).trans
              (mul_le_mul_of_nonneg_right h1 (by positivity))
        _ = 1/2 := by field_simp
    linarith
  let K : Set ChartData := Icc 0 (1/(2*A)) ×ˢ closedBall (0 : E × E) N
  obtain ⟨C,hC,h⟩ := BoundaryCollar.compact_bounds
    (isCompact_Icc.prod (isCompact_closedBall _ _) : IsCompact K) (f := chartRest)
    (fun z hz => chartRest_smooth (den hz.1.1 hz.1.2 (p := z.2) (by simpa using hz.2)).ne') 5
  refine ⟨1/(2*A),120*C*M^5,by positivity,by rw [div_le_iff₀ (by positivity)]; linarith,
    by positivity,?_⟩
  intro T r f hT r0 r1 hf
  have size (x) (hx : x ∈ T) : ‖f x‖ ≤ M := by
    simpa [norm_iteratedFDeriv_zero] using (hf x hx).2 0 (by norm_num)
  refine ⟨fun x hx => (den r0 r1 ((size x hx).trans (by unfold N; linarith))).ne',?_⟩
  let L := ContinuousLinearMap.inr ℝ ℝ (E × E)
  have he (p : E × E) : (r,(0 : E × E))+L p = (r,p) := by ext <;> simp [L]
  have sm (p : E × E) (hp : p ∈ ball (0 : E × E) N) :
      ContDiffAt ℝ ∞ (fun z => chartRest ((r,(0 : E × E))+z)) (L p) := by
    have h' : ContDiffAt ℝ ∞ chartRest ((r,(0 : E × E))+L p) := by
      rw [he]; exact chartRest_smooth (den r0 r1 (mem_ball_zero_iff.mp hp).le).ne'
    exact h'.comp _ (f := fun z => (r,(0 : E × E))+z) (by fun_prop)
  have ef : (fun p : E × E => chartRest ((r,(0 : E × E))+L p)) = fun p => chartRest (r,p) := by
    funext p; rw [he]
  have map : MapsTo f T (ball (0 : E × E) N) := fun x hx =>
    mem_ball_zero_iff.mpr ((size x hx).trans_lt (by unfold N; linarith))
  refine hf.comp hT isOpen_ball hM (g := fun p => chartRest (r,p)) (fun p hp => ?_) map
    (fun x hx j hj => ?_)
  · rw [← ef]; exact (sm p hp).comp p (f := L) L.contDiff.contDiffAt
  · have hh := linearPullback_iteratedFDeriv_norm_bound_at L j (f x) (sm _ (map hx))
    rw [ef,iteratedFDeriv_comp_add_left,he] at hh
    exact hh.trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..))).trans
      (h (r,f x) ⟨⟨r0,r1⟩,by simpa using (mem_ball_zero_iff.mp (map hx)).le⟩ j hj))

/-- The jet only sees derivatives. -/
theorem jet_translate (n e : E) (Y : Plane → E) (x : Plane) :
    jet n (fun y => Y y+e) x.1 x.2 1 = jet n Y x.1 x.2 1 := by
  have h (f : ℝ → E) : deriv (fun y => f y+e) = deriv f := funext fun z => deriv_add_const e
  simp only [jet,surfaceJet,h]

/-- The middle graph contributes the quadratic term and a small rest. -/
theorem full_rest : ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : Plane → ℝ} {R K k t a : ℝ}, 0 ≤ K → MiddleJet B R K k t →
    0 < a → ∀ (x₀ : Plane), |x₀.2| ≤ 4 →
    let ρ := a*Real.cosh x₀.1
    let q := (Real.cosh x₀.1)⁻¹
    ρ ≤ 1 → 3*ρ < R →
    ∃ v : Plane → E, JetBound (ball x₀ 1) (C*(1+K)) v ∧
      ∀ x, fullBridge a k B x =
        a • cat x.1 x.2+ρ^2 • (k • (q^2 • quadGraph x))+(|t| *ρ^2+ρ^3) • v x := by
  obtain ⟨M,hM,hp⟩ := piece_jets
  obtain ⟨A,hA,hm⟩ := middle_patch
  refine ⟨M+A,by linarith,?_⟩
  intro B R K k t a hK hB apos x₀ hx₀ ρ q r₂ hR
  have hρ : 0 < ρ := mul_pos apos (Real.cosh_pos _)
  obtain ⟨_,_,_,_,p₅⟩ := hp x₀ hx₀
  let G := fun x => B (ρ • foot q x)-middleQuad k t (ρ • foot q x)
  have hG : JetBound (ball x₀ 1) (A*K*ρ^3) G := hm hB x₀ hx₀ hρ r₂ hR
  have hGe : JetBound (ball x₀ 1) (A*K*ρ^3) (fun x => G x • (vec 0 0 1 : E)) :=
    hG.linear ((ContinuousLinearMap.id ℝ ℝ).smulRight (vec 0 0 1)) (by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
      simp [vec,norm_smul])
  let c := |t| *ρ^2+ρ^3
  have c0 : 0 < c := by unfold c; positivity
  refine ⟨fun x => (c⁻¹*(1/4*t*ρ^2)) • ((q*Real.cosh x.1)^2 • (vec 0 0 1 : E))+
    c⁻¹ • (G x • (vec 0 0 1 : E)),((p₅.smul _).add (hGe.smul _)).mono ?_,?_⟩
  · have i₁ : |c⁻¹*(1/4*t*ρ^2)| ≤ 1 := by
      rw [abs_mul,abs_inv,abs_of_pos c0,inv_mul_le_iff₀ c0,abs_mul,abs_mul,abs_sq,mul_one]
      unfold c
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
      nlinarith [mul_nonneg (abs_nonneg t) (sq_nonneg ρ),pow_pos hρ 3]
    have i₂ : |c⁻¹| *(A*K*ρ^3) ≤ A*K := by
      rw [abs_inv,abs_of_pos c0,inv_mul_le_iff₀ c0]
      have : ρ^3 ≤ c := by unfold c; nlinarith [mul_nonneg (abs_nonneg t) (sq_nonneg ρ)]
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hA hK)]
    nlinarith [mul_le_mul_of_nonneg_right i₁ (by linarith : 0 ≤ M),mul_nonneg hK (by linarith : 0 ≤ M)]
  · intro x
    have hq : ρ*q = a := by
      have := (Real.cosh_pos x₀.1).ne'
      simp only [ρ,q]; field_simp
    have ef : ρ • foot q x = a • foot 1 x := foot_scale a x₀.1 x
    have eB : B (a • foot 1 x) = G x+(a^2*(1/2*k*Real.cosh x.1^2*Real.cos (2*x.2))+
        1/4*t*(a*Real.cosh x.1)^2) := by
      rw [← middleQuad_foot]; simp only [G,ef]; ring
    rw [fullBridge_eq,eB]
    have hv0 (z : ℝ) : (vec 0 0 z : E) = z • vec 0 0 1 := by simp [vec]
    simp only [quadGraph,hv0 (1/2*Real.cosh x.1^2*Real.cos (2*x.2)),smul_add,smul_smul]
    rw [← hq]
    have cc : c*c⁻¹ = 1 := mul_inv_cancel₀ c0.ne'
    change _ = _ + _ + ((c*(c⁻¹*(1/4*t*ρ^2)*(q*Real.cosh x.1)^2)) • _+(c*(c⁻¹*G x)) • _)
    match_scalars
    · ring
    · linear_combination (-(1/4*t*ρ^2*(q*Real.cosh x.1)^2)-G x)*cc
    · ring


theorem halfBridge_raw (a k : ℝ) (B : Plane → ℝ) (x : Plane) :
    articleHalfBridgeRaw a k (fun x y => B (x,y)) x.1 x.2 =
      fullBridge a k B x+(a^2*articleBridgeSphereCorrection x.1 x.2) • nor x.1 x.2 := by
  have h₃ : Real.Angle.cos (2 • (x.2 : Real.Angle)) = Real.cos (2*x.2) := by
    rw [← Real.Angle.coe_nsmul,Real.Angle.cos_coe,nsmul_eq_mul]; norm_num
  unfold fullBridge articleFullBridgeMap articleHalfBridgeRaw
  simp only [h₃,nor_eq]
  module


end SteklovLean.Realization.Finite.BridgeCurvature

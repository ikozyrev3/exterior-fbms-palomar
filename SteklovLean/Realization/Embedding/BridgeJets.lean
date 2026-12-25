module

public import SteklovLean.Realization.Finite.InitialForcedCore

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The bridge with its force profile on unit patches along its whole length. The construction of the bridges has the estimate on `|σ| ≤ S` with constants depending on `S`. Here the constants do not depend on `S`,
so the tails up to a fixed multiple of `√τ` are included. -/
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace SteklovLean.Realization.Embedding
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.BridgeScale
open SteklovLean.Realization.Finite.InitialError SteklovLean.Realization.Finite.BridgeTail
open SteklovLean.Realization.Finite.BridgeCurvature

private abbrev E := ExteriorAmbient
private abbrev Plane := ℝ × ℝ

theorem jetBound_congr {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Set (ℝ × ℝ)}
    (hT : IsOpen T) {M : ℝ} {f g : ℝ × ℝ → F} (h : JetBound T M f) (e : EqOn g f T) :
    JetBound T M g := by
  intro x hx
  have ev : g =ᶠ[𝓝 x] f := eventually_of_mem (hT.mem_nhds hx) e
  refine ⟨(h x hx).1.congr_of_eventuallyEq ev,fun j hj => ?_⟩
  rw [(ev.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (h x hx).2 j hj

/-- The force profile outside the support of the source. -/
theorem forceW_tail {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) :
    ∃ K₀ : ℝ, ∀ s : ℝ, 1 ≤ s → forceW χ s =
      K₀/Real.cosh s + (Real.sinh s + s/Real.cosh s)/(4*Real.pi) := by
  let g := fun x => (Real.sinh x * Real.cosh x + x)/(4*Real.pi)
  refine ⟨forceNumerator χ 1 - g 1,fun s h => ?_⟩
  have hd (x : ℝ) : HasDerivAt g (Real.cosh x^2*(1/(2*Real.pi))) x := by
    apply ((((Real.hasDerivAt_sinh x).mul (Real.hasDerivAt_cosh x)).add
      (hasDerivAt_id' x)).div_const (4*Real.pi)).congr_deriv
    field_simp
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have hf : Continuous fun x => Real.cosh x^2*forceFlux χ x :=
    (Real.continuous_cosh.pow 2).mul (force_flux_smooth hc).continuous
  have h1 : forceNumerator χ s = forceNumerator χ 1 + (g s - g 1) := by
    have h2 : (∫ x in (1:ℝ)..s, Real.cosh x^2*forceFlux χ x) = g s - g 1 := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        (((Real.continuous_cosh.pow 2).mul continuous_const).intervalIntegrable 1 s)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le h] at hx
      change Real.cosh x^2*forceFlux χ x = _
      rw [force_flux_tail hc.continuous he hs hm hx.1]
    rw [← h2]
    exact (intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 1)
      (hf.intervalIntegrable 1 s)).symm
  have hp := (Real.cosh_pos s).ne'
  unfold forceW
  rw [h1]
  change _ = _/_ + _
  unfold g
  field_simp
  ring

/-- The tail profile on the side `e = ±1`, continued to all `σ`. -/
def tailW (K₀ e s : ℝ) := K₀/Real.cosh s + e*((Real.sinh s + s/Real.cosh s)/(4*Real.pi))

def tailVec (K₀ e b c : ℝ) (x : ℝ × ℝ) : ExteriorAmbient :=
  (tailW K₀ e x.1*forceAngle 1 b c x.2) • nor x.1 x.2

def famForce (K₀ e b c : ℝ) (z : Param × (ℝ × ℝ)) : ExteriorAmbient :=
  ((K₀*z.1.2.1^2/growth z + e*((BridgeCurvature.slope z+z.1.2.1*(z.1.2.2.1+z.1.2.1*z.2.1)/growth z)/(4*Real.pi)))*
    (4*Real.pi*(b*Real.cos (angle z)+c*Real.sin (angle z)))) • famNor z

theorem famForce_smooth (K₀ e b c : ℝ) {z : Param × (ℝ × ℝ)} (h : |z.1.1| ≤ 1) :
    ContDiffAt ℝ ∞ (famForce K₀ e b c) z := by
  have hg : ContDiffAt ℝ ∞ growth z := by unfold growth; fun_prop
  have hs : ContDiffAt ℝ ∞ BridgeCurvature.slope z := by unfold BridgeCurvature.slope; fun_prop
  have hθ : ContDiffAt ℝ ∞ angle z := by unfold angle; fun_prop
  have g0 := (growth_pos h).ne'
  have hc := Real.contDiff_cos.contDiffAt.comp z hθ
  have hs' := Real.contDiff_sin.contDiffAt.comp z hθ
  have hq : ContDiffAt ℝ ∞ (fun z : Param × Plane => z.1.2.1) z := by fun_prop
  have hr : ContDiffAt ℝ ∞ (fun z : Param × Plane =>
    z.1.2.1*(z.1.2.2.1+z.1.2.1*z.2.1)) z := by fun_prop
  exact ((((contDiffAt_const.mul (hq.pow 2)).div hg g0).add
    (contDiffAt_const.mul ((hs.add (hr.div hg g0)).div_const _))).mul
    (contDiffAt_const.mul ((contDiffAt_const.mul hc).add (contDiffAt_const.mul hs')))).smul
      (fam_smooth h).2.1

theorem famForce_eq (K₀ e b c s t : ℝ) (y : ℝ × ℝ) :
    famForce K₀ e b c (centre s t,y) = (Real.cosh s)⁻¹ • tailVec K₀ e b c ((s,t)+y) := by
  have h := (Real.cosh_pos s).ne'
  have h' := (Real.cosh_pos (s+y.1)).ne'
  unfold famForce tailVec
  rw [famNor_eq,growth_eq,slope_eq,smul_smul]
  change _ = ((Real.cosh s)⁻¹*(tailW K₀ e (s+y.1)*forceAngle 1 b c (t+y.2))) •
    nor (s+y.1) (t+y.2)
  congr 1
  simp only [tailW,forceAngle,centre,angle]
  field_simp

theorem normal_eq_nor (σ φ : ℝ) : articleBridgeNormal σ (φ : Real.Angle) = nor σ φ := by
  simp only [articleBridgeNormal,nor,vec,Real.Angle.cos_coe,Real.Angle.sin_coe]
  rfl

/-- **The force term on unit patches**, without a bound on `σ`. -/
theorem force_jets_uniform {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a b c : ℝ, 0 < a → ∀ x₀ : ℝ × ℝ, |x₀.2| ≤ 4 →
      JetBound (ball x₀ 1) (a*(|b|+|c|)*(Real.cosh x₀.1*M))
        (fun x => forceVector χ a b c x.1 x.2) := by
  obtain ⟨M₀,hM₀,near⟩ := force_jets hc 2
  obtain ⟨K₀,tail⟩ := forceW_tail hc he hs hm
  have fam (e b c : ℝ) := family_jets (f := famForce K₀ e b c) fun z h => famForce_smooth K₀ e b c h
  obtain ⟨M₁,h₁,b₁⟩ := fam 1 1 0
  obtain ⟨M₂,h₂,b₂⟩ := fam 1 0 1
  obtain ⟨M₃,h₃,b₃⟩ := fam (-1) 1 0
  obtain ⟨M₄,h₄,b₄⟩ := fam (-1) 0 1
  refine ⟨M₀+M₁+M₂+M₃+M₄,by linarith,fun a b c ha x₀ h2 => ?_⟩
  have ch := Real.one_le_cosh x₀.1
  have s0 : 0 ≤ a*(|b|+|c|) := by positivity
  rcases le_or_gt |x₀.1| 2 with h1|h1
  · refine (near a b c ha x₀ h1 h2).mono (mul_le_mul_of_nonneg_left ?_ s0)
    nlinarith
  -- one side of the tail
  have side (e : ℝ) (P Q : ℝ) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
      (sum : P+Q ≤ M₀+M₁+M₂+M₃+M₄)
      (jP : JetBound (ball x₀ 1) P fun x => (Real.cosh x₀.1)⁻¹ • tailVec K₀ e 1 0 x)
      (jQ : JetBound (ball x₀ 1) Q fun x => (Real.cosh x₀.1)⁻¹ • tailVec K₀ e 0 1 x)
      (eq : ∀ x ∈ ball x₀ 1, forceW χ x.1 = tailW K₀ e x.1) :
      JetBound (ball x₀ 1) (a*(|b|+|c|)*(Real.cosh x₀.1*(M₀+M₁+M₂+M₃+M₄)))
        (fun x => forceVector χ a b c x.1 x.2) := by
    refine jetBound_congr isOpen_ball (((jP.smul (a*Real.cosh x₀.1*b)).add
      (jQ.smul (a*Real.cosh x₀.1*c))).mono ?_) fun x hx => ?_
    · rw [abs_mul (a*Real.cosh x₀.1),abs_mul (a*Real.cosh x₀.1),
        abs_of_pos (by positivity : 0 < a*Real.cosh x₀.1)]
      have p1 : a*Real.cosh x₀.1*|b| *P ≤ a*Real.cosh x₀.1*|b| *(P+Q) := by gcongr; linarith
      have p2 : a*Real.cosh x₀.1*|c| *Q ≤ a*Real.cosh x₀.1*|c| *(P+Q) := by gcongr; linarith
      calc _ ≤ a*(|b|+|c|)*(Real.cosh x₀.1*(P+Q)) := by linarith
        _ ≤ _ := by gcongr
    · have h0 := (Real.cosh_pos x₀.1).ne'
      change forceHeight χ a b c x.1 x.2 • articleBridgeNormal x.1 (x.2 : Real.Angle) =
        (a*Real.cosh x₀.1*b) • ((Real.cosh x₀.1)⁻¹ • tailVec K₀ e 1 0 x) +
          (a*Real.cosh x₀.1*c) • ((Real.cosh x₀.1)⁻¹ • tailVec K₀ e 0 1 x)
      rw [normal_eq_nor]
      unfold tailVec forceHeight
      rw [eq x hx,smul_smul,smul_smul,smul_smul,smul_smul,← add_smul]
      congr 1
      unfold forceAngle
      field_simp
      ring
  have fst {x : ℝ × ℝ} (hx : x ∈ ball x₀ 1) : |x.1-x₀.1| < 1 :=
    (norm_fst_le (x-x₀)).trans_lt (mem_ball_iff_norm.mp hx)
  rcases lt_abs.mp h1 with h|h
  · refine side 1 M₁ M₂ h₁ h₂ (by linarith)
      (b₁ x₀ h2 _ fun y => (famForce_eq K₀ 1 1 0 x₀.1 x₀.2 y).symm)
      (b₂ x₀ h2 _ fun y => (famForce_eq K₀ 1 0 1 x₀.1 x₀.2 y).symm) fun x hx => ?_
    rw [tail x.1 (by linarith [(abs_lt.mp (fst hx)).1])]
    unfold tailW
    ring
  · refine side (-1) M₃ M₄ h₃ h₄ (by linarith)
      (b₃ x₀ h2 _ fun y => (famForce_eq K₀ (-1) 1 0 x₀.1 x₀.2 y).symm)
      (b₄ x₀ h2 _ fun y => (famForce_eq K₀ (-1) 0 1 x₀.1 x₀.2 y).symm) fun x hx => ?_
    rw [← force_W_even he,tail (-x.1) (by linarith [(abs_lt.mp (fst hx)).2]),Real.cosh_neg,
      Real.sinh_neg]
    unfold tailW
    ring

/-- **The whole bridge**, before the chart, is the catenoid up to `r²` times bounded jets,
`r = a cosh σ`. The proof is that of `core_rest` with the uniform force bound. -/
theorem bridge_rest {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hsup : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) {K U : ℝ} (hK : 0 < K) (hU : 0 < U) :
    ∃ N : ℝ, 0 < N ∧ ∀ (half : Bool) {B : Plane → ℝ} {R k t a b c : ℝ}, MiddleJet B R K k t →
      |k| ≤ K → |t| ≤ K → 0 < a → |b|+|c| ≤ U*a → ∀ x₀ : ℝ × ℝ, |x₀.2| ≤ 4 →
      let r := a*Real.cosh x₀.1
      r ≤ 1 → 3*r < R →
      ∃ w : Plane → E, JetBound (ball x₀ 1) N w ∧
        ∀ x, rawPoint half a k (fun u v => B (u,v)) x.1 x.2+forceVector χ a b c x.1 x.2 =
          a • cat x.1 x.2+r^2 • w x := by
  obtain ⟨M,hM,hp⟩ := piece_jets
  obtain ⟨A,hA,hfull⟩ := full_rest
  obtain ⟨Q,hQ,hq⟩ := family_jets (f := fun z => articleBridgeQuadraticTerm (famCat z))
    fun z h => quadratic_smooth.contDiffAt.comp z (fam_smooth h).1
  obtain ⟨D,hD,hF⟩ := force_jets_uniform hc he hsup hm
  refine ⟨K*M+(K+1)*(A*(1+K))+(M+Q)+U*D,by positivity,?_⟩
  intro half B R k t a b c hB hk ht apos hbc x₀ hx₀ r r1 hR
  have hr : 0 < r := mul_pos apos (Real.cosh_pos _)
  let q := (Real.cosh x₀.1)⁻¹
  have hrq : r*q = a := by
    have := (Real.cosh_pos x₀.1).ne'
    simp only [r,q]; field_simp
  have ar : a ≤ r := le_mul_of_one_le_right apos.le (Real.one_le_cosh _)
  obtain ⟨_,_,p₃,p₄,_⟩ := hp x₀ hx₀
  have pQ : JetBound (ball x₀ 1) Q (fun x => articleBridgeQuadraticTerm (q • cat x.1 x.2)) :=
    hq x₀ hx₀ _ fun y => by rw [famCat_eq]; rfl
  obtain ⟨v,hv,ev⟩ := hfull hK.le hB apos x₀ hx₀ r1 hR
  change ∀ x, fullBridge a k B x =
    a • cat x.1 x.2+r^2 • (k • (q^2 • quadGraph x))+(|t| *r^2+r^3) • v x at ev
  let h : ℝ := if half then 1 else 0
  have h1 : |h| ≤ 1 := by unfold h; split_ifs <;> simp
  let w := fun x : Plane => (k • (q^2 • quadGraph x)+(|t|+r) • v x+
    h • (q^2 • quadSphere x+(-1:ℝ) • articleBridgeQuadraticTerm (q • cat x.1 x.2)))+
    (r^2)⁻¹ • forceVector χ a b c x.1 x.2
  refine ⟨w,((((p₃.smul k).add (hv.smul (|t|+r))).add ((p₄.add (pQ.smul (-1))).smul h)).add
    ((hF a b c apos x₀ hx₀).smul (r^2)⁻¹)).mono ?_,fun x => ?_⟩
  · have M0 : 0 ≤ M := by linarith
    have Q0 : 0 ≤ Q := by linarith
    have i₁ : |k| *M ≤ K*M := mul_le_mul_of_nonneg_right hk M0
    have i₂ : |(|t|+r)| *(A*(1+K)) ≤ (K+1)*(A*(1+K)) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (add_le_add ht r1) (by positivity)
    have i₃ : |h| *(M+|(-1:ℝ)| *Q) ≤ M+Q := by
      rw [abs_neg,abs_one,one_mul]; exact mul_le_of_le_one_left (by positivity) h1
    have i₄ : |(r^2)⁻¹| *(a*(|b|+|c|)*(Real.cosh x₀.1*D)) ≤ U*D := by
      rw [abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
      have c0 := Real.cosh_pos x₀.1
      calc a*(|b|+|c|)*(Real.cosh x₀.1*D) ≤ a*(U*a)*(Real.cosh x₀.1*D) := by gcongr
        _ = (a*r)*(U*D) := by unfold r; ring
        _ ≤ (r*r)*(U*D) := by gcongr
        _ = r^2*(U*D) := by ring
    exact add_le_add (add_le_add (add_le_add i₁ i₂) i₃) i₄
  have e2 : a^2 = r^2*q^2 := by rw [← mul_pow,hrq]
  have base : rawPoint half a k (fun u v => B (u,v)) x.1 x.2 =
      fullBridge a k B x+(h*(a^2*articleBridgeSphereCorrection x.1 x.2)) • nor x.1 x.2 := by
    cases half
    · simp [rawPoint,h,fullBridge]
    · simp only [rawPoint,ite_true,h,one_mul]
      exact halfBridge_raw a k B x
  have eq2 : q^2 • quadSphere x = articleBridgeQuadraticTerm (q • cat x.1 x.2)+
      (q^2*articleBridgeSphereCorrection x.1 x.2) • nor x.1 x.2 := by
    rw [quadratic_homogeneous]; simp only [quadSphere]; module
  have ff : r^2 • ((r^2)⁻¹ • forceVector χ a b c x.1 x.2) = forceVector χ a b c x.1 x.2 :=
    smul_inv_smul₀ (by positivity) _
  rw [base,ev x]
  simp only [w,eq2]
  rw [smul_add (r^2) _ ((r^2)⁻¹ • _),ff,e2]
  generalize articleBridgeQuadraticTerm (q • cat x.1 x.2) = Q'
  generalize forceVector χ a b c x.1 x.2 = F'
  clear_value r q h
  module

end SteklovLean.Realization.Embedding

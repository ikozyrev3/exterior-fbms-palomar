module

public import SteklovLean.Realization.Analytic.BridgeFactor
public import SteklovLean.Realization.Finite.InitialForcedCore

@[expose] public section

/-! **prop:operator, the necks with their force profiles.** The force profile of gradient `|β| ≤ U a` has relative size `O(𝔯)` on every unit patch of the
neck, uniformly in its length, so the forced bridge is `O(𝔯)`-close to the catenoid and the operator comparison holds for it with the actual factor `Ω`.
The proofs of `neck_rest` and `forced_neck` are those of `core_rest` and `forced_core`, with `force_neck_jets` in place of the bound on the
waist core. -/
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace SteklovLean.Realization.Finite.InitialError
open BridgeScale ScaledHolder BridgeTail BridgeCurvature AnnulusGraph
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
local notation "E" => ExteriorAmbient
local notation "Plane" => ℝ × ℝ

/-- The three pieces of the profile in the compactified parameters: `v` is the radial factor. -/
theorem profile_family {v : Param × Plane → ℝ} (hv : ∀ z : Param × Plane, |z.1.1| ≤ 1 → ContDiffAt ℝ ∞ v z) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (b c : ℝ) (x₀ : Plane), |x₀.2| ≤ 4 → ∀ w : ℝ → ℝ, (∀ y : Plane, w (x₀.1+y.1) = v (BridgeCurvature.centre x₀.1 x₀.2,y)) →
      JetBound (ball x₀ 1) ((|b|+|c|)*M) (fun x => (w x.1*(b*Real.cos x.2+c*Real.sin x.2)) • nor x.1 x.2) := by
  have ha (z : Param × Plane) : ContDiffAt ℝ ∞ BridgeCurvature.angle z := by unfold BridgeCurvature.angle; fun_prop
  obtain ⟨M₁,b₁,h₁⟩ := family_jets (f := fun z => (v z*Real.cos (BridgeCurvature.angle z)) • famNor z)
    fun z h => ((hv z h).mul (Real.contDiff_cos.contDiffAt.comp z (ha z))).smul (fam_smooth h).2.1
  obtain ⟨M₂,b₂,h₂⟩ := family_jets (f := fun z => (v z*Real.sin (BridgeCurvature.angle z)) • famNor z)
    fun z h => ((hv z h).mul (Real.contDiff_sin.contDiffAt.comp z (ha z))).smul (fam_smooth h).2.1
  refine ⟨M₁+M₂,by linarith,fun b c x₀ hx₀ w hw => ?_⟩
  have j₁ := h₁ x₀ hx₀ (fun x => (w x.1*Real.cos x.2) • nor x.1 x.2) fun y => by
    simp only [famNor_eq,← hw,Prod.fst_add,Prod.snd_add]; rfl
  have j₂ := h₂ x₀ hx₀ (fun x => (w x.1*Real.sin x.2) • nor x.1 x.2) fun y => by
    simp only [famNor_eq,← hw,Prod.fst_add,Prod.snd_add]; rfl
  have e : (fun x : Plane => (w x.1*(b*Real.cos x.2+c*Real.sin x.2)) • nor x.1 x.2) = fun x =>
      b • ((w x.1*Real.cos x.2) • nor x.1 x.2)+c • ((w x.1*Real.sin x.2) • nor x.1 x.2) := by
    funext x; module
  rw [e]
  refine ((j₁.smul b).add (j₂.smul c)).mono ?_
  nlinarith [abs_nonneg b,abs_nonneg c]

theorem JetBound.congr' {T : Set Plane} (hT : IsOpen T) {M : ℝ} {f g : Plane → E} (h : JetBound T M f) (e : ∀ x ∈ T, g x = f x) : JetBound T M g := by
  intro x hx
  have he : g =ᶠ[𝓝 x] f := Filter.mem_of_superset (hT.mem_nhds hx) e
  refine ⟨(h x hx).1.congr_of_eventuallyEq he,fun j hj => ?_⟩
  rw [he.iteratedFDeriv ℝ j |>.eq_of_nhds]
  exact (h x hx).2 j hj

/-- **The force profile on the whole neck.** On every unit patch the profile of gradient `(b, c)` is bounded, with its derivatives through order five, by
`M (|b| + |c|) 𝔯`, `𝔯 = a cosh σ₀`; the constant does not depend on `σ₀`. -/
theorem force_neck_jets {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a b c : ℝ, 0 < a → ∀ x₀ : Plane, |x₀.2| ≤ 4 →
      JetBound (ball x₀ 1) (a*Real.cosh x₀.1*(|b|+|c|)*M) (fun x => forceVector χ a b c x.1 x.2) := by
  obtain ⟨M₀,h₀,core⟩ := force_jets hc 2
  obtain ⟨C,tail⟩ := force_W_tail hc he hs hm
  have hg (z : Param × Plane) : ContDiffAt ℝ ∞ growth z := by unfold growth; fun_prop
  have hi (z : Param × Plane) (h : |z.1.1| ≤ 1) : ContDiffAt ℝ ∞ (fun z => (growth z)⁻¹) z := (hg z).inv (growth_pos h).ne'
  obtain ⟨M₁,b₁,h₁⟩ := profile_family (v := BridgeCurvature.slope) fun z _ => by unfold BridgeCurvature.slope; fun_prop
  obtain ⟨M₂,b₂,h₂⟩ := profile_family (v := fun z => (growth z)⁻¹) hi
  obtain ⟨M₃,b₃,h₃⟩ := profile_family (v := fun z => (z.1.2.2.1+z.1.2.1*z.2.1)*(growth z)⁻¹) fun z h =>
    ContDiffAt.mul (by fun_prop) (hi z h)
  refine ⟨M₀+M₁+M₃+4*Real.pi*|C| *M₂,by positivity,fun a b c ha x₀ hx₀ => ?_⟩
  have ch := Real.cosh_pos x₀.1
  have ch1 := Real.one_le_cosh x₀.1
  have bc : 0 ≤ |b|+|c| := by positivity
  rcases le_or_gt |x₀.1| 2 with h2 | h2
  · refine (core a b c ha x₀ h2 hx₀).mono ?_
    have e₁ : a*(|b|+|c|)*M₀ ≤ a*Real.cosh x₀.1*(|b|+|c|)*M₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha.le ch1) bc) h₀
    refine e₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 0 ≤ 4*Real.pi*|C| *M₂ := by positivity
    linarith
  · obtain ⟨sg,hsg,pos⟩ : ∃ sg : ℝ, (sg = 1 ∨ sg = -1) ∧ 2 < sg*x₀.1 := by
      rcases le_or_gt 0 x₀.1 with h | h
      · exact ⟨1,Or.inl rfl,by rwa [abs_of_nonneg h,← one_mul x₀.1] at h2⟩
      · exact ⟨-1,Or.inr rfl,by rw [abs_of_neg h] at h2; linarith⟩
    let q := (Real.cosh x₀.1)⁻¹
    have q0 : 0 < q := inv_pos.mpr ch
    have q1 : q ≤ 1 := inv_le_one_of_one_le₀ ch1
    -- the three radial factors
    have j₁ := h₁ b c x₀ hx₀ (fun s => q*Real.sinh s) fun y => (slope_eq _ _ _).symm
    have j₂ := h₂ b c x₀ hx₀ (fun s => (q*Real.cosh s)⁻¹) fun y => by rw [growth_eq]
    have j₃ := h₃ b c x₀ hx₀ (fun s => q*s*(q*Real.cosh s)⁻¹) fun y => by
      rw [growth_eq]; simp only [BridgeCurvature.centre,q]; ring
    have formula (x : Plane) (hx : x ∈ ball x₀ 1) : forceVector χ a b c x.1 x.2 =
        (a*Real.cosh x₀.1*sg) • ((q*Real.sinh x.1*(b*Real.cos x.2+c*Real.sin x.2)) • nor x.1 x.2)+
        (a*Real.cosh x₀.1*(sg*q)) • ((q*x.1*(q*Real.cosh x.1)⁻¹*(b*Real.cos x.2+c*Real.sin x.2)) • nor x.1 x.2)+
        (a*Real.cosh x₀.1*(4*Real.pi*C*q^2)) • (((q*Real.cosh x.1)⁻¹*(b*Real.cos x.2+c*Real.sin x.2)) • nor x.1 x.2) := by
      have d : |x.1-x₀.1| < 1 := (le_max_left _ _).trans_lt (mem_ball.mp hx)
      have d' := abs_lt.mp d
      have W : forceW χ x.1 = sg*(Real.sinh x.1+x.1/Real.cosh x.1)/(4*Real.pi)+C/Real.cosh x.1 := by
        rcases hsg with rfl | rfl
        · rw [tail x.1 (by linarith),one_mul]
        · rw [← force_W_even he,tail (-x.1) (by linarith),Real.sinh_neg,Real.cosh_neg]; ring
      have n : articleBridgeNormal x.1 (x.2 : Real.Angle) = nor x.1 x.2 := nor_eq _ _
      have hq : q*Real.cosh x₀.1 = 1 := inv_mul_cancel₀ ch.ne'
      have cx := (Real.cosh_pos x.1).ne'
      have pi := Real.pi_pos.ne'
      simp only [forceVector,forceHeight,forceAngle,n,W,smul_smul,← add_smul]
      congr 1
      simp only [q]
      field_simp
    refine JetBound.congr' isOpen_ball ?_ formula
    refine (((j₁.smul _).add (j₃.smul _)).add (j₂.smul _)).mono ?_
    have asg : |sg| = 1 := by rcases hsg with rfl | rfl <;> simp
    have r0 : 0 < a*Real.cosh x₀.1 := mul_pos ha ch
    have a₁ : |a*Real.cosh x₀.1*sg| = a*Real.cosh x₀.1 := by rw [abs_mul,asg,mul_one,abs_of_pos r0]
    have a₂ : |a*Real.cosh x₀.1*(sg*q)| ≤ a*Real.cosh x₀.1 := by
      rw [abs_mul,abs_of_pos r0,abs_mul sg,asg,one_mul,abs_of_pos q0]; exact mul_le_of_le_one_right r0.le q1
    have a₃ : |a*Real.cosh x₀.1*(4*Real.pi*C*q^2)| ≤ a*Real.cosh x₀.1*(4*Real.pi*|C|) := by
      rw [abs_mul,abs_of_pos r0,abs_mul (4*Real.pi*C),abs_mul (4*Real.pi),abs_of_pos (by positivity : 0 < 4*Real.pi),abs_of_pos (by positivity : 0 < q^2)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (pow_le_one₀ q0.le q1)) r0.le
    rw [a₁]
    have e₂ := mul_le_mul_of_nonneg_right a₂ (by positivity : 0 ≤ (|b|+|c|)*M₃)
    have e₃ := mul_le_mul_of_nonneg_right a₃ (by positivity : 0 ≤ (|b|+|c|)*M₂)
    have e₄ : 0 ≤ a*Real.cosh x₀.1*(|b|+|c|)*M₀ := by positivity
    nlinarith

/-- On the whole neck the bridge with its profile, before the chart, is the catenoid up to `𝔯²` times bounded jets. -/
theorem neck_rest {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1)
    (hm : 0 < forceMass χ) {K U : ℝ} (hK : 0 < K) (hU : 0 < U) :
    ∃ N : ℝ, 0 < N ∧ ∀ (half : Bool) {B : Plane → ℝ} {R k t a b c : ℝ}, MiddleJet B R K k t →
      |k| ≤ K → |t| ≤ K → 0 < a → |b|+|c| ≤ U*a → ∀ x₀ : Plane, |x₀.2| ≤ 4 →
      let r := a*Real.cosh x₀.1
      r ≤ 1 → 3*r < R →
      ∃ w : Plane → E, JetBound (ball x₀ 1) N w ∧
        ∀ x, rawPoint half a k (fun u v => B (u,v)) x.1 x.2+forceVector χ a b c x.1 x.2 =
          a • cat x.1 x.2+r^2 • w x := by
  obtain ⟨M,hM,hp⟩ := piece_jets
  obtain ⟨A,hA,hfull⟩ := full_rest
  obtain ⟨Q,hQ,hq⟩ := family_jets (f := fun z => articleBridgeQuadraticTerm (famCat z))
    fun z h => quadratic_smooth.contDiffAt.comp z (fam_smooth h).1
  obtain ⟨D,hD,hF⟩ := force_neck_jets hc he hs hm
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
    have i₄ : |(r^2)⁻¹| *(r*(|b|+|c|)*D) ≤ U*D := by
      rw [abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
      have s₁ : r*(|b|+|c|) ≤ r*(U*r) :=
        mul_le_mul_of_nonneg_left (hbc.trans (mul_le_mul_of_nonneg_left ar hU.le)) hr.le
      calc r*(|b|+|c|)*D ≤ r*(U*r)*D := mul_le_mul_of_nonneg_right s₁ hD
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

/-- **The forced bridge on the whole neck** differs, after division by `𝔯 = a cosh σ₀`, from the centred catenoid by at most `C 𝔯` in `C^{4,α}` of the unit
patch, for gradients `|β| ≤ U a`. The constants do not depend on the length of the neck. -/
theorem forced_neck {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x) (hs : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) (half : Bool)
    {α K r₀ U : ℝ} (ha : 0 < α) (ha1 : α < 1) (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 0 < U) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (B : Plane → ℝ) (k t η a b c : ℝ),
      MiddleGraph half α K r₀ k t η B → 0 < a → |b|+|c| ≤ U*a →
      ∀ x₀ : Plane, |x₀.2| ≤ 4 →
        let r := a*Real.cosh x₀.1
        let Y := forcedBridge half χ a k b c B
        r ≤ ε →
        MemScaledHolder (ball x₀ 1) 4 α 1 (fun x => r⁻¹ • (Y x-(bridgeCentre half+a • cat x.1 x.2))) ∧
          scaledHolderNorm (ball x₀ 1) 4 α 1 (fun x => r⁻¹ • (Y x-(bridgeCentre half+a • cat x.1 x.2))) ≤ C*r := by
  let K' := 2*K+1
  have hK' : 0 < K' := by unfold K'; positivity
  obtain ⟨N,hN,rest⟩ := neck_rest hc he hs hm hK' hU
  obtain ⟨M,hM,hp⟩ := piece_jets
  obtain ⟨Q,hQ,hq⟩ := family_jets (f := fun z => articleBridgeQuadraticTerm (famCat z))
    fun z h => quadratic_smooth.contDiffAt.comp z (fam_smooth h).1
  obtain ⟨δ,D,hδ,hδ1,hD,hrest⟩ := chartRest_jets (M+N) (by linarith)
  let P := 1+N+Q+D
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨ε₀,C₀,hε₀,hC₀,h⟩ := displaced_patch ha ha1 hP
  refine ⟨min (min ε₀ δ) (r₀/4),C₀,by positivity,hC₀,?_⟩
  intro B k t η a b c hB apos hbc x₀ hx₀ r Y small
  obtain ⟨hk,ht⟩ := hB.coeff hr₀
  have hr : 0 < r := mul_pos apos (Real.cosh_pos _)
  obtain ⟨⟨r₁,r₂⟩,r₃⟩ := (le_min_iff.trans (and_congr_left fun _ => le_min_iff)).mp small
  have r1 : r ≤ 1 := r₂.trans hδ1
  let q := (Real.cosh x₀.1)⁻¹
  have hrq : r*q = a := by
    have := (Real.cosh_pos x₀.1).ne'
    simp only [r,q]; field_simp
  obtain ⟨p₁,_⟩ := hp x₀ hx₀
  have pQ : JetBound (ball x₀ 1) Q (fun x => articleBridgeQuadraticTerm (q • cat x.1 x.2)) :=
    hq x₀ hx₀ _ fun y => by rw [famCat_eq]; rfl
  obtain ⟨w,hw,ew⟩ := rest half (hB.middleJet hr₀ (K' := K') (by unfold K'; linarith))
    (hk.trans (by unfold K'; linarith)) (ht.trans (by unfold K'; linarith)) apos hbc x₀ hx₀ r1
    (by change 3*r < r₀; linarith)
  change ∀ x, _ = a • cat x.1 x.2+r^2 • w x at ew
  let e := |(1:ℝ)| *r^2+r^3
  have e0 : 0 < e := by unfold e; positivity
  have er : r^2 ≤ e := by unfold e; rw [abs_one,one_mul]; linarith [pow_pos hr 3]
  have er3 : r^3 ≤ e := by unfold e; rw [abs_one,one_mul]; linarith [pow_pos hr 2]
  have c₁ : |e⁻¹*r^2| ≤ 1 := by
    rw [abs_of_pos (by positivity),inv_mul_le_iff₀ e0,mul_one]; exact er
  have c₂ : |e⁻¹*r^3| ≤ 1 := by
    rw [abs_of_pos (by positivity),inv_mul_le_iff₀ e0,mul_one]; exact er3
  -- the displacement in the form required by the patch estimate
  obtain ⟨v,hv,ev⟩ : ∃ v : Plane → E, JetBound (ball x₀ 1) P v ∧ ∀ x ∈ ball x₀ 1,
      Y x+(-bridgeCentre half) = a • cat x.1 x.2+r^2 • (0:E)+e • v x := by
    cases half
    · refine ⟨fun x => (e⁻¹*r^2) • w x,(hw.smul _).mono ?_,fun x _ => ?_⟩
      · have := mul_le_mul_of_nonneg_right c₁ hN.le
        unfold P; linarith
      · have : Y x = a • cat x.1 x.2+r^2 • w x := by
          rw [← ew x]; simp [Y,forcedBridge]
        rw [this,smul_smul,mul_inv_cancel_left₀ e0.ne']
        simp [bridgeCentre]
    · obtain ⟨hden,hr'⟩ := hrest isOpen_ball hr.le r₂ (p₁.pair hw)
      refine ⟨fun x => (e⁻¹*r^2) • (w x+articleBridgeQuadraticTerm (q • cat x.1 x.2))+
        (e⁻¹*r^3) • chartRest (r,(q • cat x.1 x.2,w x)),
        (((hw.add pQ).smul _).add (hr'.smul _)).mono ?_,fun x hx => ?_⟩
      · have i₁ := mul_le_mul_of_nonneg_right c₁ (by linarith : 0 ≤ N+Q)
        have i₂ := mul_le_mul_of_nonneg_right c₂ hD
        unfold P; linarith
      · have raw : Y x = sphereChart (r • (q • cat x.1 x.2+r • w x)) := by
          have : r • (q • cat x.1 x.2+r • w x) = a • cat x.1 x.2+r^2 • w x := by
            rw [smul_add,smul_smul,smul_smul,hrq,← sq]
          rw [this,← ew x]; simp [Y,forcedBridge]
        have E₁ (X X' : E) : e • ((e⁻¹*r^2) • X+(e⁻¹*r^3) • X') = r^2 • X+r^3 • X' := by
          rw [smul_add,smul_smul,smul_smul,mul_inv_cancel_left₀ e0.ne',mul_inv_cancel_left₀ e0.ne']
        have E₂ : r • (q • cat x.1 x.2) = a • cat x.1 x.2 := by rw [smul_smul,hrq]
        rw [raw,chart_expansion r _ _ (hden x hx),E₂]
        beta_reduce
        rw [E₁]
        simp only [bridgeCentre,ite_true]
        module
  have P1 : |(1:ℝ)| ≤ P := by rw [abs_one]; unfold P; linarith
  let Z := fun x => Y x+(-bridgeCentre half)
  have z0 : JetBound (ball x₀ 1) P (fun _ : Plane => (0:E)) := fun x _ =>
    ⟨contDiffAt_const,fun j _ => by
      have : iteratedFDeriv ℝ j (fun _ : Plane => (0:E)) x = 0 := by
        rw [show (fun _ : Plane => (0:E)) = 0 from rfl]; simp
      rw [this]; simpa using hP.le⟩
  have main := h x₀ hx₀ (Y := Z) (u := fun _ => 0) (v := v) apos rfl r₁ P1 z0
    (fun x => by
      rw [show (fun _ : Plane => (0:E)) = (0:ℝ) • quadGraph by funext y; simp,linear_smul,zero_mul])
    hv ev
  have ez : (fun x : Plane => r⁻¹ • (Z x-a • cat x.1 x.2)) =
      fun x => r⁻¹ • (Y x-(bridgeCentre half+a • cat x.1 x.2)) := by
    funext x; simp only [Z]; congr 1; abel
  have m := main.1
  change MemScaledHolder _ _ _ _ (fun x : Plane => r⁻¹ • (Z x-a • cat x.1 x.2)) ∧
    scaledHolderNorm _ _ _ _ (fun x : Plane => r⁻¹ • (Z x-a • cat x.1 x.2)) ≤ C₀*r at m
  rwa [ez] at m


end SteklovLean.Realization.Finite.InitialError

namespace Steklov.Realization.Analytic.Jets
open SteklovLean.Realization.Finite SteklovLean.Realization.Finite.ScaledHolder SteklovLean.Realization.Finite.BridgeCurvature

/-- **A chart that is `O(𝔯)`-close to a translated catenoid, with the actual factor `Ω`.** If on an open convex patch `D` in the unit ball about `x₀` the chart `Y`, divided by
`𝔯 = a cosh σ₀`, differs from `c + Cat_a` by at most `K₁ 𝔯` with its derivatives through order three, and a rigid motion sends `c` into the exterior `|x| ≥ 1`, then
`𝔯² Ω J Ω⁻¹` differs from `L_cat` by `C 𝔯`. -/
theorem near_catenoid_omega {K₁ : ℝ} (hK₁ : 0 ≤ K₁) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (α a M : ℝ) (x₀ : ℝ × ℝ) (D : Set (ℝ × ℝ)) (c : ExteriorAmbient) (Y : ℝ × ℝ → ExteriorAmbient) (u : Fin 6 → ℝ × ℝ → ℝ), IsOpen D → Convex ℝ D → D ⊆ ball x₀ 1 → 0 ≤ α → α ≤ 1 → 0 < a →
      |x₀.2| ≤ 4 → a * Real.cosh x₀.1 ≤ ε → 0 ≤ M →
      C3Bound D (K₁ * (a * Real.cosh x₀.1)) (fun x => (a * Real.cosh x₀.1)⁻¹ • (Y x - (c + a • cat x.1 x.2))) →
      (∀ m, HB D (hd α) M (u m)) →
      ∀ (p : ExteriorAmbient) (Q : ExteriorAmbient ≃ₗᵢ[ℝ] ExteriorAmbient), 1 ≤ ‖p + Q c‖ →
        let w := scalarJet fun q => articleAuxiliaryRadialOmegaAmbient (p + Q (Y q))
        (∀ k, IsJet D (jetOf Y k)) ∧ IsJet D w ∧ (∀ q ∈ D, 0 < gdet (entries (jetOf Y) w q)) ∧
        HB D (hd α) (C * (a * Real.cosh x₀.1) * M) fun q =>
          catOperator q.1 (fun m => u m q) - (a * Real.cosh q.1) ^ 2 * conjJacobi (entries (jetOf Y) w q) fun m => u m q := by
  obtain ⟨M₀, hM₀, hp⟩ := piece_jets
  obtain ⟨ε₁, C₁, hε₁, hC₁, h₁⟩ := near_catenoid_operator
  obtain ⟨K', hK', h₃⟩ := omega_exterior
  let C₂ := K₁ + M₀
  have hC₂ : 0 < C₂ := by simp only [C₂]; linarith
  let P := 288 * K' ^ 2 * C₂
  have hP : 0 < P := by positivity
  refine ⟨min 1 (min (ε₁ / (K₁ + P)) (1 / (4 * C₂))), C₁ * (K₁ + P), by positivity, by positivity, ?_⟩
  intro α a M x₀ D c Y u hD hDc hDb hα hα1 apos hx₀ hρ hM m hu p Q hp1 w
  obtain ⟨r1, r3, r4⟩ : a * Real.cosh x₀.1 ≤ 1 ∧ a * Real.cosh x₀.1 ≤ ε₁ / (K₁ + P) ∧ a * Real.cosh x₀.1 ≤ 1 / (4 * C₂) := by
    simpa only [le_min_iff] using hρ
  set ρ := a * Real.cosh x₀.1 with hρd
  have hcosh := Real.cosh_pos x₀.1
  have hρ0 : 0 < ρ := mul_pos apos hcosh
  rw [le_div_iff₀ (by positivity)] at r3
  rw [le_div_iff₀ (by positivity)] at r4
  set N := fun x : ℝ × ℝ => ρ⁻¹ • (Y x - (c + a • cat x.1 x.2)) with hN
  have cN : ContDiffOn ℝ 3 N D := m.smooth
  let G := fun x : ℝ × ℝ => (Real.cosh x₀.1)⁻¹ • cat x.1 x.2
  have hG : JetBound D M₀ G := fun q hq => (hp x₀ hx₀).1 q (hDb hq)
  have cG : ContDiff ℝ 3 G := cat_contDiff.const_smul _
  have e : (fun q => Y q - c) = ρ • (N + G) := funext fun q => by
    have h1 : ρ * (Real.cosh x₀.1)⁻¹ = a := by rw [hρd]; field_simp
    simp only [Pi.smul_apply, Pi.add_apply, hN, G, smul_add, smul_inv_smul₀ hρ0.ne', smul_smul, h1]
    abel
  have cS : ContDiffOn ℝ 3 (N + G) D := cN.add cG.contDiffOn
  have cYs : ContDiffOn ℝ 3 Y D := ((cS.const_smul ρ).add (contDiffOn_const (c := c))).congr fun q _ => by
    have := congrFun e q
    simp only [Pi.smul_apply] at this ⊢
    rw [← this, sub_add_cancel]
  have jY (j) (hj : j ≤ 3) (q) (hq : q ∈ D) : ‖iteratedFDeriv ℝ j (fun q => Y q - c) q‖ ≤ C₂ * ρ := by
    have hj' : (j : ℕ∞ω) ≤ 3 := by exact_mod_cast hj
    have c1 : ContDiffAt ℝ j N q := (cN.contDiffAt (hD.mem_nhds hq)).of_le hj'
    have c2 : ContDiffAt ℝ j G q := cG.contDiffAt.of_le hj'
    rw [e, iteratedFDeriv_const_smul_apply (show ContDiffAt ℝ j (N + G) q from c1.add c2), iteratedFDeriv_add_apply c1 c2, norm_smul,
      Real.norm_of_nonneg hρ0.le, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ((hG q hq).2 j (by omega)))) hρ0.le
    exact (m.bound j hj q hq).trans (mul_le_of_le_one_right hK₁ r1)
  obtain ⟨cW, bW, sW⟩ := h₃ p c Q hp1
  let W := fun X => articleAuxiliaryRadialOmegaAmbient (p + Q X)
  have fj := factor_jet (W := W) hα hα1 hDc hD (by positivity : 0 < C₂ * ρ) (by linarith) (by linarith) cW bW hK' sW cYs jY
  have s0 : 0 < W c := articleAuxiliaryRadialOmegaProfile_pos _
  obtain ⟨g1, g2, g3⟩ := h₁ α a (K₁ * ρ) (P * ρ) M x₀ D c Y (fun j q => (W c)⁻¹ * w j q) u hD hDc hDb hα hα1 apos (by positivity) (by positivity) (by linarith) hM m
    (fun j => (fj j).mono (hd_nonneg α) (le_of_eq (by simp only [P]; ring))) hu
  have mb : MapsTo Y D (ball c (1 / 2)) := fun q hq => by
    rw [mem_ball, dist_eq_norm]
    have h := jY 0 (by norm_num) q hq
    rw [norm_iteratedFDeriv_zero] at h
    linarith
  have cL : ContDiff ℝ 3 scalarEmb := scalarEmb.toContinuousLinearMap.contDiff
  refine ⟨g1, isJet_jetOf hD ((cL.comp_contDiffOn (cW.comp cYs mb)).of_le (by norm_num)) 0, g2, (g3.congr fun q _ => ?_).mono (hd_nonneg α)
    (le_of_eq (by ring))⟩
  rw [conjJacobi_const (a := entries (jetOf Y) (fun j q => (W c)⁻¹ * w j q) q) (b := entries (jetOf Y) w q) s0.ne' (fun _ => rfl)
    fun j => (mul_inv_cancel_left₀ s0.ne' (w j q)).symm]


end Steklov.Realization.Analytic.Jets

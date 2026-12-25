module

public import SteklovLean.Realization.Finite.BridgeCurvatureLemma
public import SteklovLean.Realization.Finite.BridgeHalfCurvature

@[expose] public section

/-!
# Curvature of the forced bridges in the waist cores

On the part `|σ| ≤ S` of a bridge with waist `a` and force profile of gradient `|β| ≤ U a` the
normalized curvature `r² H`, `r = a cosh σ`, is at most `C a²`. There `r` is comparable to `a`, so it
suffices that the bridge differs from the centred catenoid by `C r²`; no cancellation is used.
-/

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

/-- The bridge with its force profile, in the coordinates of the ambient space. -/
def forcedBridge (half : Bool) (χ : ℝ → ℝ) (a k b c : ℝ) (B : Plane → ℝ) (x : Plane) : E :=
  let Z := rawPoint half a k (fun u v => B (u,v)) x.1 x.2+forceVector χ a b c x.1 x.2
  if half then sphereChart Z else Z

theorem force_jets {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (S : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a b c : ℝ, 0 < a → ∀ x₀ : Plane, |x₀.1| ≤ S → |x₀.2| ≤ 4 →
      JetBound (ball x₀ 1) (a*(|b|+|c|)*M) (fun x => forceVector χ a b c x.1 x.2) := by
  have sm (b c : ℝ) : ContDiff ℝ ∞ (fun x : Plane => forceVector χ 1 b c x.1 x.2) := by
    have hN : ContDiff ℝ ∞ (fun p : Plane => articleBridgeNormal p.1 (p.2 : Real.Angle)) := by
      simp only [articleBridgeNormal,Real.Angle.cos_coe,Real.Angle.sin_coe,
        Real.tanh_eq_sinh_div_cosh]
      fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')
    exact (force_height_smooth hc 1 b c).smul hN
  obtain ⟨M₁,h₁,b₁⟩ := BoundaryCollar.compact_bounds (isCompact_closedBall (0:Plane) (|S|+5))
    (fun x _ => (sm 1 0).contDiffAt) 5
  obtain ⟨M₂,h₂,b₂⟩ := BoundaryCollar.compact_bounds (isCompact_closedBall (0:Plane) (|S|+5))
    (fun x _ => (sm 0 1).contDiffAt) 5
  refine ⟨M₁+M₂,by linarith,fun a b c ha x₀ h1 h2 => ?_⟩
  have mem {x : Plane} (hx : x ∈ ball x₀ 1) : x ∈ closedBall (0:Plane) (|S|+5) := by
    rw [mem_closedBall_zero_iff]
    have n₀ : ‖x₀‖ ≤ |S|+4 := by
      rw [Prod.norm_def]
      exact max_le (h1.trans (by linarith [le_abs_self S])) (h2.trans (by linarith [abs_nonneg S]))
    have := norm_sub_norm_le x x₀
    rw [mem_ball_iff_norm] at hx
    linarith
  have j₁ : JetBound (ball x₀ 1) M₁ (fun x => forceVector χ 1 1 0 x.1 x.2) :=
    fun x hx => ⟨(sm 1 0).contDiffAt,fun j hj => b₁ x (mem hx) j hj⟩
  have j₂ : JetBound (ball x₀ 1) M₂ (fun x => forceVector χ 1 0 1 x.1 x.2) :=
    fun x hx => ⟨(sm 0 1).contDiffAt,fun j hj => b₂ x (mem hx) j hj⟩
  have e : (fun x : Plane => forceVector χ a b c x.1 x.2) = fun x =>
      (a*b) • forceVector χ 1 1 0 x.1 x.2+(a*c) • forceVector χ 1 0 1 x.1 x.2 := by
    funext x
    simp only [forceVector,forceHeight,forceAngle]
    module
  rw [e]
  refine ((j₁.smul _).add (j₂.smul _)).mono ?_
  rw [abs_mul,abs_mul,abs_of_pos ha]
  have p₁ : 0 ≤ a*|b| *M₂ := by positivity
  have p₂ : 0 ≤ a*|c| *M₁ := by positivity
  linarith

/-- In the core the bridge, before the chart, is the catenoid up to `r²` times bounded jets. -/
theorem core_rest {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) {S K U : ℝ} (hK : 0 < K) (hU : 0 < U) :
    ∃ N : ℝ, 0 < N ∧ ∀ (half : Bool) {B : Plane → ℝ} {R k t a b c : ℝ}, MiddleJet B R K k t →
      |k| ≤ K → |t| ≤ K → 0 < a → |b|+|c| ≤ U*a → ∀ x₀ : Plane, |x₀.1| ≤ S → |x₀.2| ≤ 4 →
      let r := a*Real.cosh x₀.1
      r ≤ 1 → 3*r < R →
      ∃ w : Plane → E, JetBound (ball x₀ 1) N w ∧
        ∀ x, rawPoint half a k (fun u v => B (u,v)) x.1 x.2+forceVector χ a b c x.1 x.2 =
          a • cat x.1 x.2+r^2 • w x := by
  obtain ⟨M,hM,hp⟩ := piece_jets
  obtain ⟨A,hA,hfull⟩ := full_rest
  obtain ⟨Q,hQ,hq⟩ := family_jets (f := fun z => articleBridgeQuadraticTerm (famCat z))
    fun z h => quadratic_smooth.contDiffAt.comp z (fam_smooth h).1
  obtain ⟨D,hD,hF⟩ := force_jets hc S
  refine ⟨K*M+(K+1)*(A*(1+K))+(M+Q)+U*D,by positivity,?_⟩
  intro half B R k t a b c hB hk ht apos hbc x₀ hs hx₀ r r1 hR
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
    ((hF a b c apos x₀ hs hx₀).smul (r^2)⁻¹)).mono ?_,fun x => ?_⟩
  · have M0 : 0 ≤ M := by linarith
    have Q0 : 0 ≤ Q := by linarith
    have i₁ : |k| *M ≤ K*M := mul_le_mul_of_nonneg_right hk M0
    have i₂ : |(|t|+r)| *(A*(1+K)) ≤ (K+1)*(A*(1+K)) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (add_le_add ht r1) (by positivity)
    have i₃ : |h| *(M+|(-1:ℝ)| *Q) ≤ M+Q := by
      rw [abs_neg,abs_one,one_mul]; exact mul_le_of_le_one_left (by positivity) h1
    have i₄ : |(r^2)⁻¹| *(a*(|b|+|c|)*D) ≤ U*D := by
      rw [abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
      have s₁ : a*(|b|+|c|) ≤ a*(U*a) := mul_le_mul_of_nonneg_left hbc apos.le
      have s₂ : U*(a*a) ≤ U*(r*r) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ar ar apos.le hr.le) hU.le
      calc a*(|b|+|c|)*D ≤ U*(r*r)*D := mul_le_mul_of_nonneg_right (by linarith) hD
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

/-- **The waist core.** On `|σ| ≤ S` the bridge with its force profile differs, after division by
`r = a cosh σ₀`, from the centred catenoid by at most `C a` in `C^{4,α}` of the unit patch, and its
normalized curvature `r² H` is at most `C a²` in `C^{0,α}`. The constants depend only on the bounds of
the middle graph, on `S`, `U`, `χ` and `α`. -/
theorem forced_core {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (half : Bool) {α K r₀ S U : ℝ} (ha : 0 < α)
    (ha1 : α < 1) (hK : 0 < K) (hr₀ : 0 < r₀) (hU : 0 < U) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (B : Plane → ℝ) (k t η a b c : ℝ),
      MiddleGraph half α K r₀ k t η B → 0 < a → a ≤ ε → |b|+|c| ≤ U*a →
      ∀ x₀ : Plane, |x₀.1| ≤ S → |x₀.2| ≤ 4 →
        let r := a*Real.cosh x₀.1
        let Y := forcedBridge half χ a k b c B
        (MemScaledHolder (ball x₀ 1) 4 α 1
            (fun x => r⁻¹ • (Y x-(bridgeCentre half+a • cat x.1 x.2))) ∧
          scaledHolderNorm (ball x₀ 1) 4 α 1
            (fun x => r⁻¹ • (Y x-(bridgeCentre half+a • cat x.1 x.2))) ≤ C*a) ∧
        (∀ x ∈ ball x₀ 1, 0 < patchGram Y x ∧ |r^2*meanTrace Y x| ≤ C*a^2) ∧
        ∀ x ∈ ball x₀ 1, ∀ y ∈ ball x₀ 1,
          |r^2*meanTrace Y x-r^2*meanTrace Y y| ≤ C*a^2*dist x y^α := by
  let K' := 2*K+1
  have hK' : 0 < K' := by unfold K'; positivity
  obtain ⟨N,hN,rest⟩ := core_rest hc (S := S) hK' hU
  obtain ⟨M,hM,hp⟩ := piece_jets
  obtain ⟨Q,hQ,hq⟩ := family_jets (f := fun z => articleBridgeQuadraticTerm (famCat z))
    fun z h => quadratic_smooth.contDiffAt.comp z (fam_smooth h).1
  obtain ⟨δ,D,hδ,hδ1,hD,hrest⟩ := chartRest_jets (M+N) (by linarith)
  let P := 1+N+Q+D
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨ε₀,C₀,hε₀,hC₀,h⟩ := displaced_patch ha ha1 hP
  let T := Real.cosh S
  have hT : 1 ≤ T := Real.one_le_cosh _
  let ε := min (min ε₀ δ) (r₀/4)/T
  have hε : 0 < ε := by unfold ε; positivity
  refine ⟨ε,2*(C₀+1)*T^2,hε,by positivity,?_⟩
  intro B k t η a b c hB apos haε hbc x₀ hs hx₀ r Y
  obtain ⟨hk,ht⟩ := hB.coeff hr₀
  have hr : 0 < r := mul_pos apos (Real.cosh_pos _)
  have ch : Real.cosh x₀.1 ≤ T := by
    rw [Real.cosh_le_cosh]
    exact hs.trans (le_abs_self S)
  have rT : r ≤ a*T := mul_le_mul_of_nonneg_left ch apos.le
  have small : r ≤ min (min ε₀ δ) (r₀/4) :=
    rT.trans ((le_div_iff₀ (by linarith)).mp haε)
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
    (hk.trans (by unfold K'; linarith)) (ht.trans (by unfold K'; linarith)) apos hbc x₀ hs hx₀ r1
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
  have tr (x : Plane) : meanTrace Z x = meanTrace Y x := by
    unfold meanTrace; rw [jet_translate]
  have gr (x : Plane) : patchGram Z x = patchGram Y x := by
    unfold patchGram; rw [jet_translate]
  have ez : (fun x : Plane => r⁻¹ • (Z x-a • cat x.1 x.2)) =
      fun x => r⁻¹ • (Y x-(bridgeCentre half+a • cat x.1 x.2)) := by
    funext x; simp only [Z]; congr 1; abel
  change (MemScaledHolder _ _ _ _ (fun x : Plane => r⁻¹ • (Z x-a • cat x.1 x.2)) ∧
    scaledHolderNorm _ _ _ _ (fun x : Plane => r⁻¹ • (Z x-a • cat x.1 x.2)) ≤ C₀*r) ∧ _ at main
  simp only [tr,gr,ez] at main
  obtain ⟨⟨m₁,m₂⟩,m₃,m₄⟩ := main
  have T2 : T ≤ T^2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have s₁ : C₀*r ≤ 2*(C₀+1)*T^2*a := by
    have := mul_le_mul_of_nonneg_left (rT.trans (mul_le_mul_of_nonneg_left T2 apos.le)) hC₀
    have : 0 ≤ (C₀+2)*(a*T^2) := by positivity
    linarith
  have s₂ : C₀*(r^3+|(1:ℝ)| *r^2) ≤ 2*(C₀+1)*T^2*a^2 := by
    have r3 : r^3 ≤ r^2 := pow_le_pow_of_le_one hr.le r1 (by norm_num)
    have r4 : r^2 ≤ (a*T)^2 := pow_le_pow_left₀ hr.le rT 2
    rw [abs_one,one_mul]
    have := mul_le_mul_of_nonneg_left (show r^3+r^2 ≤ 2*(a*T)^2 by linarith) hC₀
    have : 0 ≤ 2*(a*T)^2 := by positivity
    linarith
  exact ⟨⟨m₁,m₂.trans s₁⟩,fun x hx => ⟨(m₃ x hx).1,(m₃ x hx).2.trans s₂⟩,fun x hx y hy =>
    (m₄ x hx y hy).trans (mul_le_mul_of_nonneg_right s₂ (by positivity))⟩

end SteklovLean.Realization.Finite.InitialError

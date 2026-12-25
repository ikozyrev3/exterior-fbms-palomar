module

public import SteklovLean.Realization.Embedding.BridgeJets
public import SteklovLean.Realization.Embedding.ChartTube
public import SteklovLean.Realization.Finite.CoreChart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The tube condition along one bridge. At the parameter `x₀` the bridge has the scale
`r = a cosh σ`, and on a patch of fixed parameter size the condition holds with `κ = C/r`. -/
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

private abbrev Plane := ℝ × ℝ

/-- **The placed bridge** (after the sphere chart for a half bridge) is the centred catenoid up
to `r²` times bounded jets, uniformly along its length. -/
theorem bridge_shape {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hsup : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) {K U : ℝ} (hK : 0 < K) (hU : 0 < U) :
    ∃ N δ : ℝ, 1 ≤ N ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ (half : Bool) {B : ℝ × ℝ → ℝ} {R k t a b c : ℝ},
      MiddleJet B R K k t → |k| ≤ K → |t| ≤ K → 0 < a → |b|+|c| ≤ U*a →
      ∀ x₀ : ℝ × ℝ, |x₀.2| ≤ 4 →
      let r := a*Real.cosh x₀.1
      r ≤ δ → 3*r < R →
      ∃ w : ℝ × ℝ → ExteriorAmbient, JetBound (ball x₀ 1) N w ∧
        ∀ x ∈ ball x₀ 1, forcedBridge half χ a k b c B x =
          bridgeCentre half + a • cat x.1 x.2+r^2 • w x := by
  obtain ⟨N,hN,rest⟩ := bridge_rest hc he hsup hm hK hU
  obtain ⟨M,hM,hp⟩ := piece_jets
  obtain ⟨Q,hQ,hq⟩ := family_jets (f := fun z => articleBridgeQuadraticTerm (famCat z))
    fun z h => quadratic_smooth.contDiffAt.comp z (fam_smooth h).1
  obtain ⟨δ,D,hδ,hδ1,hD,hrest⟩ := chartRest_jets (M+N) (by linarith)
  refine ⟨N+Q+D,δ,by linarith,hδ,hδ1,?_⟩
  intro half B R k t a b c hB hk ht apos hbc x₀ hx₀ r hr1 hR
  have hr : 0 < r := mul_pos apos (Real.cosh_pos _)
  have r1 : r ≤ 1 := hr1.trans hδ1
  let q := (Real.cosh x₀.1)⁻¹
  have hrq : r*q = a := by
    have := (Real.cosh_pos x₀.1).ne'
    simp only [r,q]; field_simp
  obtain ⟨p₁,_⟩ := hp x₀ hx₀
  have pQ : JetBound (ball x₀ 1) Q (fun x => articleBridgeQuadraticTerm (q • cat x.1 x.2)) :=
    hq x₀ hx₀ _ fun y => by rw [famCat_eq]; rfl
  obtain ⟨w,hw,ew⟩ := rest half hB hk ht apos hbc x₀ hx₀ r1 hR
  change ∀ x, _ = a • cat x.1 x.2+r^2 • w x at ew
  cases half
  · refine ⟨w,hw.mono (by linarith),fun x _ => ?_⟩
    have : forcedBridge false χ a k b c B x = a • cat x.1 x.2+r^2 • w x := by
      rw [← ew x]; simp [forcedBridge]
    rw [this]
    simp [bridgeCentre]
  · obtain ⟨hden,hr'⟩ := hrest isOpen_ball hr.le hr1 (p₁.pair hw)
    refine ⟨fun x => (w x+articleBridgeQuadraticTerm (q • cat x.1 x.2))+
      r • chartRest (r,(q • cat x.1 x.2,w x)),((hw.add pQ).add (hr'.smul r)).mono ?_,
      fun x hx => ?_⟩
    · rw [abs_of_pos hr]
      nlinarith
    · have raw : forcedBridge true χ a k b c B x = sphereChart (r • (q • cat x.1 x.2+r • w x)) := by
        have : r • (q • cat x.1 x.2+r • w x) = a • cat x.1 x.2+r^2 • w x := by
          rw [smul_add,smul_smul,smul_smul,hrq,← sq]
        rw [this,← ew x]; simp [forcedBridge]
      have E₂ : r • (q • cat x.1 x.2) = a • cat x.1 x.2 := by rw [smul_smul,hrq]
      rw [raw,chart_expansion r _ _ (hden x hx),E₂]
      simp only [bridgeCentre,ite_true]
      module

/-- A bound for the second jet makes the derivative Lipschitz. -/
theorem JetBound.fderiv_lipschitz {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : ℝ × ℝ} {M : ℝ} {f : ℝ × ℝ → F} (h : JetBound (ball x₀ 1) M f) :
    (∀ x ∈ ball x₀ 1, ‖fderiv ℝ f x‖ ≤ M) ∧ ∀ x ∈ ball x₀ 1, ∀ y ∈ ball x₀ 1,
      ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ M*‖x-y‖ := by
  refine ⟨fun x hx => ?_,fun x hx y hy => ?_⟩
  · rw [← norm_iteratedFDeriv_one]
    exact (h x hx).2 1 (by norm_num)
  · refine (convex_ball x₀ 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ f)
      (fun z hz => ?_) (fun z hz => ?_) hy hx
    · exact ((h z hz).1.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
    · rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
      exact (h z hz).2 2 (by norm_num)

theorem cat_fderiv_lower (x w : ℝ × ℝ) :
    Real.cosh x.1*‖w‖ ≤ ‖fderiv ℝ (fun y : ℝ × ℝ => cat y.1 y.2) x w‖ := by
  have e : fderiv ℝ (fun y : ℝ × ℝ => cat y.1 y.2) x w = w.1 • catS x.1 x.2+w.2 • catT x.1 x.2 := by
    rw [← (cat_frame x).1,← (cat_frame x).2,← map_smul,← map_smul,← map_add]
    congr 1
    ext <;> simp
  obtain ⟨_,n₁,n₂,_,_,o⟩ := frame_norms x.1 x.2
  have cp := Real.cosh_pos x.1
  have sq : ‖w.1 • catS x.1 x.2+w.2 • catT x.1 x.2‖^2 = Real.cosh x.1^2*(w.1^2+w.2^2) := by
    rw [norm_add_sq_real,norm_smul,norm_smul,n₁,n₂,inner_smul_left,inner_smul_right,o]
    simp only [Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  rw [e]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [sq,mul_pow]
  gcongr
  rcases max_choice ‖w.1‖ ‖w.2‖ with h|h
  · rw [Prod.norm_def,h,Real.norm_eq_abs,sq_abs]; nlinarith [sq_nonneg w.2]
  · rw [Prod.norm_def,h,Real.norm_eq_abs,sq_abs]; nlinarith [sq_nonneg w.1]

/-- **The tube condition on one patch of a bridge**, with `κ = C/r` at the scale `r = a cosh σ`.
The patch radius `θ` and `C` do not depend on the waist or on the position along the neck. -/
theorem bridge_patch_tube {χ : ℝ → ℝ} (hc : ContDiff ℝ ∞ χ) (he : ∀ x, χ (-x) = χ x)
    (hsup : tsupport χ ⊆ Ioo (-1) 1) (hm : 0 < forceMass χ) {K U : ℝ} (hK : 0 < K) (hU : 0 < U) :
    ∃ θ δ C : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < δ ∧ 0 < C ∧
      ∀ (half : Bool) {B : ℝ × ℝ → ℝ} {R k t a b c : ℝ},
      MiddleJet B R K k t → |k| ≤ K → |t| ≤ K → 0 < a → |b|+|c| ≤ U*a →
      ∀ x₀ : ℝ × ℝ, |x₀.2| ≤ 4 →
      let r := a*Real.cosh x₀.1
      let Y := forcedBridge half χ a k b c B
      r ≤ δ → 3*r < R →
      (∀ x ∈ ball x₀ θ, DifferentiableAt ℝ Y x) ∧
      ∀ x ∈ ball x₀ θ, ∀ y ∈ ball x₀ θ, r/2*‖x-y‖ ≤ ‖Y x-Y y‖ ∧
        tubeCondition (C/r) (Y x) (Y y) (unitCross (fderiv ℝ Y x)) (unitCross (fderiv ℝ Y y)) := by
  obtain ⟨N,δ₀,hN,hδ₀,hδ1,shape⟩ := bridge_shape hc he hsup hm hK hU
  obtain ⟨M,hM,hp⟩ := piece_jets
  let L := M+N
  have hL : 2 ≤ L := by unfold L; linarith
  refine ⟨1/(4*M),min δ₀ (1/(4*N)),4*L+32*L^2,by positivity,?_,by positivity,by positivity,?_⟩
  · rw [div_le_one (by positivity)]; linarith
  intro half B R k t a b c hB hk ht apos hbc x₀ hx₀ r Y hr' hR
  have hr : 0 < r := mul_pos apos (Real.cosh_pos _)
  have r₁ : r ≤ δ₀ := hr'.trans (min_le_left _ _)
  have r₂ : r*N ≤ 1/4 := by
    have := hr'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have r1 : r ≤ 1 := r₁.trans hδ1
  obtain ⟨w,hw,ew⟩ := shape half hB hk ht apos hbc x₀ hx₀ r₁ hR
  change ∀ x ∈ ball x₀ 1, Y x = _+r^2 • w x at ew
  obtain ⟨p₁,_⟩ := hp x₀ hx₀
  let q := (Real.cosh x₀.1)⁻¹
  let G := fun x : Plane => q • cat x.1 x.2
  change JetBound (ball x₀ 1) M G at p₁
  have hrq : r*q = a := by
    have := (Real.cosh_pos x₀.1).ne'
    simp only [r,q]; field_simp
  have sub : ball x₀ (1/(4*M)) ⊆ ball x₀ 1 := ball_subset_ball (by
    rw [div_le_one (by positivity)]; linarith)
  have hd (x : Plane) (hx : x ∈ ball x₀ 1) :
      HasFDerivAt Y (r • fderiv ℝ G x+r^2 • fderiv ℝ w x) x := by
    have h₁ := ((p₁ x hx).1.differentiableAt (by simp)).hasFDerivAt
    have h₂ := ((hw x hx).1.differentiableAt (by simp)).hasFDerivAt
    refine (((h₁.const_smul r).add (h₂.const_smul (r^2))).const_add
      (bridgeCentre half)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy => ?_)
    rw [ew y hy]
    simp only [Pi.add_apply,Pi.smul_apply,G]
    rw [smul_smul,hrq,add_assoc]
  obtain ⟨g₁,g₂⟩ := JetBound.fderiv_lipschitz p₁
  obtain ⟨w₁,w₂⟩ := JetBound.fderiv_lipschitz hw
  have x₀m : x₀ ∈ ball x₀ 1 := mem_ball_self one_pos
  have lower (v : Plane) : 2*(r/2)*‖v‖ ≤ ‖(r • fderiv ℝ G x₀) v‖ := by
    have e : fderiv ℝ G x₀ = q • fderiv ℝ (fun y : Plane => cat y.1 y.2) x₀ :=
      fderiv_const_smul ((BridgeCurvature.cat_smooth.differentiable (by simp)) x₀) q
    rw [e,smul_smul,hrq,_root_.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos apos]
    have := mul_le_mul_of_nonneg_left (cat_fderiv_lower x₀ v) apos.le
    unfold r
    linarith
  have r2 : r^2*N ≤ r*(1/4) := by nlinarith
  have key := patch_condition (convex_ball x₀ (1/(4*M))) (Φ := Y)
    (D := fun x => r • fderiv ℝ G x+r^2 • fderiv ℝ w x) (A := r • fderiv ℝ G x₀)
    (m := r/2) (L := r*L) (Λ := r*L) (by positivity) (by positivity) lower
    (fun x hx => (hd x (sub hx)).hasFDerivWithinAt) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx y hy => ?_)
  · refine ⟨fun x hx => (hd x (sub hx)).differentiableAt,fun x hx y hy => ?_⟩
    obtain ⟨k₁,k₂⟩ := key x hx y hy
    refine ⟨k₁,?_⟩
    rw [(hd x (sub hx)).fderiv,(hd y (sub hy)).fderiv]
    refine k₂.mono (le_of_eq ?_)
    field_simp
    ring
  · have e : r • fderiv ℝ G x+r^2 • fderiv ℝ w x-r • fderiv ℝ G x₀ =
        r • (fderiv ℝ G x-fderiv ℝ G x₀)+r^2 • fderiv ℝ w x := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,
      abs_of_pos (by positivity : 0 < r^2)]
    have i₁ : ‖fderiv ℝ G x-fderiv ℝ G x₀‖ ≤ 1/4 := by
      refine (g₂ x (sub hx) x₀ x₀m).trans ?_
      have := (mem_ball_iff_norm.mp hx).le
      calc M*‖x-x₀‖ ≤ M*(1/(4*M)) := by gcongr
        _ = 1/4 := by field_simp
    have i₂ : r^2*‖fderiv ℝ w x‖ ≤ r^2*N := by gcongr; exact w₁ x (sub hx)
    have i₃ := mul_le_mul_of_nonneg_left i₁ hr.le
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,
      abs_of_pos (by positivity : 0 < r^2)]
    have i₁ : r*‖fderiv ℝ G x‖ ≤ r*M := by gcongr; exact g₁ x (sub hx)
    have i₂ : r^2*‖fderiv ℝ w x‖ ≤ r*N := by
      have : r^2 ≤ r := by nlinarith
      gcongr; exact w₁ x (sub hx)
    unfold L; linarith
  · have e : r • fderiv ℝ G x+r^2 • fderiv ℝ w x-(r • fderiv ℝ G y+r^2 • fderiv ℝ w y) =
        r • (fderiv ℝ G x-fderiv ℝ G y)+r^2 • (fderiv ℝ w x-fderiv ℝ w y) := by module
    change ‖r • fderiv ℝ G x+r^2 • fderiv ℝ w x-(r • fderiv ℝ G y+r^2 • fderiv ℝ w y)‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr,
      abs_of_pos (by positivity : 0 < r^2)]
    have i₁ : r*‖fderiv ℝ G x-fderiv ℝ G y‖ ≤ r*(M*‖x-y‖) := by
      gcongr; exact g₂ x (sub hx) y (sub hy)
    have i₂ : r^2*‖fderiv ℝ w x-fderiv ℝ w y‖ ≤ r*(N*‖x-y‖) := by
      have : r^2 ≤ r := by nlinarith
      gcongr; exact w₂ x (sub hx) y (sub hy)
    unfold L; linarith

end SteklovLean.Realization.Embedding
